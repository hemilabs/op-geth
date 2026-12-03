// Copyright 2026 Hemi Labs, Inc.
// This file is part of the go-ethereum library.
//
// The go-ethereum library is free software: you can redistribute it and/or modify
// it under the terms of the GNU Lesser General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// The go-ethereum library is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
// GNU Lesser General Public License for more details.
//
// You should have received a copy of the GNU Lesser General Public License
// along with the go-ethereum library. If not, see <http://www.gnu.org/licenses/>.

package eth

import (
	"bytes"
	"cmp"
	"errors"
	"fmt"
	"slices"
	"sync"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/log"
	"github.com/ethereum/go-ethereum/params"
	"github.com/ethereum/go-ethereum/rlp"
)

const (
	// btcBackfillInterval is how often the backfiller runs a round: scan forward over up to
	// btcBackfillBlocksPerTick L2 blocks, request the BTC blocks newly found missing, and (if
	// btcDeferredRetryInterval has elapsed) re-request the ones still missing from earlier rounds.
	btcBackfillInterval = 10 * time.Second

	// btcBackfillBlocksPerTick caps how many L2 blocks are scanned per round, bounding body reads per tick.
	btcBackfillBlocksPerTick = 2000

	// btcRequestChunk matches the serve-side per-response cap (maxBtcBlocksServe in eth/protocols/eth), so
	// asking for more hashes in one message would be wasted.
	btcRequestChunk = 32

	// btcDeferredRetryInterval is how often the backfiller re-requests BTC blocks it has already scanned past
	// but still does not have (the "deferred" set). The forward scan does not stall on a missing block — it
	// records the missing hashes there and moves on — so this interval, not the round interval, bounds how
	// often a block is asked for again while nothing is arriving. While blocks are arriving the next
	// re-request follows on the next round (see advance). The first request for a newly found block counts
	// as well when nothing else was missing, so that block is not asked for again on the following round.
	btcDeferredRetryInterval = 60 * time.Second

	// maxDeferredBtcHashes bounds the deferred set, and with it the size of the persisted scan state and the
	// work per round, however many BTC blocks are unavailable. When the set is full the forward scan stops
	// advancing (backpressure) until arrivals drain it. 4096 hashes is far more than the handful of
	// historically-unservable blocks this is expected to hold.
	maxDeferredBtcHashes = 4096

	// btcMaxRequestHashesPerRound bounds how many BTC block hashes one round asks peers for, separately for
	// newly found hashes and for the deferred re-request. Without a bound a single round could ask for the
	// whole deferred set — over a hundred request messages, each answerable with megabytes of blocks that the
	// peer serves synchronously on its message loop — and a node far behind on BTC blocks would do so every
	// retry interval. With it, the forward scan stops for the round once it has found this many new missing
	// hashes (it resumes next round), and the deferred re-request walks the set in a rotating window of this
	// size.
	btcMaxRequestHashesPerRound = 4 * btcRequestChunk

	// btcBackfillRequestPeers is how many peers a backfill request larger than one message is spread over.
	btcBackfillRequestPeers = 3

	// btcBackfillScanStateVersion is the schema version of the persisted scan state. A record with any other
	// version is discarded, which is safe: the scan then resumes from lastBTCConfirmedL2Block.
	btcBackfillScanStateVersion = 1
)

// btcBackfillChain is the view of the L2 chain the backfiller needs. Abstracted so the scan logic is
// unit-testable without a full BlockChain.
type btcBackfillChain interface {
	// headNumber returns the current canonical head number.
	headNumber() uint64
	// finalizedNumber returns the finalized block number, or ok=false if none is known.
	finalizedNumber() (uint64, bool)
	// canonicalHash returns the canonical hash at number (zero hash if unknown).
	canonicalHash(number uint64) common.Hash
	// btcRefs returns the BTC block hashes referenced by the canonical L2 block at number, parents before
	// children. It returns an error if the refs cannot be determined: the block (or its body) is not
	// available locally, or its BtcAttr data cannot be decoded.
	btcRefs(number uint64) (hashes []common.Hash, err error)
}

// blockchainBackfillView adapts *core.BlockChain to btcBackfillChain.
type blockchainBackfillView struct {
	bc *core.BlockChain
	// db is the chain database, read directly for block bodies so the scan does not push every historical
	// block it visits through the BlockChain's small shared block cache (see btcRefs).
	db ethdb.Reader
	// config tells which L2 blocks are from before hVM activation (see btcRefs). Nil disables that check.
	config *params.ChainConfig
}

func (v blockchainBackfillView) headNumber() uint64 {
	if h := v.bc.CurrentBlock(); h != nil {
		return h.Number.Uint64()
	}
	return 0
}

func (v blockchainBackfillView) finalizedNumber() (uint64, bool) {
	if h := v.bc.CurrentFinalBlock(); h != nil {
		return h.Number.Uint64(), true
	}
	return 0, false
}

func (v blockchainBackfillView) canonicalHash(number uint64) common.Hash {
	return v.bc.GetCanonicalHash(number)
}

func (v blockchainBackfillView) btcRefs(number uint64) ([]common.Hash, error) {
	hash := rawdb.ReadCanonicalHash(v.db, number)
	if hash == (common.Hash{}) {
		return nil, fmt.Errorf("L2 block %d has no canonical hash", number)
	}
	// Read straight from the database rather than through the BlockChain's block getters: those add every
	// block they load to a shared LRU cache of a few hundred entries, so a catch-up scan of up to
	// btcBackfillBlocksPerTick old blocks per round would evict the recent blocks that block import and the
	// engine API rely on, once per round. The scan never revisits a block, and the few old blocks read again
	// to order a re-request should not displace recent ones either, so nothing here gains from the cache.
	//
	// A block from before hVM activation references nothing as far as consensus is concerned: block import
	// neither validates nor applies BtcAttributesDeposited data before activation, so whatever such a block
	// carries was never checked (it may not even decode) and no node ever needed the BTC blocks it names.
	// Reading it here would let unvalidated history stop the scan or fill the deferred set, so such a block is
	// recognised from its header alone and its body is not read at all.
	if v.config != nil {
		header := rawdb.ReadHeader(v.db, hash, number)
		if header == nil {
			return nil, fmt.Errorf("L2 block %d (%s) not available locally", number, hash)
		}
		if !v.config.IsHvm0(header.Time) {
			return nil, nil
		}
	}
	block := rawdb.ReadBlock(v.db, hash, number)
	if block == nil {
		return nil, fmt.Errorf("L2 block %d (%s) not available locally", number, hash)
	}
	return btcHashesReferencedByBlock(block)
}

// btcHashesReferencedByBlock returns every BTC block hash referenced by block's BtcAttributesDeposited tx:
// the hash of each carried header, in the order the transaction lists them, followed by the canonical tip.
// That order puts parents before children: peers serve, and the receiver stores, blocks in request order, and
// a block whose parent header is not yet known is dropped, so asking for a child first would waste the reply.
// The set of hashes mirrors the extraction the engine API performs on forkchoice updates
// (eth/catalyst/api.go). A block without a BtcAttr tx yields nil. An error is returned if the BtcAttr data or
// any carried header cannot be decoded.
func btcHashesReferencedByBlock(block *types.Block) ([]common.Hash, error) {
	data, err := block.Transactions().ExtractBtcAttrData()
	if err != nil {
		return nil, fmt.Errorf("decode BtcAttr data in L2 block %d (%s): %w", block.NumberU64(), block.Hash(), err)
	}
	if data == nil {
		return nil, nil
	}
	hashes := make([]common.Hash, 0, 1+len(data.Headers))
	for i, headerBytes := range data.Headers {
		var header wire.BlockHeader
		if err := header.Deserialize(bytes.NewReader(headerBytes[:])); err != nil {
			return nil, fmt.Errorf("decode BTC header %d in BtcAttr data of L2 block %d (%s): %w",
				i, block.NumberU64(), block.Hash(), err)
		}
		hashes = append(hashes, common.Hash(header.BlockHash()))
	}
	hashes = append(hashes, common.Hash(data.CanonicalTip))
	return hashes, nil
}

// btcBackfiller periodically walks the canonical L2 chain from low to high, looking at every BTC block hash
// referenced by BtcAttributesDeposited txs, and requests from peers every referenced BTC block the TBC full
// node does not have (handleBTCBlocks inserts the response into TBC). This ensures every node eventually
// holds — and can therefore serve to syncing peers — every BTC block the chain references.
//
// Progress is tracked as lastBTCConfirmedL2Block: the highest L2 block such that every BTC block referenced
// by it and by all lower blocks is present. Blocks at or below it are not rescanned unless the scan is clamped
// down or restarted from genesis (see below).
//
// The scan does not stop at an L2 block with missing BTC blocks, because one block that no peer can supply
// would then hold up everything after it. It records the missing blocks in the deferred set (BTC
// hash -> lowest L2 block that referenced it), to be requested, and moves on, so later L2 blocks — whose BTC blocks peers
// may well have — are still checked. The scan position and the deferred set form the scan state: every BTC
// block referenced by an L2 block in (lastBTCConfirmedL2Block, scanned] is present or in the deferred set.
// Each round drops the deferred entries that have arrived, and lastBTCConfirmedL2Block follows: it is the
// block just below the lowest outstanding entry, or the scan position when nothing is outstanding. The
// deferred set is bounded to maxDeferredBtcHashes: when it is full the scan stops advancing until arrivals
// drain it.
//
// What a round asks of peers is bounded too (btcMaxRequestHashesPerRound): the scan stops for the round once
// it has found that many new missing hashes, and the deferred set is re-requested in a rotating window of
// that size — once per btcDeferredRetryInterval, or on the next round while blocks are arriving.
//
// None of this progress is held in memory between rounds (only request pacing is). lastBTCConfirmedL2Block
// and the scan state live only in the chain database, are read at the start of every round and written back
// together, in one batch, when they changed, so a restart resumes where the previous run left off. Every read
// and write goes through dbMu, so a round's read-modify-write is atomic. The scan state is only an
// optimization on top of lastBTCConfirmedL2Block: if it is absent, undecodable or inconsistent with
// lastBTCConfirmedL2Block, it is discarded and the scan resumes from lastBTCConfirmedL2Block, which
// rediscovers whatever is still missing.
//
// A round never moves either value past the finalized L2 block: the scan only covers finalized blocks, which are not
// expected to change, so there is no reorg handling. As a safeguard the scan state records the hash of the
// block the scan has reached; if that block is ever found replaced, the scan starts over from genesis. If the
// finalized block moves backwards (e.g. a manual SetHead), or a stored value is ahead of the current
// finalized block, the scan position is clamped down to finalized and the deferred entries learned above it
// are dropped. No scanning happens while no finalized block is known, nor while the head is below the scan
// position (after an unclean shutdown the head can be repaired to below the finalized block): the scan waits
// for the head to return, and then checks that the block it had reached is still the same one. A state with
// no recorded block hash (rebuilt from lastBTCConfirmedL2Block alone) has nothing to check and does not
// wait: it is clamped down to the head as well.
//
// A round never takes the node down: a panic in it (the callbacks reach into the chain database and the TBC
// store) is recovered and reported as the round's error, with the lock released.
type btcBackfiller struct {
	// db holds lastBTCConfirmedL2Block and the scan state. Access them only under dbMu.
	db    ethdb.KeyValueStore
	chain btcBackfillChain
	// enabled reports false while the TBC full node is unavailable or there are no peers.
	enabled func() bool
	// available reports whether the TBC full node has the full BTC block.
	available func(common.Hash) bool
	// request fans a request for hashes out to peers, abandoning the fan-out early if done is closed (so a
	// shutdown mid-request is not held up by the remaining sends).
	request func(hashes []common.Hash, done <-chan struct{})

	// dbMu serializes every read and write of lastBTCConfirmedL2Block and the scan state in db, and guards
	// the fields below.
	dbMu sync.Mutex
	// lastRetry is when the deferred set was last re-requested. Deliberately not persisted: after a restart
	// the first timed re-request is one interval out.
	lastRetry time.Time
	// retryCursor is the last hash of the rotating part of a deferred re-request; the next one continues
	// after it (in hash order, wrapping), so a set larger than btcMaxRequestHashesPerRound is walked in turn.
	retryCursor common.Hash
	// lastBackpressureWarn throttles the "deferred set full" warning.
	lastBackpressureWarn time.Time
	// lastWaitLog throttles the "waiting for the head" message.
	lastWaitLog time.Time

	quit     chan struct{}
	stopOnce sync.Once
	wg       sync.WaitGroup
}

// newBtcBackfiller creates a backfiller that keeps its progress (lastBTCConfirmedL2Block) in db.
func newBtcBackfiller(db ethdb.KeyValueStore, chain btcBackfillChain, enabled func() bool, available func(common.Hash) bool, request func([]common.Hash, <-chan struct{})) *btcBackfiller {
	b := &btcBackfiller{
		db:        db,
		chain:     chain,
		enabled:   enabled,
		available: available,
		request:   request,
		lastRetry: time.Now(),
		quit:      make(chan struct{}),
	}
	b.dbMu.Lock()
	st, _ := b.readState()
	b.dbMu.Unlock()
	log.Info("hVM BTC backfill: resuming", "lastBTCConfirmedL2Block", st.confirmed(), "scanned", st.scanned, "deferred", len(st.deferred))
	return b
}

// start launches the background loop.
func (b *btcBackfiller) start() {
	b.wg.Add(1)
	go b.loop()
}

// stop terminates the background loop and waits for it to exit. It is idempotent: a second call (or a call
// after a teardown path has already stopped the backfiller) is a no-op rather than a panic on a closed
// channel.
func (b *btcBackfiller) stop() {
	b.stopOnce.Do(func() { close(b.quit) })
	b.wg.Wait()
}

func (b *btcBackfiller) loop() {
	defer b.wg.Done()

	timer := time.NewTimer(0) // first round immediately
	defer timer.Stop()
	for {
		select {
		case <-timer.C:
			// The loop is the top of the call chain, so errors are logged here; the round is retried on
			// the next tick.
			if err := b.tick(); err != nil {
				log.Error("hVM BTC backfill: round failed", "err", err)
			}
			timer.Reset(btcBackfillInterval)
		case <-b.quit:
			return
		}
	}
}

// readLastBTCConfirmedL2Block returns lastBTCConfirmedL2Block from the database (0 if not stored). The
// caller must hold b.dbMu.
func (b *btcBackfiller) readLastBTCConfirmedL2Block() uint64 {
	if stored := rawdb.ReadLastBTCConfirmedL2Block(b.db); stored != nil {
		return *stored
	}
	return 0
}

// currentLastBTCConfirmedL2Block reads lastBTCConfirmedL2Block from the database.
func (b *btcBackfiller) currentLastBTCConfirmedL2Block() uint64 {
	b.dbMu.Lock()
	defer b.dbMu.Unlock()
	return b.readLastBTCConfirmedL2Block()
}

// btcDeferredEntry is the RLP form of one deferred-set entry.
type btcDeferredEntry struct {
	Hash   common.Hash
	Number uint64
}

// btcBackfillScanRecord is the RLP form of the persisted scan state. RLP struct decoding is positional and
// element-count-strict; a record that does not decode, or carries another Version, is discarded. A change
// that keeps the shape but alters the meaning of a field must bump btcBackfillScanStateVersion.
type btcBackfillScanRecord struct {
	Version uint
	Scanned uint64
	// ScannedHash is the canonical hash of block Scanned when it was passed. It ties the record to the chain
	// it describes: block numbers alone cannot tell that scanned blocks were since replaced.
	ScannedHash common.Hash
	Deferred    []btcDeferredEntry
}

// btcBackfillState is one round's working copy of the persisted state.
type btcBackfillState struct {
	// scanned is the highest L2 block the scan has passed.
	scanned uint64
	// scannedHash is the canonical hash of block scanned when it was passed, or the zero hash if that is not
	// known (the state was rebuilt from lastBTCConfirmedL2Block alone).
	scannedHash common.Hash
	// deferred maps each BTC block hash the scan has passed but TBC still lacks to the lowest L2 block that
	// referenced it.
	deferred map[common.Hash]uint64
}

// confirmed returns the lastBTCConfirmedL2Block this state implies: the block just below the lowest L2 block
// with an outstanding BTC block, or the scan position when nothing is outstanding.
func (st *btcBackfillState) confirmed() uint64 {
	confirmed := st.scanned
	for _, n := range st.deferred {
		confirmed = min(confirmed, n-1)
	}
	return confirmed
}

// readState loads the state from the database. The scan state is used only if it is consistent with
// lastBTCConfirmedL2Block; otherwise it is discarded (stale=true, so the caller rewrites it) and the scan
// resumes from lastBTCConfirmedL2Block with nothing deferred. The caller must hold b.dbMu.
func (b *btcBackfiller) readState() (st *btcBackfillState, stale bool) {
	confirmed := b.readLastBTCConfirmedL2Block()
	fallback := &btcBackfillState{scanned: confirmed, deferred: make(map[common.Hash]uint64)}

	blob := rawdb.ReadBTCBackfillScanState(b.db)
	if len(blob) == 0 {
		return fallback, false
	}
	var rec btcBackfillScanRecord
	if err := rlp.DecodeBytes(blob, &rec); err != nil {
		log.Warn("hVM BTC backfill: discarding undecodable scan state, resuming from lastBTCConfirmedL2Block",
			"lastBTCConfirmedL2Block", confirmed, "err", err)
		return fallback, true
	}
	st = &btcBackfillState{scanned: rec.Scanned, scannedHash: rec.ScannedHash, deferred: make(map[common.Hash]uint64, len(rec.Deferred))}
	valid := rec.Version == btcBackfillScanStateVersion && len(rec.Deferred) <= maxDeferredBtcHashes && rec.Scanned >= confirmed
	for _, e := range rec.Deferred {
		// Every entry must be a real hash learned from a block the scan passed and that is not yet confirmed.
		if e.Hash == (common.Hash{}) || e.Number <= confirmed || e.Number > rec.Scanned {
			valid = false
		}
		st.deferred[e.Hash] = e.Number
	}
	if !valid || st.confirmed() != confirmed {
		log.Warn("hVM BTC backfill: discarding unusable scan state, resuming from lastBTCConfirmedL2Block",
			"lastBTCConfirmedL2Block", confirmed, "version", rec.Version, "scanned", rec.Scanned, "deferred", len(rec.Deferred))
		return fallback, true
	}
	return st, false
}

// writeState stores lastBTCConfirmedL2Block and the scan state in one batch, so the two can never be seen
// out of step. The caller must hold b.dbMu.
func (b *btcBackfiller) writeState(st *btcBackfillState) error {
	if st.scannedHash == (common.Hash{}) {
		st.scannedHash = b.chain.canonicalHash(st.scanned)
	}
	rec := btcBackfillScanRecord{
		Version:     btcBackfillScanStateVersion,
		Scanned:     st.scanned,
		ScannedHash: st.scannedHash,
		Deferred:    make([]btcDeferredEntry, 0, len(st.deferred)),
	}
	for h, n := range st.deferred {
		rec.Deferred = append(rec.Deferred, btcDeferredEntry{Hash: h, Number: n})
	}
	blob, err := rlp.EncodeToBytes(&rec)
	if err != nil {
		return fmt.Errorf("encode scan state: %w", err)
	}
	batch := b.db.NewBatch()
	rawdb.WriteLastBTCConfirmedL2Block(batch, st.confirmed())
	rawdb.WriteBTCBackfillScanState(batch, blob)
	if err := batch.Write(); err != nil {
		return fmt.Errorf("write backfill state: %w", err)
	}
	return nil
}

// tick runs one backfill round: drop the deferred BTC blocks that have arrived, scan forward recording and
// requesting the BTC blocks newly found missing, and — once per btcDeferredRetryInterval, or on the next
// round while blocks are arriving — re-request some of the ones still missing from earlier rounds. If the scan
// fails, progress made before the failure is still persisted and the error is returned.
//
// A panic anywhere in the round is recovered and returned as the round's error, so a fault in this
// best-effort background fetch (for example a store read failing underneath a callback) cannot crash the
// process; the sibling detached BTC-request goroutines are contained the same way.
func (b *btcBackfiller) tick() (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic in backfill round: %v", r)
		}
	}()

	if !b.enabled() {
		return nil
	}

	fin, ok := b.chain.finalizedNumber()
	if !ok {
		log.Debug("hVM BTC backfill: no finalized L2 block yet, skipping round")
		return nil
	}

	confirmed, fresh, retry, err := b.advance(fin)

	// Peer sends happen outside the lock, after the state was written: the deferred set already records
	// every hash about to be requested, so nothing in the stored state depends on the requests having been
	// sent. Newly found missing blocks were logged by scan; the deferred batch is re-requested quietly.
	if len(fresh) > 0 {
		b.request(fresh, b.quit)
	}
	if len(retry) > 0 {
		log.Debug("hVM BTC backfill: re-requesting deferred missing BTC blocks", "count", len(retry))
		b.request(retry, b.quit)
	}
	if err != nil {
		return fmt.Errorf("round at lastBTCConfirmedL2Block %d: %w", confirmed, err)
	}
	if len(fresh) == 0 && len(retry) == 0 {
		log.Debug("hVM BTC backfill: no missing BTC blocks to request", "lastBTCConfirmedL2Block", confirmed, "finalized", fin)
	}
	return nil
}

// advance runs the round's read-modify-write under dbMu, so the update is atomic: read the state, clamp it,
// drop arrived deferred entries, scan forward, and write the state back if it changed. It returns the
// resulting lastBTCConfirmedL2Block, the newly found missing BTC blocks (fresh), the deferred ones due for a
// re-request (retry), and any error; progress made before an error is still written. The lock is released
// by defer so that a panic cannot leave it held.
func (b *btcBackfiller) advance(fin uint64) (confirmed uint64, fresh, retry []common.Hash, err error) {
	b.dbMu.Lock()
	defer b.dbMu.Unlock()

	st, changed := b.readState()
	before := st.scanned

	// The scanned block must still be the block that was scanned. Finalized blocks are not supposed to change,
	// but they can be replaced without any round seeing it happen: rounds do nothing while there are no peers
	// or no finalized block is known, and a head rewind below the finalized block clears finality. Block
	// numbers cannot show that, so the record carries the scanned block's hash. On a mismatch nothing is known
	// about where the chain diverged — lastBTCConfirmedL2Block has no hash of its own — so start over from
	// genesis.
	//
	// The comparison is only meaningful at or below the head. After an unclean shutdown the head can be
	// repaired to below the scanned block while the canonical markers above it are left in place, still naming
	// the old blocks until new ones overwrite them one height at a time; a marker up there matches whether or
	// not the chain growing back underneath is the one that was scanned. So while the scanned block is above
	// the head, the round does nothing and waits for the head to reach it. (The head is sampled before the
	// marker is read: block import writes the marker first and raises the head second, so a head that
	// already covers the scanned block means the marker read next is a live one.)
	head := b.chain.headNumber()
	if st.scannedHash != (common.Hash{}) {
		if st.scanned > head {
			if time.Since(b.lastWaitLog) >= btcDeferredRetryInterval {
				log.Info("hVM BTC backfill: head is below the scanned L2 block, waiting for it to catch up",
					"head", head, "scanned", st.scanned)
				b.lastWaitLog = time.Now()
			}
			return st.confirmed(), nil, nil, nil
		}
		if b.chain.canonicalHash(st.scanned) != st.scannedHash {
			log.Warn("hVM BTC backfill: scanned L2 block is no longer canonical, restarting the scan from genesis",
				"scanned", st.scanned, "hash", st.scannedHash)
			st = &btcBackfillState{deferred: make(map[common.Hash]uint64)}
			changed = true
		}
	}

	limit := min(fin, head)
	if st.scanned > limit {
		log.Warn("hVM BTC backfill: scan position above the finalized block or the head, clamping",
			"from", st.scanned, "to", limit, "finalized", fin)
		st.scanned, st.scannedHash = limit, b.chain.canonicalHash(limit)
		changed = true
		for h, n := range st.deferred {
			if n > limit {
				delete(st.deferred, h) // learned from a block that will be scanned again
			}
		}
	}

	pruned, pruneErr := b.pruneArrived(st)
	// Re-request once per btcDeferredRetryInterval — or on the next round while blocks are arriving (this
	// round dropped some). A reply carries only as many blocks as fit its size limit (a handful of full-size
	// blocks per request), so the rest of a request has to be asked for again, and waiting a whole interval
	// each time would make catching up many times slower. When nothing arrives there is nothing to hurry for:
	// a set of blocks no peer can supply is asked for once per interval, however large it is.
	prevRetry, prevCursor := b.lastRetry, b.retryCursor
	if len(st.deferred) > 0 && (pruned || time.Since(b.lastRetry) >= btcDeferredRetryInterval) {
		b.lastRetry = time.Now()
		missing := make([]common.Hash, 0, len(st.deferred))
		for h := range st.deferred {
			missing = append(missing, h)
		}
		retry = b.nextRetryWindow(missing, st.deferred)
		b.orderByReference(retry, st.deferred)
	}

	nothingMissing := len(st.deferred) == 0
	fresh, scanErr := b.scan(st, limit)
	if nothingMissing && len(fresh) > 0 {
		// The retry clock has been idle since the set was last empty, so it would be due on the very next
		// round, moments after this first request. Start it here. (With older hashes still missing the clock
		// is left alone: newly found ones must not postpone their re-request.)
		b.lastRetry = time.Now()
	}

	if changed || pruned || st.scanned != before {
		if writeErr := b.writeState(st); writeErr != nil {
			// Nothing was stored, so the next round starts again from the previous state; do not request
			// anything on the strength of state that does not exist, and do not count this as a re-request.
			b.lastRetry, b.retryCursor = prevRetry, prevCursor
			return b.readLastBTCConfirmedL2Block(), nil, nil, errors.Join(pruneErr, scanErr, writeErr)
		}
	}
	return st.confirmed(), fresh, retry, errors.Join(pruneErr, scanErr)
}

// nextRetryWindow picks which of the still-missing deferred hashes to re-request: all of them when they fit
// in one round's budget. Otherwise the window always starts with the btcRequestChunk hashes deferred from the
// lowest L2 blocks, and the rest of it is the next hashes in hash order after retryCursor, wrapping around.
//
// The oldest references lead every window because of how blocks are stored: a received block whose parent
// header is unknown is dropped, so when the missing blocks form a chain only the oldest missing ones can be
// stored at all. A window taken purely in hash order would contain them only now and then, and everything
// else it asked for would be downloaded and dropped. The rotating part still walks the whole set in turn, for
// blocks that can be stored in any order. It reorders missing. The caller must hold b.dbMu.
func (b *btcBackfiller) nextRetryWindow(missing []common.Hash, origins map[common.Hash]uint64) []common.Hash {
	if len(missing) <= btcMaxRequestHashesPerRound {
		return missing
	}
	byHash := func(x, y common.Hash) int { return bytes.Compare(x[:], y[:]) }
	slices.SortFunc(missing, func(x, y common.Hash) int {
		if c := cmp.Compare(origins[x], origins[y]); c != 0 {
			return c
		}
		return byHash(x, y)
	})
	window := make([]common.Hash, 0, btcMaxRequestHashesPerRound)
	window = append(window, missing[:btcRequestChunk]...)

	rest := missing[btcRequestChunk:]
	slices.SortFunc(rest, byHash)
	start, found := slices.BinarySearchFunc(rest, b.retryCursor, byHash)
	if found {
		start++
	}
	for i := 0; len(window) < btcMaxRequestHashesPerRound && i < len(rest); i++ {
		window = append(window, rest[(start+i)%len(rest)])
	}
	b.retryCursor = window[len(window)-1]
	return window
}

// orderByReference sorts hashes into the order the L2 chain referenced them: by the L2 block each was deferred
// from (origins), and within one L2 block by position among that block's references. That puts parents before
// children, which matters because peers serve, and the receiver stores, blocks in request order, and a
// received block whose parent header is unknown is dropped.
//
// The stored state keeps only the referencing L2 block, not the position, so each such block is read again
// here: at most one block per hash, for at most one request window. The order holds within one request
// message; a request larger than one message is split over several peers, whose replies can arrive in any
// order. This is best effort. If a block cannot be
// read (or the read panics), its hashes keep their place after the others from that block that could be
// placed, in hash order; the request is still made.
func (b *btcBackfiller) orderByReference(hashes []common.Hash, origins map[common.Hash]uint64) {
	position := make(map[common.Hash]int, len(hashes))
	seen := make(map[uint64]struct{})
	for _, h := range hashes {
		select {
		case <-b.quit:
			return // shutting down: the request is abandoned too, so its order no longer matters
		default:
		}
		n := origins[h]
		if _, done := seen[n]; done {
			continue
		}
		seen[n] = struct{}{}
		for i, ref := range b.refsForOrdering(n) {
			if _, ok := position[ref]; !ok && origins[ref] == n {
				position[ref] = i
			}
		}
	}
	slices.SortFunc(hashes, func(x, y common.Hash) int {
		if c := cmp.Compare(origins[x], origins[y]); c != 0 {
			return c
		}
		px, okx := position[x]
		py, oky := position[y]
		switch {
		case okx && oky:
			return cmp.Compare(px, py)
		case okx:
			return -1
		case oky:
			return 1
		default:
			return bytes.Compare(x[:], y[:])
		}
	})
}

// refsForOrdering returns the BTC references of L2 block n for orderByReference, or nil if they cannot be read.
func (b *btcBackfiller) refsForOrdering(n uint64) (refs []common.Hash) {
	defer func() {
		if r := recover(); r != nil {
			log.Warn("hVM BTC backfill: panic reading an L2 block to order a re-request", "number", n, "panic", r)
			refs = nil
		}
	}()
	refs, err := b.chain.btcRefs(n)
	if err != nil {
		log.Debug("hVM BTC backfill: cannot read an L2 block to order a re-request", "number", n, "err", err)
		return nil
	}
	return refs
}

// pruneArrived drops from the deferred set every BTC block that is now present in TBC and reports whether it
// dropped any. A panic in an availability check is returned as an error; the entries not yet visited simply
// stay for the next round.
func (b *btcBackfiller) pruneArrived(st *btcBackfillState) (pruned bool, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic while checking deferred BTC blocks: %v", r)
		}
	}()
	for h := range st.deferred {
		if b.available(h) {
			delete(st.deferred, h)
			pruned = true
		}
	}
	return pruned, nil
}

// scan advances st.scanned from its current value towards limit, over at most btcBackfillBlocksPerTick L2
// blocks. For each L2 block it adds every referenced BTC block that TBC does not have, and that is not
// already deferred, to st.deferred, and returns those hashes (deduplicated, non-zero) so the caller can
// request them. It does not touch the database; the caller persists st.
//
// It stops early, without passing the current block, when adding that block's missing hashes would exceed
// maxDeferredBtcHashes (backpressure: a block is only passed once everything it references is present or
// tracked), when it has found btcMaxRequestHashesPerRound new missing hashes this round (the request budget;
// it continues from that block next round), and when the BTC refs of a block cannot be read: that block is
// retried next round, and the error is returned along with the progress made below it. A panic in a callback
// is returned the same way.
func (b *btcBackfiller) scan(st *btcBackfillState, limit uint64) (fresh []common.Hash, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic while scanning L2 block %d: %v", st.scanned+1, r)
		}
	}()

	for scanned := 0; st.scanned < limit && scanned < btcBackfillBlocksPerTick; scanned++ {
		select {
		case <-b.quit:
			return fresh, nil
		default:
		}
		next := st.scanned + 1
		nextHash := b.chain.canonicalHash(next)
		log.Trace("hVM BTC backfill: checking L2 block for BTC blocks", "number", next, "hash", nextHash)
		refs, err := b.chain.btcRefs(next)
		if err != nil {
			return fresh, fmt.Errorf("read BTC refs of L2 block %d (%s): %w", next, nextHash, err)
		}
		var missing []common.Hash
		seen := make(map[common.Hash]struct{}, len(refs))
		for _, h := range refs {
			if h == (common.Hash{}) {
				// A zero hash is never a real BTC block (e.g. an unset CanonicalTip). It can never become
				// available, so tracking it as missing would keep it in the deferred set forever.
				continue
			}
			if _, dup := seen[h]; dup {
				continue
			}
			seen[h] = struct{}{}
			if _, tracked := st.deferred[h]; tracked {
				continue // already requested and tracked from a lower L2 block
			}
			if !b.available(h) {
				missing = append(missing, h)
			}
		}

		// Request budget: stop for this round, without passing the block, once the hashes found missing so
		// far plus this block's would exceed what one round asks peers for. Every newly missing hash is then
		// requested in the round that finds it.
		if len(fresh) > 0 && len(fresh)+len(missing) > btcMaxRequestHashesPerRound {
			return fresh, nil
		}
		if len(st.deferred)+len(missing) > maxDeferredBtcHashes {
			// Under sustained backpressure this block is revisited every round; warn only periodically.
			if time.Since(b.lastBackpressureWarn) >= btcDeferredRetryInterval {
				log.Warn("hVM BTC backfill: deferred set full, pausing scan until missing BTC blocks arrive",
					"deferred", len(st.deferred), "cap", maxDeferredBtcHashes, "pausedAt", next)
				b.lastBackpressureWarn = time.Now()
			}
			return fresh, nil
		}
		if len(missing) > 0 {
			sample := missing
			if len(sample) > 8 {
				sample = sample[:8] // bound the log line; count carries the true total
			}
			log.Info("hVM BTC backfill: L2 block references missing BTC blocks, fetching from peers",
				"l2Number", next, "l2Hash", nextHash, "count", len(missing), "missing", sample)
		}
		for _, h := range missing {
			st.deferred[h] = next // the scan runs low to high, so this is the lowest referencing block
		}
		fresh = append(fresh, missing...)
		st.scanned, st.scannedHash = next, nextHash
	}
	return fresh, nil
}
