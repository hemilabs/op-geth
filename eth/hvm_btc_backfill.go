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
	"fmt"
	"runtime/debug"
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
)

const (
	// btcBackfillInterval is how often the backfiller runs a round. Each round requests the missing BTC
	// blocks referenced by at most one L2 block, so this also bounds how often the same missing blocks are
	// re-requested from every peer.
	btcBackfillInterval = 10 * time.Second

	// btcBackfillBlocksPerTick caps how many L2 blocks are scanned per round, bounding body reads per tick.
	btcBackfillBlocksPerTick = 2000

	// btcRequestChunk matches the serve-side per-response cap (maxBtcBlocksServe in eth/protocols/eth), so
	// asking for more hashes in one message would be wasted.
	btcRequestChunk = 32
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
	// headerNumber returns the number of the L2 block with the given hash, or ok=false if no such block is
	// known locally (e.g. it was deleted by a rewind).
	headerNumber(hash common.Hash) (number uint64, ok bool)
	// btcRefs returns the BTC block hashes referenced by the canonical L2 block at number, parents before
	// children. It returns an error if the refs cannot be determined: the block (or its body) is not
	// available locally, or its BtcAttr data cannot be decoded.
	btcRefs(number uint64) (hashes []common.Hash, err error)
	// parentHash returns the parent hash of the L2 block with the given hash, or the zero hash if the block
	// is not known locally.
	parentHash(common.Hash) common.Hash
	// lastPreHvmBlock returns the number and hash of the highest canonical L2 block from before hVM Phase 0
	// activation (genesis if activation is at genesis or not configured). Whenever the scan starts over, this
	// is the first block it reads (see scanOrigin).
	lastPreHvmBlock() (number uint64, hash common.Hash)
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

// parentHash returns the parent hash of the L2 block with the given hash, or the zero hash if the block is not
// known locally. Like btcRefs, it reads the header straight from the database so the scan does not churn the
// BlockChain's shared caches.
func (v blockchainBackfillView) parentHash(hash common.Hash) common.Hash {
	number, ok := rawdb.ReadHeaderNumber(v.db, hash)
	if !ok {
		return common.Hash{}
	}
	header := rawdb.ReadHeader(v.db, hash, number)
	if header == nil {
		return common.Hash{}
	}
	return header.ParentHash
}

func (v blockchainBackfillView) lastPreHvmBlock() (uint64, common.Hash) {
	genesis := rawdb.ReadCanonicalHash(v.db, 0)
	if v.config == nil || v.config.Hvm0Time == nil {
		return 0, genesis
	}
	// preHvm reports whether the canonical block at n exists and is from before activation. The check reads
	// the header of that exact hash, so the answer holds for the returned block even if the chain changes
	// during the search. Block timestamps only increase, so every ancestor of a pre-activation block is also
	// pre-activation, and none of them references a BTC block.
	preHvm := func(n uint64) (common.Hash, bool) {
		hash := rawdb.ReadCanonicalHash(v.db, n)
		if hash == (common.Hash{}) {
			return hash, false
		}
		header := rawdb.ReadHeader(v.db, hash, n)
		return hash, header != nil && !v.config.IsHvm0(header.Time)
	}
	if _, ok := preHvm(0); !ok {
		return 0, genesis // active from genesis
	}
	head, ok := rawdb.ReadHeaderNumber(v.db, rawdb.ReadHeadBlockHash(v.db))
	if !ok {
		return 0, genesis
	}
	// Binary search for the highest pre-activation canonical block in [0, head]. Invariant: lo is
	// pre-activation and the answer is in [lo, hi].
	lo, hi := uint64(0), head
	for lo < hi {
		mid := lo + (hi-lo+1)/2
		if _, ok := preHvm(mid); ok {
			lo = mid
		} else {
			hi = mid - 1
		}
	}
	hash, ok := preHvm(lo)
	if !ok {
		return 0, genesis // the chain changed under the search
	}
	return lo, hash
}

func (v blockchainBackfillView) headerNumber(hash common.Hash) (uint64, bool) {
	return rawdb.ReadHeaderNumber(v.db, hash)
}

func (v blockchainBackfillView) btcRefs(number uint64) ([]common.Hash, error) {
	hash := rawdb.ReadCanonicalHash(v.db, number)
	if hash == (common.Hash{}) {
		return nil, fmt.Errorf("L2 block %d has no canonical hash", number)
	}
	// Read straight from the database rather than through the BlockChain's block getters: those add every
	// block they load to a shared LRU cache of a few hundred entries, so a catch-up scan of up to
	// btcBackfillBlocksPerTick old blocks per round would evict the recent blocks that block import and the
	// engine API rely on, once per round. The scan never revisits a block, so it gains nothing from the cache.
	//
	// A block from before hVM activation references nothing as far as consensus is concerned: block import
	// neither validates nor applies BtcAttributesDeposited data before activation, so whatever such a block
	// carries was never checked (it may not even decode) and no node ever needed the BTC blocks it names.
	// Reading it here would let unvalidated history stop the scan for good, so such a block is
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
// referenced by BtcAttributesDeposited txs, and requests from peers every BTC block referenced by the first
// L2 block that has any the TBC full node does not have (handleBTCBlocks inserts the response into TBC).
// This ensures every node eventually holds — and can therefore serve to syncing peers — every BTC block the
// chain references.
//
// Progress is tracked as lastBTCConfirmedL2Block: the highest L2 block such that every BTC block referenced
// by it and by all lower blocks is present. Blocks at or below it are not rescanned while it stays canonical.
// It is not held in memory: it lives only in the chain database, as the block's hash
// (rawdb.Read/WriteLastBTCConfirmedL2BlockHash), is read whenever it is needed and written whenever it
// changes, so a restart resumes where the previous run left off. Every read and write goes through dbMu, so a
// round's read-modify-write is atomic.
//
// It is stored as a hash rather than a number because finalized blocks can still be replaced: SetHead can
// rewind below the finalized block (clearing finality), after which different blocks are imported at the
// same heights and finalized again. A stored number would silently skip the replaced blocks. Each round
// therefore checks that the stored hash is still the canonical block at its height. If it is not, the scan
// starts over at the last block before hVM Phase 0 activation (see scanOrigin). Nothing below that block
// references a BTC block, so it does not need scanning.
//
// lastBTCConfirmedL2Block never exceeds the finalized L2 block: if the finalized block moves backwards, or a
// stored value is ahead of the current finalized block, it is clamped down to finalized. It is likewise
// clamped down to the head: after an unclean shutdown the head can be repaired to below the finalized block.
// The clamp moves to the confirmed block's own ancestor at that height, not to whatever block is canonical
// there, since the chain may have been rewound and replaced in between (see clampToAncestor).
// No scanning happens while no finalized block is known.
//
// A round never takes the node down: a panic in it (the callbacks reach into the chain database and the TBC
// store) is recovered and reported as the round's error, with the lock released.
//
// Only the missing BTC blocks of one L2 block are pursued at a time, so memory use is bounded by the number
// of BTC blocks a single L2 block references, regardless of how many are missing overall.
type btcBackfiller struct {
	// db holds lastBTCConfirmedL2Block. Access it only under dbMu.
	db    ethdb.KeyValueStore
	chain btcBackfillChain
	// enabled reports false while the TBC full node is unavailable or there are no peers.
	enabled func() bool
	// available reports whether the TBC full node has the full BTC block.
	available func(common.Hash) bool
	// request fans a request for hashes out to peers, abandoning the fan-out early if done is closed (so a
	// shutdown mid-request is not held up by the remaining sends).
	request func(hashes []common.Hash, done <-chan struct{})

	// dbMu serializes every read and write of lastBTCConfirmedL2Block in db.
	dbMu sync.Mutex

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
		quit:      make(chan struct{}),
	}
	log.Info("hVM BTC backfill: resuming", "lastBTCConfirmedL2Block", b.currentLastBTCConfirmedL2Block())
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

// readLastBTCConfirmedL2Block resolves the stored hash of lastBTCConfirmedL2Block to its number and hash. If
// nothing is stored, or the stored block is no longer the canonical block at its height (the chain was
// rewound or reorged past it), it returns scanOrigin, so the scan starts over at the last pre-hVM block.
// stored is the raw value read from the database (zero hash if none), for the caller to decide whether to
// write. The caller must hold b.dbMu.
func (b *btcBackfiller) readLastBTCConfirmedL2Block() (number uint64, hash, stored common.Hash) {
	stored = rawdb.ReadLastBTCConfirmedL2BlockHash(b.db)
	if stored == (common.Hash{}) {
		number, hash = b.scanOrigin()
		return number, hash, stored
	}
	if n, ok := b.chain.headerNumber(stored); ok && b.chain.canonicalHash(n) == stored {
		return n, stored, stored
	}
	number, hash = b.scanOrigin()
	log.Warn("hVM BTC backfill: lastBTCConfirmedL2Block is no longer canonical, restarting the scan at the last pre-hVM block",
		"hash", stored, "restartAt", number+1)
	return number, hash, stored
}

// scanOrigin returns the lastBTCConfirmedL2Block value a scan that starts over begins from: the parent of
// the last pre-hVM block, so the first block the scan reads is the last pre-hVM block itself. It is genesis
// if hVM is active from genesis (or not configured), or if the parent is not available locally.
func (b *btcBackfiller) scanOrigin() (uint64, common.Hash) {
	n, hash := b.chain.lastPreHvmBlock()
	if n == 0 {
		return 0, hash
	}
	parent := b.chain.parentHash(hash)
	if parent == (common.Hash{}) {
		return 0, b.chain.canonicalHash(0)
	}
	return n - 1, parent
}

// writeLastBTCConfirmedL2Block stores the hash of lastBTCConfirmedL2Block in the database. The caller must
// hold b.dbMu.
func (b *btcBackfiller) writeLastBTCConfirmedL2Block(hash common.Hash) {
	rawdb.WriteLastBTCConfirmedL2BlockHash(b.db, hash)
}

// currentLastBTCConfirmedL2Block returns the number of lastBTCConfirmedL2Block as resolved from the database
// (the last pre-hVM block if nothing is stored or the stored block is no longer canonical).
func (b *btcBackfiller) currentLastBTCConfirmedL2Block() uint64 {
	b.dbMu.Lock()
	defer b.dbMu.Unlock()
	n, _, _ := b.readLastBTCConfirmedL2Block()
	return n
}

// tick runs one backfill round: find the first L2 block with missing BTC blocks and request all of them.
// If the scan fails, progress made before the failure is still persisted and the error is returned.
//
// A panic anywhere in the round is recovered and returned as the round's error, so a fault in this
// best-effort background fetch (for example a store read failing underneath a callback) cannot crash the
// process; the sibling detached BTC-request goroutines are contained the same way. The stack is logged
// where the panic is recovered, since the returned error cannot carry it.
func (b *btcBackfiller) tick() (err error) {
	defer func() {
		if r := recover(); r != nil {
			log.Error("hVM BTC backfill: recovered from panic in round", "panic", r, "stack", string(debug.Stack()))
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

	last, missing, err := b.advance(fin)
	if err != nil {
		return fmt.Errorf("scan from lastBTCConfirmedL2Block %d: %w", last, err)
	}

	// Peer sends happen outside the lock. The missing hashes were logged by getNextMissingBtcBlocks.
	if len(missing) > 0 {
		b.request(missing, b.quit)
		return nil
	}
	log.Debug("hVM BTC backfill: no missing BTC blocks", "lastBTCConfirmedL2Block", last, "finalized", fin)
	return nil
}

// advance reads lastBTCConfirmedL2Block, clamps it, scans forward from it and writes it back if it changed,
// all under dbMu so the update is atomic. It returns the new value, the missing BTC blocks to request and
// any scan error (progress made before the error is still written). The lock is released by defer so that a
// panic in the scan cannot leave it held.
func (b *btcBackfiller) advance(fin uint64) (uint64, []common.Hash, error) {
	b.dbMu.Lock()
	defer b.dbMu.Unlock()

	last, lastHash, stored := b.readLastBTCConfirmedL2Block()
	if limit := min(fin, b.chain.headNumber()); last > limit {
		log.Warn("hVM BTC backfill: lastBTCConfirmedL2Block above the finalized block or the head, clamping",
			"from", last, "to", limit, "finalized", fin)
		last, lastHash = b.clampToAncestor(last, lastHash, limit)
	}
	last, lastHash, missing, err := b.getNextMissingBtcBlocks(last, lastHash, fin)
	if lastHash != stored {
		b.writeLastBTCConfirmedL2Block(lastHash)
	}
	return last, missing, err
}

// clampToAncestor returns the ancestor at height limit of the confirmed block (number, hash), found by
// following parent hashes from it. It does not use the canonical hash at limit. dbMu does not hold off chain
// writes, so between the canonicality check in readLastBTCConfirmedL2Block and the clamp the chain can be
// rewound and different blocks imported. The canonical block at limit may then be a replacement whose
// ancestors above the rewind point were never scanned. Storing it would pass every later canonicality check
// and skip those blocks for good. An ancestor of a confirmed block is itself confirmed. If it is no longer
// canonical, the scan's parent check fails, and the next round's canonicality check restarts the scan. If
// the ancestry cannot be followed (a rewind deleted the blocks), the scan restarts at the last pre-hVM block.
func (b *btcBackfiller) clampToAncestor(number uint64, hash common.Hash, limit uint64) (uint64, common.Hash) {
	for ; number > limit; number-- {
		if hash = b.chain.parentHash(hash); hash == (common.Hash{}) {
			origin, originHash := b.scanOrigin()
			log.Warn("hVM BTC backfill: ancestry of lastBTCConfirmedL2Block not available, restarting the scan at the last pre-hVM block",
				"missingParentOf", number, "restartAt", origin+1)
			return origin, originHash
		}
	}
	return number, hash
}

// getNextMissingBtcBlocks scans forward from the block after from (whose hash is fromHash), advancing over
// every L2 block whose referenced BTC blocks are all present, and returns the new lastBTCConfirmedL2Block
// (number and hash) together with every (deduplicated) referenced BTC block hash the TBC full node does not
// have from the first L2 block that has any missing (nil if none). The scan never goes past the finalized
// block fin (or the head, if lower) and reads at most btcBackfillBlocksPerTick L2 blocks per call. It does not
// touch the database; the caller persists the returned value.
//
// If the BTC refs of an L2 block cannot be read, it returns an error along with the progress made up to
// the block just below it: that block cannot be marked confirmed and is retried next round. A panic while
// reading a block is reported the same way, so that a block which panics every round does not also throw
// away the progress made below it every round.
func (b *btcBackfiller) getNextMissingBtcBlocks(from uint64, fromHash common.Hash, fin uint64) (last uint64, lastHash common.Hash, missing []common.Hash, err error) {
	last, lastHash = from, fromHash
	defer func() {
		if r := recover(); r != nil {
			log.Error("hVM BTC backfill: recovered from panic in scan", "l2Number", last+1, "panic", r, "stack", string(debug.Stack()))
			missing, err = nil, fmt.Errorf("panic scanning L2 block %d: %v", last+1, r)
		}
	}()
	limit := min(fin, b.chain.headNumber())

	for scanned := 0; last < limit && scanned < btcBackfillBlocksPerTick; scanned++ {
		select {
		case <-b.quit:
			return last, lastHash, nil, nil
		default:
		}
		next := last + 1
		nextHash := b.chain.canonicalHash(next)
		parent := b.chain.parentHash(nextHash)
		if parent != lastHash {
			return last, lastHash, nil, fmt.Errorf(
				"L2 block %d (%s) has parent %s, not lastBTCConfirmedL2Block %d (%s): chain reorged mid-scan, restarting next round",
				next, nextHash, parent, last, lastHash)
		}
		log.Trace("hVM BTC backfill: checking L2 block for BTC blocks", "number", next, "hash", nextHash)
		refs, err := b.chain.btcRefs(next)
		if err != nil {
			return last, lastHash, nil, fmt.Errorf("read BTC refs of L2 block %d (%s): %w", next, nextHash, err)
		}
		var missing []common.Hash
		seen := make(map[common.Hash]struct{}, len(refs))
		for _, h := range refs {
			if h == (common.Hash{}) {
				// A zero hash is never a real BTC block (e.g. an unset CanonicalTip). It can never become
				// available, so treating it as missing would hold the scan at this L2 block forever.
				continue
			}
			if _, dup := seen[h]; dup {
				continue
			}
			seen[h] = struct{}{}
			if !b.available(h) {
				missing = append(missing, h)
			}
		}
		if len(missing) > 0 {
			log.Info("hVM BTC backfill: L2 block references missing BTC blocks, fetching from peers",
				"l2Number", next, "l2Hash", nextHash, "count", len(missing), "missing", missing)
			return last, lastHash, missing, nil
		}
		last, lastHash = next, nextHash
	}
	return last, lastHash, nil, nil
}
