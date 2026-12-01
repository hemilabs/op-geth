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
	"sync"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/log"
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
	// btcRefs returns the BTC block hashes referenced by the canonical L2 block at number. It returns an
	// error if the refs cannot be determined: the block (or its body) is not available locally, or its
	// BtcAttr data cannot be decoded.
	btcRefs(number uint64) (hashes []common.Hash, err error)
}

// blockchainBackfillView adapts *core.BlockChain to btcBackfillChain.
type blockchainBackfillView struct {
	bc *core.BlockChain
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
	block := v.bc.GetBlockByNumber(number)
	if block == nil {
		return nil, fmt.Errorf("L2 block %d not available locally", number)
	}
	return btcHashesReferencedByBlock(block)
}

// btcHashesReferencedByBlock returns every BTC block hash referenced by block's BtcAttributesDeposited tx:
// the canonical tip plus the hash of each carried header. Mirrors the extraction the engine API performs
// on forkchoice updates (eth/catalyst/api.go). A block without a BtcAttr tx yields nil. An error is returned
// if the BtcAttr data or any carried header cannot be decoded.
func btcHashesReferencedByBlock(block *types.Block) ([]common.Hash, error) {
	data, err := block.Transactions().ExtractBtcAttrData()
	if err != nil {
		return nil, fmt.Errorf("decode BtcAttr data in L2 block %d (%s): %w", block.NumberU64(), block.Hash(), err)
	}
	if data == nil {
		return nil, nil
	}
	hashes := make([]common.Hash, 0, 1+len(data.Headers))
	hashes = append(hashes, common.Hash(data.CanonicalTip))
	for i, headerBytes := range data.Headers {
		var header wire.BlockHeader
		if err := header.Deserialize(bytes.NewReader(headerBytes[:])); err != nil {
			return nil, fmt.Errorf("decode BTC header %d in BtcAttr data of L2 block %d (%s): %w",
				i, block.NumberU64(), block.Hash(), err)
		}
		hashes = append(hashes, common.Hash(header.BlockHash()))
	}
	return hashes, nil
}

// btcBackfiller periodically walks the canonical L2 chain from low to high, looking at every BTC block hash
// referenced by BtcAttributesDeposited txs, and requests from peers every BTC block referenced by the first
// L2 block that has any the TBC full node does not have (handleBTCBlocks inserts the response into TBC).
// This ensures every node eventually holds — and can therefore serve to syncing peers — every BTC block the
// chain references.
//
// Progress is tracked as lastBTCConfirmedL2Block: the highest L2 block such that every BTC block referenced
// by it and by all lower blocks is present. Blocks at or below it are never rescanned. It is not held in
// memory: it lives only in the chain database (rawdb.Read/WriteLastBTCConfirmedL2Block), is read whenever
// it is needed and written whenever it changes, so a restart resumes where the previous run left off. Every
// read and write goes through dbMu, so a round's read-modify-write is atomic.
//
// lastBTCConfirmedL2Block never exceeds the finalized L2 block: the scan only covers finalized blocks, which
// cannot reorg, so no reorg detection is needed. If the finalized block moves backwards (e.g. a manual
// SetHead), or a stored value is ahead of the current finalized block, it is clamped down to finalized. No
// scanning happens while no finalized block is known.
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
	// request fans a request for hashes out to peers.
	request func(hashes []common.Hash)

	// dbMu serializes every read and write of lastBTCConfirmedL2Block in db.
	dbMu sync.Mutex

	quit chan struct{}
	wg   sync.WaitGroup
}

// newBtcBackfiller creates a backfiller that keeps its progress (lastBTCConfirmedL2Block) in db.
func newBtcBackfiller(db ethdb.KeyValueStore, chain btcBackfillChain, enabled func() bool, available func(common.Hash) bool, request func([]common.Hash)) *btcBackfiller {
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

// stop terminates the background loop and waits for it to exit.
func (b *btcBackfiller) stop() {
	close(b.quit)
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

// writeLastBTCConfirmedL2Block stores lastBTCConfirmedL2Block in the database. The caller must hold b.dbMu.
func (b *btcBackfiller) writeLastBTCConfirmedL2Block(n uint64) {
	rawdb.WriteLastBTCConfirmedL2Block(b.db, n)
}

// currentLastBTCConfirmedL2Block reads lastBTCConfirmedL2Block from the database.
func (b *btcBackfiller) currentLastBTCConfirmedL2Block() uint64 {
	b.dbMu.Lock()
	defer b.dbMu.Unlock()
	return b.readLastBTCConfirmedL2Block()
}

// tick runs one backfill round: find the first L2 block with missing BTC blocks and request all of them.
// If the scan fails, progress made before the failure is still persisted and the error is returned.
func (b *btcBackfiller) tick() error {
	if !b.enabled() {
		return nil
	}

	fin, ok := b.chain.finalizedNumber()
	if !ok {
		log.Debug("hVM BTC backfill: no finalized L2 block yet, skipping round")
		return nil
	}

	// Read, advance and write back lastBTCConfirmedL2Block under dbMu so the update is atomic.
	b.dbMu.Lock()
	stored := b.readLastBTCConfirmedL2Block()
	last := stored
	if last > fin {
		log.Warn("hVM BTC backfill: lastBTCConfirmedL2Block above finalized, clamping", "from", last, "to", fin)
		last = fin
	}
	last, missing, err := b.getNextMissingBtcBlocks(last, fin)
	if last != stored {
		b.writeLastBTCConfirmedL2Block(last)
	}
	b.dbMu.Unlock()

	if err != nil {
		return fmt.Errorf("scan from lastBTCConfirmedL2Block %d: %w", last, err)
	}

	// Peer sends happen outside the lock. The missing hashes were logged by getNextMissingBtcBlocks.
	if len(missing) > 0 {
		b.request(missing)
		return nil
	}
	log.Debug("hVM BTC backfill: no missing BTC blocks", "lastBTCConfirmedL2Block", last, "finalized", fin)
	return nil
}

// getNextMissingBtcBlocks scans forward from last+1, advancing over every L2 block whose referenced BTC
// blocks are all present, and returns the new lastBTCConfirmedL2Block together with every (deduplicated)
// referenced BTC block hash the TBC full node does not have from the first L2 block that has any missing
// (nil if none). The scan never goes past the finalized block fin (or the head, if lower) and reads at most
// btcBackfillBlocksPerTick L2 blocks per call. It does not touch the database; the caller persists the
// returned value.
//
// If the BTC refs of an L2 block cannot be read, it returns an error along with the progress made up to
// the block just below it: that block cannot be marked confirmed and is retried next round.
func (b *btcBackfiller) getNextMissingBtcBlocks(last, fin uint64) (uint64, []common.Hash, error) {
	limit := min(fin, b.chain.headNumber())

	for scanned := 0; last < limit && scanned < btcBackfillBlocksPerTick; scanned++ {
		select {
		case <-b.quit:
			return last, nil, nil
		default:
		}
		next := last + 1
		nextHash := b.chain.canonicalHash(next)
		log.Trace("hVM BTC backfill: checking L2 block for BTC blocks", "number", next, "hash", nextHash)
		refs, err := b.chain.btcRefs(next)
		if err != nil {
			return last, nil, fmt.Errorf("read BTC refs of L2 block %d (%s): %w", next, nextHash, err)
		}
		var missing []common.Hash
		seen := make(map[common.Hash]struct{}, len(refs))
		for _, h := range refs {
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
			return last, missing, nil
		}
		last = next
	}
	return last, nil, nil
}
