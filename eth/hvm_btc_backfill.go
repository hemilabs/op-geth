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
	"sync"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/log"
)

const (
	// btcBackfillInterval is how often the backfiller runs a round. Each round requests the missing BTC
	// blocks referenced by at most one L2 block, so this also bounds how often the same missing blocks are
	// re-requested from every peer.
	btcBackfillInterval = 10 * time.Second

	// btcBackfillConfirmations keeps the scan this many L2 blocks behind the head, so it does not chase
	// unsafe-head reorgs.
	btcBackfillConfirmations = 64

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
	// btcRefs returns the BTC block hashes referenced by the canonical L2 block at number. ok=false means
	// the block (or its body) is not available locally.
	btcRefs(number uint64) (hashes []common.Hash, ok bool)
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

func (v blockchainBackfillView) btcRefs(number uint64) ([]common.Hash, bool) {
	block := v.bc.GetBlockByNumber(number)
	if block == nil {
		return nil, false
	}
	return btcHashesReferencedByBlock(block), true
}

// btcHashesReferencedByBlock returns every BTC block hash referenced by block's BtcAttributesDeposited tx:
// the canonical tip plus the hash of each carried header. Mirrors the extraction the engine API performs
// on forkchoice updates (eth/catalyst/api.go). A block without a BtcAttr tx (or with an undecodable one)
// yields nil.
func btcHashesReferencedByBlock(block *types.Block) []common.Hash {
	data, err := block.Transactions().ExtractBtcAttrData()
	if err != nil {
		log.Warn("hVM BTC backfill: unable to decode BtcAttr data", "number", block.NumberU64(), "hash", block.Hash(), "err", err)
		return nil
	}
	if data == nil {
		return nil
	}
	hashes := make([]common.Hash, 0, 1+len(data.Headers))
	hashes = append(hashes, common.Hash(data.CanonicalTip))
	for _, headerBytes := range data.Headers {
		var header wire.BlockHeader
		if err := header.Deserialize(bytes.NewReader(headerBytes[:])); err != nil {
			log.Warn("hVM BTC backfill: unable to decode BTC header in BtcAttr data", "number", block.NumberU64(), "err", err)
			continue
		}
		hashes = append(hashes, common.Hash(header.BlockHash()))
	}
	return hashes
}

// btcBackfiller periodically walks the canonical L2 chain from low to high, looking at every BTC block hash
// referenced by BtcAttributesDeposited txs, and requests from peers every BTC block referenced by the first
// L2 block that has any the TBC full node does not have (handleBTCBlocks inserts the response into TBC). This ensures every node eventually holds — and can
// therefore serve to syncing peers — every BTC block the chain references.
//
// It keeps an in-memory watermark: the highest L2 block such that every BTC block referenced by it and by
// all lower blocks is present. Blocks at or below the watermark are never rescanned (unless a reorg moves
// the chain below it). The watermark is not persisted, so after a restart the scan starts over from genesis.
//
// Only the missing BTC blocks of one L2 block are pursued at a time, so memory use is bounded by the number
// of BTC blocks a single L2 block references, regardless of how many are missing overall.
//
// The mutable state (watermark, watermarkHash) is guarded by mu.
type btcBackfiller struct {
	chain btcBackfillChain
	// enabled reports false while the TBC full node is unavailable or there are no peers.
	enabled func() bool
	// available reports whether the TBC full node has the full BTC block.
	available func(common.Hash) bool
	// request fans a request for hashes out to peers.
	request func(hashes []common.Hash)

	// mu guards watermark and watermarkHash.
	mu sync.Mutex
	// watermark: all L2 blocks <= watermark have every referenced BTC block present.
	watermark uint64
	// watermarkHash is the canonical hash at watermark when it was set (reorg detection).
	watermarkHash common.Hash

	quit chan struct{}
	wg   sync.WaitGroup
}

func newBtcBackfiller(chain btcBackfillChain, enabled func() bool, available func(common.Hash) bool, request func([]common.Hash)) *btcBackfiller {
	return &btcBackfiller{
		chain:         chain,
		enabled:       enabled,
		available:     available,
		request:       request,
		watermarkHash: chain.canonicalHash(0),
		quit:          make(chan struct{}),
	}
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
			b.tick()
			timer.Reset(btcBackfillInterval)
		case <-b.quit:
			return
		}
	}
}

// tick runs one backfill round: find the first L2 block with missing BTC blocks and request all of them.
func (b *btcBackfiller) tick() {
	if !b.enabled() {
		return
	}

	b.mu.Lock()
	b.checkReorg()
	missing := b.getNextMissingBtcBlocks()
	watermark := b.watermark
	b.mu.Unlock()

	// Peer sends happen outside the lock. The missing hashes were logged by getNextMissingBtcBlocks.
	if len(missing) > 0 {
		b.request(missing)
		return
	}
	log.Debug("hVM BTC backfill: no missing BTC blocks", "watermark", watermark)
}

// currentWatermark returns the current watermark.
func (b *btcBackfiller) currentWatermark() uint64 {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.watermark
}

// getNextMissingBtcBlocks scans forward from watermark+1, advancing the watermark over every L2 block whose
// referenced BTC blocks are all present, and returns every (deduplicated) referenced BTC block hash the TBC
// full node does not have from the first L2 block that has any missing (nil if none). The scan stays
// btcBackfillConfirmations behind the head and reads at most btcBackfillBlocksPerTick L2 blocks per call.
// The caller must hold b.mu.
func (b *btcBackfiller) getNextMissingBtcBlocks() []common.Hash {
	head := b.chain.headNumber()
	if head <= btcBackfillConfirmations {
		return nil
	}
	limit := head - btcBackfillConfirmations

	for scanned := 0; b.watermark < limit && scanned < btcBackfillBlocksPerTick; scanned++ {
		select {
		case <-b.quit:
			return nil
		default:
		}
		next := b.watermark + 1
		nextHash := b.chain.canonicalHash(next)
		log.Trace("hVM BTC backfill: checking L2 block for BTC blocks", "number", next, "hash", nextHash)
		refs, ok := b.chain.btcRefs(next)
		if !ok {
			// Body unavailable (e.g. history pruned): nothing to learn from this block.
			log.Debug("hVM BTC backfill: L2 block body unavailable, skipping", "number", next)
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
			return missing
		}
		b.watermark = next
		b.watermarkHash = nextHash
	}
	return nil
}

// checkReorg rewinds the watermark if the canonical chain no longer contains the watermark block. The caller
// must hold b.mu.
func (b *btcBackfiller) checkReorg() {
	if b.chain.canonicalHash(b.watermark) == b.watermarkHash {
		return
	}
	rewind := uint64(0)
	if fin, ok := b.chain.finalizedNumber(); ok && fin < b.watermark {
		rewind = fin
	}
	log.Warn("hVM BTC backfill: watermark block no longer canonical, rewinding", "from", b.watermark, "to", rewind)
	b.watermark = rewind
	b.watermarkHash = b.chain.canonicalHash(rewind)
}
