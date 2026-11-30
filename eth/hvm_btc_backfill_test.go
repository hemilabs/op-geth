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
	"encoding/binary"
	"testing"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/types"
)

// fakeBackfillChain is an in-memory btcBackfillChain.
type fakeBackfillChain struct {
	head      uint64
	finalized *uint64
	hashes    map[uint64]common.Hash   // canonical hash overrides; default derived from number
	refs      map[uint64][]common.Hash // BTC refs per L2 block
	reads     map[uint64]int           // btcRefs call count per L2 block
}

func newFakeBackfillChain(head uint64) *fakeBackfillChain {
	return &fakeBackfillChain{
		head:   head,
		hashes: make(map[uint64]common.Hash),
		refs:   make(map[uint64][]common.Hash),
		reads:  make(map[uint64]int),
	}
}

func (c *fakeBackfillChain) headNumber() uint64 { return c.head }

func (c *fakeBackfillChain) finalizedNumber() (uint64, bool) {
	if c.finalized == nil {
		return 0, false
	}
	return *c.finalized, true
}

func (c *fakeBackfillChain) canonicalHash(n uint64) common.Hash {
	if h, ok := c.hashes[n]; ok {
		return h
	}
	var h common.Hash
	binary.BigEndian.PutUint64(h[24:], n+1)
	return h
}

func (c *fakeBackfillChain) btcRefs(n uint64) ([]common.Hash, bool) {
	c.reads[n]++
	return c.refs[n], true
}

func btcHash(i int) common.Hash {
	var h common.Hash
	h[0] = 0xbb
	binary.BigEndian.PutUint64(h[24:], uint64(i))
	return h
}

type backfillHarness struct {
	chain     *fakeBackfillChain
	have      map[common.Hash]bool
	requested []common.Hash
	enabled   bool
	b         *btcBackfiller
}

func newBackfillHarness(head uint64) *backfillHarness {
	h := &backfillHarness{
		chain:   newFakeBackfillChain(head),
		have:    make(map[common.Hash]bool),
		enabled: true,
	}
	h.b = newBtcBackfiller(h.chain,
		func() bool { return h.enabled },
		func(x common.Hash) bool { return h.have[x] },
		func(xs []common.Hash) { h.requested = append(h.requested, xs...) },
	)
	return h
}

// fill gives every L2 block in [1, head] one BTC ref, all present.
func (h *backfillHarness) fill() {
	for i := uint64(1); i <= h.chain.head; i++ {
		h.chain.refs[i] = []common.Hash{btcHash(int(i))}
		h.have[btcHash(int(i))] = true
	}
}

func TestBtcBackfillAllAvailableAdvances(t *testing.T) {
	head := uint64(btcBackfillBlocksPerTick + 500 + btcBackfillConfirmations)
	h := newBackfillHarness(head)
	h.fill()

	h.b.tick()
	if h.b.currentWatermark() != btcBackfillBlocksPerTick {
		t.Fatalf("watermark after first tick = %d, want %d", h.b.currentWatermark(), btcBackfillBlocksPerTick)
	}
	h.b.tick()
	limit := head - btcBackfillConfirmations
	if h.b.currentWatermark() != limit {
		t.Fatalf("watermark after second tick = %d, want %d", h.b.currentWatermark(), limit)
	}
	if len(h.requested) != 0 {
		t.Fatalf("unexpected requests: %v", h.requested)
	}

	// Further ticks never rescan below the watermark or past head-confirmations.
	h.b.tick()
	for n, c := range h.chain.reads {
		if c != 1 {
			t.Fatalf("L2 block %d read %d times, want 1", n, c)
		}
	}
	if _, ok := h.chain.reads[limit+1]; ok {
		t.Fatalf("scanned past head-confirmations")
	}

	// New blocks beyond the margin are picked up.
	h.chain.head += 10
	for i := head + 1; i <= h.chain.head; i++ {
		h.chain.refs[i] = []common.Hash{btcHash(int(i))}
		h.have[btcHash(int(i))] = true
	}
	h.b.tick()
	if h.b.currentWatermark() != limit+10 {
		t.Fatalf("watermark = %d, want %d", h.b.currentWatermark(), limit+10)
	}
}

func TestBtcBackfillMissingHoldsWatermark(t *testing.T) {
	h := newBackfillHarness(100 + btcBackfillConfirmations)
	h.fill()
	first, second := btcHash(40), btcHash(70)
	h.have[first] = false
	h.have[second] = false

	// Stops at the first missing block and requests only it.
	h.b.tick()
	if h.b.currentWatermark() != 39 {
		t.Fatalf("watermark = %d, want 39", h.b.currentWatermark())
	}
	if len(h.requested) != 1 || h.requested[0] != first {
		t.Fatalf("requested %v, want [%x]", h.requested, first)
	}

	// Still missing: re-requested on the next tick, watermark unchanged, nothing below rescanned.
	h.b.tick()
	if h.b.currentWatermark() != 39 || len(h.requested) != 2 || h.requested[1] != first {
		t.Fatalf("watermark=%d requested=%v", h.b.currentWatermark(), h.requested)
	}
	if h.chain.reads[39] != 1 {
		t.Fatalf("block below watermark rescanned (%d reads)", h.chain.reads[39])
	}

	// Arrives: advance to the next missing block.
	h.have[first] = true
	h.b.tick()
	if h.b.currentWatermark() != 69 || h.requested[len(h.requested)-1] != second {
		t.Fatalf("watermark=%d last requested=%x, want 69 / %x", h.b.currentWatermark(), h.requested[len(h.requested)-1], second)
	}

	// All present: run to the limit.
	h.have[second] = true
	h.b.tick()
	if h.b.currentWatermark() != 100 {
		t.Fatalf("watermark = %d, want 100", h.b.currentWatermark())
	}
}

func TestBtcBackfillMultipleRefsInOneBlock(t *testing.T) {
	h := newBackfillHarness(10 + btcBackfillConfirmations)
	a, c, d := btcHash(1), btcHash(2), btcHash(3)
	h.chain.refs[5] = []common.Hash{a, c, d, c}
	h.chain.refs[6] = []common.Hash{btcHash(4)}
	h.have[a] = true

	// Every missing ref of block 5 is requested in one round (deduplicated); block 6 is not reached.
	h.b.tick()
	if h.b.currentWatermark() != 4 || len(h.requested) != 2 || h.requested[0] != c || h.requested[1] != d {
		t.Fatalf("watermark=%d requested=%v, want 4 / [%x %x]", h.b.currentWatermark(), h.requested, c, d)
	}
}

func TestBtcBackfillReorgRewinds(t *testing.T) {
	h := newBackfillHarness(100 + btcBackfillConfirmations)
	h.b.tick()
	if h.b.currentWatermark() != 100 {
		t.Fatalf("watermark = %d, want 100", h.b.currentWatermark())
	}

	fin := uint64(60)
	h.chain.finalized = &fin
	h.chain.hashes[100] = common.HexToHash("0xdead")
	reorged := btcHash(999)
	h.chain.refs[70] = []common.Hash{reorged}

	h.b.tick()
	if h.b.currentWatermark() != 69 {
		t.Fatalf("watermark after reorg = %d, want 69", h.b.currentWatermark())
	}
	if len(h.requested) != 1 || h.requested[0] != reorged {
		t.Fatalf("requested %v, want [%x]", h.requested, reorged)
	}
	if h.chain.reads[61] != 2 || h.chain.reads[60] != 1 {
		t.Fatalf("rescan did not restart just above finalized: reads[60]=%d reads[61]=%d", h.chain.reads[60], h.chain.reads[61])
	}
}

func TestBtcBackfillReorgNoFinalizedRewindsToGenesis(t *testing.T) {
	h := newBackfillHarness(100 + btcBackfillConfirmations)
	h.b.tick()
	h.chain.hashes[100] = common.HexToHash("0xdead") // no finalized block known

	h.b.tick()
	if h.chain.reads[1] != 2 {
		t.Fatalf("expected rescan from genesis, reads[1]=%d", h.chain.reads[1])
	}
	if h.b.currentWatermark() != 100 {
		t.Fatalf("watermark = %d, want 100", h.b.currentWatermark())
	}
}

func TestBtcBackfillDisabledIsNoop(t *testing.T) {
	h := newBackfillHarness(100 + btcBackfillConfirmations)
	h.chain.refs[1] = []common.Hash{btcHash(1)}
	h.enabled = false
	h.b.tick()
	if h.b.currentWatermark() != 0 || len(h.requested) != 0 || len(h.chain.reads) != 0 {
		t.Fatalf("disabled tick did work: watermark=%d requests=%d reads=%d",
			h.b.currentWatermark(), len(h.requested), len(h.chain.reads))
	}
}

func TestBtcBackfillShortChainNoScan(t *testing.T) {
	h := newBackfillHarness(btcBackfillConfirmations)
	h.b.tick()
	if h.b.currentWatermark() != 0 || len(h.chain.reads) != 0 {
		t.Fatalf("scanned within confirmation margin: watermark=%d", h.b.currentWatermark())
	}
}

func TestBtcHashesReferencedByBlock(t *testing.T) {
	// No BtcAttr tx.
	plain := types.NewBlockWithHeader(&types.Header{}).WithBody(types.Body{
		Transactions: []*types.Transaction{types.NewTx(&types.LegacyTx{Nonce: 1})},
	})
	if got := btcHashesReferencedByBlock(plain); got != nil {
		t.Fatalf("block without BtcAttr tx returned %v", got)
	}

	// BtcAttr tx with a canonical tip and two headers.
	var data types.BtcAttributesDepositData
	tip := btcHash(7)
	copy(data.CanonicalTip[:], tip[:])
	var want []common.Hash
	want = append(want, tip)
	for i := uint32(0); i < 2; i++ {
		hdr := wire.BlockHeader{Version: 1, Nonce: i, Timestamp: time.Unix(1600000000+int64(i), 0)}
		var buf bytes.Buffer
		if err := hdr.Serialize(&buf); err != nil {
			t.Fatal(err)
		}
		var raw [types.BitcoinHeaderLengthBytes]byte
		copy(raw[:], buf.Bytes())
		data.Headers = append(data.Headers, raw)
		want = append(want, common.Hash(hdr.BlockHash()))
	}
	encoded, err := data.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	block := types.NewBlockWithHeader(&types.Header{}).WithBody(types.Body{
		Transactions: []*types.Transaction{types.NewTx(&types.BtcAttributesDepositedTx{Data: encoded})},
	})
	got := btcHashesReferencedByBlock(block)
	if len(got) != len(want) {
		t.Fatalf("got %d hashes, want %d", len(got), len(want))
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("hash %d = %x, want %x", i, got[i], want[i])
		}
	}
}
