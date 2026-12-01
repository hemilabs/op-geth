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
	"errors"
	"reflect"
	"testing"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/ethdb"
)

// fakeBackfillChain is an in-memory btcBackfillChain.
type fakeBackfillChain struct {
	head      uint64
	finalized *uint64
	hashes    map[uint64]common.Hash   // canonical hash overrides; default derived from number
	refs      map[uint64][]common.Hash // BTC refs per L2 block
	errs      map[uint64]error         // btcRefs error per L2 block
	reads     map[uint64]int           // btcRefs call count per L2 block
}

func newFakeBackfillChain(head uint64) *fakeBackfillChain {
	return &fakeBackfillChain{
		head:   head,
		hashes: make(map[uint64]common.Hash),
		refs:   make(map[uint64][]common.Hash),
		errs:   make(map[uint64]error),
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

func (c *fakeBackfillChain) btcRefs(n uint64) ([]common.Hash, error) {
	c.reads[n]++
	if err := c.errs[n]; err != nil {
		return nil, err
	}
	return c.refs[n], nil
}

func btcHash(i int) common.Hash {
	var h common.Hash
	h[0] = 0xbb
	binary.BigEndian.PutUint64(h[24:], uint64(i))
	return h
}

type backfillHarness struct {
	db        ethdb.KeyValueStore
	chain     *fakeBackfillChain
	have      map[common.Hash]bool
	requested []common.Hash
	enabled   bool
	b         *btcBackfiller
}

// newBackfillHarness builds a backfiller over a fresh in-memory database with the given head and finalized
// L2 block numbers.
func newBackfillHarness(head, finalized uint64) *backfillHarness {
	return newBackfillHarnessWithDB(rawdb.NewMemoryDatabase(), head, finalized)
}

// newBackfillHarnessWithDB builds a backfiller over db, so tests can simulate a restart by reusing it.
func newBackfillHarnessWithDB(db ethdb.KeyValueStore, head, finalized uint64) *backfillHarness {
	h := &backfillHarness{
		db:      db,
		chain:   newFakeBackfillChain(head),
		have:    make(map[common.Hash]bool),
		enabled: true,
	}
	h.setFinalized(finalized)
	h.b = newBtcBackfiller(db, h.chain,
		func() bool { return h.enabled },
		func(x common.Hash) bool { return h.have[x] },
		func(xs []common.Hash) { h.requested = append(h.requested, xs...) },
	)
	return h
}

func (h *backfillHarness) setFinalized(n uint64) { h.chain.finalized = &n }

// stored returns the persisted lastBTCConfirmedL2Block (ok=false if none).
func (h *backfillHarness) stored() (uint64, bool) {
	if p := rawdb.ReadLastBTCConfirmedL2Block(h.db); p != nil {
		return *p, true
	}
	return 0, false
}

// expect checks lastBTCConfirmedL2Block both through the backfiller's accessor and directly in the db.
func (h *backfillHarness) expect(t *testing.T, want uint64) {
	t.Helper()
	if got := h.b.currentLastBTCConfirmedL2Block(); got != want {
		t.Fatalf("lastBTCConfirmedL2Block = %d, want %d", got, want)
	}
	if got, ok := h.stored(); !ok || got != want {
		t.Fatalf("stored lastBTCConfirmedL2Block = %d (present=%v), want %d", got, ok, want)
	}
}

// tick runs one backfill round and fails the test if it returns an error.
func (h *backfillHarness) tick(t *testing.T) {
	t.Helper()
	if err := h.b.tick(); err != nil {
		t.Fatalf("tick: %v", err)
	}
}

// fill gives every L2 block in [1, head] one BTC ref, all present.
func (h *backfillHarness) fill() {
	for i := uint64(1); i <= h.chain.head; i++ {
		h.chain.refs[i] = []common.Hash{btcHash(int(i))}
		h.have[btcHash(int(i))] = true
	}
}

func TestBtcBackfillAllAvailableAdvances(t *testing.T) {
	fin := uint64(btcBackfillBlocksPerTick + 500)
	h := newBackfillHarness(fin+100, fin)
	h.fill()

	h.tick(t)
	h.expect(t, btcBackfillBlocksPerTick)
	h.tick(t)
	h.expect(t, fin)
	if len(h.requested) != 0 {
		t.Fatalf("unexpected requests: %v", h.requested)
	}

	// Further ticks never rescan below lastBTCConfirmedL2Block or past finalized.
	h.tick(t)
	for n, c := range h.chain.reads {
		if c != 1 {
			t.Fatalf("L2 block %d read %d times, want 1", n, c)
		}
	}
	if _, ok := h.chain.reads[fin+1]; ok {
		t.Fatalf("scanned past finalized")
	}

	// Newly finalized blocks are picked up.
	h.setFinalized(fin + 10)
	h.tick(t)
	h.expect(t, fin+10)
}

func TestBtcBackfillMissingHoldsProgress(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	first, second := btcHash(40), btcHash(70)
	h.have[first] = false
	h.have[second] = false

	// Stops at the first missing block and requests only it.
	h.tick(t)
	h.expect(t, 39)
	if len(h.requested) != 1 || h.requested[0] != first {
		t.Fatalf("requested %v, want [%x]", h.requested, first)
	}

	// Still missing: re-requested on the next tick, progress unchanged, nothing below rescanned.
	h.tick(t)
	h.expect(t, 39)
	if len(h.requested) != 2 || h.requested[1] != first {
		t.Fatalf("requested=%v", h.requested)
	}
	if h.chain.reads[39] != 1 {
		t.Fatalf("block below lastBTCConfirmedL2Block rescanned (%d reads)", h.chain.reads[39])
	}

	// Arrives: advance to the next missing block.
	h.have[first] = true
	h.tick(t)
	h.expect(t, 69)
	if h.requested[len(h.requested)-1] != second {
		t.Fatalf("last requested=%x, want %x", h.requested[len(h.requested)-1], second)
	}

	// All present: run to finalized.
	h.have[second] = true
	h.tick(t)
	h.expect(t, 100)
}

func TestBtcBackfillMultipleRefsInOneBlock(t *testing.T) {
	h := newBackfillHarness(10, 10)
	a, c, d := btcHash(1), btcHash(2), btcHash(3)
	h.chain.refs[5] = []common.Hash{a, c, d, c}
	h.chain.refs[6] = []common.Hash{btcHash(4)}
	h.have[a] = true

	// Every missing ref of block 5 is requested in one round (deduplicated); block 6 is not reached.
	h.tick(t)
	h.expect(t, 4)
	if want := []common.Hash{c, d}; !reflect.DeepEqual(h.requested, want) {
		t.Fatalf("requested = %x, want %x", h.requested, want)
	}
}

func TestBtcBackfillNeverPassesFinalized(t *testing.T) {
	h := newBackfillHarness(500, 100)
	h.fill()

	h.tick(t)
	h.expect(t, 100)
	if _, ok := h.chain.reads[101]; ok {
		t.Fatalf("scanned past finalized")
	}

	// Defensive: if head were ever below finalized, the scan stops at head.
	h2 := newBackfillHarness(50, 100)
	h2.fill()
	h2.tick(t)
	h2.expect(t, 50)

	h.setFinalized(150)
	h.tick(t)
	h.expect(t, 150)
}

func TestBtcBackfillFinalizedMovesBackClamps(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)

	// Finalized rewinds (e.g. SetHead): clamp down and persist, without scanning past the new finalized.
	h.setFinalized(60)
	h.tick(t)
	h.expect(t, 60)
	if h.chain.reads[61] != 1 {
		t.Fatalf("scanned past finalized after clamp: reads[61]=%d", h.chain.reads[61])
	}

	// The re-finalized chain references a missing BTC block: the rescan restarts just above the clamp.
	reorged := btcHash(999)
	h.chain.refs[70] = []common.Hash{reorged}
	h.setFinalized(100)
	h.tick(t)
	h.expect(t, 69)
	if len(h.requested) != 1 || h.requested[0] != reorged {
		t.Fatalf("requested %v, want [%x]", h.requested, reorged)
	}
	if h.chain.reads[61] != 2 || h.chain.reads[60] != 1 {
		t.Fatalf("rescan did not restart just above finalized: reads[60]=%d reads[61]=%d", h.chain.reads[60], h.chain.reads[61])
	}
}

func TestBtcBackfillNoFinalizedIsNoop(t *testing.T) {
	h := newBackfillHarness(200, 0)
	h.chain.finalized = nil
	h.fill()
	h.tick(t)
	if h.b.currentLastBTCConfirmedL2Block() != 0 || len(h.requested) != 0 || len(h.chain.reads) != 0 {
		t.Fatalf("tick without finalized did work: last=%d requests=%d reads=%d",
			h.b.currentLastBTCConfirmedL2Block(), len(h.requested), len(h.chain.reads))
	}
	if _, ok := h.stored(); ok {
		t.Fatalf("progress persisted without a finalized block")
	}
}

func TestBtcBackfillPersistsAcrossRestart(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	h := newBackfillHarnessWithDB(db, 200, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)

	// "Restart": a new backfiller over the same database resumes from the stored value.
	h2 := newBackfillHarnessWithDB(db, 200, 150)
	h2.fill()
	if got := h2.b.currentLastBTCConfirmedL2Block(); got != 100 {
		t.Fatalf("lastBTCConfirmedL2Block after restart = %d, want 100", got)
	}
	h2.tick(t)
	h2.expect(t, 150)
	for n := range h2.chain.reads {
		if n <= 100 {
			t.Fatalf("L2 block %d rescanned after restart", n)
		}
	}
}

func TestBtcBackfillStoredAboveFinalizedClamped(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2Block(db, 500)
	h := newBackfillHarnessWithDB(db, 1000, 100)
	h.fill()
	if got := h.b.currentLastBTCConfirmedL2Block(); got != 500 {
		t.Fatalf("loaded lastBTCConfirmedL2Block = %d, want 500", got)
	}
	h.tick(t)
	h.expect(t, 100)
	if len(h.chain.reads) != 0 {
		t.Fatalf("unexpected reads after clamp: %v", h.chain.reads)
	}
}

func TestBtcBackfillDisabledIsNoop(t *testing.T) {
	h := newBackfillHarness(100, 100)
	h.chain.refs[1] = []common.Hash{btcHash(1)}
	h.enabled = false
	h.tick(t)
	if h.b.currentLastBTCConfirmedL2Block() != 0 || len(h.requested) != 0 || len(h.chain.reads) != 0 {
		t.Fatalf("disabled tick did work: last=%d requests=%d reads=%d",
			h.b.currentLastBTCConfirmedL2Block(), len(h.requested), len(h.chain.reads))
	}
}

func TestBtcHashesReferencedByBlock(t *testing.T) {
	// No BtcAttr tx.
	plain := types.NewBlockWithHeader(&types.Header{}).WithBody(types.Body{
		Transactions: []*types.Transaction{types.NewTx(&types.LegacyTx{Nonce: 1})},
	})
	if got, err := btcHashesReferencedByBlock(plain); err != nil || got != nil {
		t.Fatalf("block without BtcAttr tx returned %v, %v", got, err)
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
	got, err := btcHashesReferencedByBlock(block)
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != len(want) {
		t.Fatalf("got %d hashes, want %d", len(got), len(want))
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("hash %d = %x, want %x", i, got[i], want[i])
		}
	}

	// Undecodable BtcAttr data (two BtcAttr txs in one block) returns an error.
	bad := types.NewBlockWithHeader(&types.Header{}).WithBody(types.Body{
		Transactions: []*types.Transaction{
			types.NewTx(&types.BtcAttributesDepositedTx{Data: encoded}),
			types.NewTx(&types.BtcAttributesDepositedTx{Data: encoded}),
		},
	})
	if got, err := btcHashesReferencedByBlock(bad); err == nil {
		t.Fatalf("undecodable BtcAttr data returned %v, want error", got)
	}
}

// An L2 block whose BTC references cannot be read makes tick return the error, with progress persisted
// just below that block; it is retried (not skipped) on later rounds until it can be read.
func TestBtcBackfillRefsErrorHoldsProgress(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	refsErr := errors.New("undecodable BtcAttr data")
	h.chain.errs[40] = refsErr

	if err := h.b.tick(); !errors.Is(err, refsErr) {
		t.Fatalf("tick error = %v, want %v", err, refsErr)
	}
	h.expect(t, 39)
	if len(h.requested) != 0 {
		t.Fatalf("unexpected requests: %v", h.requested)
	}
	if _, ok := h.chain.reads[41]; ok {
		t.Fatalf("scanned past the block with the error")
	}

	if err := h.b.tick(); !errors.Is(err, refsErr) {
		t.Fatalf("tick error on retry = %v, want %v", err, refsErr)
	}
	h.expect(t, 39)
	if h.chain.reads[40] != 2 {
		t.Fatalf("block with the error not retried: reads[40]=%d", h.chain.reads[40])
	}

	delete(h.chain.errs, 40)
	h.tick(t)
	h.expect(t, 100)
}

// The backfiller keeps no in-memory copy of lastBTCConfirmedL2Block: a value written to the database
// out-of-band is what the next round reads and resumes from.
func TestBtcBackfillReadsProgressFromDB(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)

	rawdb.WriteLastBTCConfirmedL2Block(h.db, 50)
	if got := h.b.currentLastBTCConfirmedL2Block(); got != 50 {
		t.Fatalf("lastBTCConfirmedL2Block = %d, want 50 (read from db)", got)
	}
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[51] != 2 || h.chain.reads[50] != 1 {
		t.Fatalf("did not resume from db value: reads[50]=%d reads[51]=%d", h.chain.reads[50], h.chain.reads[51])
	}
}
