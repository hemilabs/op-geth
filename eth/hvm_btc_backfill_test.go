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
	"math/big"
	"reflect"
	"slices"
	"sync"
	"testing"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	ethproto "github.com/ethereum/go-ethereum/eth/protocols/eth"
	"github.com/ethereum/go-ethereum/ethdb"
	"github.com/ethereum/go-ethereum/p2p"
	"github.com/ethereum/go-ethereum/p2p/enode"
	"github.com/ethereum/go-ethereum/params"
	"github.com/ethereum/go-ethereum/rlp"
)

// fakeBackfillChain is an in-memory btcBackfillChain.
type fakeBackfillChain struct {
	head      uint64
	finalized *uint64
	hashes    map[uint64]common.Hash   // canonical hash overrides; default derived from number
	refs      map[uint64][]common.Hash // BTC refs per L2 block
	errs      map[uint64]error         // btcRefs error per L2 block
	reads     map[uint64]int           // btcRefs call count per L2 block
	onBtcRefs func(n uint64)           // optional hook invoked inside btcRefs (e.g. to panic or close quit)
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
	if c.onBtcRefs != nil {
		c.onBtcRefs(n)
	}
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
		func(xs []common.Hash, _ <-chan struct{}) { h.requested = append(h.requested, xs...) },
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

// expectScan checks the persisted scan position and the size of the deferred set.
func (h *backfillHarness) expectScan(t *testing.T, scanned uint64, deferred int) {
	t.Helper()
	h.b.dbMu.Lock()
	st, stale := h.b.readState()
	h.b.dbMu.Unlock()
	if stale {
		t.Fatal("stored scan state is inconsistent with lastBTCConfirmedL2Block")
	}
	if st.scanned != scanned || len(st.deferred) != deferred {
		t.Fatalf("scan state: scanned=%d deferred=%d, want %d/%d", st.scanned, len(st.deferred), scanned, deferred)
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

// A missing BTC block holds lastBTCConfirmedL2Block at the block below the L2 block that references it, but
// not the scan: later L2 blocks are still checked and their missing BTC blocks requested in the same round.
func TestBtcBackfillMissingDefersAndScansOn(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	first, second := btcHash(40), btcHash(70)
	h.have[first] = false
	h.have[second] = false

	// One round finds both gaps, requests each once, and scans to finalized.
	h.tick(t)
	h.expect(t, 39)
	h.expectScan(t, 100, 2)
	if want := []common.Hash{first, second}; !reflect.DeepEqual(h.requested, want) {
		t.Fatalf("requested %x, want %x", h.requested, want)
	}

	// Still missing: within the retry interval nothing is re-requested and nothing is rescanned.
	h.tick(t)
	h.expect(t, 39)
	if len(h.requested) != 2 {
		t.Fatalf("deferred blocks re-requested before the retry interval: %x", h.requested)
	}
	if h.chain.reads[39] != 1 || h.chain.reads[40] != 1 || h.chain.reads[100] != 1 {
		t.Fatalf("scanned blocks were read again: reads[39]=%d reads[40]=%d reads[100]=%d",
			h.chain.reads[39], h.chain.reads[40], h.chain.reads[100])
	}

	// Retry interval elapsed: both are re-requested as a batch.
	h.b.lastRetry = time.Time{}
	h.tick(t)
	if len(h.requested) != 4 {
		t.Fatalf("after the retry interval requested %d hashes in total, want 4", len(h.requested))
	}

	// The lower one arrives: lastBTCConfirmedL2Block moves up to just below the next outstanding block.
	h.have[first] = true
	h.tick(t)
	h.expect(t, 69)
	h.expectScan(t, 100, 1)

	// All present: confirmed up to the scan position.
	h.have[second] = true
	h.tick(t)
	h.expect(t, 100)
	h.expectScan(t, 100, 0)
}

func TestBtcBackfillMultipleRefsInOneBlock(t *testing.T) {
	h := newBackfillHarness(10, 10)
	a, c, d := btcHash(1), btcHash(2), btcHash(3)
	h.chain.refs[5] = []common.Hash{a, c, d, c}
	h.chain.refs[6] = []common.Hash{btcHash(4), d} // d is already tracked from block 5
	h.have[a] = true

	// Every missing ref is requested exactly once (deduplicated within and across blocks), and the scan
	// runs through to finalized rather than stopping at block 5.
	h.tick(t)
	h.expect(t, 4)
	h.expectScan(t, 10, 3)
	if want := []common.Hash{c, d, btcHash(4)}; !reflect.DeepEqual(h.requested, want) {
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
	var want []common.Hash // carried headers in order, then the tip: parents are requested before children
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
	want = append(want, tip)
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

// A zero BTC hash (e.g. an unset CanonicalTip) is never a real block and can never become available: it
// must not be requested, and it must not hold the scan at that L2 block forever.
func TestBtcBackfillSkipsZeroHash(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	real := btcHash(9000)
	h.chain.refs[5] = []common.Hash{{}, real} // zero hash alongside a real missing one

	h.tick(t)
	h.expect(t, 4)
	h.expectScan(t, 100, 1)
	if len(h.requested) != 1 || h.requested[0] != real {
		t.Fatalf("requested %v, want only [%x]", h.requested, real)
	}

	h.have[real] = true
	h.tick(t)
	h.expect(t, 100)
	h.expectScan(t, 100, 0) // the zero hash was never tracked
}

// A panic while scanning is returned as the round's error instead of crashing the process, releases the lock,
// and keeps the progress made before it: the block that panicked is not passed and is retried.
func TestBtcBackfillTickRecoversFromPanic(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.chain.onBtcRefs = func(n uint64) {
		if n == 40 {
			panic("store read failed")
		}
	}
	if err := h.b.tick(); err == nil {
		t.Fatal("tick returned nil for a round that panicked")
	}
	if !h.b.dbMu.TryLock() {
		t.Fatal("lock still held after a recovered panic")
	}
	h.b.dbMu.Unlock()
	h.expect(t, 39)

	h.chain.onBtcRefs = nil
	h.tick(t)
	h.expect(t, 100)
}

// stop is idempotent, and works whether or not the loop was started.
func TestBtcBackfillStopIdempotent(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.b.stop() // never started
	h.b.stop()

	h2 := newBackfillHarness(200, 100)
	h2.b.start()
	h2.b.stop()
	h2.b.stop()
}

// The real loop runs a first round immediately and exits cleanly on stop.
func TestBtcBackfillStartStopLifecycle(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.b.start()
	deadline := time.Now().Add(5 * time.Second)
	for h.b.currentLastBTCConfirmedL2Block() != 100 {
		if time.Now().After(deadline) {
			t.Fatalf("lastBTCConfirmedL2Block = %d after 5s, want 100", h.b.currentLastBTCConfirmedL2Block())
		}
		time.Sleep(5 * time.Millisecond)
	}
	h.b.stop()
}

// Shutdown interrupts a scan in progress; the progress made up to that point is kept.
func TestBtcBackfillQuitInterruptsScan(t *testing.T) {
	h := newBackfillHarness(2000, 1500)
	h.fill()
	h.chain.onBtcRefs = func(n uint64) {
		if n == 300 {
			h.b.stopOnce.Do(func() { close(h.b.quit) })
		}
	}
	h.tick(t)
	h.expect(t, 300)
	if _, ok := h.chain.reads[302]; ok {
		t.Fatal("scan continued after quit was closed")
	}
}

// A bare lastBTCConfirmedL2Block above the head (no scan state, so no hash to check it against) is clamped
// down to the head, as it is to the finalized block: blocks above the head are not known to be the ones that
// were scanned.
func TestBtcBackfillStoredAboveHeadClamped(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2Block(db, 90)
	h := newBackfillHarnessWithDB(db, 60, 100) // head 60 below finalized 100
	h.fill()
	h.tick(t)
	h.expect(t, 60)

	// The chain grows back past the old value: the blocks above 60 are scanned again.
	h.chain.head = 200
	h.fill()
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[61] != 1 || h.chain.reads[90] != 1 {
		t.Fatalf("blocks above the repaired head were not rescanned: reads[61]=%d reads[90]=%d", h.chain.reads[61], h.chain.reads[90])
	}
}

// The request chunk size must equal the serve-side per-response cap, or chunked requests would be silently
// oversized or undersized.
func TestBtcRequestChunkMatchesServeCap(t *testing.T) {
	if btcRequestChunk != ethproto.MaxBtcBlocksServe {
		t.Fatalf("btcRequestChunk (%d) must equal eth protocol MaxBtcBlocksServe (%d)", btcRequestChunk, ethproto.MaxBtcBlocksServe)
	}
}

// The production chain view reads blocks from the database: a stored canonical block yields its refs, while
// a height with no canonical hash, or a canonical header without a body, is an error (the scan must stop
// there rather than pass a block it could not read).
func TestBtcBackfillViewReadsRealDB(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	v := blockchainBackfillView{db: db}

	block := types.NewBlockWithHeader(&types.Header{Number: big.NewInt(7), Difficulty: big.NewInt(0)})
	rawdb.WriteBlock(db, block)
	rawdb.WriteCanonicalHash(db, block.Hash(), 7)
	if refs, err := v.btcRefs(7); err != nil || len(refs) != 0 {
		t.Fatalf("stored canonical block: refs=%v err=%v, want none/nil", refs, err)
	}

	headerOnly := &types.Header{Number: big.NewInt(8), ParentHash: block.Hash(), Difficulty: big.NewInt(0)}
	rawdb.WriteHeader(db, headerOnly)
	rawdb.WriteCanonicalHash(db, headerOnly.Hash(), 8)
	if _, err := v.btcRefs(8); err == nil {
		t.Fatal("canonical header without a body: want an error")
	}

	if _, err := v.btcRefs(9); err == nil {
		t.Fatal("height with no canonical hash: want an error")
	}
}

// A block from before hVM activation is passed without looking at its BtcAttributesDeposited data, which
// block import never validated: here it is too short to decode, and the block's body is not read at all (a
// pre-activation header without a body is passed too). The same content after activation is an error.
func TestBtcBackfillViewIgnoresPreActivationBlocks(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	activation := uint64(1000)
	v := blockchainBackfillView{db: db, config: &params.ChainConfig{Hvm0Time: &activation}}

	bad := []*types.Transaction{
		types.NewTx(&types.BtcAttributesDepositedTx{Data: []byte{0x01}}),
		types.NewTx(&types.BtcAttributesDepositedTx{Data: []byte{0x02}}),
	}
	for number, time := range map[uint64]uint64{7: activation - 1, 8: activation} {
		block := types.NewBlockWithHeader(&types.Header{Number: new(big.Int).SetUint64(number), Time: time, Difficulty: big.NewInt(0)}).
			WithBody(types.Body{Transactions: bad})
		rawdb.WriteBlock(db, block)
		rawdb.WriteCanonicalHash(db, block.Hash(), number)
	}
	if refs, err := v.btcRefs(7); err != nil || len(refs) != 0 {
		t.Fatalf("pre-activation block: refs=%v err=%v, want none/nil", refs, err)
	}
	if _, err := v.btcRefs(8); err == nil {
		t.Fatal("undecodable BtcAttr data at activation: want an error")
	}

	early := &types.Header{Number: big.NewInt(9), Time: activation - 1, Difficulty: big.NewInt(0)}
	rawdb.WriteHeader(db, early)
	rawdb.WriteCanonicalHash(db, early.Hash(), 9)
	if refs, err := v.btcRefs(9); err != nil || len(refs) != 0 {
		t.Fatalf("pre-activation header without a body: refs=%v err=%v, want none/nil", refs, err)
	}
}

// The deferred set is bounded: once maxDeferredBtcHashes blocks are outstanding the scan stops advancing,
// and it resumes once arrivals drain the set.
func TestBtcBackfillBackpressureAtCap(t *testing.T) {
	n := uint64(maxDeferredBtcHashes + 50)
	h := newBackfillHarness(n, n)
	for i := uint64(1); i <= n; i++ {
		h.chain.refs[i] = []common.Hash{btcHash(1_000_000 + int(i))} // all missing
	}
	// Every block here has a missing ref, so each round is limited by the request budget.
	for range int(n)/btcMaxRequestHashesPerRound + 2 {
		h.tick(t)
	}
	h.expect(t, 0)
	h.expectScan(t, maxDeferredBtcHashes, maxDeferredBtcHashes)

	for i := uint64(1); i <= n; i++ {
		h.have[btcHash(1_000_000+int(i))] = true
	}
	h.tick(t) // arrivals are dropped and the scan resumes in the same round
	h.expect(t, n)
	h.expectScan(t, n, 0)
	if h.chain.reads[1] != 1 {
		t.Fatalf("block 1 read %d times, want 1 (nothing below the pause point is rescanned)", h.chain.reads[1])
	}
}

// A restart resumes from the stored scan state: blocks already scanned are not read again, and the deferred
// set is still there to be re-requested and to hold lastBTCConfirmedL2Block.
func TestBtcBackfillScanStateSurvivesRestart(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	missing := btcHash(40)
	h.have[missing] = false
	h.tick(t)
	h.expect(t, 39)

	h2 := newBackfillHarnessWithDB(h.db, 200, 150)
	h2.fill()
	h2.have[missing] = false
	h2.tick(t)
	h2.expect(t, 39)
	h2.expectScan(t, 150, 1)
	if len(h2.chain.reads) != 50 || h2.chain.reads[100] != 0 || h2.chain.reads[101] != 1 {
		t.Fatalf("restart read %d blocks (reads[100]=%d reads[101]=%d), want only 101..150",
			len(h2.chain.reads), h2.chain.reads[100], h2.chain.reads[101])
	}
	if len(h2.requested) != 0 {
		t.Fatalf("restart requested %x before the retry interval", h2.requested)
	}
	h2.b.lastRetry = time.Time{}
	h2.tick(t)
	if want := []common.Hash{missing}; !reflect.DeepEqual(h2.requested, want) {
		t.Fatalf("restored deferred block not re-requested: %x", h2.requested)
	}
}

// The scan state is only an optimization on top of lastBTCConfirmedL2Block. A record that cannot be decoded,
// has another version, or does not agree with lastBTCConfirmedL2Block is discarded: the scan resumes from
// lastBTCConfirmedL2Block, rediscovers what is missing, and overwrites the record.
func TestBtcBackfillBadScanStateFallsBack(t *testing.T) {
	encode := func(rec btcBackfillScanRecord) []byte {
		blob, err := rlp.EncodeToBytes(&rec)
		if err != nil {
			t.Fatal(err)
		}
		return blob
	}
	missing := btcHash(40)
	over := make([]btcDeferredEntry, maxDeferredBtcHashes+1)
	for i := range over {
		over[i] = btcDeferredEntry{Hash: btcHash(5_000_000 + i), Number: 40}
	}
	for name, blob := range map[string][]byte{
		"undecodable":            {0xff, 0x00, 0x01},
		"unknown version":        encode(btcBackfillScanRecord{Version: 99, Scanned: 100, Deferred: []btcDeferredEntry{{missing, 40}}}),
		"scanned below":          encode(btcBackfillScanRecord{Version: 1, Scanned: 10}),
		"nothing deferred":       encode(btcBackfillScanRecord{Version: 1, Scanned: 100}),
		"origin at confirmed":    encode(btcBackfillScanRecord{Version: 1, Scanned: 100, Deferred: []btcDeferredEntry{{missing, 39}}}),
		"origin above scanned":   encode(btcBackfillScanRecord{Version: 1, Scanned: 100, Deferred: []btcDeferredEntry{{missing, 40}, {btcHash(7), 101}}}),
		"lowest origin too high": encode(btcBackfillScanRecord{Version: 1, Scanned: 100, Deferred: []btcDeferredEntry{{missing, 60}}}),
		"zero hash":              encode(btcBackfillScanRecord{Version: 1, Scanned: 100, Deferred: []btcDeferredEntry{{missing, 40}, {common.Hash{}, 50}}}),
		"over the cap":           encode(btcBackfillScanRecord{Version: 1, Scanned: 100, Deferred: over}),
	} {
		t.Run(name, func(t *testing.T) {
			db := rawdb.NewMemoryDatabase()
			rawdb.WriteLastBTCConfirmedL2Block(db, 39)
			rawdb.WriteBTCBackfillScanState(db, blob)
			h := newBackfillHarnessWithDB(db, 200, 100)
			h.fill()
			h.have[missing] = false
			h.tick(t)
			h.expect(t, 39)
			h.expectScan(t, 100, 1)
			if h.chain.reads[40] != 1 || h.chain.reads[39] != 0 {
				t.Fatalf("did not resume from lastBTCConfirmedL2Block: reads[39]=%d reads[40]=%d", h.chain.reads[39], h.chain.reads[40])
			}
			if want := []common.Hash{missing}; !reflect.DeepEqual(h.requested, want) {
				t.Fatalf("requested %x, want %x", h.requested, want)
			}
		})
	}
}

// A consistent stored state is used as is: nothing is rescanned.
func TestBtcBackfillGoodScanStateIsUsed(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	missing := btcHash(40)
	blob, err := rlp.EncodeToBytes(&btcBackfillScanRecord{Version: 1, Scanned: 100, Deferred: []btcDeferredEntry{{missing, 40}}})
	if err != nil {
		t.Fatal(err)
	}
	rawdb.WriteLastBTCConfirmedL2Block(db, 39)
	rawdb.WriteBTCBackfillScanState(db, blob)
	h := newBackfillHarnessWithDB(db, 200, 100)
	h.fill()
	h.have[missing] = false
	h.tick(t)
	h.expectScan(t, 100, 1)
	if len(h.chain.reads) != 0 {
		t.Fatalf("a consistent scan state was not used: %d blocks read", len(h.chain.reads))
	}
}

// When the finalized block moves back, the scan position is clamped to it and the deferred entries learned
// above it are dropped (those blocks are scanned again); entries from blocks at or below it are kept.
func TestBtcBackfillClampDropsDeferredAbove(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	low, high := btcHash(30), btcHash(80)
	h.have[low] = false
	h.have[high] = false
	h.tick(t)
	h.expect(t, 29)
	h.expectScan(t, 100, 2)

	h.setFinalized(60)
	h.tick(t)
	h.expect(t, 29)
	h.expectScan(t, 60, 1)

	// Finality advances again; block 80 now references something else, which is what gets tracked.
	other := btcHash(81_000)
	h.chain.refs[80] = []common.Hash{other}
	h.setFinalized(100)
	h.tick(t)
	h.expectScan(t, 100, 2)
	h.b.dbMu.Lock()
	st, _ := h.b.readState()
	h.b.dbMu.Unlock()
	if _, ok := st.deferred[high]; ok {
		t.Fatal("deferred entry learned above the clamp point survived it")
	}
	if st.deferred[low] != 30 || st.deferred[other] != 80 {
		t.Fatalf("deferred = %v, want the entry from block 30 kept and block 80's new reference tracked", st.deferred)
	}
}

// failingBatchDB makes every batch write fail.
type failingBatchDB struct {
	ethdb.KeyValueStore
	fail bool
}

type failingBatch struct {
	ethdb.Batch
	db *failingBatchDB
}

func (d *failingBatchDB) NewBatch() ethdb.Batch { return failingBatch{d.KeyValueStore.NewBatch(), d} }
func (b failingBatch) Write() error {
	if b.db.fail {
		return errors.New("disk full")
	}
	return b.Batch.Write()
}

// A failed state write is returned as the round's error and nothing is requested on the strength of state
// that was not stored. Since no state is held in memory, the next round simply does the work again.
func TestBtcBackfillWriteFailureIsRetried(t *testing.T) {
	db := &failingBatchDB{KeyValueStore: rawdb.NewMemoryDatabase(), fail: true}
	h := newBackfillHarnessWithDB(db, 200, 100)
	h.fill()
	missing := btcHash(40)
	h.have[missing] = false

	if err := h.b.tick(); err == nil {
		t.Fatal("tick returned nil although the state write failed")
	}
	if _, ok := h.stored(); ok || len(h.requested) != 0 {
		t.Fatalf("after a failed write: stored=%v requested=%x, want nothing stored and nothing requested", ok, h.requested)
	}

	db.fail = false
	h.tick(t)
	h.expect(t, 39)
	h.expectScan(t, 100, 1)
	if want := []common.Hash{missing}; !reflect.DeepEqual(h.requested, want) {
		t.Fatalf("requested %x, want %x", h.requested, want)
	}
}

// A deferred hash whose availability check panics every time is reported as the round's error but cannot
// stop the forward scan from running.
func TestBtcBackfillPrunePanicDoesNotStopScan(t *testing.T) {
	bad := btcHash(7)
	chain := newFakeBackfillChain(200)
	fin := uint64(100)
	chain.finalized = &fin
	chain.refs[10] = []common.Hash{bad}
	poisoned := false
	db := rawdb.NewMemoryDatabase()
	b := newBtcBackfiller(db, chain,
		func() bool { return true },
		func(x common.Hash) bool {
			if poisoned && x == bad {
				panic("store read failed")
			}
			return false
		},
		func([]common.Hash, <-chan struct{}) {},
	)
	if err := b.tick(); err != nil {
		t.Fatal(err)
	}
	poisoned = true
	fin = 150
	if err := b.tick(); err == nil {
		t.Fatal("tick returned nil although an availability check panicked")
	}
	b.dbMu.Lock()
	st, _ := b.readState()
	b.dbMu.Unlock()
	if st.scanned != 150 {
		t.Fatalf("scanned = %d, want 150 (the forward scan must still run)", st.scanned)
	}
}

// TestRandomSubset pins the peer-selection helper used for backfill requests.
func TestRandomSubset(t *testing.T) {
	if got := randomSubset([]int{}, 3); len(got) != 0 {
		t.Fatalf("empty input -> %v", got)
	}
	if got := randomSubset([]int{1, 2}, 3); len(got) != 2 {
		t.Fatalf("fewer items than k -> %v, want both", got)
	}
	// Over many draws from 7 items every item must be picked, each draw has 3 distinct items.
	seen := map[int]int{}
	for i := 0; i < 500; i++ {
		got := randomSubset([]int{0, 1, 2, 3, 4, 5, 6}, 3)
		if len(got) != 3 || got[0] == got[1] || got[0] == got[2] || got[1] == got[2] {
			t.Fatalf("draw %v is not 3 distinct items", got)
		}
		for _, x := range got {
			seen[x]++
		}
	}
	if len(seen) != 7 {
		t.Fatalf("500 draws of 3 reached only %d of 7 items: %v", len(seen), seen)
	}
}

// The per-round bounds on what is asked of peers: the forward scan stops for the round once it has found
// btcMaxRequestHashesPerRound new missing hashes (and resumes next round), and a deferred set larger than
// that is re-requested one window at a time — once per retry interval, or on the next round while blocks are
// arriving — in windows that together cover every hash.
func TestBtcBackfillRequestBudget(t *testing.T) {
	const n = 3*btcMaxRequestHashesPerRound + 10
	h := newBackfillHarness(n, n)
	for i := 1; i <= n; i++ {
		h.chain.refs[uint64(i)] = []common.Hash{btcHash(2_000_000 + i)}
	}

	h.tick(t)
	h.expectScan(t, btcMaxRequestHashesPerRound, btcMaxRequestHashesPerRound)
	if len(h.requested) != btcMaxRequestHashesPerRound {
		t.Fatalf("first round requested %d hashes, want %d", len(h.requested), btcMaxRequestHashesPerRound)
	}
	// Each later round finds at most one budget of new hashes. Nothing is arriving and the retry interval has
	// not elapsed, so nothing is re-requested however large the set gets.
	scanned := uint64(btcMaxRequestHashesPerRound)
	for scanned < n {
		before := len(h.requested)
		h.tick(t)
		if got := len(h.requested) - before; got == 0 || got > btcMaxRequestHashesPerRound {
			t.Fatalf("round requested %d hashes, want 1..%d", got, btcMaxRequestHashesPerRound)
		}
		h.b.dbMu.Lock()
		st, _ := h.b.readState()
		h.b.dbMu.Unlock()
		if adv := st.scanned - scanned; adv == 0 || adv > btcMaxRequestHashesPerRound {
			t.Fatalf("round advanced %d blocks (one new hash each), want 1..%d", adv, btcMaxRequestHashesPerRound)
		}
		scanned = st.scanned
	}

	// The scan is done. With nothing arriving, the set is not re-requested until the retry interval elapses.
	before := len(h.requested)
	h.tick(t)
	if got := len(h.requested) - before; got != 0 {
		t.Fatalf("re-requested %d hashes with nothing arriving and the retry interval not elapsed, want 0", got)
	}

	// Each elapsed interval re-requests one window; the windows together cover the whole set.
	seen := make(map[common.Hash]bool)
	for r := 0; r < (n+btcMaxRequestHashesPerRound-1)/btcMaxRequestHashesPerRound; r++ {
		before := len(h.requested)
		h.b.lastRetry = time.Time{}
		h.tick(t)
		window := h.requested[before:]
		if len(window) != btcMaxRequestHashesPerRound {
			t.Fatalf("retry window %d has %d hashes, want %d", r, len(window), btcMaxRequestHashesPerRound)
		}
		for _, x := range window {
			seen[x] = true
		}
	}
	if len(seen) != n {
		t.Fatalf("rotating retry windows covered %d distinct hashes, want all %d", len(seen), n)
	}

	// Some arrive: the round that drops them re-requests a window at once, without waiting for the interval,
	// and once nothing more arrives the interval applies again.
	for i := 1; i <= n-10; i++ {
		h.have[btcHash(2_000_000+i)] = true
	}
	before = len(h.requested)
	h.tick(t)
	h.expectScan(t, n, 10)
	if got := len(h.requested) - before; got != 10 {
		t.Fatalf("round that saw arrivals re-requested %d hashes, want the 10 still missing", got)
	}
	before = len(h.requested)
	h.tick(t)
	if got := len(h.requested) - before; got != 0 {
		t.Fatalf("small set re-requested %d hashes before the retry interval elapsed, want 0", got)
	}
}

// TestBtcBackfillNextRetryWindow pins the re-request window directly. A set that fits is returned whole. A
// larger one always starts with the hashes deferred from the lowest L2 blocks (one message's worth), and the
// rest of the window walks the remaining hashes in hash order from just after the cursor, wrapping, whether
// or not the cursor hash is still in the set.
func TestBtcBackfillNextRetryWindow(t *testing.T) {
	const budget, lead = btcMaxRequestHashesPerRound, btcRequestChunk
	// Hash i (increasing in hash order) is deferred from L2 block 1000-i, so the lowest L2 blocks hold the
	// HIGHEST hashes: the lead of a window is the top `lead` hashes of the set.
	mk := func(n int) ([]common.Hash, map[common.Hash]uint64) {
		out, origins := make([]common.Hash, n), make(map[common.Hash]uint64, n)
		for i := range out {
			out[i] = btcHash(i + 1)
			origins[out[i]] = uint64(1000 - i)
		}
		return out, origins
	}
	b := newBackfillHarness(0, 0).b

	if got := b.nextRetryWindow(nil, nil); len(got) != 0 {
		t.Fatalf("empty set -> %d hashes, want 0", len(got))
	}
	if set, origins := mk(budget); len(b.nextRetryWindow(set, origins)) != budget {
		t.Fatal("a set of exactly the budget must be returned whole")
	}

	const n = 3 * budget
	set, origins := mk(n)
	leadSet, rest := set[n-lead:], set[:n-lead]
	check := func(name string, got []common.Hash, wantRest []common.Hash) {
		t.Helper()
		if len(got) != budget {
			t.Fatalf("%s: window has %d hashes, want %d", name, len(got), budget)
		}
		wantLead := slices.Clone(leadSet)
		slices.Reverse(wantLead) // by L2 block, lowest first, which here is highest hash first
		if !reflect.DeepEqual(got[:lead], wantLead) {
			t.Fatalf("%s: window does not start with the hashes from the lowest L2 blocks", name)
		}
		if !reflect.DeepEqual(got[lead:], wantRest) {
			t.Fatalf("%s: rotating part = [%x .. %x], want [%x .. %x]", name, got[lead], got[budget-1], wantRest[0], wantRest[len(wantRest)-1])
		}
	}
	rot := budget - lead
	check("first", b.nextRetryWindow(slices.Clone(set), origins), rest[:rot])
	check("second", b.nextRetryWindow(slices.Clone(set), origins), rest[rot:2*rot])

	// The cursor hash has since left the set: continue from its successor, not from the start.
	b.retryCursor = rest[10]
	without := append(slices.Clone(set[:10]), set[11:]...)
	check("cursor removed", b.nextRetryWindow(without, origins), rest[11:11+rot])

	// Wrap around the end of the rotating part.
	b.retryCursor = rest[len(rest)-3]
	check("wrap", b.nextRetryWindow(slices.Clone(set), origins), append(slices.Clone(rest[len(rest)-2:]), rest[:rot-2]...))
}

// TestBtcBackfillMultiChunkRequestIsSplitAcrossPeers: a multi-chunk request must be split across the picked
// peers, each chunk to ONE peer.
func TestBtcBackfillMultiChunkRequestIsSplitAcrossPeers(t *testing.T) {
	e := &Ethereum{handler: &handler{peers: newPeerSet()}}
	const nPeers = 5
	var (
		mu      sync.Mutex
		perHash = map[common.Hash]int{}
		perPeer = map[int]int{}
		msgs    int
		wg      sync.WaitGroup
		apps    []*p2p.MsgPipeRW
	)
	for i := 0; i < nPeers; i++ {
		app, net := p2p.MsgPipe()
		apps = append(apps, app)
		var id enode.ID
		id[0] = byte(i + 1)
		peer := ethproto.NewPeer(ethproto.ETH68, p2p.NewPeer(id, "p", nil), net, nil)
		defer peer.Close()
		if err := e.handler.peers.registerPeer(peer, nil); err != nil {
			t.Fatal(err)
		}
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			for {
				msg, err := app.ReadMsg()
				if err != nil {
					return
				}
				var p ethproto.GetBTCBlocksPacket
				if err := msg.Decode(&p); err != nil {
					t.Errorf("decode: %v", err)
					return
				}
				mu.Lock()
				msgs++
				perPeer[i]++
				if len(p.GetBTCBlocksRequest) > btcRequestChunk {
					t.Errorf("message carries %d hashes, cap %d", len(p.GetBTCBlocksRequest), btcRequestChunk)
				}
				for _, h := range p.GetBTCBlocksRequest {
					perHash[h]++
				}
				mu.Unlock()
			}
		}(i)
	}
	hashes := make([]common.Hash, btcMaxRequestHashesPerRound)
	for i := range hashes {
		hashes[i][0] = 0xbb
		binary.BigEndian.PutUint64(hashes[i][24:], uint64(i+1))
	}
	e.requestBtcHashesForBackfill(hashes, nil)
	for _, app := range apps {
		app.Close()
	}
	wg.Wait()

	if want := btcMaxRequestHashesPerRound / btcRequestChunk; msgs != want {
		t.Fatalf("multi-chunk request sent %d messages, want %d (one per chunk, not one per chunk per peer)", msgs, want)
	}
	if len(perHash) != len(hashes) {
		t.Fatalf("%d distinct hashes requested, want %d", len(perHash), len(hashes))
	}
	for h, n := range perHash {
		if n != 1 {
			t.Fatalf("hash %x requested %d times, want 1", h, n)
		}
	}
	if len(perPeer) != btcBackfillRequestPeers {
		t.Fatalf("chunks went to %d peers, want %d", len(perPeer), btcBackfillRequestPeers)
	}
}

// A backfill request that fits in one message goes to every peer, so a block held by a single peer is found
// at once.
func TestBtcBackfillSingleChunkRequestGoesToAllPeers(t *testing.T) {
	e := &Ethereum{handler: &handler{peers: newPeerSet()}}
	const nPeers = 5
	var (
		wg   sync.WaitGroup
		got  = make([]int, nPeers)
		apps []*p2p.MsgPipeRW
	)
	for i := 0; i < nPeers; i++ {
		app, net := p2p.MsgPipe()
		apps = append(apps, app)
		var id enode.ID
		id[0] = byte(i + 1)
		peer := ethproto.NewPeer(ethproto.ETH68, p2p.NewPeer(id, "p", nil), net, nil)
		defer peer.Close()
		if err := e.handler.peers.registerPeer(peer, nil); err != nil {
			t.Fatal(err)
		}
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			for {
				msg, err := app.ReadMsg()
				if err != nil {
					return
				}
				msg.Discard()
				got[i]++
			}
		}(i)
	}
	e.requestBtcHashesForBackfill([]common.Hash{btcHash(1), btcHash(2)}, nil)
	for _, app := range apps {
		app.Close()
	}
	wg.Wait()
	for i, n := range got {
		if n != 1 {
			t.Fatalf("peer %d received %d messages, want 1 (a single-message request goes to every peer)", i, n)
		}
	}
}

// A panic outside the scan (here: in the peer request) is contained by the round as well.
func TestBtcBackfillRoundRecoversFromRequestPanic(t *testing.T) {
	chain := newFakeBackfillChain(200)
	fin := uint64(100)
	chain.finalized = &fin
	chain.refs[10] = []common.Hash{btcHash(10)}
	db := rawdb.NewMemoryDatabase()
	b := newBtcBackfiller(db, chain,
		func() bool { return true },
		func(common.Hash) bool { return false },
		func([]common.Hash, <-chan struct{}) { panic("peer send failed") },
	)
	if err := b.tick(); err == nil {
		t.Fatal("tick returned nil although the request panicked")
	}
	// The state was written before the request, so nothing is lost.
	if got := rawdb.ReadLastBTCConfirmedL2Block(db); got == nil || *got != 9 {
		t.Fatalf("stored lastBTCConfirmedL2Block = %v, want 9", got)
	}
}

// The scan state records the hash of the block the scan has reached. If that block is later found replaced
// — which block numbers alone cannot show, and which can happen without any round running in between (no
// peers, or no finalized block known after a head rewind below it) — the scan starts over from genesis, so
// the blocks that replaced the scanned ones are checked.
func TestBtcBackfillReplacedScannedBlockRestartsFromGenesis(t *testing.T) {
	h := newBackfillHarness(300, 200)
	h.fill()
	stale := btcHash(77_000)
	h.chain.refs[180] = []common.Hash{stale} // missing: deferred from the old block 180
	h.tick(t)
	h.expect(t, 179)
	h.expectScan(t, 200, 1)

	// No round runs while blocks 121.. are replaced; block 150 now references a missing BTC block, block 180
	// no longer references the old one, and finality passes them again.
	h.enabled = false
	h.tick(t)
	for n := uint64(121); n <= 300; n++ {
		h.chain.hashes[n] = common.BytesToHash([]byte{0xee, byte(n >> 8), byte(n)})
	}
	missing := btcHash(150_000)
	h.chain.refs[150] = []common.Hash{missing}
	h.chain.refs[180] = nil
	h.setFinalized(250)
	h.enabled = true

	h.tick(t)
	h.expect(t, 149)
	h.expectScan(t, 250, 1)
	if h.chain.reads[1] != 2 || h.chain.reads[150] != 2 {
		t.Fatalf("reads[1]=%d reads[150]=%d, want 2/2 (rescan from genesis)", h.chain.reads[1], h.chain.reads[150])
	}
	h.b.dbMu.Lock()
	st, _ := h.b.readState()
	h.b.dbMu.Unlock()
	if _, ok := st.deferred[stale]; ok {
		t.Fatal("entry learned from a replaced block survived the restart")
	}
	if st.deferred[missing] != 150 {
		t.Fatalf("deferred = %v, want the replaced block 150's reference tracked", st.deferred)
	}
}

// A deferred entry learned exactly at the clamp point is kept: that block is not scanned again.
func TestBtcBackfillClampKeepsEntryAtClampPoint(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	at := btcHash(60)
	h.have[at] = false
	h.tick(t)
	h.setFinalized(60)
	h.tick(t)
	h.expect(t, 59)
	h.expectScan(t, 60, 1)
}

// After falling back from an unusable record, the record is rewritten even when the round changes nothing
// else, so the fallback (and its warning) does not repeat every round.
func TestBtcBackfillBadScanStateIsRewrittenAtOnce(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2Block(db, 100)
	rawdb.WriteBTCBackfillScanState(db, []byte{0xff, 0x00, 0x01})
	h := newBackfillHarnessWithDB(db, 200, 100) // already at finalized: nothing to scan
	h.fill()
	h.tick(t)
	var rec btcBackfillScanRecord
	if err := rlp.DecodeBytes(rawdb.ReadBTCBackfillScanState(db), &rec); err != nil {
		t.Fatalf("unusable scan state was not rewritten by the round that fell back from it: %v", err)
	}
	if rec.Version != btcBackfillScanStateVersion || rec.Scanned != 100 || rec.ScannedHash != h.chain.canonicalHash(100) {
		t.Fatalf("rewritten record = %+v, want version %d at block 100 with its canonical hash", rec, btcBackfillScanStateVersion)
	}
	h.expect(t, 100)
}

// A record entry with origin 0 can only come from corruption (the scan starts at block 1) and must be
// rejected rather than fed into lastBTCConfirmedL2Block arithmetic.
func TestBtcBackfillRecordWithOriginZeroIsRejected(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	// The other entry makes the record imply lastBTCConfirmedL2Block 4, as stored, so only the origin check
	// can reject it.
	blob, err := rlp.EncodeToBytes(&btcBackfillScanRecord{Version: 1, Scanned: 10,
		Deferred: []btcDeferredEntry{{btcHash(1), 0}, {btcHash(2), 5}}})
	if err != nil {
		t.Fatal(err)
	}
	rawdb.WriteLastBTCConfirmedL2Block(db, 4)
	rawdb.WriteBTCBackfillScanState(db, blob)
	h := newBackfillHarnessWithDB(db, 200, 100)
	h.b.dbMu.Lock()
	st, stale := h.b.readState()
	h.b.dbMu.Unlock()
	if !stale || st.scanned != 4 || len(st.deferred) != 0 {
		t.Fatalf("record with origin 0: stale=%v scanned=%d deferred=%d, want rejected", stale, st.scanned, len(st.deferred))
	}
}

// Re-request pacing: a small deferred set is re-requested once per retry interval, and again on the round
// after some of it arrived (a reply carries only part of a request, so the rest is asked for promptly). The
// first request for newly found hashes starts the interval when nothing else was missing, however long ago
// the last re-request was.
func TestBtcBackfillRetryPacing(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	a, b2, c := btcHash(10), btcHash(20), btcHash(30)
	h.have[a], h.have[b2], h.have[c] = false, false, false
	h.b.lastRetry = time.Time{} // nothing has been missing for a long time
	h.tick(t)
	if len(h.requested) != 3 {
		t.Fatalf("first round requested %d, want 3", len(h.requested))
	}
	h.tick(t) // just requested: not again on the next round
	if len(h.requested) != 3 {
		t.Fatalf("re-requested on the round after the first request: %d hashes in total, want 3", len(h.requested))
	}

	h.b.lastRetry = time.Time{}
	h.tick(t) // interval elapsed: all three, in the order the chain referenced them
	if want := []common.Hash{a, b2, c}; !reflect.DeepEqual(h.requested[3:], want) {
		t.Fatalf("re-request = %x, want %x", h.requested[3:], want)
	}
	h.tick(t) // the retry clock was restarted: nothing
	if len(h.requested) != 6 {
		t.Fatalf("re-requested again within the interval: %d hashes in total, want 6", len(h.requested))
	}

	h.have[a] = true
	h.tick(t) // one arrived: the rest are asked for again right away
	if want := []common.Hash{b2, c}; !reflect.DeepEqual(h.requested[6:], want) {
		t.Fatalf("after an arrival re-requested %x, want %x", h.requested[6:], want)
	}
}

// A re-request asks for the hashes deferred from one L2 block in the order that block references them
// (parents before children), not in hash order: the stored state keeps only the referencing block, so the
// block is read again. Hashes deferred from different L2 blocks follow the order of those blocks.
func TestBtcBackfillRetryKeepsReferenceOrder(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	// Block 20 references a chain of BTC blocks whose hashes sort in the opposite order; block 10 references
	// two more, and block 30 one that block 20 also references (deferred from 20, the lower block).
	chain := []common.Hash{btcHash(9005), btcHash(9004), btcHash(9003), btcHash(9002), btcHash(9001)}
	early := []common.Hash{btcHash(9900), btcHash(9800)}
	h.chain.refs[10] = early
	h.chain.refs[20] = append([]common.Hash{{}, chain[0], chain[0]}, chain[1:]...) // zero hash and a duplicate
	h.chain.refs[30] = []common.Hash{chain[4], btcHash(9950)}
	want := append(append(slices.Clone(early), chain...), btcHash(9950))

	h.tick(t)
	if !reflect.DeepEqual(h.requested, want) {
		t.Fatalf("first request = %x, want %x", h.requested, want)
	}
	h.b.lastRetry = time.Time{}
	h.tick(t)
	if got := h.requested[len(want):]; !reflect.DeepEqual(got, want) {
		t.Fatalf("re-request = %x, want reference order %x", got, want)
	}
	if h.chain.reads[10] != 2 || h.chain.reads[20] != 2 || h.chain.reads[30] != 2 || h.chain.reads[40] != 1 {
		t.Fatalf("reads[10,20,30,40] = %d,%d,%d,%d, want 2,2,2,1 (only the blocks something is deferred from are read again)",
			h.chain.reads[10], h.chain.reads[20], h.chain.reads[30], h.chain.reads[40])
	}

	// Some arrive: the rest keep their relative order.
	h.have[chain[0]], h.have[chain[2]], h.have[early[0]] = true, true, true
	before := len(h.requested)
	h.tick(t)
	if got, rest := h.requested[before:], []common.Hash{early[1], chain[1], chain[3], chain[4], btcHash(9950)}; !reflect.DeepEqual(got, rest) {
		t.Fatalf("re-request after arrivals = %x, want %x", got, rest)
	}
}

// Ordering a re-request is best effort: if a referencing L2 block cannot be read again (or reading it
// panics), the round does not fail and every deferred hash is still re-requested, the ones from that block in
// hash order.
func TestBtcBackfillRetryOrderSurvivesUnreadableBlock(t *testing.T) {
	for _, mode := range []string{"error", "panic"} {
		h := newBackfillHarness(200, 100)
		h.fill()
		refs20 := []common.Hash{btcHash(9003), btcHash(9001), btcHash(9002)}
		h.chain.refs[10] = []common.Hash{btcHash(9900)}
		h.chain.refs[20] = refs20
		h.tick(t)

		if mode == "error" {
			h.chain.errs[20] = errors.New("block body unreadable")
		} else {
			h.chain.onBtcRefs = func(n uint64) {
				if n == 20 {
					panic("store read failed")
				}
			}
		}
		h.b.lastRetry = time.Time{}
		h.tick(t)
		want := []common.Hash{btcHash(9900), btcHash(9001), btcHash(9002), btcHash(9003)}
		if got := h.requested[4:]; !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: re-request = %x, want %x", mode, got, want)
		}
		h.expect(t, 9)
	}
}

// A failed write does not use up the re-request: it is made on the next round instead.
func TestBtcBackfillWriteFailureKeepsRetryDue(t *testing.T) {
	db := &failingBatchDB{KeyValueStore: rawdb.NewMemoryDatabase()}
	h := newBackfillHarnessWithDB(db, 200, 100)
	h.fill()
	missing := btcHash(40)
	h.have[missing] = false
	h.tick(t)

	h.setFinalized(150) // so the round has something to write
	h.b.lastRetry = time.Time{}
	db.fail = true
	if err := h.b.tick(); err == nil {
		t.Fatal("tick returned nil although the state write failed")
	}
	if len(h.requested) != 1 {
		t.Fatalf("requested %d hashes after a failed write, want 1 (only the first round's)", len(h.requested))
	}
	db.fail = false
	h.tick(t)
	if len(h.requested) != 2 || h.requested[1] != missing {
		t.Fatalf("re-request not made on the round after the failed write: %x", h.requested)
	}
}

// The peer fan-out stops before the next message once done is closed.
func TestBtcRequestFanOutStopsWhenDone(t *testing.T) {
	e := &Ethereum{handler: &handler{peers: newPeerSet()}}
	app, net := p2p.MsgPipe()
	defer app.Close()
	peer := ethproto.NewPeer(ethproto.ETH68, p2p.NewPeer(enode.ID{1}, "p", nil), net, nil)
	defer peer.Close()
	if err := e.handler.peers.registerPeer(peer, nil); err != nil {
		t.Fatal(err)
	}
	done := make(chan struct{})
	close(done)
	finished := make(chan struct{})
	go func() {
		// Nobody reads the pipe: a send would block forever.
		e.requestBtcHashesFromPeers(e.handler.peers.all(), []common.Hash{btcHash(1)}, done)
		close(finished)
	}()
	select {
	case <-finished:
	case <-time.After(5 * time.Second):
		t.Fatal("fan-out attempted a send although done was closed")
	}
}

// While the head is below the scan position, a round does nothing: canonical markers above the head are
// left in place by the head repair after an unclean shutdown and prove nothing about the chain growing back
// underneath. Once the head has returned, the scanned block is checked against its recorded hash.
func TestBtcBackfillWaitsWhileHeadBelowScanPosition(t *testing.T) {
	for _, same := range []bool{true, false} {
		h := newBackfillHarness(300, 200)
		h.fill()
		h.tick(t)
		h.expectScan(t, 200, 0)

		// Head repaired to 180; the marker at 200 still names the old block. Different blocks may be growing
		// back: the round must neither clamp onto them nor trust the marker.
		h.chain.head = 180
		if !same {
			for n := uint64(121); n <= 180; n++ {
				h.chain.hashes[n] = common.BytesToHash([]byte{0xee, byte(n >> 8), byte(n)})
			}
			h.chain.refs[150] = []common.Hash{btcHash(150_000)} // missing on the new chain
		}
		reads := len(h.chain.reads)
		h.tick(t)
		h.expect(t, 200)
		h.expectScan(t, 200, 0)
		if len(h.chain.reads) != reads {
			t.Fatalf("same=%v: a round with the head below the scan position read blocks", same)
		}

		// The head passes the scan position again.
		h.chain.head = 300
		if !same {
			for n := uint64(181); n <= 300; n++ {
				h.chain.hashes[n] = common.BytesToHash([]byte{0xee, byte(n >> 8), byte(n)})
			}
		}
		h.tick(t)
		if same {
			h.expect(t, 200) // same chain: nothing to do
			if h.chain.reads[1] != 1 {
				t.Fatalf("identical regrowth caused a rescan: reads[1]=%d", h.chain.reads[1])
			}
		} else {
			h.expect(t, 149) // replaced: rescanned from genesis, the new block 150's reference found
			h.expectScan(t, 200, 1)
		}
	}
}
