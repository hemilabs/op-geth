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
	"fmt"
	"maps"
	"math"
	"math/big"
	"math/rand"
	"reflect"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/btcsuite/btcd/wire"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core"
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

// What follows is a seeded, single-goroutine, deterministic property test of the btcBackfiller. A model drives
// the fake L2 chain, the BTC block availability and the stored state through random operations, runs one
// backfill round (tick) after every few of them, and checks every round.
//
// A round is one of three kinds, and the model says which before it runs:
//
//   - idle: the scanner is disabled or no finalized block is known;
//   - waiting: the stored scan state carries a scanned-block hash and its scan position is above the head (the
//     head was repaired or rewound to below it). The stored state then still describes the chain as it was,
//     and nothing tells yet whether the same chain will grow back;
//   - running: every other round. It runs the scan.
//
// An idle or a waiting round must do nothing at all: read no block, request nothing, return no error and
// leave both stored keys byte for byte as they were. A waiting round must occur exactly when the model says
// so. After every running round that wrote its state:
//
//	I1. For every L2 block n with 1 <= n <= scanned, every non-zero BTC hash referenced by the canonical
//	    block n is available or in the deferred set.
//	I2. The stored lastBTCConfirmedL2Block <= scanned <= min(finalized, head), and every BTC hash referenced
//	    by a block at or below lastBTCConfirmedL2Block is available.
//	I3. The stored scan state is consistent with the stored lastBTCConfirmedL2Block (readState does not
//	    report it stale), holds at most maxDeferredBtcHashes entries, no zero hash and no BTC block that is
//	    available; nothing zero is ever requested.
//	I4. Liveness: once the chain stops changing, the head is at or above the stored scan position and every
//	    referenced BTC block is available, a bounded number of rounds brings lastBTCConfirmedL2Block to
//	    min(finalized, head). Checked at the end of a seed.
//
// and, beyond those, that every deferred entry names a block that references it and no lower referencing
// block exists (I5), that a stored scanned-block hash is the hash of the canonical block at the scan position
// (I6), and the mechanics of a round: apart from the blocks a re-request is ordered by (read again first, each
// once), blocks are read in order from just above the position the round starts from and never above
// min(finalized, head), a round that cannot write leaves the stored state untouched, a
// block whose references cannot be read is not passed, nothing is requested that is not tracked, and a round
// asks for at most two request budgets.
//
// I1, I2, I5 and I6 speak about the canonical blocks up to the scan position, so they can only be evaluated
// when those blocks exist, and "<= min(finalized, head)" is only promised by a round that ran the scan.
// Between running rounds — through idle and waiting rounds — the stored lastBTCConfirmedL2Block and scan
// position may stay above the head, and above the finalized block, for any length of time: they describe the
// chain before the head went back. That is why I4 needs the head to return: a scanner that waits cannot
// finish before it does. The model's final phase grows the head back to the stored scan position (the blocks
// that were finalized return as they were, otherwise new ones grow), which is what a node does after a head
// repair, and only then demands progress.
//
// The position a running round starts from is the stored scan position, clamped to min(finalized, head) —
// unless the stored state carries a scanned-block hash and the model's block at the scan position (which is
// at or below the head, or the round would be waiting) is not that block. Then, and only then, the round must
// start over from genesis with nothing deferred. A restart from genesis in any other round is a violation, and
// so is a missing one. With a scanned-block hash the clamp can only be to a lower finalized block; a state
// without one (rebuilt from the bare lastBTCConfirmedL2Block) is clamped to the head as well.
//
// What the model may do to the chain. Blocks at or below the finalized block are immutable while it stays
// where it is: if the head is rewound to below it (what the head repair after an unclean shutdown does) they
// are kept aside and return unchanged when the head grows again. Everything else is free: the finalized block
// moves back or is forgotten, blocks above the lowest of head and finalized are removed and replaced by
// different ones, the finalized block advances over the new blocks, and any number of those steps happen with
// no round running in between. The canonical markers of removed blocks behave as on the real chain: a head
// repair leaves all of them in place above the new head, naming blocks that may never be canonical again,
// until a new block at that height overwrites them one at a time; a SetHead or a reorg removes them. Two
// things the model does not do:
//
//	R1. Replace a block and keep a higher one. The model only ever replaces a whole suffix of the chain, and
//	    every new block has a new canonical hash. This is not a restriction on what is tested but what a
//	    hash-linked chain is: a block cannot keep its hash when one of its ancestors changes.
//	R2. Let a different block become canonical at a height at or below the stored lastBTCConfirmedL2Block
//	    while the stored state has no usable scanned-block hash (no scan state, or one readState rejects, so
//	    the round resumes from lastBTCConfirmedL2Block alone) — and, the same thing in the other order, damage
//	    the scan state after such a block changed and before a running round. A number cannot show that the
//	    blocks below it changed; this is the limit of resuming from lastBTCConfirmedL2Block and is by design.
//	    See bfModel.heldBelow, bfModel.confValidTo and bfSnapshot.validTo. Removing such blocks is allowed
//	    (the clamp to the head handles it), and so is any replacement above lastBTCConfirmedL2Block.

const (
	// fuzzBackfillSeeds is how many seeds (1..fuzzBackfillSeeds) TestFuzzBtcBackfill runs. Raise it to fuzz
	// harder; the run time grows linearly.
	fuzzBackfillSeeds = 32
	// fuzzBackfillRounds is the number of backfill rounds per seed, each preceded by one to three random
	// operations.
	fuzzBackfillRounds = 220
	// fuzzBackfillMaxRefs is the largest number of BTC references the model gives one L2 block.
	fuzzBackfillMaxRefs = 5
)

// bfBlock is the model's record of one canonical L2 block: its hash and the ids of the BTC hashes it
// references, in order. Id 0 is the zero hash; ids may repeat within a block and across blocks.
type bfBlock struct {
	ids []int
	// canon is the block's canonical hash. A replacement of the block has another one.
	canon common.Hash
}

// bfHash returns the BTC hash with the given model id.
func bfHash(id int) common.Hash {
	if id == 0 {
		return common.Hash{}
	}
	return btcHash(id)
}

// bfID is the inverse of bfHash; it returns -1 for a hash the model did not create.
func bfID(h common.Hash) int {
	if h == (common.Hash{}) {
		return 0
	}
	id := int(binary.BigEndian.Uint64(h[24:]))
	if btcHash(id) != h {
		return -1
	}
	return id
}

// bfSnapshot is a copy of both stored keys, taken right after a round that wrote its state.
type bfSnapshot struct {
	confirmed uint64
	blob      []byte
	scanned   uint64
	// validTo is bfModel.confValidTo for this copy's lastBTCConfirmedL2Block.
	validTo uint64
}

// bfInjection describes a regression to emulate without touching production code: wrappers around what the
// backfiller is given, a rewrite of the stored state before a round to what a buggy implementation would
// have read, or a rewrite after a round to what it would have written.
type bfInjection struct {
	name        string
	chain       func(m *bfModel, inner btcBackfillChain) btcBackfillChain
	available   func(m *bfModel, inner func(common.Hash) bool) func(common.Hash) bool
	beforeRound func(m *bfModel)
	// rejudge makes the model decide what kind of round to expect from the state beforeRound left, not from
	// the state before it. The regression is then not caught by the round doing something other than the
	// expected kind of round would, only by what it leaves in the stored state.
	rejudge bool
	// afterRound gets the state the round started from (the empty state if it had to restart from genesis).
	afterRound func(m *bfModel, pre *btcBackfillState, preConfirmed, limit uint64)
}

// bfChainWrapper is a btcBackfillChain that passes selected answers of another one through a function.
type bfChainWrapper struct {
	btcBackfillChain
	head func(uint64) uint64
	fin  func(uint64, bool) (uint64, bool)
	refs func(n uint64, hashes []common.Hash, err error) ([]common.Hash, error)
}

func (w bfChainWrapper) headNumber() uint64 {
	if w.head != nil {
		return w.head(w.btcBackfillChain.headNumber())
	}
	return w.btcBackfillChain.headNumber()
}

func (w bfChainWrapper) finalizedNumber() (uint64, bool) {
	n, ok := w.btcBackfillChain.finalizedNumber()
	if w.fin != nil {
		return w.fin(n, ok)
	}
	return n, ok
}

func (w bfChainWrapper) btcRefs(n uint64) ([]common.Hash, error) {
	hashes, err := w.btcBackfillChain.btcRefs(n)
	if w.refs != nil {
		return w.refs(n, hashes, err)
	}
	return hashes, err
}

// bfProfile is the per-seed shape of a run.
type bfProfile struct {
	name string
	// pAvail is the probability that a newly referenced BTC block is available from the start.
	pAvail float64
	// head and fin are the initial head and finalized block.
	head, fin uint64
	// quiet is the number of initial rounds during which only gentle operations run (growth, retries,
	// restarts), so a large deferred set can build up.
	quiet int
	// growth is the largest number of blocks one growth operation adds.
	growth int
}

// bfCoverage counts what a run exercised, as far as the model can see it from outside the scanner.
type bfCoverage struct {
	rounds, goodRounds   int
	idleRounds           int // disabled or no finalized block
	clamps               int // round started above min(finalized, head)
	clampDrops           int // ... with deferred entries above it
	fallbacks            int // round started from a stored state readState rejects
	writeFailures        int // round failed because its write failed
	readErrorStops       int // round stopped at a block whose refs could not be read
	budgetStops          int // round stopped with a full request budget
	atCap                int // round ended with the deferred set at its cap, below the limit
	retryWindows         int // round re-requested part of a deferred set larger than one window
	orderingReads        int // round read the origin blocks of a re-request again to order it
	retries              int // round re-requested a deferred set that fits one window
	headClamps           int // ... from a state without a scanned-block hash, to a head below the finalized block
	restarts, replaced   int
	headBelowFinalRounds int
	rescans              int // round restarted from genesis: the block at the scan position was replaced
	hashless             int // round started from a state without a scanned-block hash
	waits                int // round waited: scanned-block hash stored, scan position above the head
	waitResumes          int // first running round after a wait found the scanned block back and went on
	waitRescans          int // first running round after a wait found another block there and restarted
	staleMarkerWaits     int // round waited although the (stale) marker at the scan position matched the stored hash
	staleMarkerRescans   int // ... and the wait ended in a restart from genesis
	withheld             int // operations the model did not perform because of R2
	maxDeferred          int
}

func (c *bfCoverage) add(o bfCoverage) {
	c.rounds += o.rounds
	c.goodRounds += o.goodRounds
	c.idleRounds += o.idleRounds
	c.clamps += o.clamps
	c.clampDrops += o.clampDrops
	c.fallbacks += o.fallbacks
	c.writeFailures += o.writeFailures
	c.readErrorStops += o.readErrorStops
	c.budgetStops += o.budgetStops
	c.atCap += o.atCap
	c.retryWindows += o.retryWindows
	c.orderingReads += o.orderingReads
	c.retries += o.retries
	c.headClamps += o.headClamps
	c.waits += o.waits
	c.waitResumes += o.waitResumes
	c.waitRescans += o.waitRescans
	c.staleMarkerWaits += o.staleMarkerWaits
	c.staleMarkerRescans += o.staleMarkerRescans
	c.restarts += o.restarts
	c.replaced += o.replaced
	c.headBelowFinalRounds += o.headBelowFinalRounds
	c.rescans += o.rescans
	c.hashless += o.hashless
	c.withheld += o.withheld
	c.maxDeferred = max(c.maxDeferred, o.maxDeferred)
}

// bfModel is the ground truth the scanner is checked against, and the driver of the fake chain.
type bfModel struct {
	rng  *rand.Rand
	inj  *bfInjection
	prof bfProfile

	db      *failingBatchDB
	chain   *fakeBackfillChain
	b       *btcBackfiller
	enabled bool

	// blocks[n] is canonical block n for 0 <= n <= head; blocks[0] is the genesis block, which references
	// nothing and is never replaced.
	blocks []bfBlock
	// stash holds blocks above the head that are at or below the finalized block (the head was rewound to
	// below it): they are immutable, so growing the head again brings back exactly these.
	stash map[uint64]bfBlock
	// fin is the finalized block, if finKnown.
	fin      uint64
	finKnown bool
	// avail[id] reports whether BTC block id is available. Availability only ever turns on.
	avail   []bool
	missing []int // ids not yet available

	// confValidTo belongs to the stored lastBTCConfirmedL2Block, as a number: no height at or below
	// confValidTo has got a different block since that number was right (MaxUint64 if none has). The number
	// alone may be resumed from only while it is <= confValidTo (R2). A scan state with a scanned-block hash
	// does not need this: the hash shows whether the blocks it covers changed.
	confValidTo uint64
	// snaps are earlier copies of the stored state that can be put back. They are kept when the blocks they
	// cover are replaced: the scan state's hash has to deal with that.
	snaps []bfSnapshot

	// Per round.
	limit     uint64
	waiting   bool // the round must wait for the head
	reads     []uint64
	requested []common.Hash
	violation error

	// planted reports that the stored scan state may be a damaged record written by corrupt.
	planted bool

	// waited is the stored state the most recent round waited on (nil if that round ran), and waitedStale
	// tells whether a stale canonical marker at its scan position matched its hash in one of those rounds.
	// Coverage only.
	waited      *btcBackfillState
	waitedStale bool

	// staleKept is used by the clamp regressions: deferred entries a correct clamp dropped.
	staleKept map[common.Hash]uint64

	cov   bfCoverage
	trace []string
}

func bfProfileFor(seed int64, rng *rand.Rand) bfProfile {
	if seed%16 == 0 {
		// Nearly nothing is available: the deferred set grows to its cap.
		return bfProfile{name: "pressure", pAvail: 0.02, head: 6200, fin: 6000, quiet: 70, growth: 30}
	}
	p := bfProfile{name: "mixed", quiet: 0, growth: 60}
	p.pAvail = []float64{0.97, 0.85, 0.6, 0.3}[rng.Intn(4)]
	p.head = uint64(rng.Intn(400))
	p.fin = uint64(rng.Intn(int(p.head) + 1))
	if seed%6 == 3 {
		// A long, mostly available chain: rounds limited by btcBackfillBlocksPerTick.
		p.name, p.pAvail, p.head, p.fin, p.growth = "long", 0.995, 7000, 6500, 400
	}
	return p
}

func newBfModel(seed int64, inj *bfInjection) *bfModel {
	rng := rand.New(rand.NewSource(seed))
	m := &bfModel{
		rng:         rng,
		inj:         inj,
		prof:        bfProfileFor(seed, rng),
		db:          &failingBatchDB{KeyValueStore: rawdb.NewMemoryDatabase()},
		chain:       newFakeBackfillChain(0),
		enabled:     true,
		blocks:      make([]bfBlock, 1),
		stash:       make(map[uint64]bfBlock),
		avail:       make([]bool, 1),
		confValidTo: math.MaxUint64,
		staleKept:   make(map[common.Hash]uint64),
	}
	rng.Read(m.blocks[0].canon[:])
	m.chain.hashes[0] = m.blocks[0].canon
	m.chain.onBtcRefs = func(n uint64) {
		m.reads = append(m.reads, n)
		if m.violation != nil {
			return
		}
		if !m.enabled || !m.finKnown || m.waiting {
			m.violation = fmt.Errorf("round read L2 block %d although it must do nothing (enabled %v, finalized known %v, waiting for the head %v)", n, m.enabled, m.finKnown, m.waiting)
		} else if n == 0 || n > m.limit {
			m.violation = fmt.Errorf("I2: round read L2 block %d, above min(finalized, head) = %d", n, m.limit)
		}
	}
	m.grow(int(m.prof.head))
	m.fin, m.finKnown = m.prof.fin, true
	m.syncFinalized()
	m.newBackfiller()
	return m
}

func (m *bfModel) logf(format string, args ...any) {
	m.trace = append(m.trace, fmt.Sprintf(format, args...))
}

func (m *bfModel) head() uint64 { return uint64(len(m.blocks) - 1) }

func (m *bfModel) syncFinalized() {
	if !m.finKnown {
		m.chain.finalized = nil
		return
	}
	fin := m.fin
	m.chain.finalized = &fin
}

func (m *bfModel) isAvailable(h common.Hash) bool {
	id := bfID(h)
	return id > 0 && id < len(m.avail) && m.avail[id]
}

// newBackfiller builds a backfiller over the model's database; called again for every simulated restart.
func (m *bfModel) newBackfiller() {
	var chain btcBackfillChain = m.chain
	available := m.isAvailable
	if m.inj != nil && m.inj.chain != nil {
		chain = m.inj.chain(m, chain)
	}
	if m.inj != nil && m.inj.available != nil {
		available = m.inj.available(m, available)
	}
	m.b = newBtcBackfiller(m.db, chain,
		func() bool { return m.enabled },
		available,
		func(hashes []common.Hash, _ <-chan struct{}) {
			for _, h := range hashes {
				if h == (common.Hash{}) && m.violation == nil {
					m.violation = errors.New("I3: the zero hash was requested")
				}
			}
			m.requested = append(m.requested, hashes...)
		},
	)
}

// newBlock makes up a block: zero to fuzzBackfillMaxRefs references, some of them the zero hash, some
// repeated within the block, some shared with recently created blocks (including replaced ones).
func (m *bfModel) newBlock() bfBlock {
	var count int
	switch r := m.rng.Intn(10); {
	case r < 2:
		count = 0
	case r < 6:
		count = 1
	case r < 8:
		count = 2
	default:
		count = 3 + m.rng.Intn(fuzzBackfillMaxRefs-2)
	}
	var blk bfBlock
	for i := 0; i < count; i++ {
		var id int
		switch r := m.rng.Intn(100); {
		case r < 6:
			id = 0
		case r < 16 && len(blk.ids) > 0:
			id = blk.ids[m.rng.Intn(len(blk.ids))]
		case r < 45 && len(m.avail) > 1:
			id = len(m.avail) - 1 - m.rng.Intn(min(len(m.avail)-1, 40))
		default:
			id = len(m.avail)
			m.avail = append(m.avail, m.rng.Float64() < m.prof.pAvail)
			if !m.avail[id] {
				m.missing = append(m.missing, id)
			}
		}
		blk.ids = append(blk.ids, id)
	}
	return blk
}

// heldBelow is R2: the highest height at which no different block may become canonical now (0 if there is
// none). It is the stored lastBTCConfirmedL2Block while the stored state has no scanned-block hash, because a
// round would then resume from that number alone.
func (m *bfModel) heldBelow() uint64 {
	if m.b == nil {
		return 0
	}
	if st, _ := m.readStored(); st.scannedHash == (common.Hash{}) {
		return st.scanned
	}
	return 0
}

// grow extends the head by up to k blocks: stashed (immutable) blocks come back as they were, the rest are
// new. It stops where a new block is not allowed (R2).
func (m *bfModel) grow(k int) {
	held := m.heldBelow()
	for i := 0; i < k; i++ {
		n := m.head() + 1
		blk, ok := m.stash[n]
		if ok {
			delete(m.stash, n)
		} else {
			if n <= held {
				m.cov.withheld++
				break
			}
			blk = m.newBlock()
			m.rng.Read(blk.canon[:])
			// Height n has a different block now: the stored numbers are only good below it.
			m.confValidTo = min(m.confValidTo, n-1)
			for j := range m.snaps {
				m.snaps[j].validTo = min(m.snaps[j].validTo, n-1)
			}
		}
		m.blocks = append(m.blocks, blk)
		hashes := make([]common.Hash, len(blk.ids))
		for j, id := range blk.ids {
			hashes[j] = bfHash(id)
		}
		m.chain.refs[n] = hashes
		m.chain.hashes[n] = blk.canon
	}
	m.chain.head = m.head()
}

// floor is the highest immutable block.
func (m *bfModel) floor() uint64 {
	if m.finKnown {
		return m.fin
	}
	return 0
}

// rewindHead moves the head back to r. Blocks above r that are at or below the finalized block are kept
// aside and return unchanged when the head grows again. The others are gone, and whatever grows in their place
// is different.
//
// With repair set this is the head repair after an unclean shutdown: the canonical markers of all blocks
// above r stay in place, whether or not those blocks will ever be canonical again. Otherwise it is a SetHead
// or a reorg to a shorter chain, which removes the markers of the blocks that are gone. (The fake chain
// answers a derived, non-zero hash for a height without a marker; no block of the model has that hash.)
func (m *bfModel) rewindHead(r uint64, repair bool) {
	head, floor := m.head(), m.floor()
	if r >= head {
		return
	}
	for n := r + 1; n <= head; n++ {
		if n <= floor {
			m.stash[n] = m.blocks[n]
		} else if !repair {
			delete(m.chain.hashes, n)
		}
		delete(m.chain.refs, n)
		delete(m.chain.errs, n)
	}
	m.blocks = m.blocks[:r+1]
	m.chain.head = r
	if head > max(r, floor) {
		m.cov.replaced++
	}
}

// dropStashAbove discards the stashed blocks above the new floor: they are no longer immutable, so what
// grows there will be different blocks. Their canonical markers stay where they are, above the head, until
// those blocks overwrite them: nothing on a real chain removes a marker because the finalized block moved.
func (m *bfModel) dropStashAbove(floor uint64) {
	dropped := false
	for n := range m.stash {
		if n > floor {
			delete(m.stash, n)
			dropped = true
		}
	}
	if dropped {
		m.cov.replaced++
	}
}

func (m *bfModel) readStored() (st *btcBackfillState, stale bool) {
	m.b.dbMu.Lock()
	defer m.b.dbMu.Unlock()
	return m.b.readState()
}

// raw returns both stored keys.
func (m *bfModel) raw() (confirmed uint64, blob []byte) {
	if p := rawdb.ReadLastBTCConfirmedL2Block(m.db); p != nil {
		confirmed = *p
	}
	return confirmed, rawdb.ReadBTCBackfillScanState(m.db)
}

func (m *bfModel) putRecord(rec btcBackfillScanRecord) {
	blob, err := rlp.EncodeToBytes(&rec)
	if err != nil {
		panic(err)
	}
	rawdb.WriteBTCBackfillScanState(m.db, blob)
}

// putState stores st the way the backfiller would (both keys), bypassing it.
func (m *bfModel) putState(st *btcBackfillState) {
	rec := btcBackfillScanRecord{Version: btcBackfillScanStateVersion, Scanned: st.scanned, ScannedHash: st.scannedHash}
	for h, n := range st.deferred {
		rec.Deferred = append(rec.Deferred, btcDeferredEntry{Hash: h, Number: n})
	}
	rawdb.WriteLastBTCConfirmedL2Block(m.db, st.confirmed())
	m.putRecord(rec)
}

// currentRecord returns the stored state as a record, for the corruptions that start from it.
func (m *bfModel) currentRecord() btcBackfillScanRecord {
	st, _ := m.readStored()
	rec := btcBackfillScanRecord{Version: btcBackfillScanStateVersion, Scanned: st.scanned, ScannedHash: st.scannedHash}
	for h, n := range st.deferred {
		rec.Deferred = append(rec.Deferred, btcDeferredEntry{Hash: h, Number: n})
	}
	slices.SortFunc(rec.Deferred, func(x, y btcDeferredEntry) int { return bytes.Compare(x.Hash[:], y.Hash[:]) })
	return rec
}

// corrupt damages the stored state in one of the ways the scanner must survive: a record readState must
// reject, missing keys, or older copies of one or both keys, however old. It never leaves a state that is
// wrong but self-consistent in a way no implementation could detect: a higher lastBTCConfirmedL2Block out of
// nowhere (it is the value everything else is derived from), or (R2) a lastBTCConfirmedL2Block that has to
// be resumed from as a bare number although a block at or below it was replaced since the number was right.
// Damage that would leave the latter is undone.
func (m *bfModel) corrupt() {
	confirmed, blob := m.raw()
	planted, validTo := m.planted, m.confValidTo
	m.damage()
	if st, _ := m.readStored(); st.scannedHash == (common.Hash{}) && st.scanned > m.confValidTo {
		rawdb.WriteLastBTCConfirmedL2Block(m.db, confirmed)
		rawdb.WriteBTCBackfillScanState(m.db, blob)
		m.planted, m.confValidTo = planted, validTo
		m.cov.withheld++
		m.logf("... undone: lastBTCConfirmedL2Block %d alone cannot be resumed from, a block at or below it was replaced", st.scanned)
	}
}

func (m *bfModel) damage() {
	confirmed, _ := m.raw()
	rec := m.currentRecord()
	kind := m.rng.Intn(15)
	if kind >= 12 && len(m.snaps) == 0 {
		kind = m.rng.Intn(12)
	}
	if kind <= 8 {
		m.planted = true
	} else if m.planted && (kind == 11 || kind == 14) {
		// A planted record is one readState rejects given the stored lastBTCConfirmedL2Block. Changing only
		// that value could turn it into a record that is accepted and wrong, which is not a fault any
		// implementation could detect.
		return
	}
	switch kind {
	case 0:
		garbage := make([]byte, 1+m.rng.Intn(40))
		m.rng.Read(garbage)
		garbage[0] = 0xff // never a valid list header for this record
		rawdb.WriteBTCBackfillScanState(m.db, garbage)
		m.logf("corrupt: undecodable scan state")
	case 1:
		rec.Version = 99
		m.putRecord(rec)
		m.logf("corrupt: unknown version")
	case 2:
		if confirmed == 0 {
			return
		}
		m.putRecord(btcBackfillScanRecord{Version: btcBackfillScanStateVersion, Scanned: uint64(m.rng.Int63n(int64(confirmed)))})
		m.logf("corrupt: scan position below lastBTCConfirmedL2Block")
	case 3:
		m.putRecord(btcBackfillScanRecord{Version: btcBackfillScanStateVersion, Scanned: confirmed + 1 + uint64(m.rng.Intn(500))})
		m.logf("corrupt: scan position ahead with nothing deferred")
	case 4:
		rec.Deferred = append(rec.Deferred, btcDeferredEntry{Number: rec.Scanned})
		m.putRecord(rec)
		m.logf("corrupt: zero hash entry")
	case 5:
		rec.Deferred = append(rec.Deferred, btcDeferredEntry{Hash: common.Hash{0xee, 1}, Number: rec.Scanned + 1 + uint64(m.rng.Intn(50))})
		m.putRecord(rec)
		m.logf("corrupt: entry above the scan position")
	case 6:
		if confirmed == 0 {
			return
		}
		rec.Deferred = append(rec.Deferred, btcDeferredEntry{Hash: common.Hash{0xee, 2}, Number: 1 + uint64(m.rng.Int63n(int64(confirmed)))})
		m.putRecord(rec)
		m.logf("corrupt: entry at or below lastBTCConfirmedL2Block")
	case 7:
		if len(rec.Deferred) == 0 {
			return
		}
		// Remove every entry of the lowest referencing block, so that the record implies a higher
		// lastBTCConfirmedL2Block than the one stored.
		lowest := uint64(math.MaxUint64)
		for _, e := range rec.Deferred {
			lowest = min(lowest, e.Number)
		}
		rec.Deferred = slices.DeleteFunc(rec.Deferred, func(e btcDeferredEntry) bool { return e.Number == lowest })
		m.putRecord(rec)
		m.logf("corrupt: lowest deferred entries removed")
	case 8:
		over := btcBackfillScanRecord{Version: btcBackfillScanStateVersion, Scanned: confirmed + 1}
		for i := 0; i <= maxDeferredBtcHashes; i++ {
			over.Deferred = append(over.Deferred, btcDeferredEntry{Hash: common.Hash{0xee, 3, byte(i >> 8), byte(i)}, Number: confirmed + 1})
		}
		m.putRecord(over)
		m.logf("corrupt: more entries than the cap")
	case 9:
		rawdb.WriteBTCBackfillScanState(m.db, nil)
		m.logf("corrupt: scan state removed")
	case 10:
		rawdb.WriteLastBTCConfirmedL2Block(m.db, 0)
		rawdb.WriteBTCBackfillScanState(m.db, nil)
		m.logf("corrupt: both keys reset")
	case 11:
		if confirmed == 0 {
			return
		}
		lower := uint64(m.rng.Int63n(int64(confirmed)))
		rawdb.WriteLastBTCConfirmedL2Block(m.db, lower)
		m.logf("corrupt: lastBTCConfirmedL2Block lowered %d -> %d", confirmed, lower)
	case 12:
		s := m.snaps[m.rng.Intn(len(m.snaps))]
		rawdb.WriteLastBTCConfirmedL2Block(m.db, s.confirmed)
		rawdb.WriteBTCBackfillScanState(m.db, s.blob)
		m.confValidTo = s.validTo
		m.logf("corrupt: both keys rolled back to a snapshot (confirmed %d, scanned %d)", s.confirmed, s.scanned)
	case 13:
		s := m.snaps[m.rng.Intn(len(m.snaps))]
		rawdb.WriteBTCBackfillScanState(m.db, s.blob)
		m.logf("corrupt: only the scan state rolled back (scanned %d)", s.scanned)
	case 14:
		s := m.snaps[m.rng.Intn(len(m.snaps))]
		rawdb.WriteLastBTCConfirmedL2Block(m.db, s.confirmed)
		if s.confirmed == confirmed {
			m.confValidTo = max(m.confValidTo, s.validTo) // the same number: right if either copy of it is
		} else {
			m.confValidTo = s.validTo
		}
		m.logf("corrupt: only lastBTCConfirmedL2Block rolled back (%d)", s.confirmed)
	}
}

// arrive makes k of the missing BTC blocks available.
func (m *bfModel) arrive(k int) {
	for ; k > 0 && len(m.missing) > 0; k-- {
		i := m.rng.Intn(len(m.missing))
		m.avail[m.missing[i]] = true
		m.missing[i] = m.missing[len(m.missing)-1]
		m.missing = m.missing[:len(m.missing)-1]
	}
}

// arriveDeferred makes every deferred BTC block available with probability p each.
func (m *bfModel) arriveDeferred(p float64) {
	st, _ := m.readStored()
	ids := make([]int, 0, len(st.deferred))
	for h := range st.deferred {
		if id := bfID(h); id > 0 && id < len(m.avail) {
			ids = append(ids, id)
		}
	}
	slices.Sort(ids) // map order must not reach the random source: a seed has to replay exactly
	for _, id := range ids {
		if m.rng.Float64() < p {
			m.avail[id] = true
		}
	}
	m.missing = slices.DeleteFunc(m.missing, func(id int) bool { return m.avail[id] })
}

// op performs one random operation.
func (m *bfModel) op(round int) {
	if round < m.prof.quiet {
		switch r := m.rng.Intn(100); {
		case r < 40:
			m.grow(1 + m.rng.Intn(5))
		case r < 55:
			m.b.lastRetry = time.Time{}
		case r < 62:
			m.newBackfiller()
			m.cov.restarts++
			m.logf("restart")
		case r < 66:
			m.db.fail = true
			m.logf("next write fails")
		case r < 80:
			if c := m.head(); m.finKnown && m.fin < c {
				m.fin += 1 + uint64(m.rng.Int63n(int64(min(c-m.fin, 20))))
				m.syncFinalized()
			}
		}
		return
	}
	if !m.enabled && m.rng.Intn(2) == 0 {
		m.enabled = true // keep disabled stretches short
		m.logf("enabled = true")
	}
	switch r := m.rng.Intn(1000); {
	case r < 200: // the head grows
		k, from := 1+m.rng.Intn(m.prof.growth), m.head()
		m.grow(k)
		m.logf("head grows from %d to %d (%d wanted)", from, m.head(), k)
	case r < 380: // the finalized block advances, or becomes known again
		c := m.head()
		switch {
		case !m.finKnown:
			m.fin, m.finKnown = uint64(m.rng.Int63n(int64(c)+1)), true
		case m.fin < c:
			m.fin += 1 + uint64(m.rng.Int63n(int64(c-m.fin)))
		default:
			return
		}
		m.syncFinalized()
		m.logf("finalized -> %d (head %d)", m.fin, m.head())
	case r < 500: // BTC blocks arrive
		switch q := m.rng.Intn(10); {
		case q < 5:
			m.arrive(1 + m.rng.Intn(6))
		case q < 8:
			m.arriveDeferred(0.3)
		case q < 9:
			m.arriveDeferred(1)
		default:
			m.arrive(len(m.missing))
		}
	case r < 540: // the scanner is disabled or enabled
		m.enabled = !m.enabled
		m.logf("enabled = %v", m.enabled)
	case r < 600: // the retry interval elapses
		m.b.lastRetry = time.Time{}
	case r < 650: // restart
		m.newBackfiller()
		m.cov.restarts++
		m.logf("restart")
	case r < 690: // the next state write fails
		m.db.fail = true
		m.logf("next write fails")
	case r < 740: // an L2 block's references cannot be read
		st, _ := m.readStored()
		n := min(st.scanned, m.limitNow()) + 1 + uint64(m.rng.Intn(30))
		if n <= m.head() {
			m.chain.errs[n] = fmt.Errorf("model: refs of L2 block %d unreadable", n)
			m.logf("refs of block %d unreadable", n)
		}
	case r < 800: // ... and can be read again
		clear(m.chain.errs)
	case r < 860: // the finalized block moves back, or is forgotten
		if !m.finKnown {
			return
		}
		switch q := m.rng.Intn(10); {
		case q < 1:
			m.finKnown = false
		case q < 3:
			m.fin = uint64(m.rng.Int63n(int64(m.fin) + 1))
		default:
			m.fin -= min(m.fin, uint64(m.rng.Intn(40)))
		}
		m.syncFinalized()
		m.dropStashAbove(m.floor())
		m.logf("finalized back to %d (known %v, head %d)", m.fin, m.finKnown, m.head())
	case r < 920: // the head is rewound; what was above it and not finalized is gone and will be replaced
		head := m.head()
		var to uint64
		var repair bool
		switch q := m.rng.Intn(10); {
		case q < 5: // to above the finalized block
			to = head - min(head-min(head, m.floor()), uint64(m.rng.Intn(60)))
			repair = m.rng.Intn(4) == 0
		case q < 9: // a little below the finalized block (what the head repair after an unclean shutdown leaves)
			f := min(head, m.floor())
			to = f - min(f, uint64(m.rng.Intn(40)))
			repair = true
		default:
			to = uint64(m.rng.Int63n(int64(head) + 1))
			repair = m.rng.Intn(2) == 0
		}
		m.rewindHead(to, repair)
		m.logf("head rewound %d -> %d (finalized %d, known %v, canonical markers above the new head left in place %v)", head, to, m.fin, m.finKnown, repair)
	case r < 1000: // the stored state is damaged or rolled back
		m.corrupt()
	}
}

func (m *bfModel) limitNow() uint64 { return min(m.floor(), m.head()) }

// bfSpan formats the block numbers a round read: all of them if they are few, else the ends and the count.
func bfSpan(reads []uint64) string {
	if len(reads) <= 12 {
		return fmt.Sprint(reads)
	}
	return fmt.Sprintf("[%d %d %d ... %d] (%d blocks)", reads[0], reads[1], reads[2], reads[len(reads)-1], len(reads))
}

// fail formats a violation with the tail of the operation trace.
func (m *bfModel) fail(format string, args ...any) error {
	tail := m.trace
	if len(tail) > 25 {
		tail = tail[len(tail)-25:]
	}
	return fmt.Errorf("%s\n  last operations:\n    %s", fmt.Sprintf(format, args...), strings.Join(tail, "\n    "))
}

// expected says what an enabled round with a finalized block must do with the stored state st, from the
// model's own knowledge of its blocks (not from what the fake chain answers, whose markers above the head may
// be stale). A state without a scanned-block hash is never waited on and never restarted. One with a hash
// must be waited on exactly while its scan position is above the head, and makes the round restart from
// genesis exactly if the scan position is at or below the head and the block there is another one.
func (m *bfModel) expected(st *btcBackfillState) (waiting, rescan bool) {
	if st.scannedHash == (common.Hash{}) {
		return false, false
	}
	if st.scanned > m.head() {
		return true, false
	}
	return false, m.blocks[st.scanned].canon != st.scannedHash
}

// round runs one backfill round and checks it.
func (m *bfModel) round() error {
	limit := m.limitNow()
	pre, preStale := m.readStored()
	waiting, rescan := m.expected(pre)
	if m.inj != nil && m.inj.beforeRound != nil {
		m.inj.beforeRound(m)
		if m.inj.rejudge {
			pre, preStale = m.readStored()
			waiting, rescan = m.expected(pre)
		}
	}
	// A stale marker: the scan position is above the head, the canonical marker there still names the block
	// the state was scanned up to, and that block is gone for good. Nothing the chain answers shows it.
	staleMarker := false
	if waiting {
		_, kept := m.stash[pre.scanned]
		staleMarker = !kept && m.chain.canonicalHash(pre.scanned) == pre.scannedHash
	}
	preConfirmed, preBlob := m.raw()
	m.limit, m.waiting, m.reads, m.requested, m.violation = limit, waiting, m.reads[:0], m.requested[:0], nil
	failing := m.db.fail

	err := m.b.tick()
	m.db.fail = false
	m.cov.rounds++
	m.logf("round: enabled=%v finalized=%d(known %v) head=%d failing=%v from scanned=%d (hash known %v, must wait for the head %v, block replaced %v) -> err=%v reads=%s requested=%d",
		m.enabled, m.fin, m.finKnown, m.head(), failing, pre.scanned, pre.scannedHash != (common.Hash{}), waiting, rescan, err, bfSpan(m.reads), len(m.requested))

	if m.violation != nil {
		return m.fail("%v", m.violation)
	}
	postConfirmed, postBlob := m.raw()
	unchanged := postConfirmed == preConfirmed && bytes.Equal(preBlob, postBlob)
	if !m.enabled || !m.finKnown {
		m.cov.idleRounds++
		if err != nil || len(m.reads) != 0 || len(m.requested) != 0 || !unchanged {
			return m.fail("a round that must do nothing (enabled %v, finalized known %v) did something: err=%v reads=%d requested=%d state unchanged=%v",
				m.enabled, m.finKnown, err, len(m.reads), len(m.requested), unchanged)
		}
		return nil
	}
	if waiting {
		// The head is below the block the scan had reached. Whether the stored state still describes the
		// chain shows only when the head is back there, so the round must leave everything as it is: no
		// clamp, no prune, no scan, no write (so a failing write goes unnoticed), no request.
		m.cov.waits++
		if m.waited == nil || m.waited.scanned != pre.scanned || m.waited.scannedHash != pre.scannedHash {
			m.waited, m.waitedStale = pre, false
		}
		if staleMarker {
			m.cov.staleMarkerWaits++
			m.waitedStale = true
		}
		if err != nil || len(m.reads) != 0 || len(m.requested) != 0 || !unchanged {
			return m.fail("the head %d is below the scan position %d of a state with a scanned-block hash, so the round must wait and do nothing, but: err=%v reads=%s requested=%d state unchanged=%v (stale marker at the scan position matches the stored hash: %v)",
				m.head(), pre.scanned, err, bfSpan(m.reads), len(m.requested), unchanged, staleMarker)
		}
		return nil
	}
	if failing {
		if !unchanged {
			return m.fail("the stored state changed although the write failed")
		}
		// A round with nothing to write does not notice that the write would fail.
		if err != nil && strings.Contains(err.Error(), "write backfill state") {
			m.cov.writeFailures++
			if len(m.requested) != 0 {
				return m.fail("%d hashes requested in a round whose write failed", len(m.requested))
			}
		}
		return nil
	}

	// The round wrote whatever it had to write.
	m.cov.goodRounds++
	if preStale {
		m.cov.fallbacks++
	}
	if m.head() < m.fin {
		m.cov.headBelowFinalRounds++
	}
	if m.waited != nil {
		// The first running round after a wait. If it starts from the state that was waited on, the head is
		// back at its scan position, and the block there decides.
		if m.waited.scanned == pre.scanned && m.waited.scannedHash == pre.scannedHash {
			if rescan {
				m.cov.waitRescans++
				if m.waitedStale {
					m.cov.staleMarkerRescans++
				}
			} else {
				m.cov.waitResumes++
			}
		}
		m.waited = nil
	}
	if rescan {
		// Everything the stored state says is about blocks that are gone: the round starts from nothing.
		m.cov.rescans++
		pre = &btcBackfillState{deferred: make(map[common.Hash]uint64)}
	} else if pre.scannedHash == (common.Hash{}) {
		m.cov.hashless++
	}
	start := pre.scanned
	if start > limit {
		// A state with a scanned-block hash is at or below the head here, so this is a clamp to a lower
		// finalized block; only a state without one can be clamped to the head.
		start = limit
		m.cov.clamps++
		if limit < m.floor() {
			m.cov.headClamps++
		}
		for _, n := range pre.deferred {
			if n > limit {
				m.cov.clampDrops++
				break
			}
		}
	}
	// Before it scans, a round that re-requests deferred hashes reads the L2 blocks they were deferred from
	// again, to put the request in reference order. Those blocks are at or below the position the round
	// starts from; each is read at most once and must be one that something is deferred from.
	origins := make(map[uint64]bool, len(pre.deferred))
	for _, n := range pre.deferred {
		origins[n] = true
	}
	ordering := 0
	for ordering < len(m.reads) && m.reads[ordering] <= start {
		n := m.reads[ordering]
		if !origins[n] {
			return m.fail("round starting at %d read L2 block %d again, which nothing is deferred from (or twice)", start, n)
		}
		delete(origins, n)
		ordering++
	}
	if ordering > 0 {
		m.cov.orderingReads++
		m.reads = m.reads[ordering:]
	}
	for i, n := range m.reads {
		if n == start+1+uint64(i) {
			continue
		}
		switch {
		case rescan:
			return m.fail("the block at the stored scan position was replaced since it was scanned, so the round must restart from genesis, but it read blocks %s", bfSpan(m.reads))
		case i == 0 && n == 1:
			return m.fail("round restarted from genesis (read blocks %s) although the block at the scan position %d is the one that was scanned, or the state has no hash to tell (scanned-block hash stored: %v); it must start at %d",
				bfSpan(m.reads), pre.scanned, pre.scannedHash != (common.Hash{}), start)
		default:
			return m.fail("round starting at %d read blocks %s: not the blocks just above it, in order", start, bfSpan(m.reads))
		}
	}
	st, stale := m.readStored()
	var readErr error
	for i, n := range m.reads {
		if e := m.chain.errs[n]; e != nil {
			readErr = e
			if st.scanned >= n {
				return m.fail("the scan passed L2 block %d (now at %d) although its refs could not be read", n, st.scanned)
			}
			if i != len(m.reads)-1 {
				return m.fail("the scan read on after L2 block %d, whose refs could not be read: %s", n, bfSpan(m.reads))
			}
		}
	}
	if readErr != nil {
		m.cov.readErrorStops++
		if !errors.Is(err, readErr) {
			return m.fail("round hit an unreadable block but returned %v", err)
		}
	} else if err != nil {
		return m.fail("round failed: %v", err)
	}
	if !stale {
		if lo, hi := start+uint64(max(len(m.reads), 1)-1), start+uint64(len(m.reads)); st.scanned < lo || st.scanned > hi {
			return m.fail("round started at %d and read %d blocks but the scan position is %d", start, len(m.reads), st.scanned)
		}
		fresh := 0
		for _, h := range m.requested {
			n, ok := st.deferred[h]
			if !ok {
				return m.fail("requested %x, which is not in the deferred set", h)
			}
			if _, was := pre.deferred[h]; !was || n > start {
				fresh++
			}
		}
		if len(m.requested) > 2*btcMaxRequestHashesPerRound {
			return m.fail("round requested %d hashes, more than two request budgets", len(m.requested))
		}
		m.cov.maxDeferred = max(m.cov.maxDeferred, len(st.deferred))
		if st.scanned < limit && readErr == nil && len(m.reads) < btcBackfillBlocksPerTick {
			if len(st.deferred) > maxDeferredBtcHashes-fuzzBackfillMaxRefs {
				m.cov.atCap++
			} else if fresh > btcMaxRequestHashesPerRound-fuzzBackfillMaxRefs {
				m.cov.budgetStops++
			} else {
				return m.fail("round stopped at %d below the limit %d for no reason (deferred %d, newly requested %d)",
					st.scanned, limit, len(st.deferred), fresh)
			}
		}
		if retried := len(m.requested) - fresh; retried > 0 {
			if len(st.deferred) > btcMaxRequestHashesPerRound {
				m.cov.retryWindows++
			} else {
				m.cov.retries++
			}
		}
	}

	if m.inj != nil && m.inj.afterRound != nil {
		m.inj.afterRound(m, pre, preConfirmed, limit)
		st, stale = m.readStored()
	}
	if err := m.checkStored(limit, st, stale); err != nil {
		return err
	}
	// I2 holds on the chain as it is now, so the stored lastBTCConfirmedL2Block is right as a number again.
	// (Only a running round establishes that: idle and waiting rounds returned above.)
	m.confValidTo, m.planted = math.MaxUint64, false
	if m.rng.Intn(8) == 0 {
		c, blob := m.raw()
		snap := bfSnapshot{confirmed: c, blob: blob, scanned: st.scanned, validTo: math.MaxUint64}
		if len(m.snaps) < 4 {
			m.snaps = append(m.snaps, snap)
		} else {
			m.snaps[m.rng.Intn(len(m.snaps))] = snap
		}
	}
	return nil
}

// checkStored checks I1, I2, I3, I5 and I6 on the state in the database after a running round; st and stale
// are what readState makes of it. It is not called after an idle or a waiting round: the state those leave
// untouched may describe blocks above the head, which the model no longer has.
func (m *bfModel) checkStored(limit uint64, st *btcBackfillState, stale bool) error {
	confirmed, blob := m.raw()
	if stale {
		// Say why, where the record itself shows it.
		var rec btcBackfillScanRecord
		if err := rlp.DecodeBytes(blob, &rec); err != nil {
			return m.fail("I3: the stored scan state does not decode: %v", err)
		}
		if len(rec.Deferred) > maxDeferredBtcHashes {
			return m.fail("I3: %d deferred entries stored, cap %d", len(rec.Deferred), maxDeferredBtcHashes)
		}
		for _, e := range rec.Deferred {
			if e.Hash == (common.Hash{}) {
				return m.fail("I3: the zero hash is in the stored deferred set (L2 block %d)", e.Number)
			}
		}
		return m.fail("I3: the stored scan state is inconsistent with the stored lastBTCConfirmedL2Block %d", confirmed)
	}
	// readState accepted the record, so st is the record: no zero hash and at most the cap, by its checks.
	// Assert both anyway, on what will be used.
	if _, zero := st.deferred[common.Hash{}]; zero || len(st.deferred) > maxDeferredBtcHashes {
		return m.fail("I3: deferred set has %d entries (cap %d), zero hash present: %v", len(st.deferred), maxDeferredBtcHashes, zero)
	}
	if st.confirmed() != confirmed {
		return m.fail("I3: stored lastBTCConfirmedL2Block %d, the scan state implies %d", confirmed, st.confirmed())
	}
	if confirmed > st.scanned || st.scanned > limit {
		return m.fail("I2: lastBTCConfirmedL2Block %d <= scanned %d <= min(finalized, head) %d does not hold after a round that ran the scan", confirmed, st.scanned, limit)
	}
	if st.scannedHash != (common.Hash{}) && st.scannedHash != m.blocks[st.scanned].canon {
		return m.fail("I6: the stored scanned-block hash %x is not the hash of the canonical L2 block %d", st.scannedHash, st.scanned)
	}
	for n := uint64(1); n <= st.scanned; n++ {
		for _, id := range m.blocks[n].ids {
			if id == 0 || m.avail[id] {
				continue
			}
			if n <= confirmed {
				return m.fail("I2: L2 block %d <= lastBTCConfirmedL2Block %d references BTC block %d, which is not available", n, confirmed, id)
			}
			origin, ok := st.deferred[bfHash(id)]
			if !ok {
				return m.fail("I1: L2 block %d <= scanned %d references BTC block %d, which is neither available nor deferred", n, st.scanned, id)
			}
			if origin > n {
				return m.fail("I5: BTC block %d is deferred from L2 block %d but L2 block %d references it too", id, origin, n)
			}
		}
	}
	for h, n := range st.deferred {
		id := bfID(h)
		if n == 0 || n > st.scanned || id <= 0 || !slices.Contains(m.blocks[n].ids, id) {
			return m.fail("I5: deferred entry %x -> L2 block %d (scanned %d): that block does not reference it", h, n, st.scanned)
		}
		if m.avail[id] {
			return m.fail("I3: BTC block %d (from L2 block %d) is available and still deferred after a round that ran", id, n)
		}
	}
	return nil
}

// settle checks I4. If the stored scan position is above the head, the head first grows back to it, as it
// does on a node that syncs after a head repair: blocks that are still finalized return as they were, the
// others are new (a scanner that waits for the head must not be asked to finish without it; a state without a
// scanned-block hash does not wait, and R2 may stop its head short, which the clamp to the head handles). Then
// the chain stops changing, everything referenced becomes available, and a bounded number of rounds must
// bring lastBTCConfirmedL2Block to min(finalized, head).
func (m *bfModel) settle() error {
	clear(m.chain.errs)
	m.enabled = true
	m.db.fail = false
	if st, _ := m.readStored(); st.scanned > m.head() {
		from := m.head()
		m.grow(int(st.scanned - from))
		m.logf("settle: head grows back from %d to %d (stored scan position %d)", from, m.head(), st.scanned)
	}
	if !m.finKnown {
		m.fin, m.finKnown = m.head(), true
		m.syncFinalized()
	}
	for n := uint64(1); n <= m.head(); n++ {
		for _, id := range m.blocks[n].ids {
			m.avail[id] = id != 0
		}
	}
	m.missing = slices.DeleteFunc(m.missing, func(id int) bool { return m.avail[id] })
	limit := m.limitNow()
	m.logf("settle: finalized %d head %d", m.fin, m.head())
	for i := uint64(0); i < limit/btcBackfillBlocksPerTick+3; i++ {
		if err := m.round(); err != nil {
			return err
		}
	}
	st, _ := m.readStored()
	if waiting, _ := m.expected(st); waiting {
		return m.fail("I4: the model left the head %d below the scan position %d", m.head(), st.scanned)
	}
	if confirmed, _ := m.raw(); confirmed != limit {
		return m.fail("I4: lastBTCConfirmedL2Block %d did not reach min(finalized, head) %d (scanned %d, deferred %d)",
			confirmed, limit, st.scanned, len(st.deferred))
	}
	return nil
}

// runBackfillFuzz runs one seed and returns the first violation, or nil.
func runBackfillFuzz(seed int64, rounds int, inj *bfInjection) (*bfModel, error) {
	m := newBfModel(seed, inj)
	for r := 0; r < rounds; r++ {
		for i, k := 0, 1+m.rng.Intn(3); i < k; i++ {
			m.op(r)
		}
		if err := m.round(); err != nil {
			return m, fmt.Errorf("seed %d, round %d (%s profile): %w", seed, r, m.prof.name, err)
		}
	}
	if err := m.settle(); err != nil {
		return m, fmt.Errorf("seed %d, settling (%s profile): %w", seed, m.prof.name, err)
	}
	return m, nil
}

// TestFuzzBtcBackfill runs the property test over the default seeds, and checks that the run was not
// vacuous: every situation the scanner has a code path for must have occurred.
func TestFuzzBtcBackfill(t *testing.T) {
	var total bfCoverage
	for seed := int64(1); seed <= fuzzBackfillSeeds; seed++ {
		m, err := runBackfillFuzz(seed, fuzzBackfillRounds, nil)
		if err != nil {
			t.Fatal(err)
		}
		total.add(m.cov)
	}
	t.Logf("coverage over %d seeds: %+v", fuzzBackfillSeeds, total)
	for name, count := range map[string]int{
		"rounds that wrote state":                      total.goodRounds,
		"disabled or unfinalized rounds":               total.idleRounds,
		"clamps":                                       total.clamps,
		"clamps dropping deferred entries":             total.clampDrops,
		"fallbacks from a rejected stored state":       total.fallbacks,
		"failed writes":                                total.writeFailures,
		"stops at an unreadable block":                 total.readErrorStops,
		"re-reads origin blocks to order a re-request": total.orderingReads,
		"stops on the request budget":                  total.budgetStops,
		"rounds held at the deferred cap":              total.atCap,
		"rotating re-request windows":                  total.retryWindows,
		"re-requests of a small deferred set":          total.retries,
		"process restarts":                             total.restarts,
		"replacements of blocks":                       total.replaced,
		"restarts from genesis (scanned block gone)":   total.rescans,
		"rounds without a scanned-block hash":          total.hashless,
		"clamps to the head of a state without hash":   total.headClamps,
		"rounds waiting for the head":                  total.waits,
		"waits ended by the scanned block returning":   total.waitResumes,
		"waits ended by a restart from genesis":        total.waitRescans,
		"waits with a matching stale marker":           total.staleMarkerWaits,
		"... ended by a restart from genesis":          total.staleMarkerRescans,
		"rounds with the head below finalized":         total.headBelowFinalRounds,
		"deferred set reaching maxDeferredBtcHashes":   total.maxDeferred / maxDeferredBtcHashes,
	} {
		if count == 0 {
			t.Errorf("the default seeds never exercised: %s", name)
		}
	}
}

// bfInjections are the regressions TestFuzzBtcBackfillCatchesRegressions emulates. None changes production
// code: each wraps what the backfiller is given, or rewrites the stored state before a round (to what an
// implementation with that bug would have read) or after it (to what it would have written).
func bfInjections() []*bfInjection {
	return []*bfInjection{
		{
			// WriteState loses the deferred set: the scan position is stored with nothing deferred.
			name: "deferred entries lost on write",
			afterRound: func(m *bfModel, _ *btcBackfillState, _, _ uint64) {
				st, _ := m.readStored()
				if len(st.deferred) > 0 {
					clear(st.deferred)
					m.putState(st)
				}
			},
		},
		{
			// The clamp keeps the deferred entries learned above the clamp point. Exactly what such an
			// implementation stores: the kept entries stay in the record until they arrive.
			name: "clamp keeps deferred entries learned above it",
			afterRound: func(m *bfModel, pre *btcBackfillState, _, limit uint64) {
				bfKeepClamped(m, pre, limit, false)
			},
		},
		{
			// The same bug in an implementation whose readState would not notice an entry above the
			// scan position: the kept entry only shows once the scan has passed its block again. It is wrong
			// only if the rescan found different references there, which is what the model's replaced blocks
			// provide.
			name: "clamp keeps deferred entries learned above it (visible once rescanned)",
			afterRound: func(m *bfModel, pre *btcBackfillState, _, limit uint64) {
				bfKeepClamped(m, pre, limit, true)
			},
		},
		{
			// The scanned-block hash is ignored: every round finds the stored hash equal to whatever is
			// canonical at the scan position now, so replaced blocks below it are never noticed. Emulated by
			// storing that hash before the round.
			name: "scanned-block hash ignored",
			beforeRound: func(m *bfModel) {
				st, stale := m.readStored()
				if stale || st.scannedHash == (common.Hash{}) {
					return
				}
				rec := m.currentRecord()
				rec.ScannedHash = m.chain.canonicalHash(rec.Scanned)
				m.putRecord(rec)
			},
		},
		{
			// The round does not wait while the head is below the scan position: it compares the stored
			// hash with whatever canonical marker is at the scan position, and on a match clamps to the head.
			// Caught at once, by the round doing anything at all when it has to wait.
			name:        "does not wait for the head",
			beforeRound: bfDoNotWait,
		},
		{
			// The same bug, with the model not insisting on a waiting round: it accepts the clamp
			// to the head as the state the round starts from. What is left to catch it is what it does to the
			// stored state when the marker it trusted was stale: blocks that grew back different below the old
			// scan position count as scanned without having been read (I1, I2).
			name:        "does not wait for the head (judged by the stored state only)",
			beforeRound: bfDoNotWait,
			rejudge:     true,
		},
		{
			// The scan passes a block whose references could not be read, as if it referenced nothing.
			name: "scan passes an unreadable block",
			chain: func(_ *bfModel, inner btcBackfillChain) btcBackfillChain {
				return bfChainWrapper{btcBackfillChain: inner, refs: func(_ uint64, hashes []common.Hash, err error) ([]common.Hash, error) {
					return hashes, nil
				}}
			},
		},
		{
			// The two keys are not written together: lastBTCConfirmedL2Block keeps its previous value.
			name: "lastBTCConfirmedL2Block not written with the scan state",
			afterRound: func(m *bfModel, _ *btcBackfillState, preConfirmed, _ uint64) {
				rawdb.WriteLastBTCConfirmedL2Block(m.db, preConfirmed)
			},
		},
		{
			// The scan runs past the finalized block.
			name: "scan passes the finalized block",
			chain: func(_ *bfModel, inner btcBackfillChain) btcBackfillChain {
				return bfChainWrapper{btcBackfillChain: inner, fin: func(n uint64, ok bool) (uint64, bool) { return n + 3, ok }}
			},
		},
		{
			// The head is taken to be higher than any block: a state without a scanned-block hash is not
			// clamped to it, one with a hash never waits for it, and the scan runs past it.
			name: "scan position not clamped to the head",
			chain: func(_ *bfModel, inner btcBackfillChain) btcBackfillChain {
				return bfChainWrapper{btcBackfillChain: inner, head: func(uint64) uint64 { return math.MaxUint64 }}
			},
		},
		{
			// A missing BTC block is taken for available.
			name: "missing BTC block reported available",
			available: func(_ *bfModel, inner func(common.Hash) bool) func(common.Hash) bool {
				return func(h common.Hash) bool { return inner(h) || bfID(h)%5 == 0 }
			},
		},
		{
			// The zero hash is tracked as a missing BTC block.
			name: "zero hash tracked",
			afterRound: func(m *bfModel, _ *btcBackfillState, _, _ uint64) {
				rec := m.currentRecord()
				for n := rec.Scanned; n >= 1; n-- {
					if slices.Contains(m.blocks[n].ids, 0) {
						rec.Deferred = append(rec.Deferred, btcDeferredEntry{Number: n})
						m.putRecord(rec)
						return
					}
				}
			},
		},
		{
			// Arrived BTC blocks are never dropped from the deferred set.
			name: "arrived deferred entries never dropped",
			afterRound: func(m *bfModel, pre *btcBackfillState, _, limit uint64) {
				st, _ := m.readStored()
				changed := false
				for h, n := range pre.deferred {
					if _, ok := st.deferred[h]; !ok && n <= st.scanned && n <= limit {
						st.deferred[h] = n
						changed = true
					}
				}
				if changed {
					m.putState(st)
				}
			},
		},
	}
}

// bfDoNotWait emulates a scanner that does not wait while the head is below its scan position, by doing to
// the stored state, before a round that would wait, what such a scanner does first: it trusts the canonical
// marker at the scan position. If the marker is not the stored hash it starts over from genesis; if it is —
// which a stale marker above a repaired head is, whatever has grown back underneath — it clamps the scan
// position to min(finalized, head), drops what was deferred from above that and records the hash of the block
// there. The production round then carries on from that state (prune, scan, write) as such a scanner would.
func bfDoNotWait(m *bfModel) {
	st, stale := m.readStored()
	head := m.chain.headNumber()
	if !m.enabled || !m.finKnown || stale || st.scannedHash == (common.Hash{}) || st.scanned <= head {
		return
	}
	if m.chain.canonicalHash(st.scanned) != st.scannedHash {
		st = &btcBackfillState{scannedHash: m.chain.canonicalHash(0), deferred: make(map[common.Hash]uint64)}
	} else {
		limit := min(m.fin, head)
		st.scanned, st.scannedHash = limit, m.chain.canonicalHash(limit)
		for h, n := range st.deferred {
			if n > limit {
				delete(st.deferred, h)
			}
		}
	}
	m.putState(st)
}

// bfKeepClamped rewrites the stored state to what an implementation whose clamp does not drop the deferred
// entries above the clamp point would have stored. With late set, a kept entry is only written once the scan
// position has reached its block again.
func bfKeepClamped(m *bfModel, pre *btcBackfillState, limit uint64, late bool) {
	if pre.scanned > limit {
		for h, n := range pre.deferred {
			if n > limit {
				m.staleKept[h] = n
			}
		}
	}
	if len(m.staleKept) == 0 {
		return
	}
	st, _ := m.readStored()
	changed := false
	for h, n := range m.staleKept {
		if m.isAvailable(h) {
			delete(m.staleKept, h) // such an implementation still drops what arrived
			continue
		}
		if late && n > st.scanned {
			continue
		}
		if st.deferred[h] != n {
			st.deferred[h] = n
			changed = true
		}
	}
	if changed {
		m.putState(st)
	}
}

// TestFuzzBtcBackfillCatchesRegressions proves the property test is not vacuous: each emulated regression
// must make the check fail on at least one of the default seeds.
func TestFuzzBtcBackfillCatchesRegressions(t *testing.T) {
	for _, inj := range bfInjections() {
		t.Run(inj.name, func(t *testing.T) {
			for seed := int64(1); seed <= fuzzBackfillSeeds; seed++ {
				if _, err := runBackfillFuzz(seed, fuzzBackfillRounds, inj); err != nil {
					msg := err.Error()
					if i := strings.Index(msg, "\n"); i >= 0 {
						msg = msg[:i]
					}
					t.Logf("caught: %s", msg)
					return
				}
			}
			t.Fatalf("regression %q was not caught by any of the %d default seeds", inj.name, fuzzBackfillSeeds)
		})
	}
}

// TestBtcBackfillReplacedBlocksUnseenByAnyRound guards the scan state's scanned-block hash. Blocks the
// scanner had scanned are replaced, and the finalized block advances beyond them again, without a round that
// does anything running in between. That is not exotic: a round does nothing while the scanner is disabled
// (no peers, no TBC full node) or while no finalized block is known, which is what SetHead to below the
// finalized block leaves behind. The stored scan position (200) is then still above the replaced blocks and
// at or below min(finalized, head), so no clamp touches it; block numbers alone would leave the new blocks
// 121..200 unscanned for good. The record's hash of block 200 no longer matches the canonical block 200, so
// the next round restarts from genesis: the replaced blocks are scanned, and the missing BTC block one of
// them references is tracked.
func TestBtcBackfillReplacedBlocksUnseenByAnyRound(t *testing.T) {
	h := newBackfillHarness(300, 200)
	h.fill()
	h.tick(t)
	h.expect(t, 200)

	// The chain is rewound to block 120 and the finalized block with it. Rounds keep running, but the
	// scanner is disabled, so they do nothing.
	h.chain.head = 120
	h.setFinalized(120)
	h.enabled = false
	h.tick(t)

	// The chain grows back with different blocks 121..300: block 150 now references a BTC block that is
	// missing. The new chain is finalized up to block 250, and the scanner is enabled again.
	missing := btcHash(150_000)
	h.chain.head = 300
	for n := uint64(121); n <= 300; n++ {
		h.chain.hashes[n] = common.Hash{0xf0, byte(n >> 8), byte(n)}
	}
	h.chain.refs[150] = []common.Hash{missing}
	h.setFinalized(250)
	h.enabled = true
	h.tick(t)

	h.b.dbMu.Lock()
	st, stale := h.b.readState()
	h.b.dbMu.Unlock()
	confirmed, _ := h.stored()
	if stale || st.scanned != 250 || st.scannedHash != h.chain.hashes[250] {
		t.Errorf("scan state after the round: scanned %d, hash %x, rejected %v; want block 250 with its new hash", st.scanned, st.scannedHash, stale)
	}
	if n, tracked := st.deferred[missing]; !tracked || n != 150 || len(st.deferred) != 1 {
		t.Errorf("I1: deferred set is %v, want exactly the missing BTC block referenced by the new L2 block 150", st.deferred)
	}
	if !slices.Equal(h.requested, []common.Hash{missing}) {
		t.Errorf("requested %x, want the missing BTC block once", h.requested)
	}
	if confirmed != 149 {
		t.Errorf("I2: lastBTCConfirmedL2Block = %d, want 149: L2 block 150 references a missing BTC block", confirmed)
	}
	// The restart is from genesis, not from block 120: nothing records where the chains diverge.
	for n := uint64(1); n <= 300; n++ {
		want := 0
		switch {
		case n <= 200:
			want = 2
		case n <= 250:
			want = 1
		}
		if h.chain.reads[n] != want {
			t.Fatalf("L2 block %d was read %d times in total, want %d (blocks 1..250 scanned again from genesis)", n, h.chain.reads[n], want)
		}
	}

	// The missing block arrives: the scan is complete up to the finalized block.
	h.have[missing] = true
	h.tick(t)
	h.expect(t, 250)
	h.expectScan(t, 250, 0)
}

// TestBtcBackfillStaleMarkerAboveRepairedHead guards the rule that a round does nothing while the head is
// below the scan position, on the minimal sequence that needs it.
//
// After an unclean shutdown the head repair rewinds the head to below the finalized block and leaves the
// canonical markers above the new head in place. A marker above the head says nothing about what the chain
// will be there: here different blocks become canonical above the repaired head before any round runs (the
// scanner is disabled while there are no peers), and the next round runs while the head is still below the
// scan position. The marker at the scan position is the old one and still matches the stored hash. The round
// must not take that for "nothing changed" and clamp to the head — the new blocks between the repaired head
// and the new head would count as scanned without ever having been read, and the clamp would store the hash
// of the new head block, so that nothing would notice later either. It waits instead: it reads nothing,
// requests nothing and writes nothing. Once the head is back at the scan position the block there is a new
// one, the stored hash does not match, and the scan starts over from genesis: the new blocks are read and the
// missing BTC block one of them references is tracked.
//
// TestBtcBackfillChainHeadRepairedThenDifferentBlocks is the same sequence on a real chain.
func TestBtcBackfillStaleMarkerAboveRepairedHead(t *testing.T) {
	h := newBackfillHarness(300, 200)
	h.fill()
	for n := uint64(1); n <= 300; n++ {
		h.chain.hashes[n] = common.Hash{0xa0, byte(n >> 8), byte(n)}
	}
	h.tick(t)
	h.expect(t, 200)
	raw := func() (uint64, []byte) {
		confirmed, _ := h.stored()
		return confirmed, rawdb.ReadBTCBackfillScanState(h.db)
	}
	confirmed, blob := raw()
	reads := maps.Clone(h.chain.reads)

	// Unclean shutdown: the head is repaired to block 120; the finalized block (200) and the canonical
	// markers of blocks 121..300 stay as they are. No round runs.
	h.chain.head = 120
	h.enabled = false
	h.tick(t)

	// Different blocks 121..180 become canonical; block 150 references a BTC block that is missing. The
	// markers of the old blocks 181..300 are still there, the one at the scan position among them.
	missing := btcHash(150_000)
	for n := uint64(121); n <= 180; n++ {
		h.chain.hashes[n] = common.Hash{0xf0, byte(n >> 8), byte(n)}
	}
	h.chain.refs[150] = []common.Hash{missing}
	h.chain.head = 180
	h.enabled = true
	h.b.dbMu.Lock()
	st, _ := h.b.readState()
	h.b.dbMu.Unlock()
	if st.scanned != 200 || st.scannedHash != h.chain.canonicalHash(200) {
		t.Fatalf("scan state before the round: scanned %d, hash %x; this test needs the stale marker at block 200 to match it", st.scanned, st.scannedHash)
	}

	// The head (180) is below the scan position (200): the round waits, however often it runs.
	for range 3 {
		h.tick(t)
		if c, b := raw(); c != confirmed || !bytes.Equal(b, blob) {
			t.Fatalf("a round with the head below the scan position changed the stored state: lastBTCConfirmedL2Block %d -> %d", confirmed, c)
		}
		if !maps.Equal(reads, h.chain.reads) || len(h.requested) != 0 {
			t.Fatalf("a round with the head below the scan position read blocks or requested %d hashes", len(h.requested))
		}
	}

	// The new chain reaches the scan position and passes it: block 200 is not the block that was scanned.
	for n := uint64(181); n <= 300; n++ {
		h.chain.hashes[n] = common.Hash{0xf0, byte(n >> 8), byte(n)}
	}
	h.chain.head = 300
	h.tick(t)

	h.b.dbMu.Lock()
	st, stale := h.b.readState()
	h.b.dbMu.Unlock()
	confirmed, _ = h.stored()
	if stale || st.scanned != 200 || st.scannedHash != h.chain.hashes[200] {
		t.Errorf("scan state after the restart: scanned %d, hash %x, rejected %v; want block 200 with its new hash", st.scanned, st.scannedHash, stale)
	}
	if n, tracked := st.deferred[missing]; !tracked || n != 150 || len(st.deferred) != 1 {
		t.Errorf("I1: deferred set is %v, want exactly the missing BTC block referenced by the new L2 block 150", st.deferred)
	}
	if !slices.Equal(h.requested, []common.Hash{missing}) {
		t.Errorf("requested %x, want the missing BTC block once", h.requested)
	}
	if confirmed != 149 {
		t.Errorf("I2: lastBTCConfirmedL2Block = %d, want 149: L2 block 150 references a missing BTC block", confirmed)
	}
	// The restart is from genesis: nothing records where the chains diverge.
	for n := uint64(1); n <= 300; n++ {
		want := 0
		if n <= 200 {
			want = 2
		}
		if h.chain.reads[n] != want {
			t.Fatalf("L2 block %d was read %d times in total, want %d (blocks 1..200 scanned again from genesis)", n, h.chain.reads[n], want)
		}
	}

	// The missing block arrives: the scan is complete up to the finalized block.
	h.have[missing] = true
	h.tick(t)
	h.expect(t, 200)
	h.expectScan(t, 200, 0)
}

// The tests below run the btcBackfiller against a real core.BlockChain on an in-memory database,
// through the production blockchainBackfillView. The blocks carry real BtcAttributesDeposited transactions:
// a test chain is built without hVM (BlockChain.HvmEnabled() is false, there is no TBC node), so block import
// executes the transaction as a call to an address without code and performs none of the hVM header
// validation, while the view decodes it from the stored body exactly as it does in production.

// btcAttrPlan decides what the BtcAttributesDeposited tx of L2 block n carries, from the block number and a
// salt that tells forks apart. It returns hasTx=false for a block without the tx. The plan covers a zero
// canonical tip, a header carried twice, a tip that is also a carried header, and headers and tips shared
// between neighbouring blocks.
func btcAttrPlan(n uint64, salt byte) (headers []wire.BlockHeader, tip common.Hash, hasTx bool) {
	if n%4 == 0 {
		return nil, common.Hash{}, false
	}
	for j := uint64(0); j < n%3; j++ {
		key := uint32(salt)<<24 | uint32((n+j)/2) // blocks n and n+1 share a header
		headers = append(headers, wire.BlockHeader{Version: 1, Nonce: key, Timestamp: time.Unix(1_600_000_000+int64(key&0xffff), 0)})
	}
	if len(headers) > 0 && n%5 == 0 {
		headers = append(headers, headers[0]) // the same header twice in one tx
	}
	switch {
	case n%6 == 1:
		// zero tip: never a real BTC block
	case n%7 == 3 && len(headers) > 0:
		tip = common.Hash(headers[0].BlockHash()) // the tip is one of the carried headers
	default:
		tip = btcHash(int(salt)<<20 | int(n/3)) // three blocks share a tip
	}
	return headers, tip, true
}

// btcAttrPlanRefs returns the BTC hashes the plan makes block n reference: each carried header's hash in
// order, then the tip (nil for a block without the tx). It is the test's own account of what a block
// references, independent of btcHashesReferencedByBlock.
func btcAttrPlanRefs(n uint64, salt byte) []common.Hash {
	headers, tip, hasTx := btcAttrPlan(n, salt)
	if !hasTx {
		return nil
	}
	var refs []common.Hash
	for _, hdr := range headers {
		refs = append(refs, common.Hash(hdr.BlockHash()))
	}
	return append(refs, tip)
}

// btcAttrPlanTx builds the BtcAttributesDeposited tx for block n, or nil.
func btcAttrPlanTx(t *testing.T, n uint64, salt byte) *types.Transaction {
	headers, tip, hasTx := btcAttrPlan(n, salt)
	if !hasTx {
		return nil
	}
	var data types.BtcAttributesDepositData
	copy(data.CanonicalTip[:], tip[:])
	for _, hdr := range headers {
		var buf bytes.Buffer
		if err := hdr.Serialize(&buf); err != nil {
			t.Fatal(err)
		}
		var raw [types.BitcoinHeaderLengthBytes]byte
		copy(raw[:], buf.Bytes())
		data.Headers = append(data.Headers, raw)
	}
	encoded, err := data.MarshalBinary()
	if err != nil {
		t.Fatal(err)
	}
	to := types.HvmStateAddress
	return types.NewTx(&types.BtcAttributesDepositedTx{To: &to, Gas: 300_000, Data: encoded})
}

// countingBackfillView is the production view with a count of the blocks whose references were read. Every
// read goes to the production code.
type countingBackfillView struct {
	blockchainBackfillView
	reads map[uint64]int
}

func (v countingBackfillView) btcRefs(number uint64) ([]common.Hash, error) {
	v.reads[number]++
	return v.blockchainBackfillView.btcRefs(number)
}

// chainBackfillHarness is a real chain, the production view over it, and a backfiller.
type chainBackfillHarness struct {
	t      *testing.T
	gspec  *core.Genesis
	engine consensus.Engine
	genDB  ethdb.Database // the generator's database: holds the state of every generated block
	db     ethdb.Database
	bc     *core.BlockChain
	view   countingBackfillView
	b      *btcBackfiller

	// want maps the hash of every generated L2 block to the BTC hashes it references.
	want map[common.Hash][]common.Hash
	// allAvailable makes every BTC block available; until then the ones isMissing picks are not.
	allAvailable bool
	requested    []common.Hash
}

// isMissing picks, by the hash itself, about a quarter of the BTC blocks.
func isMissing(h common.Hash) bool { return h != (common.Hash{}) && h[31]%4 == 0 }

func (h *chainBackfillHarness) available(x common.Hash) bool {
	return x != (common.Hash{}) && (h.allAvailable || !isMissing(x))
}

func chainBackfillConfig(archive bool) *core.BlockChainConfig {
	cfg := core.DefaultConfig().WithArchive(archive)
	cfg.SnapshotLimit = 0
	return cfg
}

// newChainBackfillHarness creates an empty archive chain (so SetHead can rewind to any block) and a
// backfiller over it.
func newChainBackfillHarness(t *testing.T) *chainBackfillHarness {
	h := &chainBackfillHarness{
		t:      t,
		gspec:  &core.Genesis{Config: params.TestChainConfig, GasLimit: 30_000_000},
		engine: ethash.NewFaker(),
		db:     rawdb.NewMemoryDatabase(),
		want:   make(map[common.Hash][]common.Hash),
	}
	h.open(chainBackfillConfig(true))
	return h
}

// open (re)opens the chain on h.db and builds a new view and backfiller over it: a restart.
func (h *chainBackfillHarness) open(cfg *core.BlockChainConfig) {
	bc, err := core.NewBlockChain(h.db, h.gspec, nil, h.engine, cfg, nil, nil, h.t.Context())
	if err != nil {
		h.t.Fatalf("NewBlockChain: %v", err)
	}
	h.t.Cleanup(bc.Stop)
	if bc.HvmEnabled() {
		h.t.Fatal("test chain unexpectedly has hVM enabled")
	}
	h.bc = bc
	h.view = countingBackfillView{blockchainBackfillView{bc: bc, db: h.db}, make(map[uint64]int)}
	h.requested = nil
	h.b = newBtcBackfiller(h.db, h.view,
		func() bool { return true },
		h.available,
		func(xs []common.Hash, _ <-chan struct{}) { h.requested = append(h.requested, xs...) },
	)
}

// generate builds n blocks on top of parent (nil for genesis), each with the BtcAttributesDeposited tx its
// plan gives it, and records what they reference.
func (h *chainBackfillHarness) generate(parent *types.Block, n int, salt byte) []*types.Block {
	gen := func(_ int, b *core.BlockGen) {
		b.SetExtra([]byte{'s', salt}) // blocks of different forks differ even without the tx
		if tx := btcAttrPlanTx(h.t, b.Number().Uint64(), salt); tx != nil {
			b.AddTx(tx)
		}
	}
	var blocks []*types.Block
	if parent == nil {
		h.genDB, blocks, _ = core.GenerateChainWithGenesis(h.gspec, h.engine, n, gen)
	} else {
		blocks, _ = core.GenerateChain(h.gspec.Config, parent, h.engine, h.genDB, n, gen)
	}
	for _, b := range blocks {
		h.want[b.Hash()] = btcAttrPlanRefs(b.NumberU64(), salt)
	}
	return blocks
}

func (h *chainBackfillHarness) insert(blocks []*types.Block) {
	h.t.Helper()
	if i, err := h.bc.InsertChain(blocks); err != nil {
		h.t.Fatalf("InsertChain: block %d: %v", i, err)
	}
}

func (h *chainBackfillHarness) tick() {
	h.t.Helper()
	if err := h.b.tick(); err != nil {
		h.t.Fatalf("tick: %v", err)
	}
}

// state returns the stored state: lastBTCConfirmedL2Block under its own key, and the scan state.
func (h *chainBackfillHarness) state() (confirmed uint64, st *btcBackfillState) {
	h.t.Helper()
	h.b.dbMu.Lock()
	st, stale := h.b.readState()
	h.b.dbMu.Unlock()
	if stale {
		h.t.Fatal("stored scan state is inconsistent with lastBTCConfirmedL2Block")
	}
	if p := rawdb.ReadLastBTCConfirmedL2Block(h.db); p != nil {
		confirmed = *p
	}
	return confirmed, st
}

// rawState returns both stored keys as stored.
func (h *chainBackfillHarness) rawState() (uint64, []byte) {
	var confirmed uint64
	if p := rawdb.ReadLastBTCConfirmedL2Block(h.db); p != nil {
		confirmed = *p
	}
	return confirmed, rawdb.ReadBTCBackfillScanState(h.db)
}

// catchUp runs rounds until the scan position stops moving and returns it.
func (h *chainBackfillHarness) catchUp() uint64 {
	h.t.Helper()
	for range 1000 {
		_, before := h.state()
		h.tick()
		if _, after := h.state(); after.scanned == before.scanned {
			return after.scanned
		}
	}
	h.t.Fatal("scan did not settle")
	return 0
}

// canonicalRefs returns what the canonical block n references, by the test's own records.
func (h *chainBackfillHarness) canonicalRefs(n uint64) []common.Hash {
	h.t.Helper()
	hash := h.bc.GetCanonicalHash(n)
	refs, ok := h.want[hash]
	if !ok {
		h.t.Fatalf("canonical L2 block %d (%s) was not generated by this test", n, hash)
	}
	return refs
}

// expectedDeferred returns the missing BTC blocks referenced by canonical blocks (from, to], each with the
// lowest block that references it.
func (h *chainBackfillHarness) expectedDeferred(from, to uint64) map[common.Hash]uint64 {
	h.t.Helper()
	out := make(map[common.Hash]uint64)
	for n := from + 1; n <= to; n++ {
		for _, ref := range h.canonicalRefs(n) {
			if _, seen := out[ref]; !seen && ref != (common.Hash{}) && !h.available(ref) {
				out[ref] = n
			}
		}
	}
	return out
}

// tickWaiting runs a round that must wait for the head: the stored state carries a scanned-block hash and its
// scan position is above the head. The round must read no block, request nothing and leave both stored keys
// as they are — which leaves lastBTCConfirmedL2Block and the scan position above the head, describing the
// chain as it was before the head went back.
func (h *chainBackfillHarness) tickWaiting() {
	h.t.Helper()
	_, st := h.state()
	head := h.bc.CurrentBlock().Number.Uint64()
	if st.scannedHash == (common.Hash{}) || st.scanned <= head {
		h.t.Fatalf("scan position %d (hash %s), head %d: a round would not wait here", st.scanned, st.scannedHash, head)
	}
	confirmed, blob := h.rawState()
	reads, requested := maps.Clone(h.view.reads), len(h.requested)
	h.tick()
	if c, b := h.rawState(); c != confirmed || !bytes.Equal(b, blob) {
		_, after := h.state()
		h.t.Fatalf("a round with the head %d below the scan position %d changed the stored state: lastBTCConfirmedL2Block %d -> %d, scanned -> %d",
			head, st.scanned, confirmed, c, after.scanned)
	}
	if !maps.Equal(reads, h.view.reads) {
		h.t.Fatalf("a round with the head %d below the scan position %d read blocks", head, st.scanned)
	}
	if len(h.requested) != requested {
		h.t.Fatalf("a round with the head %d below the scan position %d requested %d hashes", head, st.scanned, len(h.requested)-requested)
	}
}

// checkInvariants checks I1 and I2 against the chain as it is now, after a round that ran the scan:
//
//	I1. every non-zero BTC hash referenced by a canonical block n <= scanned is available or deferred;
//	I2. lastBTCConfirmedL2Block <= scanned <= min(finalized, head), and every BTC hash referenced by a
//	    block n <= lastBTCConfirmedL2Block is available.
//
// Neither can be asked of the state a waiting round leaves (see tickWaiting): its scan position is above the
// head, where no canonical blocks are.
func (h *chainBackfillHarness) checkInvariants() {
	h.t.Helper()
	confirmed, st := h.state()
	head := h.bc.CurrentBlock().Number.Uint64()
	limit := head
	if fin := h.bc.CurrentFinalBlock(); fin != nil {
		limit = min(limit, fin.Number.Uint64())
	}
	if confirmed > st.scanned || st.scanned > limit {
		h.t.Fatalf("I2: lastBTCConfirmedL2Block %d <= scanned %d <= min(finalized, head) %d does not hold", confirmed, st.scanned, limit)
	}
	for n := uint64(1); n <= st.scanned; n++ {
		for _, ref := range h.canonicalRefs(n) {
			if ref == (common.Hash{}) || h.available(ref) {
				continue
			}
			if n <= confirmed {
				h.t.Fatalf("I2: L2 block %d <= lastBTCConfirmedL2Block %d references missing BTC block %x", n, confirmed, ref)
			}
			if _, ok := st.deferred[ref]; !ok {
				h.t.Fatalf("I1: L2 block %d <= scanned %d references BTC block %x, which is neither available nor deferred", n, st.scanned, ref)
			}
		}
	}
	if _, zero := st.deferred[common.Hash{}]; zero {
		h.t.Fatal("the zero hash is deferred")
	}
	for _, x := range h.requested {
		if x == (common.Hash{}) {
			h.t.Fatal("the zero hash was requested")
		}
	}
}

// expectDeferred checks the scan position and that the deferred set is exactly the missing BTC blocks
// referenced by the canonical blocks 1..scanned, each with its lowest referencing block.
func (h *chainBackfillHarness) expectDeferred(scanned uint64) {
	h.t.Helper()
	confirmed, st := h.state()
	if st.scanned != scanned {
		h.t.Fatalf("scanned = %d, want %d", st.scanned, scanned)
	}
	want := h.expectedDeferred(0, scanned)
	if !maps.Equal(st.deferred, want) {
		h.t.Fatalf("deferred set has %d entries, want %d: got %v, want %v", len(st.deferred), len(want), st.deferred, want)
	}
	wantConfirmed := scanned
	for _, n := range want {
		wantConfirmed = min(wantConfirmed, n-1)
	}
	if confirmed != wantConfirmed {
		h.t.Fatalf("lastBTCConfirmedL2Block = %d, want %d", confirmed, wantConfirmed)
	}
}

// Guards the whole read path on real blocks: a catch-up over a few hundred finalized blocks carrying real
// BtcAttributesDeposited transactions finds exactly the BTC blocks they reference and lack, requests each
// once, reads nothing above the finalized block, and reaches it.
func TestBtcBackfillChainCatchUp(t *testing.T) {
	h := newChainBackfillHarness(t)
	blocks := h.generate(nil, 300, 1)
	h.insert(blocks)
	h.bc.SetFinalized(blocks[249].Header())

	// The plan must have produced what this test is about.
	var zeroTips, withoutTx int
	for n := uint64(1); n <= 250; n++ {
		refs := h.canonicalRefs(n)
		if refs == nil {
			withoutTx++
		} else if refs[len(refs)-1] == (common.Hash{}) {
			zeroTips++
		}
	}
	if want := h.expectedDeferred(0, 250); len(want) < 20 || zeroTips == 0 || withoutTx == 0 {
		t.Fatalf("test chain too plain: %d missing BTC blocks, %d zero tips, %d blocks without the tx", len(want), zeroTips, withoutTx)
	}

	// The view returns exactly what the plan put into a block, in the transaction's order.
	for _, n := range []uint64{1, 3, 4, 5, 10, 17, 250} {
		got, err := h.view.blockchainBackfillView.btcRefs(n)
		if err != nil {
			t.Fatalf("btcRefs(%d): %v", n, err)
		}
		if want := h.canonicalRefs(n); !slices.Equal(got, want) {
			t.Fatalf("btcRefs(%d) = %x, want %x", n, got, want)
		}
	}

	if got := h.catchUp(); got != 250 {
		t.Fatalf("scan settled at %d, want the finalized block 250", got)
	}
	h.expectDeferred(250)
	h.checkInvariants()

	// Requested: exactly the deferred set, each hash once.
	_, st := h.state()
	seen := make(map[common.Hash]int)
	for _, x := range h.requested {
		seen[x]++
		if _, ok := st.deferred[x]; !ok || seen[x] > 1 {
			t.Fatalf("requested %x (%d times), deferred: %v", x, seen[x], ok)
		}
	}
	if len(seen) != len(st.deferred) {
		t.Fatalf("%d distinct hashes requested, %d deferred", len(seen), len(st.deferred))
	}
	for n := uint64(1); n <= 300; n++ {
		if reads := h.view.reads[n]; (n <= 250) != (reads > 0) {
			t.Fatalf("L2 block %d read %d times (finalized block is 250)", n, reads)
		}
	}

	// Everything arrives: lastBTCConfirmedL2Block reaches the finalized block.
	h.allAvailable = true
	h.tick()
	if confirmed, st := h.state(); confirmed != 250 || len(st.deferred) != 0 {
		t.Fatalf("after all arrivals: lastBTCConfirmedL2Block %d, %d deferred; want 250, 0", confirmed, len(st.deferred))
	}
	h.checkInvariants()
}

// Guards the reason the scanner needs no reorg handling: it reads nothing above the finalized block, so a
// reorg of unfinalized blocks changes nothing it stored, and the new blocks are scanned once they are
// finalized.
func TestBtcBackfillChainUnfinalizedReorg(t *testing.T) {
	h := newChainBackfillHarness(t)
	blocks := h.generate(nil, 300, 1)
	h.insert(blocks)
	h.bc.SetFinalized(blocks[199].Header())
	h.catchUp()
	h.expectDeferred(200)
	for n := range h.view.reads {
		if n > 200 {
			t.Fatalf("L2 block %d above the finalized block 200 was read", n)
		}
	}
	confirmed, blob := h.rawState()
	reads := maps.Clone(h.view.reads)

	// Blocks 221.. are replaced by another fork.
	fork := h.generate(blocks[219], 100, 2)
	h.insert(fork)
	if head := h.bc.CurrentBlock(); head.Number.Uint64() != 320 || h.bc.GetCanonicalHash(250) != fork[29].Hash() || h.bc.GetCanonicalHash(250) == blocks[249].Hash() {
		t.Fatalf("reorg did not happen: head %d", head.Number)
	}
	h.tick()
	if c, b := h.rawState(); c != confirmed || !bytes.Equal(b, blob) {
		t.Fatal("a reorg above the finalized block changed the stored backfill state")
	}
	if !maps.Equal(reads, h.view.reads) {
		t.Fatal("a reorg above the finalized block made the scanner read blocks")
	}
	h.checkInvariants()

	// The new fork is finalized: its blocks, not the replaced ones, are scanned.
	h.bc.SetFinalized(fork[59].Header()) // block 280
	if got := h.catchUp(); got != 280 {
		t.Fatalf("scan settled at %d, want 280", got)
	}
	h.expectDeferred(280)
	h.checkInvariants()
}

// Guards what the rounds do after a real SetHead to below the finalized block, while and after the chain grows
// back. SetHead removes the canonical markers above the new head and clears the finalized block in this fork,
// so rounds do nothing until a block is finalized again (here block 150, lower than before). From then on the
// stored scan position (200) and the head decide:
//
//   - while the head is below the scan position the round waits: it reads nothing and writes nothing, so the
//     stored position stays at 200, above the head and above the finalized block. That the block at the scan
//     position has no canonical marker at all does not matter, and does not make the round restart: nothing
//     can be said about block 200 before the chain is back there;
//   - the first round with the head at or above the scan position compares the canonical block 200 — after a
//     SetHead that is whatever was imported since — with the hash the scan state carries. If the same blocks
//     grew back, the state is still right and the round only clamps the scan position to the new finalized
//     block (150), dropping what was deferred from above it; it reads nothing. If different blocks grew back,
//     here from block 151 on, above the block that is finalized next, the scanner cannot know that the blocks
//     up to 150 are unchanged — its state has the hash of block 200 only — so the round restarts from genesis
//     and reads blocks 1..150 again.
//
// Both outcomes are run with the regrowth already beyond the scan position when the block is finalized (no
// round waits) and with it stopping short of the scan position first, at block 180 (a round waits, and the
// outcome follows once the rest has been imported).
//
// In every case the state after the first round that ran is exactly what the canonical blocks 1..150 require,
// and the blocks above 150 are scanned as finality advances over them.
func TestBtcBackfillChainSetHeadBelowFinalized(t *testing.T) {
	for _, tc := range []struct {
		name string
		// regrow returns the blocks 121.. that are inserted after the rewind (blocks 121..150 are always the
		// original ones) and the blocks inserted on top of them later, if any: after the waiting round if
		// there is one, else after the first round.
		regrow func(h *chainBackfillHarness, blocks []*types.Block) (first, later []*types.Block)
		// wait tells whether the regrowth stops short of the scan position, so that the first round after
		// block 150 is finalized must wait.
		wait bool
		// restart tells whether the first round with the head back at or above the scan position must
		// restart the scan from genesis.
		restart bool
	}{
		{"identical regrowth beyond the scan position", func(_ *chainBackfillHarness, blocks []*types.Block) ([]*types.Block, []*types.Block) {
			return blocks[120:], nil
		}, false, false},
		{"different blocks above the new finalized block", func(h *chainBackfillHarness, blocks []*types.Block) ([]*types.Block, []*types.Block) {
			return append(append([]*types.Block{}, blocks[120:150]...), h.generate(blocks[149], 150, 3)...), nil
		}, false, true},
		{"identical regrowth short of the scan position", func(_ *chainBackfillHarness, blocks []*types.Block) ([]*types.Block, []*types.Block) {
			return blocks[120:180], blocks[180:]
		}, true, false},
		{"different blocks above the new finalized block, short of the scan position", func(h *chainBackfillHarness, blocks []*types.Block) ([]*types.Block, []*types.Block) {
			fork := h.generate(blocks[149], 150, 3)
			return append(append([]*types.Block{}, blocks[120:150]...), fork[:30]...), fork[30:]
		}, true, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			h := newChainBackfillHarness(t)
			blocks := h.generate(nil, 300, 1)
			h.insert(blocks)
			h.bc.SetFinalized(blocks[199].Header())
			h.catchUp()
			h.expectDeferred(200)
			confirmed, blob := h.rawState()
			if _, st := h.state(); st.scannedHash != blocks[199].Hash() {
				t.Fatalf("stored scanned-block hash is %s, want the hash of block 200", st.scannedHash)
			}

			if err := h.bc.SetHead(120); err != nil {
				t.Fatal(err)
			}
			if fin := h.bc.CurrentFinalBlock(); fin != nil {
				t.Fatalf("SetHead below the finalized block left it at %d, expected it to be cleared", fin.Number)
			}
			if head := h.bc.CurrentBlock().Number.Uint64(); head != 120 {
				t.Fatalf("head = %d after SetHead(120)", head)
			}
			if got := h.bc.GetCanonicalHash(200); got != (common.Hash{}) {
				t.Fatalf("SetHead(120) left block 200 canonical (%s); this test expects the marker to be removed", got)
			}
			// No finalized block: the round does nothing, and the stored position is still 200.
			h.tick()
			if c, b := h.rawState(); c != confirmed || !bytes.Equal(b, blob) {
				t.Fatal("a round without a finalized block changed the stored backfill state")
			}

			first, later := tc.regrow(h, blocks)
			h.insert(first)
			regrown := append(append([]*types.Block{}, first...), later...) // regrown[i] is block 121+i
			if got := h.bc.CurrentBlock().Hash(); got != first[len(first)-1].Hash() {
				t.Fatal("regrown chain is not canonical")
			}

			// Finalized again, lower than before.
			h.bc.SetFinalized(regrown[29].Header()) // block 150
			if tc.wait {
				// The head (180) is below the scan position (200), which has no canonical block: the round
				// waits, with the stored position above both the head and the finalized block. Then the rest
				// of the chain is imported.
				if head := h.bc.CurrentBlock().Number.Uint64(); head != 180 || h.bc.GetCanonicalHash(200) != (common.Hash{}) {
					t.Fatalf("head %d, block 200 canonical: %v; this case needs the regrowth to stop at block 180", head, h.bc.GetCanonicalHash(200) != (common.Hash{}))
				}
				h.tickWaiting()
				h.insert(later)
				later = nil
			}
			if head := h.bc.CurrentBlock().Number.Uint64(); head < 200 {
				t.Fatalf("head %d is below the scan position 200", head)
			}
			if same := h.bc.GetCanonicalHash(200) == blocks[199].Hash(); same == tc.restart {
				t.Fatalf("block 200 is the scanned block again: %v; this case needs %v", same, !tc.restart)
			}
			reads := maps.Clone(h.view.reads)

			// The head is at or above the scan position: the round runs.
			h.tick()
			h.expectDeferred(150)
			if _, st := h.state(); st.scannedHash != blocks[149].Hash() {
				t.Fatalf("stored scanned-block hash is %s, want the hash of block 150", st.scannedHash)
			}
			for n := uint64(1); n <= 300; n++ {
				want := reads[n]
				if tc.restart && n <= 150 {
					want++
				}
				if got := h.view.reads[n]; got != want {
					if tc.restart {
						t.Fatalf("L2 block %d: read %d times before the round and %d after; want exactly blocks 1..150 read again (restart from genesis)", n, reads[n], got)
					}
					t.Fatalf("L2 block %d: read %d times before the round and %d after; want nothing read (clamp only)", n, reads[n], got)
				}
			}
			h.checkInvariants()
			reads = maps.Clone(h.view.reads)

			// Finality advances over the regrown blocks: they are scanned (again), and nothing else is.
			h.insert(later)
			h.bc.SetFinalized(regrown[129].Header()) // block 250
			if got := h.catchUp(); got != 250 {
				t.Fatalf("scan settled at %d, want 250", got)
			}
			for n := uint64(1); n <= 300; n++ {
				want := reads[n]
				if n > 150 && n <= 250 {
					want++
				}
				if got := h.view.reads[n]; got != want {
					t.Fatalf("L2 block %d: read %d times before the regrowth was finalized and %d after; want only blocks 151..250 read once more", n, reads[n], got)
				}
			}
			h.expectDeferred(250)
			h.checkInvariants()
		})
	}
}

// Guards the scanned-block hash in the scan state, on a real chain. The same rewind as above,
// but the regrown chain differs from block 121 on — below the block that is finalized next — as it would
// after a manual SetHead followed by a different chain. No round sees it happen: rounds do nothing while no
// finalized block is known, and the regrowth is beyond the scan position by the time one is (so no round has
// to wait for the head either). The stored scan position (200) is then above blocks that were replaced, and a
// clamp to the new finalized block (150) would keep the new blocks 121..150 as scanned although their
// references were never read. The canonical block 200
// is not the block whose hash the scan state carries, so the round restarts from genesis instead: every block
// up to 150 is read again, the deferred set is exactly what the canonical blocks require, and nothing learned
// from the old blocks 121..200 stays behind.
func TestBtcBackfillChainSetHeadReplacesScannedBlocks(t *testing.T) {
	h := newChainBackfillHarness(t)
	blocks := h.generate(nil, 300, 1)
	h.insert(blocks)
	h.bc.SetFinalized(blocks[199].Header())
	h.catchUp()
	h.expectDeferred(200)
	_, old := h.state()

	if err := h.bc.SetHead(120); err != nil {
		t.Fatal(err)
	}
	h.tick() // no finalized block: does nothing
	regrown := h.generate(blocks[119], 180, 3)
	h.insert(regrown)
	h.bc.SetFinalized(regrown[29].Header()) // block 150, on the new chain
	h.tick()

	// The old and the new blocks 121..150 must differ in what they reference and lack, or this shows nothing.
	want := h.expectedDeferred(0, 150)
	var stale, added int
	for ref, n := range old.deferred {
		if _, ok := want[ref]; !ok && n > 120 && n <= 150 {
			stale++
		}
	}
	for ref := range want {
		if _, ok := old.deferred[ref]; !ok {
			added++
		}
	}
	if stale == 0 || added == 0 {
		t.Fatalf("the replaced blocks 121..150 changed nothing: %d entries only the old blocks account for, %d only the new ones", stale, added)
	}

	_, st := h.state()
	if st.scanned != 150 {
		t.Fatalf("scanned = %d, want 150", st.scanned)
	}
	if st.scannedHash != regrown[29].Hash() {
		t.Errorf("stored scanned-block hash is %s, want the hash of the new block 150", st.scannedHash)
	}
	for ref, n := range want {
		if _, ok := st.deferred[ref]; !ok {
			t.Errorf("I1: canonical L2 block %d <= scanned %d references missing BTC block %x, which is not deferred", n, st.scanned, ref)
		}
	}
	for ref, n := range st.deferred {
		if _, ok := want[ref]; !ok {
			t.Errorf("deferred entry %x -> L2 block %d: no canonical block references it any more", ref, n)
		}
	}
	for n := uint64(1); n <= 300; n++ {
		want := 0
		switch {
		case n <= 150:
			want = 2 // the first scan, and the restart from genesis
		case n <= 200:
			want = 1
		}
		if h.view.reads[n] != want {
			t.Fatalf("L2 block %d was read %d times in total, want %d (blocks 1..150 scanned again from genesis in one round)", n, h.view.reads[n], want)
		}
	}
	h.expectDeferred(150)
	h.checkInvariants()

	// Finality advances on the new chain: the scan follows without another restart.
	h.bc.SetFinalized(regrown[129].Header()) // block 250
	if got := h.catchUp(); got != 250 {
		t.Fatalf("scan settled at %d, want 250", got)
	}
	if h.view.reads[100] != 2 || h.view.reads[250] != 1 {
		t.Fatalf("after finality advanced: block 100 read %d times, block 250 %d times; want 2 and 1", h.view.reads[100], h.view.reads[250])
	}
	h.expectDeferred(250)
	h.checkInvariants()
}

// Guards the plain clamp on a real chain: the finalized block moves back and the chain does not change. The
// block at the scan position is still canonical, so the stored hash matches and the round only clamps: the
// scan position drops to the new finalized block, entries deferred from above it are dropped, and nothing is
// read. When the finalized block advances again, only the blocks above the clamp point are read again.
func TestBtcBackfillChainFinalizedMovesBack(t *testing.T) {
	h := newChainBackfillHarness(t)
	blocks := h.generate(nil, 300, 1)
	h.insert(blocks)
	h.bc.SetFinalized(blocks[199].Header())
	h.catchUp()
	h.expectDeferred(200)
	_, before := h.state()
	var above bool
	for _, n := range before.deferred {
		above = above || n > 150
	}
	if !above {
		t.Fatal("nothing deferred from above block 150: the test would not show such entries being dropped")
	}
	reads := maps.Clone(h.view.reads)

	h.bc.SetFinalized(blocks[149].Header())
	if fin := h.bc.CurrentFinalBlock(); fin == nil || fin.Number.Uint64() != 150 || h.bc.GetCanonicalHash(200) != blocks[199].Hash() {
		t.Fatalf("finalized block is %v after moving it back to 150, or block 200 is no longer canonical", fin)
	}
	h.tick()
	h.expectDeferred(150)
	if _, st := h.state(); st.scannedHash != blocks[149].Hash() {
		t.Fatalf("stored scanned-block hash is %s, want the hash of block 150", st.scannedHash)
	}
	if !maps.Equal(reads, h.view.reads) {
		t.Fatal("the clamping round read blocks")
	}
	h.checkInvariants()

	h.bc.SetFinalized(blocks[249].Header())
	if got := h.catchUp(); got != 250 {
		t.Fatalf("scan settled at %d, want 250", got)
	}
	for n := uint64(1); n <= 300; n++ {
		want := reads[n]
		if n > 150 && n <= 250 {
			want++
		}
		if got := h.view.reads[n]; got != want {
			t.Fatalf("L2 block %d: read %d times before and %d after; want only blocks 151..250 read once more", n, reads[n], got)
		}
	}
	h.expectDeferred(250)
	h.checkInvariants()
}

// Guards the restart path on the real database: a new BlockChain and a new backfiller over the same
// database resume from the stored scan state — the finalized block and the deferred set are still there,
// and no block scanned before the restart is read again.
func TestBtcBackfillChainRestart(t *testing.T) {
	h := newChainBackfillHarness(t)
	blocks := h.generate(nil, 300, 1)
	h.insert(blocks)
	h.bc.SetFinalized(blocks[199].Header())
	h.catchUp()
	h.expectDeferred(200)
	confirmed, blob := h.rawState()
	if _, st := h.state(); len(st.deferred) == 0 {
		t.Fatal("nothing deferred before the restart: the test would not show the set surviving")
	}

	h.bc.Stop()
	h.open(chainBackfillConfig(true))
	if fin := h.bc.CurrentFinalBlock(); fin == nil || fin.Number.Uint64() != 200 || h.bc.CurrentBlock().Number.Uint64() != 300 {
		t.Fatalf("after reopening: finalized %v, head %d; want 200, 300", fin, h.bc.CurrentBlock().Number)
	}

	// Nothing new is finalized: the first round reads nothing and changes nothing.
	h.tick()
	if c, b := h.rawState(); c != confirmed || !bytes.Equal(b, blob) || len(h.view.reads) != 0 || len(h.requested) != 0 {
		t.Fatalf("first round after a restart did work: %d blocks read, %d hashes requested", len(h.view.reads), len(h.requested))
	}

	h.bc.SetFinalized(blocks[249].Header())
	if got := h.catchUp(); got != 250 {
		t.Fatalf("scan settled at %d, want 250", got)
	}
	for n := range h.view.reads {
		if n <= 200 || n > 250 {
			t.Fatalf("L2 block %d was read after the restart; want only 201..250", n)
		}
	}
	h.expectDeferred(250)
	h.checkInvariants()
}

// Guards the production view's error path: a canonical block whose body is not in the database is an error,
// and the scan stops just below it instead of passing a block whose references it could not read. Once the
// body is back the scan continues.
func TestBtcBackfillChainMissingBody(t *testing.T) {
	h := newChainBackfillHarness(t)
	blocks := h.generate(nil, 220, 1)
	h.insert(blocks)
	h.bc.SetFinalized(blocks[199].Header())

	// Pick a block that references a missing BTC block, so that passing it would lose something.
	var victim *types.Block
	for _, b := range blocks[99:] {
		if len(h.expectedDeferred(b.NumberU64()-1, b.NumberU64())) > 0 {
			victim = b
			break
		}
	}
	if victim == nil {
		t.Fatal("no block with a missing BTC reference")
	}
	n := victim.NumberU64()
	rawdb.DeleteBody(h.db, victim.Hash(), n)

	if _, err := h.view.blockchainBackfillView.btcRefs(n); err == nil {
		t.Fatalf("btcRefs(%d) returned no error for a canonical block without a body", n)
	}
	if h.view.canonicalHash(n) != victim.Hash() {
		t.Fatal("block is no longer canonical")
	}
	for range 3 {
		if err := h.b.tick(); err == nil {
			t.Fatal("tick returned no error although a block body is missing")
		}
		h.expectDeferred(n - 1)
		if h.view.reads[n+1] != 0 {
			t.Fatalf("the scan read L2 block %d, past the block without a body", n+1)
		}
		h.checkInvariants()
	}
	if h.view.reads[n] != 3 {
		t.Fatalf("the block without a body was read %d times in 3 rounds, want 3 (retried every round)", h.view.reads[n])
	}

	rawdb.WriteBody(h.db, victim.Hash(), n, victim.Body())
	if got := h.catchUp(); got != 200 {
		t.Fatalf("scan settled at %d after the body was restored, want 200", got)
	}
	h.expectDeferred(200)
	h.checkInvariants()
}

// copyDatabase returns a copy of every key in db: what a crash at this moment would leave on disk.
func copyDatabase(t *testing.T, db ethdb.Database) ethdb.Database {
	t.Helper()
	out := rawdb.NewMemoryDatabase()
	it := db.NewIterator(nil, nil)
	defer it.Release()
	for it.Next() {
		if err := out.Put(common.CopyBytes(it.Key()), common.CopyBytes(it.Value())); err != nil {
			t.Fatal(err)
		}
	}
	if err := it.Error(); err != nil {
		t.Fatal(err)
	}
	return out
}

// crashedChainBackfillHarness returns a harness as an unclean shutdown leaves it: the chain ran to block 300,
// finalized block 200 and scanned up to it, crashed, and was opened again. The startup head repair has
// rewound the head to the last block whose state is on disk (block 120, where an earlier clean shutdown put
// it) and left the finalized block where it was, above the head, along with the canonical markers of the
// blocks above the head.
//
// The unclean shutdown is real: a non-archive chain keeps recent state in memory only, so a copy of the
// database taken while it runs is what a crash would leave, and opening a BlockChain on it runs the repair.
func crashedChainBackfillHarness(t *testing.T) (h *chainBackfillHarness, blocks []*types.Block, head uint64) {
	h = &chainBackfillHarness{
		t:      t,
		gspec:  &core.Genesis{Config: params.TestChainConfig, GasLimit: 30_000_000},
		engine: ethash.NewFaker(),
		db:     rawdb.NewMemoryDatabase(),
		want:   make(map[common.Hash][]common.Hash),
	}
	blocks = h.generate(nil, 300, 1)

	// A clean shutdown at block 120 puts that block's state on disk.
	h.open(chainBackfillConfig(false))
	h.insert(blocks[:120])
	h.bc.Stop()
	// The node runs on to block 300, finalizes block 200 and scans up to it ...
	h.open(chainBackfillConfig(false))
	h.insert(blocks[120:])
	h.bc.SetFinalized(blocks[199].Header())
	h.catchUp()
	h.expectDeferred(200)
	_, before := h.state()
	var above bool
	for _, n := range before.deferred {
		above = above || n > 120
	}
	if !above {
		t.Fatal("nothing deferred from above block 120: the tests would not show what becomes of such entries")
	}
	// ... and crashes.
	h.db = copyDatabase(t, h.db)
	h.open(chainBackfillConfig(false))

	head = h.bc.CurrentBlock().Number.Uint64()
	fin := h.bc.CurrentFinalBlock()
	if fin == nil || fin.Number.Uint64() != 200 || head >= 200 {
		t.Fatalf("after the head repair: head %d, finalized %v; this test needs the head below the finalized block 200", head, fin)
	}
	if h.bc.GetCanonicalHash(200) != blocks[199].Hash() || h.bc.GetCanonicalHash(300) != blocks[299].Hash() {
		t.Fatal("the head repair removed the canonical markers above the new head; this test expects them left in place")
	}
	t.Logf("head repaired to %d, finalized block still %d, canonical markers up to block 300 still in place", head, fin.Number)
	return h, blocks, head
}

// Guards what the scanner does after an unclean shutdown that leaves the chain itself intact. The head repair
// leaves the finalized block (200) above the head and the canonical markers above the head in place, so the
// block at the scan position (200) still has the hash the scan state carries. The round neither restarts from
// genesis nor clamps the scan position to the head: with the head below the scan position it waits, reading
// nothing and writing nothing, for as long as the head stays below — also while the chain is growing back
// towards it. Once the same blocks have been imported again past the scan position, the marker there is a
// live one and matches: the scan goes on from block 200 without reading a single block again, and follows the
// finalized block when it advances.
func TestBtcBackfillChainHeadRepairedBelowFinalized(t *testing.T) {
	h, blocks, head := crashedChainBackfillHarness(t)
	confirmed, blob := h.rawState()
	if _, st := h.state(); st.scanned != 200 || st.scannedHash != blocks[199].Hash() {
		t.Fatalf("stored scan state after the crash: block %d, hash %s; want block 200 and its hash", st.scanned, st.scannedHash)
	}
	// The markers above the repaired head are there, the one at the scan position among them: it is not for
	// lack of a canonical block 200 that the round waits.
	for n := head + 1; n <= 300; n++ {
		if h.bc.GetCanonicalHash(n) != blocks[n-1].Hash() {
			t.Fatalf("no canonical marker for block %d above the repaired head %d; this test expects them left in place", n, head)
		}
	}

	// The head is below the scan position: the round waits.
	h.tickWaiting()

	// The chain grows back (the same blocks: they are finalized), at first not as far as the scan position:
	// the round still waits.
	short := (head + 200) / 2
	h.insert(blocks[head:short])
	if got := h.bc.CurrentBlock().Number.Uint64(); got != short {
		t.Fatalf("head = %d after importing blocks up to %d again", got, short)
	}
	h.tickWaiting()

	// The chain is back beyond the scan position. The block there is the one that was scanned, and the
	// finalized block has not moved: the round has nothing to do, and reads nothing again.
	h.insert(blocks[short:])
	if got := h.bc.CurrentBlock().Number.Uint64(); got != 300 || h.bc.GetCanonicalHash(200) != blocks[199].Hash() {
		t.Fatalf("head = %d after importing the chain again, or block 200 is another block", got)
	}
	h.tick()
	if c, b := h.rawState(); c != confirmed || !bytes.Equal(b, blob) {
		t.Fatalf("the round after the same chain grew back changed the stored state: lastBTCConfirmedL2Block %d -> %d", confirmed, c)
	}
	if len(h.view.reads) != 0 || len(h.requested) != 0 {
		t.Fatalf("the round after the same chain grew back read %d blocks and requested %d hashes; want none (the stored state is still right)", len(h.view.reads), len(h.requested))
	}
	h.expectDeferred(200)
	h.checkInvariants()

	// The finalized block advances: the scan continues from block 200.
	h.bc.SetFinalized(blocks[249].Header())
	if got := h.catchUp(); got != 250 {
		t.Fatalf("scan settled at %d, want 250", got)
	}
	for n := uint64(1); n <= 300; n++ {
		if reads := h.view.reads[n]; (n > 200 && n <= 250) != (reads > 0) {
			t.Fatalf("L2 block %d read %d times after the repair; want exactly blocks 201..250 read", n, reads)
		}
	}
	h.expectDeferred(250)
	h.checkInvariants()
}

// Guards the rule that a round does nothing while the head is below the scan position, on a real chain
// (TestBtcBackfillStaleMarkerAboveRepairedHead is the same sequence on the fake chain). After the same
// unclean shutdown, different blocks become canonical above the repaired head before any round runs, and the
// next round runs while the head is still below the scan position (200). The canonical marker of the old
// block 200 is still in the database and still matches the stored hash, but it says nothing about the chain
// that is growing back underneath it. A round that trusted it would clamp the scan position to the new head
// and count the new blocks above the repaired head as scanned without having read them. The round waits
// instead and leaves the stored state alone. When the new chain has grown past the scan position, block 200
// is another block: the scan restarts from genesis, every block up to the finalized block is read again, the
// deferred set is exactly what the canonical blocks require, and nothing learned from the old blocks stays
// behind.
//
// For this to happen the blocks at heights that had been finalized must come back different after a crash,
// which a healthy network does not do. It is the same class of event as the SetHead in
// TestBtcBackfillChainSetHeadReplacesScannedBlocks.
func TestBtcBackfillChainHeadRepairedThenDifferentBlocks(t *testing.T) {
	h, blocks, head := crashedChainBackfillHarness(t)
	_, old := h.state()

	// Different blocks head+1..head+60 become canonical: still below block 200, whose marker stays.
	fork := h.generate(blocks[head-1], 300-int(head), 3)
	h.insert(fork[:60])
	newHead := head + 60
	if h.bc.CurrentBlock().Hash() != fork[59].Hash() || newHead >= 200 || h.bc.GetCanonicalHash(200) != blocks[199].Hash() {
		t.Fatalf("head %d: the fork is not canonical, or block 200 is no longer the old block", h.bc.CurrentBlock().Number)
	}
	if len(h.expectedDeferred(head, newHead)) == 0 {
		t.Fatal("the new blocks reference no missing BTC block: the test would show nothing")
	}
	if old.scanned != 200 || old.scannedHash != h.bc.GetCanonicalHash(200) {
		t.Fatalf("stored scan state: block %d, hash %s; this test needs the stale marker at block 200 to match it", old.scanned, old.scannedHash)
	}

	// The head is below the scan position: the round waits, stale marker or not.
	h.tickWaiting()

	// The new chain grows past the scan position (the finalized block is still at height 200).
	h.insert(fork[60:])
	if h.bc.CurrentBlock().Number.Uint64() != 300 || h.bc.GetCanonicalHash(200) != fork[199-head].Hash() {
		t.Fatalf("head %d: the fork is not canonical up to block 300", h.bc.CurrentBlock().Number)
	}
	// The old and the new blocks above the repaired head must differ in what they reference and lack, or
	// this shows nothing.
	want := h.expectedDeferred(0, 200)
	var stale, added int
	for ref, n := range old.deferred {
		if _, ok := want[ref]; !ok && n > head {
			stale++
		}
	}
	for ref := range want {
		if _, ok := old.deferred[ref]; !ok {
			added++
		}
	}
	if stale == 0 || added == 0 {
		t.Fatalf("the replaced blocks %d..200 changed nothing: %d entries only the old blocks account for, %d only the new ones", head+1, stale, added)
	}

	h.tick()
	if h.view.reads[1] != 1 {
		t.Fatalf("L2 block 1 was read %d times by the round after the new chain passed the scan position; want once (restart from genesis)", h.view.reads[1])
	}
	if got := h.catchUp(); got != 200 {
		t.Fatalf("scan settled at %d, want 200", got)
	}
	_, st := h.state()
	if st.scannedHash != fork[199-head].Hash() {
		t.Errorf("stored scanned-block hash is %s, want the hash of the new block 200", st.scannedHash)
	}
	for n := uint64(1); n <= 300; n++ {
		if reads := h.view.reads[n]; (n <= 200) != (reads > 0) {
			t.Fatalf("L2 block %d was read %d times after the crash; want every block up to 200 read again, and none above", n, reads)
		}
	}
	for ref, n := range want {
		if _, ok := st.deferred[ref]; !ok {
			t.Errorf("I1: canonical L2 block %d <= scanned %d references missing BTC block %x, which is not deferred", n, st.scanned, ref)
		}
	}
	for ref, n := range st.deferred {
		if _, ok := want[ref]; !ok {
			t.Errorf("deferred entry %x -> L2 block %d: no canonical block references it any more", ref, n)
		}
	}
	h.expectDeferred(200)
	h.checkInvariants()
}
