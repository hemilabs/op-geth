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
	"strings"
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
)

// fakeBackfillChain is an in-memory btcBackfillChain.
type fakeBackfillChain struct {
	head      uint64
	finalized *uint64
	hashes    map[uint64]common.Hash   // canonical hash overrides (set with setHash); default l2Hash(number)
	numbers   map[common.Hash]uint64   // number of every block ever given an override hash
	refs      map[uint64][]common.Hash // BTC refs per L2 block
	errs      map[uint64]error         // btcRefs error per L2 block
	reads     map[uint64]int           // btcRefs call count per L2 block
	onBtcRefs func(n uint64)           // optional hook invoked inside btcRefs (e.g. to panic or close quit)
	onHead    func()                   // optional hook invoked inside headNumber (e.g. to panic)
	parents   map[common.Hash]common.Hash
	preHvm    uint64 // number returned by lastPreHvmBlock (default genesis)

	parentReads int // parentHash call count
}

func newFakeBackfillChain(head uint64) *fakeBackfillChain {
	return &fakeBackfillChain{
		head:    head,
		hashes:  make(map[uint64]common.Hash),
		numbers: make(map[common.Hash]uint64),
		refs:    make(map[uint64][]common.Hash),
		errs:    make(map[uint64]error),
		reads:   make(map[uint64]int),
		parents: make(map[common.Hash]common.Hash),
	}
}

// l2Hash is the default hash of the fake L2 block at n: n+1 in the low bytes, so it is never zero.
func l2Hash(n uint64) common.Hash {
	var h common.Hash
	binary.BigEndian.PutUint64(h[24:], n+1)
	return h
}

// setHash records the parent as it is at the time the replacement block is "imported".
// Call it in ascending order of n so each block's parent is the replacement below it.
func (c *fakeBackfillChain) setHash(n uint64, h common.Hash) {
	c.hashes[n] = h
	c.numbers[h] = n
	c.parents[h] = c.canonicalHash(n - 1)
}

func (c *fakeBackfillChain) headNumber() uint64 {
	if c.onHead != nil {
		c.onHead()
	}
	return c.head
}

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
	return l2Hash(n)
}

func (c *fakeBackfillChain) parentHash(h common.Hash) common.Hash {
	c.parentReads++
	if p, ok := c.parents[h]; ok {
		return p
	}
	if n, ok := c.headerNumber(h); ok && n > 0 {
		return l2Hash(n - 1) // default blocks form the original chain
	}
	return common.Hash{}
}

func (c *fakeBackfillChain) lastPreHvmBlock() (uint64, common.Hash) {
	return c.preHvm, c.canonicalHash(c.preHvm)
}

func (c *fakeBackfillChain) headerNumber(h common.Hash) (uint64, bool) {
	if n, ok := c.numbers[h]; ok {
		return n, true
	}
	// A default l2Hash: n+1 in the low 8 bytes, everything else zero.
	if common.BytesToHash(h[24:]) == h {
		if n := binary.BigEndian.Uint64(h[24:]); n > 0 {
			return n - 1, true
		}
	}
	return 0, false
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
	lastDone  <-chan struct{} // the done channel of the most recent request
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
		func(xs []common.Hash, done <-chan struct{}) {
			h.requested = append(h.requested, xs...)
			h.lastDone = done
		},
	)
	return h
}

func (h *backfillHarness) setFinalized(n uint64) { h.chain.finalized = &n }

// stored returns the persisted lastBTCConfirmedL2Block hash (ok=false if none).
func (h *backfillHarness) stored() (common.Hash, bool) {
	hash := rawdb.ReadLastBTCConfirmedL2BlockHash(h.db)
	return hash, hash != (common.Hash{})
}

// expect checks lastBTCConfirmedL2Block both through the backfiller's accessor and directly in the db, where
// it must be the hash of the current canonical block at want.
func (h *backfillHarness) expect(t *testing.T, want uint64) {
	t.Helper()
	if got := h.b.currentLastBTCConfirmedL2Block(); got != want {
		t.Fatalf("lastBTCConfirmedL2Block = %d, want %d", got, want)
	}
	if got, ok := h.stored(); !ok || got != h.chain.canonicalHash(want) {
		t.Fatalf("stored lastBTCConfirmedL2Block hash = %x (present=%v), want %x (block %d)",
			got, ok, h.chain.canonicalHash(want), want)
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
	fin := uint64(2500)
	h := newBackfillHarness(fin+100, fin)
	h.fill()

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

func TestBtcBackfillFinalizedMovesBackRestarts(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)

	// Finalized rewinds (e.g. SetHead): blocks above it are no longer treated as confirmed, so the scan
	// restarts from the origin and persists, without scanning past the new finalized.
	h.setFinalized(60)
	h.tick(t)
	h.expect(t, 60)
	if h.chain.reads[1] != 2 {
		t.Fatalf("scan did not restart from the origin: reads[1]=%d", h.chain.reads[1])
	}
	if h.chain.reads[61] != 1 {
		t.Fatalf("scanned past finalized after restart: reads[61]=%d", h.chain.reads[61])
	}

	// The re-finalized chain references a missing BTC block: the scan continues just above finalized.
	reorged := btcHash(999)
	h.chain.refs[70] = []common.Hash{reorged}
	h.setFinalized(100)
	h.tick(t)
	h.expect(t, 69)
	if len(h.requested) != 1 || h.requested[0] != reorged {
		t.Fatalf("requested %v, want [%x]", h.requested, reorged)
	}
	if h.chain.reads[61] != 2 || h.chain.reads[60] != 2 {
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

// A stored value above the finalized block is not trusted: the scan restarts from the origin.
func TestBtcBackfillStoredAboveFinalizedRestarts(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2BlockHash(db, l2Hash(500))
	h := newBackfillHarnessWithDB(db, 1000, 100)
	h.fill()
	if got := h.b.currentLastBTCConfirmedL2Block(); got != 500 {
		t.Fatalf("loaded lastBTCConfirmedL2Block = %d, want 500", got)
	}
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[1] != 1 || h.chain.reads[100] != 1 || h.chain.reads[101] != 0 {
		t.Fatalf("scan did not restart from the origin up to finalized: reads[1]=%d reads[100]=%d reads[101]=%d",
			h.chain.reads[1], h.chain.reads[100], h.chain.reads[101])
	}
}

// A stored value far above the finalized block is handled in constant work: no walk down its ancestry.
func TestBtcBackfillStoredFarAboveLimitRestarts(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2BlockHash(db, l2Hash(1_000_000))
	h := newBackfillHarnessWithDB(db, 100, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)
	// The scan itself reads one parent per scanned block (100); nothing beyond that.
	if h.chain.parentReads > 100 {
		t.Fatalf("parentHash called %d times, want at most 100", h.chain.parentReads)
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

	rawdb.WriteLastBTCConfirmedL2BlockHash(h.db, l2Hash(50))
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
	if len(h.requested) != 1 || h.requested[0] != real {
		t.Fatalf("requested %v, want only [%x]", h.requested, real)
	}

	h.chain.refs[5] = []common.Hash{{}} // only the zero hash: nothing is missing
	h.tick(t)
	h.expect(t, 100)
}

// A panic in a round is returned as the round's error instead of crashing the process, releases the lock,
// and loses nothing: the next round resumes from the stored progress.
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
	h.expect(t, 39) // the blocks passed before the panic are kept, as for a read error

	h.chain.onBtcRefs = nil
	h.tick(t)
	h.expect(t, 100)
}

// A panic in the round outside the scan of a block (here: reading the head, with the lock held) is recovered
// too, and does not leave the lock held.
func TestBtcBackfillTickRecoversFromPanicUnderLock(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.chain.onHead = func() { panic("head read failed") }
	if err := h.b.tick(); err == nil {
		t.Fatal("tick returned nil for a round that panicked")
	}
	if !h.b.dbMu.TryLock() {
		t.Fatal("lock still held after a recovered panic")
	}
	h.b.dbMu.Unlock()

	h.chain.onHead = nil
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

// A stored value above the head is not trusted, as it is not above the finalized block: after an unclean
// shutdown the head can be repaired to below the finalized block, and blocks above the head are not known to
// be the ones that were scanned. The scan restarts from the origin.
func TestBtcBackfillStoredAboveHeadRestarts(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2BlockHash(db, l2Hash(90))
	h := newBackfillHarnessWithDB(db, 60, 100) // head 60 below finalized 100
	h.fill()
	h.tick(t)
	h.expect(t, 60)
	if h.chain.reads[1] != 1 {
		t.Fatalf("scan did not restart from the origin: reads[1]=%d", h.chain.reads[1])
	}

	// The chain grows back past the old value: the blocks above 60 are scanned again.
	h.chain.head = 200
	h.fill()
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[61] != 1 || h.chain.reads[90] != 1 {
		t.Fatalf("blocks above the repaired head were not rescanned: reads[61]=%d reads[90]=%d", h.chain.reads[61], h.chain.reads[90])
	}
}

// reorgHash is the hash of the replacement L2 block at n in the rewind tests.
func reorgHash(n uint64) common.Hash {
	h := l2Hash(n)
	h[0] = 0xcc
	return h
}

// A rewind below the finalized block clears finality (SetHead calls SetFinalized(nil)), so no round sees the
// finalized block move backwards. Different blocks are then imported at the rewound heights and finalized
// past the old progress. The stored hash is no longer canonical, so the scan restarts from genesis and finds
// the missing BTC block that a replacement block below the old progress references.
func TestBtcBackfillRewindBelowFinalizedRescans(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)
	oldHash := h.chain.canonicalHash(100)

	// SetHead(60): finality cleared, so rounds do nothing.
	h.chain.finalized = nil
	h.tick(t)

	// Replacement blocks 61..200, one of which (80) references a BTC block the node does not have; then a
	// new finalized block above the old progress.
	for n := uint64(61); n <= 200; n++ {
		h.chain.setHash(n, reorgHash(n))
	}
	missing := btcHash(5000)
	h.chain.refs[80] = []common.Hash{missing}
	h.setFinalized(120)

	h.tick(t)
	h.expect(t, 79)
	if len(h.requested) != 1 || h.requested[0] != missing {
		t.Fatalf("requested %v, want [%x]", h.requested, missing)
	}
	if h.chain.reads[1] != 2 {
		t.Fatalf("scan did not restart from genesis: reads[1]=%d", h.chain.reads[1])
	}
	if stored, _ := h.stored(); stored == oldHash {
		t.Fatal("old, no longer canonical hash still stored")
	}

	h.have[missing] = true
	h.tick(t)
	h.expect(t, 120)
}

// A stored hash that the chain does not know at all (e.g. the rewind deleted the block) also restarts the
// scan from genesis.
func TestBtcBackfillUnknownStoredHashRestarts(t *testing.T) {
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2BlockHash(db, common.Hash{0xde, 0xad})
	h := newBackfillHarnessWithDB(db, 200, 100)
	h.fill()
	if got := h.b.currentLastBTCConfirmedL2Block(); got != 0 {
		t.Fatalf("lastBTCConfirmedL2Block for an unknown hash = %d, want 0", got)
	}
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[1] != 1 {
		t.Fatalf("scan did not start from genesis: reads[1]=%d", h.chain.reads[1])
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
	if n, ok := v.headerNumber(block.Hash()); !ok || n != 7 {
		t.Fatalf("headerNumber of stored block = %d, %v; want 7, true", n, ok)
	}
	if _, ok := v.headerNumber(common.Hash{0x77}); ok {
		t.Fatal("headerNumber of an unknown hash: want ok=false")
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

	// An unreadable block is an error, not a block without references: a canonical hash without a header,
	// and a post-activation header without a body.
	rawdb.WriteCanonicalHash(db, common.Hash{0xaa}, 10)
	if _, err := v.btcRefs(10); err == nil {
		t.Fatal("canonical hash without a header: want an error")
	}
	late := &types.Header{Number: big.NewInt(11), Time: activation, Difficulty: big.NewInt(0)}
	rawdb.WriteHeader(db, late)
	rawdb.WriteCanonicalHash(db, late.Hash(), 11)
	if _, err := v.btcRefs(11); err == nil {
		t.Fatal("post-activation header without a body: want an error")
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
	if got := rawdb.ReadLastBTCConfirmedL2BlockHash(db); got != l2Hash(9) {
		t.Fatalf("stored lastBTCConfirmedL2Block hash = %x, want the hash of block 9", got)
	}
}

// A round hands the peer request its quit channel, so a request in progress stops at shutdown.
func TestBtcBackfillRequestGetsQuitChannel(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.have[btcHash(10)] = false
	h.tick(t)
	if len(h.requested) != 1 {
		t.Fatalf("requested %d hashes, want 1", len(h.requested))
	}
	select {
	case <-h.lastDone:
		t.Fatal("the request's done channel is closed before stop")
	default:
	}
	h.b.stop()
	select {
	case <-h.lastDone:
	default:
		t.Fatal("the request's done channel is not closed by stop")
	}
}

// The peer fan-out sends a request in messages of at most btcRequestChunk hashes, in order and without
// overlap, and stops before the next message once done is closed.
func TestBtcRequestFanOutChunks(t *testing.T) {
	e := &Ethereum{handler: &handler{peers: newPeerSet()}}
	app, net := p2p.MsgPipe()
	defer app.Close()
	peer := ethproto.NewPeer(ethproto.ETH68, p2p.NewPeer(enode.ID{1}, "p", nil), net, nil)
	defer peer.Close()
	if err := e.handler.peers.registerPeer(peer, nil); err != nil {
		t.Fatal(err)
	}
	hashes := make([]common.Hash, 2*btcRequestChunk+6)
	for i := range hashes {
		hashes[i] = btcHash(i + 1)
	}
	read := func() []common.Hash {
		t.Helper()
		msg, err := app.ReadMsg()
		if err != nil {
			t.Fatal(err)
		}
		defer msg.Discard()
		if msg.Code != ethproto.GetBtcBlocksMsg {
			t.Fatalf("message code %#x, want GetBtcBlocksMsg", msg.Code)
		}
		var req ethproto.GetBTCBlocksPacket
		if err := msg.Decode(&req); err != nil {
			t.Fatal(err)
		}
		return req.GetBTCBlocksRequest
	}

	finished := make(chan struct{})
	go func() {
		e.requestBtcHashesFromPeers(e.handler.peers.all(), hashes, nil)
		close(finished)
	}()
	var got []common.Hash
	for i, want := range []int{btcRequestChunk, btcRequestChunk, 6} {
		chunk := read()
		if len(chunk) != want {
			t.Fatalf("message %d carries %d hashes, want %d", i, len(chunk), want)
		}
		got = append(got, chunk...)
	}
	<-finished
	if !reflect.DeepEqual(got, hashes) {
		t.Fatal("the messages together are not the requested hashes in order")
	}

	// done closed after the first message: the second is not sent.
	done := make(chan struct{})
	finished = make(chan struct{})
	go func() {
		e.requestBtcHashesFromPeers(e.handler.peers.all(), hashes, done)
		close(finished)
	}()
	msg, err := app.ReadMsg() // the sender is now blocked until this message is discarded
	if err != nil {
		t.Fatal(err)
	}
	close(done)
	msg.Discard()
	select {
	case <-finished:
	case <-time.After(5 * time.Second):
		t.Fatal("fan-out sent another message although done was closed")
	}
}

// The peer fan-out sends nothing when done is already closed.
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

func TestBtcBackfillReorgMidScanStops(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.chain.onBtcRefs = func(n uint64) {
		if n == 50 {
			h.chain.onBtcRefs = nil
			for m := uint64(40); m <= 200; m++ {
				h.chain.setHash(m, reorgHash(m))
			}
		}
	}

	err := h.b.tick()
	if err == nil {
		t.Fatal("want an error when the chain reorgs mid-scan")
	}
	if !strings.Contains(err.Error(), "reorged mid-scan") {
		t.Fatalf("unexpected error: %v", err)
	}
	// Progress stops at the last block checked on the old chain; nothing from the replacement chain is stored.
	if got, _ := h.stored(); got != l2Hash(50) {
		t.Fatalf("stored %x, want old block 50 %x", got, l2Hash(50))
	}
	// The round stopped before reading any refs from the replacement chain.
	if h.chain.reads[51] != 0 {
		t.Fatalf("replacement block 51 was scanned in the reorged round: reads[51]=%d", h.chain.reads[51])
	}

	// The stored hash (old 50) is no longer canonical: restart from genesis and rescan the replacements.
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[40] != 2 {
		t.Fatalf("replacement block 40 not scanned: reads[40]=%d", h.chain.reads[40])
	}
}

// The chain is rewound and replaced between the canonicality check of the stored value and the limit check:
// stored block 100 passes the check, then SetHead(39) and an import of replacement blocks 40..60 leave the head
// at 60. The stored value is above the head, so it is not trusted and the scan restarts from the origin. It
// must not adopt the canonical replacement block 60: that would pass every later canonicality check and skip
// replacement blocks 40..60 for good. The restarted scan finds the missing BTC block in replacement block 50.
func TestBtcBackfillRewindAboveHeadRestarts(t *testing.T) {
	h := newBackfillHarness(200, 100)
	h.fill()
	h.tick(t)
	h.expect(t, 100)

	// One of the never-scanned replacement blocks references a BTC block the node does not have.
	missing := btcHash(7000)
	raced := false
	h.chain.onHead = func() {
		if raced {
			return
		}
		raced = true
		h.chain.head = 60
		for n := uint64(40); n <= 60; n++ {
			h.chain.setHash(n, reorgHash(n))
		}
		h.chain.refs[50] = []common.Hash{missing}
	}

	h.tick(t)
	h.expect(t, 49)
	if len(h.requested) != 1 || h.requested[0] != missing {
		t.Fatalf("requested %v, want [%x]", h.requested, missing)
	}
	if h.chain.reads[1] != 2 {
		t.Fatalf("scan did not restart from the origin: reads[1]=%d", h.chain.reads[1])
	}
}

// A stored block whose ancestry is not available locally (a rewind deleted the blocks) and that lies above
// the head is not trusted either: the scan restarts from the origin without following its ancestry.
func TestBtcBackfillStrandedAboveHeadRestarts(t *testing.T) {
	stranded := common.Hash{0xee, 0x01}
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2BlockHash(db, stranded)
	h := newBackfillHarnessWithDB(db, 60, 100) // head 60 below finalized 100
	h.fill()
	h.chain.hashes[100] = stranded
	h.chain.numbers[stranded] = 100
	h.chain.parents[stranded] = common.Hash{} // parent not available locally

	h.tick(t)
	h.expect(t, 60)
	if h.chain.reads[1] != 1 {
		t.Fatalf("scan did not restart from genesis: reads[1]=%d", h.chain.reads[1])
	}
}

// Whenever the scan starts over (nothing stored, stored hash no longer canonical, or stored above the head) it
// starts at the last pre-hVM block, never at genesis: the first block it reads is the last pre-hVM block.
func TestBtcBackfillStartsAtLastPreHvmBlock(t *testing.T) {
	// Fresh start.
	h := newBackfillHarness(200, 100)
	h.chain.preHvm = 30
	h.fill()
	h.tick(t)
	h.expect(t, 100)
	for n := range h.chain.reads {
		if n < 30 {
			t.Fatalf("L2 block %d below the last pre-hVM block scanned on a fresh start", n)
		}
	}
	if h.chain.reads[30] != 1 {
		t.Fatalf("last pre-hVM block not scanned: reads[30]=%d", h.chain.reads[30])
	}

	// The stored hash is no longer canonical: the rescan also starts at the last pre-hVM block.
	for n := uint64(50); n <= 200; n++ {
		h.chain.setHash(n, reorgHash(n))
	}
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[30] != 2 || h.chain.reads[29] != 0 {
		t.Fatalf("rescan did not restart at the last pre-hVM block: reads[29]=%d reads[30]=%d", h.chain.reads[29], h.chain.reads[30])
	}

	// Stored above the head: restart at the last pre-hVM block too.
	stranded := common.Hash{0xee, 0x02}
	db := rawdb.NewMemoryDatabase()
	rawdb.WriteLastBTCConfirmedL2BlockHash(db, stranded)
	h2 := newBackfillHarnessWithDB(db, 60, 100)
	h2.chain.preHvm = 30
	h2.fill()
	h2.chain.hashes[100] = stranded
	h2.chain.numbers[stranded] = 100
	h2.chain.parents[stranded] = common.Hash{}
	h2.tick(t)
	h2.expect(t, 60)
	if h2.chain.reads[29] != 0 || h2.chain.reads[30] != 1 {
		t.Fatalf("restart did not begin at the last pre-hVM block: reads[29]=%d reads[30]=%d", h2.chain.reads[29], h2.chain.reads[30])
	}
}

// The last pre-hVM block may be above the finalized block (activation not yet finalized): nothing at or below
// finalized references a BTC block, so nothing is scanned or stored. Once finalized passes it, the scan starts
// at the last pre-hVM block.
func TestBtcBackfillLastPreHvmAboveFinalized(t *testing.T) {
	h := newBackfillHarness(200, 20)
	h.chain.preHvm = 30
	h.fill()
	h.tick(t)
	if len(h.chain.reads) != 0 {
		t.Fatalf("scanned pre-hVM blocks: %v", h.chain.reads)
	}
	if stored, ok := h.stored(); ok {
		t.Fatalf("stored %x while the last pre-hVM block is above finalized", stored)
	}

	h.setFinalized(100)
	h.tick(t)
	h.expect(t, 100)
	if h.chain.reads[29] != 0 || h.chain.reads[30] != 1 {
		t.Fatalf("scan did not start at the last pre-hVM block: reads[29]=%d reads[30]=%d", h.chain.reads[29], h.chain.reads[30])
	}
}

// The production view finds the last pre-hVM block by binary search over canonical headers in the database.
func TestBtcBackfillViewLastPreHvmBlock(t *testing.T) {
	const activation = uint64(1000)
	// writeChain writes canonical headers 0..head, with block activationBlock the first at activation time
	// (activationBlock > head means the chain has not reached activation yet).
	writeChain := func(head, activationBlock uint64) (ethdb.Database, []common.Hash) {
		db := rawdb.NewMemoryDatabase()
		var hashes []common.Hash
		parent := common.Hash{}
		for n := uint64(0); n <= head; n++ {
			time := activation - 100 + n // pre-activation
			if n >= activationBlock {
				time = activation + n
			}
			header := &types.Header{Number: new(big.Int).SetUint64(n), Time: time, ParentHash: parent, Difficulty: big.NewInt(0)}
			rawdb.WriteHeader(db, header)
			rawdb.WriteCanonicalHash(db, header.Hash(), n)
			hashes = append(hashes, header.Hash())
			parent = header.Hash()
		}
		rawdb.WriteHeadBlockHash(db, parent)
		return db, hashes
	}
	act := activation
	cfg := &params.ChainConfig{Hvm0Time: &act}

	for _, tc := range []struct {
		name           string
		head, actBlock uint64
		config         *params.ChainConfig
		wantNumber     uint64
	}{
		{"activation mid-chain", 50, 17, cfg, 16},
		{"activation at block 1", 50, 1, cfg, 0},
		{"activation at genesis", 50, 0, cfg, 0},
		{"activation at head", 50, 50, cfg, 49},
		{"not yet activated", 50, 51, cfg, 50},
		{"no hVM config", 50, 17, &params.ChainConfig{}, 0},
		{"no chain config", 50, 17, nil, 0},
	} {
		db, hashes := writeChain(tc.head, tc.actBlock)
		v := blockchainBackfillView{db: db, config: tc.config}
		n, hash := v.lastPreHvmBlock()
		if n != tc.wantNumber || hash != hashes[tc.wantNumber] {
			t.Errorf("%s: lastPreHvmBlock = %d (%x), want %d (%x)", tc.name, n, hash, tc.wantNumber, hashes[tc.wantNumber])
		}
	}
}
