package core

import (
	"math/big"
	"testing"

	"github.com/btcsuite/btcd/chaincfg/chainhash"
	"github.com/btcsuite/btcd/wire"
	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/stretchr/testify/require"
)

// hvmRollbackHarness builds a canonical EVM chain ON DISK (so CurrentBlock / GetBlock / GetHeaderByNumber see
// it exactly as they do after a restart) over a real lightweight TBC node, applying each block's hVM state as
// it goes. Then "phantom" blocks — applied to TBC but never committed to the EVM DB — simulate an unclean
// shutdown where TBC persisted state the EVM lost, leaving TBC's upstream state id pointing at an unknown block.
type hvmRollbackHarness struct {
	t        *testing.T
	chain    *BlockChain
	genesis  *wire.BlockHeader // BTC effective genesis
	hvm0Time uint64
	head     *types.Header // EVM disk tip
	nonce    uint32
}

const rollbackTestHvm0Time = uint64(1000)

func newHvmRollbackHarness(t *testing.T) *hvmRollbackHarness {
	if testing.Short() {
		t.Skip("builds a real lightweight TBC node")
	}
	chain, genesis := newRegtestChainWithLightTBC(t, rollbackTestHvm0Time)
	h := &hvmRollbackHarness{t: t, chain: chain, genesis: genesis, hvm0Time: rollbackTestHvm0Time,
		head: chain.CurrentBlock(), nonce: 1}
	// One pre-activation block so the activation boundary is a real block, not genesis.
	h.commit(nil, rollbackTestHvm0Time-1)
	return h
}

// mine extends prev with n regtest headers.
func (h *hvmRollbackHarness) mine(prev *wire.BlockHeader, n int) []wire.BlockHeader {
	out := make([]wire.BlockHeader, 0, n)
	for i := 0; i < n; i++ {
		c := mineRegtestChild(h.t, prev, h.nonce*1000)
		h.nonce++
		out = append(out, *c)
		prev = c
	}
	return out
}

// block builds the child of parent carrying the given BTC headers (claiming the last as canonical tip), or
// no BtcAttr tx when headers is empty.
func (h *hvmRollbackHarness) block(parent *types.Header, headers []wire.BlockHeader, time uint64) *types.Block {
	var txs types.Transactions
	if len(headers) > 0 {
		canon := headers[len(headers)-1].BlockHash()
		tx, err := types.MakeBtcAttributesDepositedTx(&canon, headers)
		require.NoError(h.t, err)
		txs = types.Transactions{types.NewTx(tx)}
	}
	hdr := &types.Header{
		ParentHash: parent.Hash(),
		Number:     new(big.Int).Add(parent.Number, common.Big1),
		Time:       time,
		Difficulty: common.Big1,
	}
	return types.NewBlockWithHeader(hdr).WithBody(types.Body{Transactions: txs})
}

// commit writes the block as the new canonical disk head and applies its hVM state transition.
func (h *hvmRollbackHarness) commit(headers []wire.BlockHeader, time uint64) *types.Block {
	b := h.block(h.head, headers, time)
	db := h.chain.db
	rawdb.WriteBlock(db, b)
	rawdb.WriteCanonicalHash(db, b.Hash(), b.NumberU64())
	rawdb.WriteHeadBlockHash(db, b.Hash())
	rawdb.WriteHeadHeaderHash(db, b.Hash())
	h.chain.hc.SetCurrentHeader(b.Header())
	h.chain.currentBlock.Store(b.Header())
	require.NoError(h.t, h.chain.applyHvmHeaderConsensusUpdate(b.Header(), false, false))
	h.head = b.Header()
	return b
}

func (h *hvmRollbackHarness) next() uint64 { return h.head.Time + 1 }

// phantom applies a block on top of parent to TBC only (via the holding pen, which a chained phantom needs
// to find its phantom parent). Call evictPhantoms once the lost chain is built so — as after an unclean
// shutdown — TBC's upstream state id references a block the EVM database does not have.
func (h *hvmRollbackHarness) phantom(parent *types.Header, headers []wire.BlockHeader) *types.Block {
	b := h.block(parent, headers, parent.Time+1)
	key := b.Hash().String()
	h.chain.tempBlocks[key] = b
	h.chain.tempHeaders[key] = b.Header()
	require.NoError(h.t, h.chain.applyHvmHeaderConsensusUpdate(b.Header(), false, false))
	return b
}

func (h *hvmRollbackHarness) evictPhantoms(bs ...*types.Block) {
	for _, b := range bs {
		delete(h.chain.tempBlocks, b.Hash().String())
		delete(h.chain.tempHeaders, b.Hash().String())
		require.Nil(h.t, h.chain.GetHeaderByHash(b.Hash()), "precondition: phantom block is not in the EVM DB")
	}
}

func (h *hvmRollbackHarness) stateId() common.Hash {
	sid, err := h.chain.tbcHeaderNode.UpstreamStateId(h.chain.ctx)
	require.NoError(h.t, err)
	return common.Hash(*sid)
}

func (h *hvmRollbackHarness) btcTip() chainhash.Hash {
	_, best, err := h.chain.tbcHeaderNode.BlockHeaderBest(h.chain.ctx)
	require.NoError(h.t, err)
	return best.BlockHash()
}

func (h *hvmRollbackHarness) requirePresent(hs []wire.BlockHeader, present bool) {
	for _, hdr := range hs {
		_, _, err := h.chain.tbcHeaderNode.BlockHeaderByHash(h.chain.ctx, hdr.BlockHash())
		if present {
			require.NoError(h.t, err, "header %s must be present", hdr.BlockHash())
		} else {
			require.Error(h.t, err, "header %s must have been removed", hdr.BlockHash())
		}
	}
}

func lastHash(hs []wire.BlockHeader) chainhash.Hash { return hs[len(hs)-1].BlockHash() }

// buildAnchoredChain: pre-activation block, anchor A1 (a1,a2), plain, anchor A2 (a3,a4), plain, plain(tip).
// The tip is placed more than 24 hours after A2 so that findHvmRollbackAnchor accepts A2 as the anchor.
func (h *hvmRollbackHarness) buildAnchoredChain() (a12, a34 []wire.BlockHeader) {
	a12 = h.mine(h.genesis, 2)
	h.commit(a12, h.hvm0Time)
	h.commit(nil, h.next())
	a34 = h.mine(&a12[1], 2)
	h.commit(a34, h.next())
	h.commit(nil, h.next())
	h.commit(nil, h.next()+24*60*60)
	require.Equal(h.t, h.head.Hash(), h.stateId())
	require.Equal(h.t, lastHash(a34), h.btcTip())
	return a12, a34
}

// The headline case: TBC persisted one (or more) blocks past the EVM tip that extended the BTC tip. Rollback
// must remove exactly those headers, land the state id on the EVM tip, and NOT wipe the store.
func TestHvmRollbackRemovesPhantomHeadersAboveAnchor(t *testing.T) {
	h := newHvmRollbackHarness(t)
	a12, a34 := h.buildAnchoredChain()

	// Sentinel: a non-canonical sibling of a2 that only survives if the store is not wiped + rebuilt.
	sentinel := h.mine(&a12[0], 1)
	_, _, _, _, err := h.chain.tbcHeaderNode.AddExternalHeaders(h.chain.ctx, &wire.MsgHeaders{
		Headers: []*wire.BlockHeader{&sentinel[0]}}, h.head.Hash().Bytes())
	require.NoError(t, err)
	require.Equal(t, lastHash(a34), h.btcTip(), "precondition: sentinel is not canonical")

	// Two lost blocks, each extending the BTC tip.
	p56 := h.mine(&a34[1], 2)
	x1 := h.phantom(h.head, p56)
	p7 := h.mine(&p56[1], 1)
	x2 := h.phantom(x1.Header(), p7)
	h.evictPhantoms(x1, x2)
	require.Equal(t, x2.Hash(), h.stateId())
	require.Equal(t, lastHash(p7), h.btcTip())

	require.True(t, h.chain.rollbackHvmHeaderStateToConfirmedAnchor())

	require.Equal(t, h.head.Hash(), h.stateId(), "state id lands on the EVM tip")
	require.Equal(t, lastHash(a34), h.btcTip(), "BTC tip is the anchor's claimed canonical tip")
	h.requirePresent(append(append([]wire.BlockHeader{}, a12...), a34...), true)
	h.requirePresent(append(append([]wire.BlockHeader{}, p56...), p7...), false)
	h.requirePresent(sentinel, true) // store was rewound, not wiped

	// The chain keeps working: the next real block re-adds the formerly-phantom headers cleanly.
	h.commit(p56, h.next())
	require.Equal(t, lastHash(p56), h.btcTip())
}

// A lost block that carried no BTC headers: nothing to remove, only the state id moves back to the tip.
func TestHvmRollbackHeaderlessPhantom(t *testing.T) {
	h := newHvmRollbackHarness(t)
	_, a34 := h.buildAnchoredChain()
	x := h.phantom(h.head, nil)
	h.evictPhantoms(x)
	require.Equal(t, x.Hash(), h.stateId())

	require.True(t, h.chain.rollbackHvmHeaderStateToConfirmedAnchor())
	require.Equal(t, h.head.Hash(), h.stateId())
	require.Equal(t, lastHash(a34), h.btcTip())
}

// No BtcAttr tx since activation: the anchor is the hVM genesis state and the replay walks from activation.
func TestHvmRollbackToHvmGenesisAnchor(t *testing.T) {
	h := newHvmRollbackHarness(t)
	h.commit(nil, h.hvm0Time)
	h.commit(nil, h.next())
	p := h.mine(h.genesis, 3)
	h.evictPhantoms(h.phantom(h.head, p))

	require.True(t, h.chain.rollbackHvmHeaderStateToConfirmedAnchor())
	require.Equal(t, h.head.Hash(), h.stateId())
	require.Equal(t, h.genesis.BlockHash(), h.btcTip())
	h.requirePresent(p, false)
}

// A lost block reorged the lightweight BTC view to a branch forking BELOW the anchor's tip, so the anchor tip
// is not an ancestor of TBC's tip. Rollback must refuse (leaving the store untouched) and the full restore
// must still produce the correct state.
func TestHvmRollbackRefusesWhenPhantomForkedBelowAnchor(t *testing.T) {
	h := newHvmRollbackHarness(t)
	a12, a34 := h.buildAnchoredChain()
	b := h.mine(&a12[1], 3) // b3..b5 off a2: more work than a4
	x := h.phantom(h.head, b)
	h.evictPhantoms(x)
	require.Equal(t, lastHash(b), h.btcTip())

	require.False(t, h.chain.rollbackHvmHeaderStateToConfirmedAnchor())
	require.Equal(t, x.Hash(), h.stateId(), "refused rollback leaves the store untouched")
	require.Equal(t, lastHash(b), h.btcTip())

	h.chain.performFullHvmHeaderStateRestore()
	require.Equal(t, h.head.Hash(), h.stateId())
	require.Equal(t, lastHash(a34), h.btcTip())
}

// Lost blocks hung a side branch off the path that would be removed; TBC refuses to leave it dangling, so
// rollback must refuse (store untouched) rather than leave stray headers behind.
func TestHvmRollbackRefusesDanglingSideBranch(t *testing.T) {
	h := newHvmRollbackHarness(t)
	_, a34 := h.buildAnchoredChain()
	p := h.mine(&a34[1], 2) // p5, p6
	x := h.phantom(h.head, p)
	h.evictPhantoms(x)
	// c6 off p5: equal work to p6, so not canonical. Injected directly (a block claiming it as tip would be
	// rejected by the apply path) — this models any stray header left hanging off the removal path.
	side := h.mine(&p[0], 1)
	_, _, _, _, err := h.chain.tbcHeaderNode.AddExternalHeaders(h.chain.ctx, &wire.MsgHeaders{
		Headers: []*wire.BlockHeader{&side[0]}}, x.Hash().Bytes())
	require.NoError(t, err)
	require.Equal(t, lastHash(p), h.btcTip(), "precondition: side branch is not canonical")

	require.False(t, h.chain.rollbackHvmHeaderStateToConfirmedAnchor())
	require.Equal(t, x.Hash(), h.stateId(), "refused rollback leaves the store untouched")
	h.requirePresent(append(append([]wire.BlockHeader{}, p...), side...), true)
}

// End to end through SetupHvmHeaderNode: restart the lightweight node over the same store with an unknown
// state id; startup must take the rollback path (store not wiped) and land on the EVM tip.
func TestSetupHvmHeaderNodeRollsBackUnknownStateId(t *testing.T) {
	h := newHvmRollbackHarness(t)
	a12, a34 := h.buildAnchoredChain()
	sentinel := h.mine(&a12[0], 1)
	_, _, _, _, err := h.chain.tbcHeaderNode.AddExternalHeaders(h.chain.ctx, &wire.MsgHeaders{
		Headers: []*wire.BlockHeader{&sentinel[0]}}, h.head.Hash().Bytes())
	require.NoError(t, err)
	p := h.mine(&a34[1], 2)
	h.evictPhantoms(h.phantom(h.head, p))

	// Simulate the restart: close the store and boot through the normal startup path.
	require.NoError(t, h.chain.tbcHeaderNode.ExternalHeaderTearDown())
	h.chain.SetupHvmHeaderNode(h.chain.tbcHeaderNodeConfig)

	require.Equal(t, h.head.Hash(), h.stateId())
	require.Equal(t, lastHash(a34), h.btcTip())
	h.requirePresent(p, false)
	h.requirePresent(sentinel, true) // rolled back, not rebuilt from activation
}

// findHvmRollbackAnchor only accepts a BtcAttr-bearing block as the anchor if it is more than 24 hours older
// (by header timestamp) than the EVM tip; newer BtcAttr blocks are skipped. The exact 24h boundary is not
// tested because the implementation compares two separate time.Now() readings there.
func TestFindHvmRollbackAnchorRequiresDayOldBlock(t *testing.T) {
	const day = uint64(24 * 60 * 60)

	t.Run("only recent anchor falls back to hVM genesis", func(t *testing.T) {
		h := newHvmRollbackHarness(t)
		a12 := h.mine(h.genesis, 2)
		h.commit(a12, h.hvm0Time)
		h.commit(nil, h.hvm0Time+day-1) // anchor is 24h-1s older than tip

		anchor, err := h.chain.findHvmRollbackAnchor(h.head)
		require.NoError(t, err)
		require.Nil(t, anchor.block, "anchor younger than 24h must not be used")
		require.Equal(t, h.genesis.BlockHash(), anchor.btcTip)
	})

	t.Run("anchor just over 24h old is returned", func(t *testing.T) {
		h := newHvmRollbackHarness(t)
		a12 := h.mine(h.genesis, 2)
		a1 := h.commit(a12, h.hvm0Time)
		h.commit(nil, h.hvm0Time+day+1) // anchor is 24h+1s older than tip

		anchor, err := h.chain.findHvmRollbackAnchor(h.head)
		require.NoError(t, err)
		require.NotNil(t, anchor.block)
		require.Equal(t, a1.Hash(), anchor.block.Hash())
		require.Equal(t, lastHash(a12), anchor.btcTip)
	})

	t.Run("recent anchor is skipped for an older day-old one", func(t *testing.T) {
		h := newHvmRollbackHarness(t)
		a12 := h.mine(h.genesis, 2)
		a1 := h.commit(a12, h.hvm0Time)
		a34 := h.mine(&a12[1], 2)
		h.commit(a34, h.hvm0Time+day)    // 10s before tip
		h.commit(nil, h.hvm0Time+day+10) // a1 is 24h+10s before tip

		anchor, err := h.chain.findHvmRollbackAnchor(h.head)
		require.NoError(t, err)
		require.NotNil(t, anchor.block)
		require.Equal(t, a1.Hash(), anchor.block.Hash())
		require.Equal(t, lastHash(a12), anchor.btcTip)
	})

	t.Run("newest day-old anchor wins", func(t *testing.T) {
		h := newHvmRollbackHarness(t)
		a12 := h.mine(h.genesis, 2)
		h.commit(a12, h.hvm0Time)
		a34 := h.mine(&a12[1], 2)
		a2 := h.commit(a34, h.hvm0Time+10)
		h.commit(nil, h.hvm0Time+day+100) // both anchors are over 24h before tip

		anchor, err := h.chain.findHvmRollbackAnchor(h.head)
		require.NoError(t, err)
		require.NotNil(t, anchor.block)
		require.Equal(t, a2.Hash(), anchor.block.Hash())
		require.Equal(t, lastHash(a34), anchor.btcTip)
	})
}
