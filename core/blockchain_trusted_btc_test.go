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

package core

import (
	"errors"
	"math/big"
	"testing"

	"github.com/btcsuite/btcd/chaincfg/chainhash"
	"github.com/btcsuite/btcd/wire"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/params"
	"github.com/stretchr/testify/require"
)

func trustedTestHeader(nonce uint32) wire.BlockHeader {
	return wire.BlockHeader{Version: 1, Nonce: nonce}
}

func TestAllMissingBtcBlocksTrusted(t *testing.T) {
	h1, h2, h3 := trustedTestHeader(1), trustedTestHeader(2), trustedTestHeader(3)
	trusted := map[chainhash.Hash]struct{}{
		h1.BlockHash(): {},
		h2.BlockHash(): {},
	}

	require.True(t, allMissingBtcBlocksTrusted([]wire.BlockHeader{h1}, trusted))
	require.True(t, allMissingBtcBlocksTrusted([]wire.BlockHeader{h1, h2}, trusted))
	require.False(t, allMissingBtcBlocksTrusted([]wire.BlockHeader{h1, h3}, trusted),
		"one untrusted missing block must keep the normal defer behavior")
	require.False(t, allMissingBtcBlocksTrusted([]wire.BlockHeader{h3}, trusted))
	require.False(t, allMissingBtcBlocksTrusted(nil, trusted), "nothing missing is not a trusted skip")
	require.False(t, allMissingBtcBlocksTrusted([]wire.BlockHeader{h1}, nil), "flag unset trusts nothing")
}

// The trusted-missing skip must only ever act on Hemi testnet, in archive mode, with a non-empty list.
func TestTrustedMissingBtcBlocksEnabled(t *testing.T) {
	h := trustedTestHeader(1)
	trusted := map[chainhash.Hash]struct{}{h.BlockHash(): {}}
	hemiTestnet := &params.ChainConfig{ChainID: new(big.Int).SetUint64(params.HemiTestnetChainID)}
	otherChain := &params.ChainConfig{ChainID: big.NewInt(43111)}

	newBC := func(cc *params.ChainConfig, archive bool, set map[chainhash.Hash]struct{}) *BlockChain {
		return &BlockChain{chainConfig: cc, cfg: &BlockChainConfig{ArchiveMode: archive, TrustedMissingBtcBlocks: set}}
	}

	require.True(t, newBC(hemiTestnet, true, trusted).trustedMissingBtcBlocksEnabled())
	require.False(t, newBC(otherChain, true, trusted).trustedMissingBtcBlocksEnabled(), "non-Hemi-testnet chain")
	require.False(t, newBC(&params.ChainConfig{}, true, trusted).trustedMissingBtcBlocksEnabled(), "nil chain ID")
	require.False(t, newBC(hemiTestnet, false, trusted).trustedMissingBtcBlocksEnabled(), "not archive mode")
	require.False(t, newBC(hemiTestnet, true, nil).trustedMissingBtcBlocksEnabled(), "no trusted list")
}

// The trusted sentinel must still look like the ordinary missing-full-block error to every existing
// handler (set-head paths, engine API), so only processBlock changes behavior.
func TestErrFullTBCMissingOnlyTrustedBlocksWraps(t *testing.T) {
	require.True(t, errors.Is(errFullTBCMissingOnlyTrustedBlocks, consensus.ErrFullTBCMissingFullBTCBlock))
	require.True(t, isHvmFullNodeBehind(errFullTBCMissingOnlyTrustedBlocks))
	require.False(t, errors.Is(consensus.ErrFullTBCMissingFullBTCBlock, errFullTBCMissingOnlyTrustedBlocks),
		"a plain missing-full-block error must never be mistaken for the trusted skip")
}

// IsTrustedMissingBtcBlock (used by the engine API forkchoiceUpdated gate) must apply the same gating as the
// ProcessBlock skip and only report listed hashes.
func TestIsTrustedMissingBtcBlock(t *testing.T) {
	listed, unlisted := trustedTestHeader(1), trustedTestHeader(2)
	trusted := map[chainhash.Hash]struct{}{listed.BlockHash(): {}}
	hemiTestnet := &params.ChainConfig{ChainID: new(big.Int).SetUint64(params.HemiTestnetChainID)}
	otherChain := &params.ChainConfig{ChainID: big.NewInt(43111)}

	newBC := func(cc *params.ChainConfig, archive bool, set map[chainhash.Hash]struct{}) *BlockChain {
		return &BlockChain{chainConfig: cc, cfg: &BlockChainConfig{ArchiveMode: archive, TrustedMissingBtcBlocks: set}}
	}

	require.True(t, newBC(hemiTestnet, true, trusted).IsTrustedMissingBtcBlock(listed.BlockHash()))
	require.False(t, newBC(hemiTestnet, true, trusted).IsTrustedMissingBtcBlock(unlisted.BlockHash()), "unlisted hash")
	require.False(t, newBC(hemiTestnet, false, trusted).IsTrustedMissingBtcBlock(listed.BlockHash()), "not archive mode")
	require.False(t, newBC(otherChain, true, trusted).IsTrustedMissingBtcBlock(listed.BlockHash()), "non-Hemi-testnet chain")
	require.False(t, newBC(hemiTestnet, true, nil).IsTrustedMissingBtcBlock(listed.BlockHash()), "no trusted list")
}
