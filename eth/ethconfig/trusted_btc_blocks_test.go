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

package ethconfig

import (
	"testing"

	"github.com/btcsuite/btcd/chaincfg/chainhash"
	"github.com/stretchr/testify/require"
)

const (
	trustedHashA = "000000000000000a6f8a2a4f1a4f5c0d6a3b0f1e2d3c4b5a69788796a5b4c3d2"
	trustedHashB = "00000000000000162e8f7a5c4b3a291807f6e5d4c3b2a1908f7e6d5c4b3a2918"
)

func TestSplitTrustedMissingBtcBlocks(t *testing.T) {
	require.Nil(t, SplitTrustedMissingBtcBlocks(""))
	require.Nil(t, SplitTrustedMissingBtcBlocks(" , ,"))
	require.Equal(t, []string{trustedHashA, trustedHashB},
		SplitTrustedMissingBtcBlocks(" "+trustedHashA+" ,"+trustedHashB+",,"))
}

func TestParseTrustedMissingBtcBlocksTestnet3(t *testing.T) {
	set, err := ParseTrustedMissingBtcBlocksTestnet3([]string{trustedHashA, trustedHashB}, "testnet3")
	require.NoError(t, err)
	require.Len(t, set, 2)

	// Hashes are parsed in Bitcoin display order, so the set key's String() round-trips the input.
	want, err := chainhash.NewHashFromStr(trustedHashA)
	require.NoError(t, err)
	_, ok := set[*want]
	require.True(t, ok)
	require.Equal(t, trustedHashA, want.String())
}

func TestParseTrustedMissingBtcBlocksEmpty(t *testing.T) {
	// Empty list is valid on any network: the feature is simply off.
	set, err := ParseTrustedMissingBtcBlocksTestnet3(nil, "mainnet")
	require.NoError(t, err)
	require.Nil(t, set)
}

func TestParseTrustedMissingBtcBlocksRejectsNonTestnet3(t *testing.T) {
	_, err := ParseTrustedMissingBtcBlocksTestnet3([]string{trustedHashA}, "mainnet")
	require.Error(t, err)
	_, err = ParseTrustedMissingBtcBlocksTestnet3([]string{trustedHashA}, "testnet4")
	require.Error(t, err)
}

func TestParseTrustedMissingBtcBlocksRejectsBadHashes(t *testing.T) {
	for _, bad := range []string{
		"00000000000000",        // truncated (chainhash alone would zero-pad and accept it)
		trustedHashA + "00",     // too long
		"zz" + trustedHashA[2:], // non-hex
	} {
		_, err := ParseTrustedMissingBtcBlocksTestnet3([]string{bad}, "testnet3")
		require.Errorf(t, err, "expected %q to be rejected", bad)
	}
}
