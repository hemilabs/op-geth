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

package vm

import (
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/stretchr/testify/require"
)

// noopHVMPrecompile is a harmless stand-in registered as an hVM precompile for the sentinel tests.
type noopHVMPrecompile struct{}

func (noopHVMPrecompile) RequiredGas([]byte) uint64               { return 100 }
func (noopHVMPrecompile) Run([]byte, common.Hash) ([]byte, error) { return []byte{0x01}, nil }
func (noopHVMPrecompile) Name() string                            { return "noop-hvm-test" }

// Config.HvmPrecompileCalled backs --trust-btc-block-testnet3: block import accepts a block executed against
// held-back full TBC indexers only if this stays false. It must flip on any hVM precompile dispatch.
func TestHvmPrecompileCalledSetOnHVMPrecompile(t *testing.T) {
	p := noopHVMPrecompile{}
	hvmPrecompileSet[p] = struct{}{}
	defer delete(hvmPrecompileSet, p)

	var called bool
	evm := &EVM{Config: Config{HvmPrecompileCalled: &called}}
	_, _, err := evm.runPrecompile(p, nil, 100_000)
	require.NoError(t, err)
	require.True(t, called, "an hVM precompile call must set HvmPrecompileCalled")
}

// The sentinel counts the call even when the precompile fails (here: out of gas), since the block still
// attempted to read hVM state.
func TestHvmPrecompileCalledSetEvenWhenCallFails(t *testing.T) {
	p := noopHVMPrecompile{}
	hvmPrecompileSet[p] = struct{}{}
	defer delete(hvmPrecompileSet, p)

	var called bool
	evm := &EVM{Config: Config{HvmPrecompileCalled: &called}}
	_, _, err := evm.runPrecompile(p, nil, 1) // less than RequiredGas
	require.ErrorIs(t, err, ErrOutOfGas)
	require.True(t, called, "a failed hVM precompile call must still set HvmPrecompileCalled")
}

// A standard precompile must not trip the sentinel, otherwise every block using e.g. ecrecover would be
// deferred under --trust-btc-block-testnet3.
func TestHvmPrecompileCalledNotSetOnStandardPrecompile(t *testing.T) {
	var called bool
	evm := &EVM{Config: Config{HvmPrecompileCalled: &called}}
	_, _, _ = evm.runPrecompile(&ecrecover{}, make([]byte, 128), 100_000)
	require.False(t, called, "a non-hVM precompile must not set HvmPrecompileCalled")
}

// With the sentinel unset (the default for every EVM outside the trusted-skip import path), hVM precompile
// dispatch behaves as before and does not dereference a nil pointer.
func TestHvmPrecompileCalledNilIsNoop(t *testing.T) {
	p := noopHVMPrecompile{}
	hvmPrecompileSet[p] = struct{}{}
	defer delete(hvmPrecompileSet, p)

	evm := &EVM{}
	require.NotPanics(t, func() { _, _, _ = evm.runPrecompile(p, nil, 100_000) })
}
