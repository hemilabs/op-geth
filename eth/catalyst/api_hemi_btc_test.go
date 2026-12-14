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

package catalyst

import (
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/stretchr/testify/require"
)

func TestBtcHashesNeedRetry(t *testing.T) {
	present := common.HexToHash("0x01")
	trustedMissing := common.HexToHash("0x02")
	untrustedMissing := common.HexToHash("0x03")

	newStubs := func() (func(common.Hash) bool, func(common.Hash) bool, *[]common.Hash) {
		requested := []common.Hash{}
		request := func(h common.Hash) bool {
			requested = append(requested, h)
			return h == present
		}
		isTrusted := func(h common.Hash) bool { return h == trustedMissing }
		return request, isTrusted, &requested
	}

	cases := []struct {
		name   string
		hashes []common.Hash
		retry  bool
	}{
		{"nothing to request", nil, false},
		{"all present", []common.Hash{present}, false},
		{"trusted missing only", []common.Hash{present, trustedMissing}, false},
		{"untrusted missing", []common.Hash{untrustedMissing}, true},
		{"trusted and untrusted missing", []common.Hash{trustedMissing, untrustedMissing}, true},
		{"untrusted missing first", []common.Hash{untrustedMissing, trustedMissing, present}, true},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			request, isTrusted, requested := newStubs()
			require.Equal(t, c.retry, btcHashesNeedRetry(c.hashes, request, isTrusted))
			// Every hash must still be requested (trusted ones included) so peer fetches keep running.
			require.Equal(t, len(c.hashes), len(*requested))
		})
	}
}
