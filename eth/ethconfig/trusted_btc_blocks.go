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
	"fmt"
	"strings"

	"github.com/btcsuite/btcd/chaincfg/chainhash"
)

// TrustedMissingBtcBlocksNetwork is the only Bitcoin network --trust-btc-block-testnet3 may be used with.
const TrustedMissingBtcBlocksNetwork = "testnet3"

// SplitTrustedMissingBtcBlocks splits the comma-separated --trust-btc-block-testnet3 value into trimmed,
// non-empty entries. It does not validate them; see ParseTrustedMissingBtcBlocksTestnet3.
func SplitTrustedMissingBtcBlocks(list string) []string {
	var out []string
	for _, s := range strings.Split(list, ",") {
		if s = strings.TrimSpace(s); s != "" {
			out = append(out, s)
		}
	}
	return out
}

// ParseTrustedMissingBtcBlocksTestnet3 validates the trusted-missing BTC block hashes and returns them as a
// set. Hashes are in Bitcoin display (big-endian) hex, the same form TBC logs via BlockHash().String().
// A non-empty list is rejected unless network is testnet3. An empty list returns a nil set and no error.
func ParseTrustedMissingBtcBlocksTestnet3(hashes []string, network string) (map[chainhash.Hash]struct{}, error) {
	if len(hashes) == 0 {
		return nil, nil
	}
	if network != TrustedMissingBtcBlocksNetwork {
		return nil, fmt.Errorf("trusted missing BTC blocks are only supported on Bitcoin %s, but the TBC "+
			"network is %q", TrustedMissingBtcBlocksNetwork, network)
	}
	set := make(map[chainhash.Hash]struct{}, len(hashes))
	for _, s := range hashes {
		s = strings.TrimSpace(s)
		// chainhash.NewHashFromStr accepts short strings (zero-padding them); require a full hash so a
		// truncated paste can't silently trust an unrelated block.
		if len(s) != chainhash.MaxHashStringSize {
			return nil, fmt.Errorf("invalid BTC block hash %q: want %d hex characters, got %d",
				s, chainhash.MaxHashStringSize, len(s))
		}
		h, err := chainhash.NewHashFromStr(s)
		if err != nil {
			return nil, fmt.Errorf("invalid BTC block hash %q: %w", s, err)
		}
		set[*h] = struct{}{}
	}
	return set, nil
}
