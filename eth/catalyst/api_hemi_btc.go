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
	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/log"
)

// btcHashesNeedRetry requests each BTC block hash referenced by a BtcAttributesDeposited tx (request returns
// whether the full TBC node already has the full block, and otherwise starts a peer fetch) and reports whether
// forkchoiceUpdated must ask the caller to retry because at least one of them is missing.
//
// A missing block for which isTrusted returns true (--trust-btc-block-testnet3) does not force a retry: the
// peer fetch still runs so the full TBC node can catch up, and ProcessBlock remains the safety net, deferring
// any Hemi block that calls an hVM precompile while the full TBC indexers are held behind that block.
// Every hash is requested, even after a retry is already needed, so all fetches start in one pass.
func btcHashesNeedRetry(hashes []common.Hash, request func(common.Hash) bool, isTrusted func(common.Hash) bool) bool {
	retryNeeded := false
	for _, hash := range hashes {
		if request(hash) {
			continue
		}
		if isTrusted(hash) {
			log.Warn("BTC block missing from full TBC node is trusted via --trust-btc-block-testnet3; "+
				"not blocking payload build on it", "hash", hash)
			continue
		}

		log.Warn("found missing bitcoin block hash that is not trusted, will retry", "hash", hash)

		retryNeeded = true
	}
	return retryNeeded
}
