// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

package viper.silicon

import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.state.terms.Term

package object debugger {
  type AnyDebugNode = DebugNode[_]
  // These are constructors which are used in decider.assume, where terms are later attached to DebugAssumptions
  type PreDebugAssumption = Term => DebugAssumptionNode[_]
  type PreDebugGroup = InsertionOrderedSet[DebugNode[_]] => DebugGroupNode[_]
}
