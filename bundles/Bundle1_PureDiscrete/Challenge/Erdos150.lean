/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import SharedDefs.Erdos150

set_option autoImplicit false

section
namespace Erdos150

theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  sorry

end Erdos150
end

section
namespace Erdos150

theorem erdos_150.variants.erdos_nesetril :
    ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m := by
  sorry

end Erdos150
end
