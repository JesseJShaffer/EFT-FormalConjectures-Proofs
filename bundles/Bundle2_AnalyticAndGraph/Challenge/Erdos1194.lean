/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SharedDefs.Erdos1194

set_option autoImplicit false

section
open scoped Classical
open Filter Real
open Filter
namespace Erdos1194

theorem erdos_1194.variants.limsup_eq_top :
    ∀ A : Set ℕ, IsPerfectDifferenceSetInt A → ∀ C : ℝ, HasLargeElement A (fun n ↦ C * n) := by
  sorry

end Erdos1194
end
