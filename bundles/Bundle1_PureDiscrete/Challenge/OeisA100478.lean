/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SharedDefs.OeisA100478

set_option autoImplicit false

section
open scoped Nat.Prime
namespace OeisA100478

theorem conjecture:
  ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ),
  ∀ᶠ n in Filter.atTop, aGeneral v n = c := by
  sorry

end OeisA100478
end
