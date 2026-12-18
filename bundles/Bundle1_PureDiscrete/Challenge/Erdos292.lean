/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SharedDefs.Erdos292

set_option autoImplicit false

section
namespace Erdos292

theorem erdos_292.variants.mul : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := by
  sorry

end Erdos292
end

section
namespace Erdos292

theorem erdos_292.variants.prime_pow : ∀ n ∈ A, ¬ IsPrimePow n := by
  sorry

end Erdos292
end

section
namespace Erdos292

theorem erdos_292.variants.two_mul : ∀ n ∈ A, 1 < n → 2 * n ∈ A := by
  sorry

end Erdos292
end
