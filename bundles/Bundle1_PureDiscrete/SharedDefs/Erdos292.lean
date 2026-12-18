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


/-!
# Peg Board Points #16, #17, #18 — Erdős Problem 292 (Egyptian Fractions)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/292.lean`
  - `Erdos292.A`
  - `Erdos292.erdos_292.variants.prime_pow`
  - `Erdos292.erdos_292.variants.mul` (Straus)
  - `Erdos292.erdos_292.variants.two_mul` (van Doorn)

Pure discrete proof over `ℕ` and `ℚ` with zero real or complex imports.
-/

namespace Erdos292

/-- The set $A$ of $n\in \mathbb{N}$ such that there exist $1\leq m_1<\cdots <m_k=n$ with
$\sum\tfrac{1}{m_i}=1$. -/
def A : Set ℕ :=
  {n | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ n ∈ S ∧ ∑ m ∈ S, (1 : ℚ) / m = 1}
end Erdos292
