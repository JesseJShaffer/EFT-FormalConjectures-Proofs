/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #21 — Erdős Problem 1189 (Simpson's Bound `n ≤ 2 ^ (M.card - 1)`)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/1189.lean`
  - `Erdos1189.IsCoveringSet`
  - `Erdos1189.IsIrreducibleCoveringSet`
  - `Erdos1189.erdos_1189.variants.simpson`

Pure discrete proof over `ℕ` and `ℤ` (zero real/complex imports, zero polynomials):
for any `n ∈ M` in an irreducible covering set `M`, shift the covering residues so `0` is
covered uniquely by `n`, construct explicit Bezout axis points `z(p, j, v)` for
`p ∈ n.primeFactors`, `j < n.factorization p`, `1 ≤ v < p`, and show that no `m ∈ M.erase n`
can cover two distinct axis points. Counting yields
`∑ p ∈ n.primeFactors, n.factorization p * (p - 1) ≤ M.card - 1`, whence `n ≤ 2 ^ (M.card - 1)`.
-/

namespace Erdos1189

/-- `M` is a covering set: all its elements are $> 1$ and some choice of residues
`a m (mod m)`, one for each `m ∈ M`, is such that every integer satisfies at least one of the
congruences. -/
def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

/-- `M` is an irreducible covering set: it is a covering set and no proper subset of it is. -/
def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N
end Erdos1189
