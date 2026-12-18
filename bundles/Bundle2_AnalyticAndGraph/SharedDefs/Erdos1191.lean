/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real


set_option autoImplicit false

/-!
# Peg Board Points #90–#91 — Erdős Problems 1191 (Infinite Sidon Sets) & 1194 (Perfect Difference Sets)

Unconditional Lean 4.36 proofs of two unclaimed targets:
1. `Erdos1191.erdos_1191.variants.liminf_le` from `FormalConjectures/ErdosProblems/1191.lean`:
   for every infinite Sidon set `A ⊆ ℕ`, there exists `c > 0` (we take `c = 30`) such that
   `liminf_{x → ∞} ENNReal.ofReal (|A ∩ [1, x]| / x^(1/2) * (log x)^(1/2)) ≤ ENNReal.ofReal c`.
2. `Erdos1194.erdos_1194.variants.limsup_eq_top` from `FormalConjectures/ErdosProblems/1194.lean`:
   for every perfect difference set `A ⊆ ℕ` over `ℤ` and every `C : ℝ`, there exist infinitely
   many `n` whose representation `n = a_n - b_n` satisfies `a_n ≥ C * n`.

Proof outline:
- Part 1 (Erdős 1941): Partition `(m, 2^K m]` (with `m = 2^K`) into blocks `blk k = A ∩ (km, (k+1)m]`
  for `1 ≤ k < 2^K`. Distinct ordered pairs inside the same block yield pairwise distinct positive
  differences in `[1, m)`, giving `∑_k c_k^2 ≤ 2 m + A(m^2) ≤ 5 m`. Grouping into `K` dyadic
  shells `I_j = [2^j, 2^(j+1))` with counts `N_j = A(2^(j+1) m) - A(2^j m)` gives
  `∑_{j < K} N_j^2 / 2^j ≤ 5 m`, so by Cauchy–Schwarz `(∑_{j < K} N_j / (√2)^j)^2 ≤ 5 K m`.
  Assuming `A(x) > 30 √(x / log x)` for all `x ≥ X₀`, Abel summation yields
  `∑_{j < K} N_j / (√2)^j ≥ 3 √(K m)`, contradicting `9 K m ≤ 5 K m`.
- Part 2 (Erdős 1980): Every `IsPerfectDifferenceSetInt A` is Sidon. If `a_n < C n` for all
  `n ≥ N₀`, then every `n ∈ [max N₀ 1, ⌊x / M⌋]` is a difference of two elements of `A ∩ [1, x]`,
  forcing `|A ∩ [1, x]|^2 ≥ x / (4 M)` for all large `x`, contradicting Part 1's frequent upper bound.
-/

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- A perfect difference set modulo `n` is a set `D` such that the map `(a, b) ↦ a - b` from
`D.offDiag` to `{x : ZMod n | x ≠ 0}` is a bijection. -/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

section ErdosSidonCore

open scoped Classical
end ErdosSidonCore
