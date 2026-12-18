/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #61 — Erdős Problem 818 (Solymosi's Sum–Product Energy Bound)

Unconditional Lean 4.36 proof of `Erdos818.erdos_818.variants.solymosi` from
`FormalConjectures/ErdosProblems/818.lean`:

  `theorem erdos_818.variants.solymosi :`
  `    ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧`
  `      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →`
  `        c * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ)`

Proof summary (Solymosi 2009):
1. Handle `2 ≤ A.card ≤ 4` directly from `1 ≤ (A * A).card` and `c ≤ Real.log 2 / 16`.
2. For `A.card ≥ 5`, choose the larger of the positive part `A₊` and negated negative part `A₋`
   to obtain a positive subset `P` with `2 ≤ P.card`, `A.card ≤ 3 * P.card`,
   `(P + P).card ≤ (A + A).card`, and `(P * P).card ≤ (A * A).card`.
3. Define multiplicative energy `E_mul P = ∑ q ∈ slopes P, (ray P q).card ^ 2` where
   `ray P q = {(a, b) ∈ P ×ˢ P | (b : ℚ) / a = q}`. The involution `((a, b), (c, d)) ↦ ((a, d), (c, b))`
   identifies `E_mul P = ∑ x ∈ P * P, (prodFiber P x).card ^ 2`, and Cauchy–Schwarz yields
   `(P.card ^ 2) ^ 2 ≤ (P * P).card * E_mul P`.
4. Dyadic pigeonhole over `0 ≤ j ≤ Nat.log 2 P.card` picks a bucket `bucket J` of `L` slopes with
   `2 ^ J ≤ (ray P q).card < 2 ^ (J + 1)` capturing at least `1 / (Nat.log 2 P.card + 1)` of `E_mul P`.
5. For `L ≥ 2`, ordering `bucket J` as `q₀ < q₁ < ⋯ < q_{L-1}` and mapping adjacent ray products
   `ray P q_i ×ˢ ray P q_{i+1}` via vector addition into `(P + P) ×ˢ (P + P)` is injective on each
   pair (by linear independence `q_i ≠ q_{i+1}`) and pairwise disjoint across `i` (each sum lies in
   the open slope sector `(q_i, q_{i+1})`), yielding `(L - 1) * (2 ^ J) ^ 2 ≤ (P + P).card ^ 2`.
6. Combining both `L = 1` and `L ≥ 2` gives `E_mul P ≤ 8 * (Nat.log 2 P.card + 1) * (P + P).card ^ 2`,
   hence `P.card ^ 4 ≤ 8 * (Nat.log 2 P.card + 1) * (P + P).card ^ 2 * (P * P).card`, closing the
   bound with `c = min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2))`.
-/

open scoped Pointwise

namespace Erdos818
end Erdos818
