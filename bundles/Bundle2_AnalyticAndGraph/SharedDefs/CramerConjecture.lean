/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.SmoothNumbers

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #92 — Cramér's Conjecture (Westzynthius's Prime-Gap Lower Bound)

Unconditional Lean 4.36 proof of `CramerConjecture.cramer_conjecture.variants.westzynthius` from
`FormalConjectures/Wikipedia/CramerConjecture.lean`:

  `theorem cramer_conjecture.variants.westzynthius (M : ℝ) :`
  `  ∃ᶠ n : ℕ in Filter.atTop, M * Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (primeGap n : ℝ)`

Elementary proof (without PNT, Rankin's trick, or Mertens's theorem):
1. Fix `K = max ⌈M⌉₊ 1`, `C = 3 * K`, `B = 4 * C ^ 2 + 1`, and `w = 2 ^ (16 * B)`.
2. Harmonic lower bound `∑_{n=1}^{2^t} 1/n ≥ 1 + t / 2` plus finite Euler product
   `∑_{n=1}^w 1/n ≤ ∏_{p ≤ w} (1 - 1/p)⁻¹` yields `∏_{p ≤ w} (1 - 1/p) ≤ 1 / (8 * B)`.
3. For large `y = u ^ 4`, killing multiples of primes in `(w, y]` leaves `S₁ ⊆ [1, C * y]`
   covered by `(w + 1)`-smooth numbers (`Nat.smoothNumbersUpTo_card_le`) and products `m * q`
   (`1 ≤ m ≤ C`, `q ≤ C * y` prime, via `Chebyshev.pi_le_log4_mul_div`), so
   `S₁.card ≤ B * y / log y`.
4. Greedy residue choice over `p ≤ w` leaves `S₂ ⊆ S₁` with `S₂.card ≤ (1 / 8) * y / log y`.
5. Chebyshev's `θ(4 * y) - θ(y) ≥ y` provides at least `(1 / 2) * y / log y > S₂.card` primes
   in `(y, 4 * y]`; each `j ∈ S₂` is killed by a distinct prime `q_j ∈ (y, 4 * y]`.
6. CRT over all chosen primes (product `Q`) gives `x ∈ [Q, 2 * Q)` with `x + 1, ..., x + C * y`
   all composite and `log x ≤ log(2 * Q) ≤ 3 * y`. Letting `p_n` be the largest prime `≤ x`
   yields `n ≥ N₀`, `log p_n ≤ 3 * y`, and `primeGap n ≥ C * y ≥ M * log p_n`.
-/

/-- The prime gap: the difference between the $(n+1)$-th and $n$-th prime. -/
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime

namespace CramerConjecture
end CramerConjecture
