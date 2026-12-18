/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #88 — Erdős Problem 1148 (Weaker Bound `n + 2 √n`)

Unconditional Lean 4.36 proof of `Erdos1148.erdos_1148.variants.weaker` from
`FormalConjectures/ErdosProblems/1148.lean`:

  `theorem erdos_1148.variants.weaker : ∀ n, erdos_1148_weaker_prop n`

Proof: let `m = Nat.sqrt n` and `r = n - m ^ 2 ≤ 2 * m`.
- If `r = 0`: take `(m, 0, 0)`.
- If `r = 2 * k + 1`: then `k + 1 ≤ m`; take `(m, k + 1, k)`.
- If `r = 2 * k` with `k ≥ 1`: let `d = m - k`; take `(m + 1, d, d + 1)`.
  Then `n + (d + 1) ^ 2 = (m + 1) ^ 2 + d ^ 2`, `d ≤ d + 1 ≤ m`, and
  `(m + 1) ^ 2 ≤ n + 2 * m - 1 < n + 2 * Real.sqrt n`.
-/

namespace Erdos1148

/--
The weaker property: $n = x^2 + y^2 - z^2$ such that $\max(x^2, y^2, z^2) \leq n + 2\sqrt{n}$.
-/
def erdos_1148_weaker_prop (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 - z ^ 2 ∧
    (x ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (y ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n ∧
    (z ^ 2 : ℝ) ≤ n + 2 * Real.sqrt n
end Erdos1148
