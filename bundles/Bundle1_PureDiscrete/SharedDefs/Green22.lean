/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #94 — Green's Open Problem 22 (Lower Bound 9)

Unconditional pure-discrete Lean 4.36 proof of `Green22.green_22.variants.lower_nine` from
`FormalConjectures/GreensOpenProblems/22.lean`:

  `theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →`
  `  ∀ N : ℕ, (∀ c : Finset.Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N`

Proof: apply the hypothesis to the constant coloring taking value `⟨0, Nat.pos_of_ne_zero hr⟩`;
unpack `x, y` with `3 ≤ x`, `3 ≤ y`, and `x * y ∈ Finset.Icc 1 N`, and conclude
`9 = 3 * 3 ≤ x * y ≤ N`.
-/

open Finset

namespace Green22

/--
The monochromatic sum-product property: a colouring $c$ of $\{1, \ldots, N\}$ has a pair $(x, y)$
with $x, y \geq 3$ such that $x + y$ and $xy$ are both in $\{1, \ldots, N\}$ and receive the same
colour.
-/
def HasMonochromaticSumProduct (N : ℕ) (r : ℕ) (coloring : Icc 1 N → Fin r) : Prop :=
  ∃ x y : ℕ, 3 ≤ x ∧ 3 ≤ y ∧
    ∃ h_sum : x + y ∈ Icc 1 N, ∃ h_prod : x * y ∈ Icc 1 N,
      coloring ⟨x + y, h_sum⟩ = coloring ⟨x * y, h_prod⟩
end Green22
