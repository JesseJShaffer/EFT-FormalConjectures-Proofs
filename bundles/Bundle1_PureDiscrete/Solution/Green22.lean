/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Order.Interval.Finset.Nat
public import SharedDefs.Green22

set_option autoImplicit false

@[expose] public section

open Finset
namespace Green22

/--
Since $x, y \geq 3$, we must have $xy \geq 9$, so every $N$ such that all $r$-colourings of
$\{1, \ldots, N\}$ have the monochromatic sum-product property is at least $9$.
-/
theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →
    ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  intro r hr N hN
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨x, y, hx, hy, _, hprod, _⟩ := hN (fun _ => ⟨0, hrpos⟩)
  have hle : x * y ≤ N := (Finset.mem_Icc.mp hprod).2
  exact (Nat.mul_le_mul hx hy).trans hle

end Green22
