/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Wilson
import SharedDefs.OeisA226163

set_option autoImplicit false

section
open Matrix Polynomial
namespace OeisA226163

theorem conjecture (n : ℕ) (hn : 2 ≤ n) :
    a n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3 := by
  sorry

end OeisA226163
end
