/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import SharedDefs.Erdos291

set_option autoImplicit false

section
open Nat Finset Set
namespace Erdos291

theorem erdos_291.parts.ii :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  sorry

end Erdos291
end
