/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SharedDefs.RamseyNumbers

set_option autoImplicit false

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_three_three : R(3, 3) = 6 := by
  sorry

end RamseyNumbers
end

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_three_four : R(3, 4) = 9 := by
  sorry

end RamseyNumbers
end

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_three_five : R(3, 5) = 14 := by
  sorry

end RamseyNumbers
end

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_four_four : R(4, 4) = 18 := by
  sorry

end RamseyNumbers
end
