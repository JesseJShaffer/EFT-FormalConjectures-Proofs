/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import SharedDefs.Erdos1084

set_option autoImplicit false

section
open scoped ENNReal Finset
open Finset Metric Real
open scoped EuclideanGeometry
variable {n : ℕ}
namespace Erdos1084

theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  sorry

end Erdos1084
end
