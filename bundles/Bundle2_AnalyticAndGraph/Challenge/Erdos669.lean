/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import SharedDefs.Erdos669

set_option autoImplicit false

section
open scoped EuclideanGeometry
namespace Erdos669

theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  sorry

end Erdos669
end
