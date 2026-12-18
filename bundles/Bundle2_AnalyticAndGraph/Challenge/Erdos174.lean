/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import SharedDefs.Erdos174

set_option autoImplicit false

section
namespace Erdos174

theorem erdos_174.variants.spherical {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : IsRamsey A) : EuclideanGeometry.Cospherical A := by
  sorry

end Erdos174
end
