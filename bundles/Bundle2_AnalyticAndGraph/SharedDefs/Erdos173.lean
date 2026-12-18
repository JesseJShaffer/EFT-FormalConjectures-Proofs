/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SharedDefs.CongruentCommon

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #98 — Erdős Problem 173 (Equilateral Strip Coloring Exception)

Unconditional Lean 4.36 proof of `Erdos173.erdos_173.variants.equilateral_exception` from
`FormalConjectures/ErdosProblems/173.lean`:

  `theorem erdos_173.variants.equilateral_exception : ∃ (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²),`
  `  dist (T.points 0) (T.points 1) = dist (T.points 1) (T.points 2) ∧`
  `  dist (T.points 1) (T.points 2) = dist (T.points 2) (T.points 0) ∧`
  `  ¬ HasMonochromaticCopy c T`

Promotion note: `Mathlib/Topology/MetricSpace/Congruence.olean` in the read-only `.lake` cache
predates `v4.36.0-rc1` (`incompatible header`), so `Congruent` and `≅` are inlined verbatim from
`Mathlib/Topology/MetricSpace/Congruence.lean:42-46`.

Proof:
1. Color `ℝ²` into alternating horizontal unit-height strips `c p := if ⌊p 1⌋ % 2 = 0 then 0 else 1`.
2. Take the equilateral triangle `T` of side length `s = 2 / √3` (`s^2 = 4 / 3`) with vertices
   `(0, 0)`, `(s, 0)`, `(s / 2, 1)`.
3. For any three points `A, B, C ∈ ℝ²` with pairwise squared distances `4 / 3`, eliminating the
   `x`-coordinates gives `(B 1 - A 1)^2 + (C 1 - A 1)^2 - (B 1 - A 1) * (C 1 - A 1) = 1`.
4. Sorting `A, B, C` so `A 1 ≤ B 1 ≤ C 1` and setting `a = B 1 - A 1 ≥ 0`, `b = C 1 - B 1 ≥ 0`
   yields `a^2 + a * b + b^2 = 1`.
5. If all three lie in the same color class (`⌊A 1⌋ % 2 = ⌊B 1⌋ % 2 = ⌊C 1⌋ % 2`), then either
   `⌊A 1⌋ = ⌊C 1⌋` (forcing `a + b < 1`, so `a^2 + a*b + b^2 < 1`), or `⌊A 1⌋ + 2 ≤ ⌊C 1⌋`
   (forcing `b > 1` if `⌊B 1⌋ = ⌊A 1⌋`, or `a > 1` if `⌊A 1⌋ + 2 ≤ ⌊B 1⌋`, so `a^2 + a*b + b^2 > 1`),
   contradiction.
-/

open Affine
open scoped Congruent EuclideanGeometry

namespace Erdos173

/--
The colouring `c` contains a monochromatic triangle congruent to `T`.

Since `T'` is arbitrary, relabellings and reflections of `T` are allowed. Rescaling is not.
-/
def HasMonochromaticCopy (c : ℝ² → Fin 2) (T : Triangle ℝ ℝ²) : Prop :=
  ∃ T' : Triangle ℝ ℝ², (T'.points ≅ T.points) ∧ ∃ i, ∀ j, c (T'.points j) = i
end Erdos173
