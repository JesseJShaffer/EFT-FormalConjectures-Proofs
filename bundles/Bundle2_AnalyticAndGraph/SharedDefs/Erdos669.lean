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
# Peg Board Point #26 — Erdős Problem 669 (Orchard Problem, `k = 2`)

Unconditional Lean 4.36 proof of `Erdos669.erdos_669.variants.k_two`
from `FormalConjectures/ErdosProblems/669.lean`:

  `theorem erdos_669.variants.k_two (n : ℕ) :`
  `  maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2`

Note on `ℝ²` imports: `Mathlib.Analysis.InnerProductSpace.PiL2` is imported strictly
to match the verbatim upstream `EuclideanSpace ℝ (Fin 2)` (`ℝ²`) type signature.

Proof:
- Upper bound (`≤ n.choose 2`): Every line spanned by two distinct points of an
  `n`-element `Finset` `S` lies in the image of `S.powersetCard 2` under
  `pair ↦ affineSpan ℝ (pair : Set ℝ²)`, hence both line counts are at most
  `(S.powersetCard 2).card = n.choose 2`.
- Lower bound (`= n.choose 2` achieved): Place `n` points `(k, k^2)` on the parabola
  `y = x^2` for `k ∈ Finset.range n`. Three points `(a, a^2), (b, b^2), (c, c^2)` are
  collinear only if `(c - a) * (c - b) = 0`, so every line spanned by two distinct
  points of `S` meets `S` in those exact two points, and distinct `2`-subsets yield
  distinct lines.
-/

open scoped EuclideanGeometry

namespace EuclideanGeometry

/--
The set of lines in $\mathbb{R}^2$ containing exactly $k$ points from a given set $S$.

Only lines through two distinct points of $S$ are considered, so a line with fewer than two
points of $S$ is never counted.
-/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

end EuclideanGeometry

namespace Erdos669

/--
The set of lines in $\mathbb{R}^2$ containing at least $k$ points of $S$. It is the analogue of
`EuclideanGeometry.linesWithPointsFor`, which asks for exactly $k$ points. Only lines spanned by two
distinct points of $S$ are counted, so the definition is meant for $k \geq 2$.
-/
noncomputable def linesWithAtLeastPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | k ≤ (↑L ∩ S).ncard }

/--
The set of numbers of distinct lines through at least $k$ points, taken over all sets of $n$
points in $\mathbb{R}^2$.
-/
noncomputable def lineCountsAtLeast (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧ (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard = m}

/--
The set of numbers of distinct lines through exactly $k$ points, taken over all sets of $n$
points in $\mathbb{R}^2$.
-/
noncomputable def lineCountsExactly (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧
    (EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²)).ncard = m}

/--
$F_k(n)$: the largest number of distinct lines passing through at least $k$ of the points, over
all sets of $n$ points in $\mathbb{R}^2$.
-/
noncomputable def maxLinesAtLeast (k n : ℕ) : ℕ :=
  sSup (lineCountsAtLeast k n)

/--
$f_k(n)$: the largest number of distinct lines passing through exactly $k$ of the points, over
all sets of $n$ points in $\mathbb{R}^2$.
-/
noncomputable def maxLinesExactly (k n : ℕ) : ℕ :=
  sSup (lineCountsExactly k n)
end Erdos669
