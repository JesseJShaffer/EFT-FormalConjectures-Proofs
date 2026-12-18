/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #33 — Erdős Problem 1084 (2D Unit-Distance Upper Bound `f 2 n < 3 * n`)

Unconditional Lean 4.36 proof of `Erdos1084.erdos_1084.variants.easy_upper_d2`
from `FormalConjectures/ErdosProblems/1084.lean` (with `ℝ^ d`, `Metric.IsSeparated'`,
and `unitDistNum` verbatim from `FormalConjecturesForMathlib`):

  `theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n`

Proof (6-sector kissing bound + extreme-point 4-sector sharpening):
1. For any 1-separated finite set `s ⊂ ℝ²` of cardinality `n ≥ 1`, let
   `unitNeighbors s x = s.filter (fun y ↦ dist x y = 1)`.
   Double-counting ordered vs. unordered unit-distance pairs gives
   `2 * unitDistNum s = ∑ x ∈ s, (unitNeighbors s x).card`.
2. Identify `ℝ²` with `ℂ` via `toComplex u = ⟨u 0, u 1⟩` (an isometry). For any `x ∈ s` and
   distinct `y₁, y₂ ∈ unitNeighbors s x`, the unit vectors `z_i = toComplex (y_i - x)` satisfy
   `dist y₁ y₂ ^ 2 = 2 - 2 * Real.cos (z₁.arg - z₂.arg) ≥ 1`, forcing `|z₁.arg - z₂.arg| ≥ π / 3`.
   Partitioning `(-π, π]` into 6 half-open sectors of width `π / 3` gives an injective map
   `unitNeighbors s x → Fin 6`, so `(unitNeighbors s x).card ≤ 6` for every `x ∈ s`.
3. Choosing `x₀ ∈ s` minimizing the first coordinate `x 0`, every `y ∈ unitNeighbors s x₀`
   satisfies `(toComplex (y - x₀)).re ≥ 0`, hence `|(toComplex (y - x₀)).arg| ≤ π / 2`.
   Thus sectors `0` (`(-π, -2π/3]`) and `5` (`(2π/3, π]`) are empty, giving
   `(unitNeighbors s x₀).card ≤ 4`.
4. Summing over `x ∈ s` yields `2 * unitDistNum s ≤ 4 + 6 * (n - 1) = 6 * n - 2`, so
   `unitDistNum s ≤ 3 * n - 1` for every valid `s`, and hence `f 2 n ≤ 3 * n - 1 < 3 * n`.
-/

open scoped ENNReal Finset

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

namespace Metric

/-- A set `s` is `≥ ε`-separated if its elements are pairwise at distance greater or equal to
 `ε` from each other. -/
def IsSeparated' {X : Type*} [PseudoEMetricSpace X] (ε : ℝ≥0∞) (s : Set X) : Prop :=
  s.Pairwise (ε ≤ edist · ·)

end Metric

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart.
-/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}

open Finset Metric Real
open scoped EuclideanGeometry

namespace Erdos1084
variable {n : ℕ}

/-- The maximal number of pairs of points which are distance 1 apart that a set of `n` 1-separated
points in `ℝ^d` make. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (ℝ^ d)) (_ : s.card = n) (_ : IsSeparated' 1 (s : Set (ℝ^ d))), unitDistNum s
end Erdos1084
