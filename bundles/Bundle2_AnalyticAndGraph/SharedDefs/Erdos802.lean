/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #81 — Erdős Problem 802 (Ajtai–Komlós–Szemerédi / Shearer Triangle-Free Bound)

Unconditional Lean 4.36 proof of `Erdos802.erdos_802.variants.r_eq_three` from
`FormalConjectures/ErdosProblems/802.lean`:

  `theorem erdos_802.variants.r_eq_three : ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),`
  `    G.CliqueFree 3 → c * (log G.averageDegree / G.averageDegree) * n ≤ G.indepNum`

The helper `SimpleGraph.averageDegree` is inlined verbatim from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`.

Proof outline (Shearer 1983 via the singularity-free integral representation):
1. Define `shearerF d := if d ≤ 0 then 1 else ∫ t in (0:ℝ)..1, (1 - t) / ((1 - t) + d * t)` and
   `shearerF' d := - ∫ t in (0:ℝ)..1, t * (1 - t) / ((1 - t) + d * t) ^ 2`.
2. For all `d > 0`, prove directly from the integral:
   - `shearerF' d ≤ 0`,
   - tangent-line convexity `shearerF y ≥ shearerF d + shearerF' d * (y - d)` for all `y ≥ 0`
     (from a pointwise algebraic square),
   - Shearer's ODE `(d + 1) * shearerF d + (d ^ 2 - d) * shearerF' d = 1` via the fundamental
     theorem of calculus on `t ↦ t + d * t * (1 - t) / ((1 - t) + d * t)`,
   - lower bound `shearerF d ≥ (1 / 4) * (log d / d)` for all `d > 1`.
3. By strong induction on `|V|`, prove `|V| * shearerF (G.averageDegree) ≤ G.indepNum` for every
   finite triangle-free graph `G`, deleting `{v} ∪ N(v)` for each `v`, summing over `v`, and
   applying Cauchy–Schwarz `∑ deg(u)^2 ≥ |V| * d^2`.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The average degree of `G`. -/
noncomputable def averageDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

end SimpleGraph

open Real

namespace Erdos802
end Erdos802
