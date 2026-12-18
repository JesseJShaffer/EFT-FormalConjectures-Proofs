/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Analysis.InnerProductSpace.PiL2


set_option autoImplicit false

/-!
# Peg Board Point #99 — Erdős Problem 174 (Every Ramsey Set is Spherical — EGMRSS 1973)

Unconditional Lean 4.36 proof of `Erdos174.erdos_174.variants.spherical` from
`FormalConjectures/ErdosProblems/174.lean`:

  `theorem erdos_174.variants.spherical {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n)))`
  `  (hA : IsRamsey A) : EuclideanGeometry.Cospherical A`

Promotion note: `Mathlib/Topology/MetricSpace/Congruence.olean` and
`Mathlib/Geometry/Euclidean/Sphere/Basic.olean` in the read-only `.lake` cache predate
`v4.36.0-rc1` (`incompatible header`), so `Congruent` (`Congruence.lean:42-43`) and
`EuclideanGeometry.Cospherical` (`Sphere/Basic.lean:149-150`) are inlined verbatim.

Proof (Erdős–Graham–Montgomery–Rothschild–Spencer–Straus 1973):
1. Suppose `A ⊆ ℝⁿ` is finite (`IsRamsey A`) and `¬ Cospherical A`. In particular `A` is nonempty.
2. In `H := EuclideanSpace ℝ A`, the vector `f(a) = ‖a‖^2` does not lie in the range `U` of
   `(c, t) ↦ (a ↦ 2 ⟪a, c⟫ + t)` (otherwise `‖a - c‖^2 = t + ‖c‖^2` makes `A` cospherical).
   Normalizing the orthogonal projection `v = Uᗮ.starProjection f ≠ 0` by `‖v‖^2` gives weights
   `w : A → ℝ` with `∑ w a = 0`, `∑ w a • a = 0`, and `∑ w a * ‖a‖^2 = 1`.
3. For any congruent copy `p : A → ℝᵈ`, expanding `‖p a - p b‖^2 = ‖a - b‖^2` against `w a * w b`
   gives `∑ w a • p a = 0`, and against `w a` at a basepoint `a₀` gives `∑ w a * ‖p a‖^2 = 1`.
4. Taking a finite `ℚ`-basis `b : Fin m → V` of `V = Submodule.span ℚ (Set.range w)` and clearing
   common positive denominator `D` yields integers `n_int : A → Fin m → ℤ` and reals `b' : Fin m → ℝ`
   with `w a = ∑ j, n_int a j * b' j` and `∑ a, n_int a j = 0` for every `j`.
5. Setting `N_tot = ∑ j, ∑ a, (n_int a j).natAbs` and `K = 4 * N_tot + 4`, color every `ℝᵈ` with
   `K^m` colors by `x ↦ (j ↦ ⌊K * Int.fract ((b' j / 2) * ‖x‖^2)⌋₊)`. Any monochromatic congruent
   copy `p` satisfies `|1/2 - Z| ≤ N_tot / K < 1/4` for an integer `Z : ℤ`, contradiction.
-/

/-- A congruence between indexed sets of vertices `v₁` and `v₂`.
Inlined verbatim from `Mathlib/Topology/MetricSpace/Congruence.lean:42-43`. -/
def Congruent {ι P₁ P₂ : Type*} [PseudoEMetricSpace P₁] [PseudoEMetricSpace P₂]
    (v₁ : ι → P₁) (v₂ : ι → P₂) : Prop :=
  ∀ i₁ i₂, edist (v₁ i₁) (v₁ i₂) = edist (v₂ i₁) (v₂ i₂)

namespace EuclideanGeometry

/-- A set of points is cospherical if they are equidistant from some point.
Inlined verbatim from `Mathlib/Geometry/Euclidean/Sphere/Basic.lean:149-150`. -/
def Cospherical {P : Type*} [MetricSpace P] (ps : Set P) : Prop :=
  ∃ (center : P) (radius : ℝ), ∀ p ∈ ps, dist p center = radius

end EuclideanGeometry

namespace Erdos174

/-- A finite set `A ⊆ ℝⁿ` is Ramsey if for every number `k ≥ 1` of colours there is a
dimension `d` such that every colouring of `ℝᵈ` with `k` colours has a monochromatic copy of
`A`. A copy of `A` is the image of a map `p : A → ℝᵈ` that preserves all distances. -/
def IsRamsey {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A.Finite ∧ ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ, ∀ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∃ p : A → EuclideanSpace ℝ (Fin d),
      Congruent (fun a : A ↦ (a : EuclideanSpace ℝ (Fin n))) p ∧ ∃ i, ∀ a, c (p a) = i
end Erdos174
