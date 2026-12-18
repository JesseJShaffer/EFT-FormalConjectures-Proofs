/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option autoImplicit false

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A congruence between indexed sets of vertices `v₁` and `v₂`.
Inlined verbatim from `Mathlib/Topology/MetricSpace/Congruence.lean`. -/
def Congruent {ι P₁ P₂ : Type*} [PseudoEMetricSpace P₁] [PseudoEMetricSpace P₂]
    (v₁ : ι → P₁) (v₂ : ι → P₂) : Prop :=
  ∀ i₁ i₂, edist (v₁ i₁) (v₁ i₂) = edist (v₂ i₁) (v₂ i₂)

@[inherit_doc]
scoped[Congruent] infixl:25 " ≅ " => Congruent
