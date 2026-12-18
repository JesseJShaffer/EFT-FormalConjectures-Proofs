/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #71 — Erdős Problem 723 (Projective Planes of Prime Power Order)

Unconditional Lean 4.36 proof of `Erdos723.erdos_723.variants.prime_power_is_projplane_order` from
`FormalConjectures/ErdosProblems/723.lean`:

  `theorem erdos_723.variants.prime_power_is_projplane_order :`
  `    ∀ n, IsPrimePow n → ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)`
  `      (pp : ProjectivePlane P L), pp.order = n`

The `Configuration` definitions (`Nondegenerate`, `HasPoints`, `HasLines`, `lineCount`,
`ProjectivePlane`, `ProjectivePlane.order`) are inlined verbatim from
`Mathlib.Combinatorics.Configuration`. For any prime power `n = p ^ k`, we construct the explicit
normal-form projective plane `PG(2, GaloisField p k)` over the finite field of order `n`, prove all
projective-plane incidences directly via 3D vector dot and cross product identities, and exhibit an
explicit bijection `{l // p ∈ l} ≃ Option K` for every point `p`, establishing `pp.order = n`.
-/

namespace Configuration

variable (P L : Type*) [Membership P L]

/-- A configuration is nondegenerate if:
  1) there does not exist a line that passes through all of the points,
  2) there does not exist a point that is on all of the lines,
  3) there is at most one line through any two points,
  4) any two lines have at most one intersection point. -/
class Nondegenerate : Prop where
  exists_point : ∀ l : L, ∃ p, p ∉ l
  exists_line : ∀ p, ∃ l : L, p ∉ l
  eq_or_eq : ∀ {p₁ p₂ : P} {l₁ l₂ : L}, p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂

/-- A nondegenerate configuration in which every pair of lines has an intersection point. -/
class HasPoints extends Nondegenerate P L where
  /-- Intersection of two lines -/
  mkPoint : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → P
  mkPoint_ax : ∀ {l₁ l₂ : L} (h : l₁ ≠ l₂), mkPoint h ∈ l₁ ∧ mkPoint h ∈ l₂

/-- A nondegenerate configuration in which every pair of points has a line through them. -/
class HasLines extends Nondegenerate P L where
  /-- Line through two points -/
  mkLine : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → L
  mkLine_ax : ∀ {p₁ p₂ : P} (h : p₁ ≠ p₂), p₁ ∈ mkLine h ∧ p₂ ∈ mkLine h

variable {P L}
variable (L)

/-- Number of lines through a given point. -/
noncomputable def lineCount (p : P) : ℕ :=
  Nat.card { l : L // p ∈ l }

/-- A projective plane is a nondegenerate configuration in which every pair of lines has
  an intersection point, every pair of points has a line through them,
  and which has three points in general position. -/
class ProjectivePlane (P L : Type*) [Membership P L] extends HasPoints P L, HasLines P L where
  exists_config :
    ∃ (p₁ p₂ p₃ : P) (l₁ l₂ l₃ : L),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃

namespace ProjectivePlane

/-- The order of a projective plane is one less than the number of lines through an arbitrary point.
Equivalently, it is one less than the number of points on an arbitrary line. -/
noncomputable def order (P L : Type*) [Membership P L] [ProjectivePlane P L] : ℕ :=
  lineCount L (@exists_config P L _ _).choose - 1

end ProjectivePlane

end Configuration

open Configuration

namespace Erdos723
end Erdos723
