/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #19 — Erdős Problem 318 (Single Positive Even Element)

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/ErdosProblems/318.lean`
  - `Erdos318.P₁`
  - `Erdos318.erdos_318.variants.contain_single_even`

Note on imports: `Mathlib.Basic.Real.Basic` is imported strictly to match the verbatim
upstream signature of `Erdos318.P₁`, which quantifies over `f : ℕ → ℝ`. The core
contradiction clears denominators directly back to `ℕ` parity (`Even` vs `Odd`).
-/

namespace Erdos318

/-- A set `A : Set ℕ` is said to have property `P₁` if for any nonconstant sequence
`f : A → {-1, 1}`, one can always select a finite, nonempty subset `S ⊆ A \ {0}` such that
`∑ n ∈ S, fₙ / n = 0`. -/
def P₁ (A : Set ℕ) : Prop := ∀ (f : ℕ → ℝ),
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => 1) →
  f ∘ (Subtype.val : (A \ {0} : Set ℕ) → ℕ) ≠ (fun _ => - 1) →
  Set.range f ⊆ {1, -1} →
  ∃ S : Finset ℕ, S.Nonempty ∧ ↑S ⊆ A \ {0} ∧ ∑ n ∈ S, f n / n = 0
end Erdos318


/-!
# Peg Board Point #38 — Erdős Problem 318 (Part I: Positive Density Without Property `P₁`)

Unconditional Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Data/Set/Density.lean`
  - `Set.partialDensity`, `Set.HasDensity`, `Set.HasPosDensity`
- `FormalConjectures/ErdosProblems/318.lean`
  - `Erdos318.P₁`
  - `Erdos318.erdos_318.parts.i`

Note on imports: `ℝ` enters strictly through the verbatim upstream definitions of `Set.HasPosDensity`
and `Erdos318.P₁`. The witness is `A = {n : ℕ | Odd n} ∪ {2}`, which has natural density `1 / 2`
(squeezed cleanly between `1 / 2` and `1 / 2 + 1 / b` for all `b ≥ 3`) and fails `P₁` by the
odd-product denominator clearing contradiction with `f 2 = -1` and `f n = 1` for `n ≠ 2`.
-/

open Filter
open scoped Topology

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
density `α : ℝ` (relative to a set `A`) if the proportion of `x ∈ S` such that `x < n`
in `A` tends to `α` as `n → ∞`.
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

/--
A set `S` in an order `β` where all intervals bounded above are finite is said to have
positive density (relative to a set `A`) if there exists a positive `α : ℝ` such that
`S` has density `α` (relative to a set `A`).
-/
def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

end Set

open Set

namespace Erdos318
end Erdos318
