/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import SharedDefs.OeisA111291
public import Solution.ColtonClosure.ColtonMonotonePrefixAndCapstone
public import Solution.ColtonClosure.Oeis111291ColtonAsymptoticAndTail

set_option autoImplicit false

@[expose] public section

namespace OeisA111291

open Nat Finset Real

private lemma countRefactorableNat_eq_eft (m : ℕ) :
    countRefactorableNat m = ExactFlickerTheorem.Research.PegBoard.countRefactorableNat m := by
  rw [ExactFlickerTheorem.Research.PegBoard.count_refactorable_read]
  rfl

private lemma countRefactorable_eq_eft (x : ℝ) :
    countRefactorable x = ExactFlickerTheorem.Research.PegBoard.countRefactorable x := by
  unfold countRefactorable ExactFlickerTheorem.Research.PegBoard.countRefactorable
  by_cases hx : x ≥ 1
  · simp [hx, countRefactorableNat_eq_eft, Int.floor_toNat]
  · simp [hx]

theorem conjecture : ∀ᶠ x in Filter.atTop,
    (countRefactorable x : ℝ) ≥ x / (2 * Real.log x) := by
  refine ExactFlickerTheorem.Research.PegBoard.oeis_111291_conjecture.mono fun x hx => ?_
  rwa [countRefactorable_eq_eft]

theorem colton_conjecture : ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n := by
  intro n
  exact ExactFlickerTheorem.Research.PegBoard.colton_divisor_form n

end OeisA111291
