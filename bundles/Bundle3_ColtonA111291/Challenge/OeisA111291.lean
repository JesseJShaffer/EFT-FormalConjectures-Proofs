/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false

@[expose] public section

section Shared_OeisA111291
namespace Nat

/-- A positive integer `n ≥ 1` is refactorable when `n.divisors.card` divides `n`
(`FormalConjecturesForMathlib/NumberTheory/Refactorable.lean`). -/
def IsRefactorable (n : ℕ) : Prop :=
  1 ≤ n ∧ n.divisors.card ∣ n

instance instDecidablePredIsRefactorable : DecidablePred IsRefactorable :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

end Nat

namespace OeisA111291

open Nat Finset Real

/-- Helper function: number of refactorable numbers `≤ m` (`FormalConjectures/OEIS/111291.lean`). -/
def countRefactorableNat (m : ℕ) : ℕ :=
  (Icc 1 m).filter IsRefactorable |>.card

/-- `a n` is the number of refactorable numbers `≤ 10^n`. -/
def a (n : ℕ) : ℕ :=
  countRefactorableNat (10 ^ n)

/-- `countRefactorable x` is the number of refactorable numbers `≤ x`. -/
noncomputable def countRefactorable (x : ℝ) : ℕ :=
  if _hx : x ≥ 1 then
    countRefactorableNat (Int.toNat (floor x))
  else
    0

end OeisA111291
end Shared_OeisA111291

namespace OeisA111291

open Nat Finset Real

theorem conjecture : ∀ᶠ x in Filter.atTop,
    (countRefactorable x : ℝ) ≥ x / (2 * Real.log x) := by
  sorry

theorem colton_conjecture : ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n := by
  sorry

end OeisA111291
