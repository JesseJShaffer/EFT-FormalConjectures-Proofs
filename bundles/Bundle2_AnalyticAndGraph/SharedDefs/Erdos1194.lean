/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SharedDefs.Erdos1191

set_option autoImplicit false

@[expose] public section

namespace Erdos1194

open Filter

/-- `IsPerfectDifferenceSetInt A` says that `A` is a set of positive integers such that every
nonzero integer is $a - b$ for exactly one pair `(a, b)` of distinct elements of `A`. -/
def IsPerfectDifferenceSetInt (A : Set ℕ) : Prop :=
  0 ∉ A ∧ IsPerfectDifferenceSet A 0

/-- `IsLargerElement A n a` says that `a` is the larger element of a representation
$n = a - b$ with $a, b \in A$. -/
def IsLargerElement (A : Set ℕ) (n a : ℕ) : Prop :=
  a ∈ A ∧ ∃ b ∈ A, a = b + n

/-- `HasLargeElement A f` says that $a_n \geq f(n)$ for infinitely many $n$, where $a_n$ is the
larger element of the representation of $n$ as a difference of two elements of `A`. -/
def HasLargeElement (A : Set ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ a, IsLargerElement A n a ∧ f n ≤ a
end Erdos1194
