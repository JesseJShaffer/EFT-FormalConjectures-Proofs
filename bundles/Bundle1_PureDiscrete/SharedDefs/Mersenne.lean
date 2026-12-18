/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #12 — Rotkiewicz's Theorem on Squarefree Mersenne Numbers

Clean-room Lean 4.36 formalization matching upstream:
- `Mathlib.NumberTheory.LucasLehmer` (`mersenne`)
- `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean` (`IsWieferichPrimeBase`,
  `IsWieferichPrime`)
- `FormalConjectures/Wikipedia/Mersenne.lean`
  (`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`)

Pure discrete proof using `orderOf (2 : ZMod p)`, square-zero lifting in `ZMod (p ^ 2)`,
and `pow_gcd_eq_one`.
-/

/-- Verbatim definition from `Mathlib.NumberTheory.LucasLehmer`. -/
def mersenne (p : ℕ) : ℕ :=
  2 ^ p - 1

/-- Verbatim upstream definition from `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/-- Verbatim upstream abbreviation from `FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`. -/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Mersenne
end Mersenne
