/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #13 — Giuga's Nine-Prime-Factor Lower Bound

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean` (`Nat.Composite`)
- `FormalConjectures/Wikipedia/AgohGiuga.lean`
  (`AgohGiuga.IsStrongGiuga`, `AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga`)

Pure discrete proof over `ℕ`, `ZMod p`, and `ℚ`:
1. Block-period reduction of `∑ i ∈ Ioo 0 a, i ^ (a - 1)` in `ZMod p` for every prime `p ∣ a`.
2. Cyclic-generator evaluation of `∑ x : ZMod p, x ^ k` (`-1` if `p - 1 ∣ k`, `0` otherwise).
3. Extraction of `Odd a`, `Squarefree a`, and `∀ p ∈ a.primeFactors, p ∣ a / p - 1`.
4. Deduction of `1 < ∑ p ∈ a.primeFactors, (1 / p : ℚ)`.
5. Pivot comparison at `1 / 24` against `P8 = {3, 5, 7, 11, 13, 17, 19, 23}`, whose reciprocal
   sum is `111429982 / 111546435 < 1`.
-/

/-- Verbatim upstream abbreviation from `FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean`. -/
abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace AgohGiuga

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/AgohGiuga.lean`. -/
def IsStrongGiuga (n : ℕ) : Prop :=
  n.Composite ∧ n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1)
end AgohGiuga
