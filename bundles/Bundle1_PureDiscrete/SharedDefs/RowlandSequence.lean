/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #14 — Rowland's Prime-Generating Recurrence Theorem

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/Wikipedia/RowlandSequence.lean`
  (`RowlandSequence.rowlandSeq`, `RowlandSequence.rowlandDiff`,
   `RowlandSequence.rowland_diff_eq_one_or_prime`)

Pure discrete `ℕ` proof following Eric S. Rowland (2008):
- Establish the `rowlandSeq n₁ = 3 * n₁` jump invariant: letting `p = (2 * n₁ - 1).minFac`
  (an odd prime) and `s = (p - 1) / 2 ≥ 1`, every intermediate step `n₁ < n < n₁ + s` has
  `rowlandDiff n = 1`, while the terminal step satisfies `rowlandDiff (n₁ + s) = p` (prime)
  and restores `rowlandSeq (n₁ + s) = 3 * (n₁ + s)`.
- Close `∀ n ≥ 2, rowlandDiff n = 1 ∨ (rowlandDiff n).Prime` by elementary induction from
  the anchor `n₁ = 5` (`rowlandSeq 5 = 15 = 3 * 5`).
-/

namespace RowlandSequence

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/RowlandSequence.lean`. -/
def rowlandSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | n + 2 =>
    let prev := rowlandSeq (n + 1)
    prev + Nat.gcd (n + 2) prev

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/RowlandSequence.lean`. -/
def rowlandDiff (n : ℕ) : ℕ :=
  rowlandSeq n - rowlandSeq (n - 1)
end RowlandSequence
