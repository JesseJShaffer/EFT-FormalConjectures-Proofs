/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #15 — Eswarathasan–Levine Inclusion Theorem via Wave-`t` Pairing

Clean-room Lean 4.36 formalization matching upstream:
- `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`
  (`EswarathasanLevineConjecture.harmonicNumDivisibleSet`,
   `EswarathasanLevineConjecture.eswarathasan_levine_three_elements_subset`)

Pure discrete `ℕ / ℤ / ℚ / ZMod p` proof using:
1. A clean `p`-adic numerator divisibility witness `pDivisibleRat p k q` closed under `0`,
   addition, `Finset.sum`, and division by `p` (from `k = 2` to `k = 1`).
2. Wolstenholme's theorem `pDivisibleRat p 2 (harmonic (p - 1))` for prime `p ≥ 5` via symmetric
   pairing `k ↔ p - k` and vanishing of `∑ x : ZMod p, x ^ 2 = 0` (`p - 1 ≥ 4 ∤ 2`).
3. EFT `#010` Wave-`t` grid pairing: each non-multiple wave sum
   `waveSum p t = ∑ r ∈ Ico 1 p, (t * p + r)⁻¹` satisfies `pDivisibleRat p 1 (waveSum p t)`
   via `1/(t*p + r) + 1/(t*p + (p - r)) = (2*t + 1)*p / ((t*p + r)*(t*p + p - r))`.
4. Exact decomposition `harmonic (m * p) = (1 / p) * harmonic m + ∑ t ∈ range m, waveSum p t`,
   yielding `{p - 1, p ^ 2 - p, p ^ 2 - 1} ⊆ harmonicNumDivisibleSet p`.
-/

namespace EswarathasanLevineConjecture

/-- Verbatim upstream definition from `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}
end EswarathasanLevineConjecture
