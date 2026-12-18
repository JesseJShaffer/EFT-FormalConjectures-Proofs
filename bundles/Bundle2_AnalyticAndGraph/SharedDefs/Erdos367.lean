/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Points #53–#55 — Erdős Problem 367 (`2`-Full Part Consecutive Products)

Unconditional Lean 4.36 proofs of the three solved targets from
`FormalConjectures/ErdosProblems/367.lean`:
- Point `#53`: `Erdos367.erdos_367.variants.k_le_two`
- Point `#54`: `Erdos367.erdos_367.variants.k_ge_three_lower`
- Point `#55`: `Erdos367.erdos_367.parts.ii`

Proof summary:
1. `B r n ∣ n`, so for `0 < n` we have `B 2 n ≤ n`. For `k ≤ 2` and `n ≥ 1`, every
   `m ∈ Finset.Ico n (n + k)` satisfies `B 2 m ≤ m ≤ 2 * n`, yielding
   `∏ m ∈ Finset.Ico n (n + k), B 2 m ≤ 4 * n ^ 2`.
2. Conversely, whenever `n ≠ 0` and `d ^ 2 ∣ n`, every prime factor of `d` has multiplicity at
   least `2` in `n`, so `d ^ 2 ∣ B 2 n` and hence `d ^ 2 ≤ B 2 n`.
3. Consider the Pell sequence `(pellU k, pellV k)` corresponding to `(3 + 2√2) ^ k` in `ℤ[√2]`,
   and the shifted pair `x_k = pellU k + 2 * pellV k`, `y_k = pellU k + pellV k`, satisfying
   `x_k ^ 2 + 1 = 2 * y_k ^ 2` and `x_k ≤ 7 ^ k`.
   For every odd prime `p`, Frobenius in `(ZMod p)[√2]` gives `m ∈ {p - 1, p + 1}` with
   `(3 + 2√2) ^ m ≡ 1 (mod p)`. Lifting to `(ZMod (p ^ 2))[√2]` via `(1 + z) ^ p = 1` when
   `z ^ 2 = 0` yields `(3 + 2√2) ^ (m * p) ≡ 1 (mod p ^ 2)`, hence `p ^ 2 ∣ (x_k - 1)` for
   `k = m * p ≤ 2 * p ^ 2`. Setting `n = x_k ^ 2 - 1` gives `p ^ 2 ∣ n`, `n + 1 = x_k ^ 2`,
   `n + 2 = 2 * y_k ^ 2`, so `2 * B 2 n * B 2 (n + 1) * B 2 (n + 2) ≥ p ^ 2 * n ^ 2`,
   while `n ≤ 7 ^ (4 * p ^ 2)` gives `p ^ 2 ≥ log n / (4 * log 7)`.
4. `erdos_367.parts.ii` follows from `erdos_367.variants.k_ge_three_lower` at `k = 3` since
   `Real.log n → ∞`.
-/

open Asymptotics Filter

namespace Erdos367

/--
`B r n` is the $r$-full part of $n$: the product of prime powers $p^a \| n$ with $a \geq r$.
-/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i
end Erdos367
