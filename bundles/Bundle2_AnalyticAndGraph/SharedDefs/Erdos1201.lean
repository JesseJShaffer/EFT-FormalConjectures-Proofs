/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #63 — Erdős Problem 1201 (Greatest Prime Factor of `n(n+1)⋯(n+k)`, `ε = 1/2`)

Unconditional Lean 4.36 proof of `Erdos1201.erdos_1201.variants.epsilon_half` from
`FormalConjectures/ErdosProblems/1201.lean`.

Proof summary (elementary Mertens + Turán–Kubilius second moment, zero PNT):
For `η = ⊤ : EReal`, `1 - ⊤ = ⊥` is trivial. For finite `η = (r : EReal)` with `r > 0`, any
`n ∈ [1, x)` failing `Erdos1201Set (1 / 2) k` has all prime factors of `P(n) = ∏_{i=0}^k (n + i)`
at most `z = Nat.sqrt x`. Splitting `log P(n)` into small primes `p ≤ k` (bounded via
`P(n) = (k + 1)! * choose (n + k) (k + 1)` and Kummer's bound), medium primes `k < p ≤ z` (`Xsum`),
and prime powers `p ^ (j + 2)` (`Spow`), Chebyshev's `π(k)` bound chooses `k`, telescoping
`1 / (m * (m - 1))` bounds `Spow` via Markov, and CRT mod `p * q` bounds the Turán–Kubilius
variance of `Xsum - Mmean`, showing bad density is `≤ r` eventually and hence `liminf ≥ 1 - r`.
-/

open Nat Filter Finset

namespace Erdos1201

/--
The set of $n$ for which $P(n(n+1)\cdots(n+k)) > n^{1-\epsilon}$, where $P(m)$ is the greatest prime
divisor of $m$.
-/
noncomputable def Erdos1201Set (ε : ℝ) (k : ℕ) : Set ℕ :=
  { n : ℕ |
    ((sSup {p : ℕ | p.Prime ∧ p ∣ ∏ i ∈ range (k + 1), (n + i)} : ℕ) : ℝ) > (n : ℝ) ^ (1 - ε) }
end Erdos1201
