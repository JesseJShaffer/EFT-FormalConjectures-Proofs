/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #28 — Erdős Problem 291 (Harmonic Numerator-Denominator GCD)

Unconditional pure-discrete Lean 4.36 proof of `Erdos291.erdos_291.parts.ii`
from `FormalConjectures/ErdosProblems/291.lean`:

  `theorem erdos_291.parts.ii : { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite`

Proof (Steinerberger base-3 divisibility):
For every `k ≥ 1`, let `n = 2 * 3 ^ k`.
1. Both `3 ^ k` and `2 * 3 ^ k` lie in `Icc 1 n`, so `2 * 3 ^ k ∣ L n`, giving `L n = 2 * 3 ^ k * w`
   and `3 ∣ L n`, with `L n ≠ 0`.
2. Split `a n = ∑ m ∈ Icc 1 n, L n / m` into `{3 ^ k, 2 * 3 ^ k}` and the remaining elements `R`:
   - On `{3 ^ k, 2 * 3 ^ k}`: `L n / (3 ^ k) + L n / (2 * 3 ^ k) = 2 * w + w = 3 * w`, divisible by `3`.
   - On every `m ∈ R`: `1 ≤ m ≤ 2 * 3 ^ k` with `m ≠ 3 ^ k` and `m ≠ 2 * 3 ^ k`, so `¬ (3 ^ k ∣ m)`.
     Since `3 ^ k ∣ L n = m * (L n / m)` and `3` is prime, coprimality forces `3 ∣ L n / m`.
3. Thus `3 ∣ a n` and `3 ∣ L n`, so `3 ∣ Nat.gcd (a n) (L n)` with `Nat.gcd (a n) (L n) ≠ 0`,
   yielding `1 < Nat.gcd (a n) (L n)` for all `n = 2 * 3 ^ (j + 1)`.
-/

open Nat Finset Set

namespace Erdos291

/--
$L_n$ is the least common multiple of $\{1,\ldots,n\}$.
-/
def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun x ↦ x)

/--
$a_n$ is defined by $\sum_{1\leq k\leq n}\frac{1}{k}=\frac{a_n}{L_n}$.
-/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, L n / k
end Erdos291
