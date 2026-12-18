/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Factorial

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #89 — Erdős Problem 1184 (Upper Bound on Large Prime Factors)

Unconditional Lean 4.36 proof of `Erdos1184.erdos_1184.variants.upper` from
`FormalConjectures/ErdosProblems/1184.lean`:

  `theorem erdos_1184.variants.upper (α : ℝ) (k n : ℕ) (hk : 2 ≤ k)`
  `  (hn : (n : ℝ) ≤ (k : ℝ) ^ α - k) :`
  `  (f n k : ℝ) < k * (α - 1) + k / Real.log k`

Proof:
1. Let `S = (Finset.Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac)`.
   For every `i ∈ S`, `p_i := (n + i).maxPrimeFac` is a prime `> k` dividing `n + i`, hence
   coprime to `k!`.
2. Therefore `∏ i ∈ S, p_i` divides `∏ i ∈ Icc 1 k, (n + i) = k! * Nat.choose (n + k) k` and is
   coprime to `k!`, so it divides `Nat.choose (n + k) k > 0`.
3. Consequently `k! * k ^ S.card ≤ k! * ∏ i ∈ S, p_i ≤ (n + k) ^ k ≤ (k ^ α) ^ k`.
4. By the Taylor series bound `1 + k ^ k / k! ≤ Real.exp k` (valid for `k ≥ 2`),
   `k ^ k < k! * Real.exp k`, so `k ^ (k + S.card) < k ^ (α * k) * Real.exp k`.
5. Taking logarithms and dividing by `Real.log k > 0` yields `S.card < k * (α - 1) + k / Real.log k`.
-/

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

lemma prime_maxPrimeFac_of_one_lt {n : ℕ} (h : 1 < n) :
    (maxPrimeFac n).Prime := by
  have hn : n.primeFactorsList ≠ [] := (primeFactorsList_ne_nil n).2 h
  have hmem : n.primeFactorsList.getLast hn ∈ n.primeFactorsList := List.getLast_mem hn
  have hprime : (n.primeFactorsList.getLast hn).Prime := prime_of_mem_primeFactorsList hmem
  simpa [maxPrimeFac, h.ne', List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hn] using hprime

lemma maxPrimeFac_dvd_self {n : ℕ} (h : 1 < n) : maxPrimeFac n ∣ n := by
  have hn : n.primeFactorsList ≠ [] := (primeFactorsList_ne_nil n).2 h
  have hmem : n.primeFactorsList.getLast hn ∈ n.primeFactorsList := List.getLast_mem hn
  have hdvd : n.primeFactorsList.getLast hn ∣ n := dvd_of_mem_primeFactorsList hmem
  simpa [maxPrimeFac, h.ne', List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hn] using hdvd

lemma one_lt_of_one_lt_maxPrimeFac {n : ℕ} (h : 1 < maxPrimeFac n) : 1 < n := by
  rcases Nat.lt_or_ge 1 n with hlt | hle
  · exact hlt
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · simp [maxPrimeFac, List.getLastI] at h
    · simp [maxPrimeFac] at h

end Nat

namespace Erdos1184

/-- $f(n,k)$ is the number of $1\le i\le k$ such that $P(n+i)>k$, where $P(m)$ is the largest
prime divisor of $m$ (`Nat.maxPrimeFac`). -/
def f (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun i => k < (n + i).maxPrimeFac).card
end Erdos1184
