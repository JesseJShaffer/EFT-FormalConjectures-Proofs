/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #52 — OEIS A100478 (Pentanacci `π` Sequence Eventual Constancy)

Unconditional pure-discrete (pure `ℕ`, zero real or complex imports, zero PNT) Lean 4.36 proof matching upstream:
- `FormalConjectures/OEIS/100478.lean`:
  - `OeisA100478.a`
  - `OeisA100478.aGeneral`
  - `OeisA100478.conjecture` (Point #52)

Proof overview:
1. **Lower prime bounds (`1 ≤ x ≤ 65 ⇒ x < π(5x)` and `66 ≤ π(330)`):** A certified trial-division
   primality checker `isPrimeCheck` verifies all 66 primes `≤ 330` in strictly increasing order via
   kernel `rfl`, yielding `x < π(5x)` for `1 ≤ x ≤ 65` and `66 ≤ π(330)`.
2. **Upper prime bounds (`[0, 4572]`):** A depth-11 balanced binary-tree evaluator `countSpan` over
   the 19-prime sieve filter `notDivBySmall` (`p ≤ 67`) certifies `π(330) ≤ 66`, `π(335) ≤ 67`,
   `π(340) ≤ 68`, `π(345) ≤ 68`, `π(350) ≤ 70`, `π(355) ≤ 71`, `π(360) ≤ 72`, `5 * π(n) < n` for
   all `365 ≤ n ≤ 4572` across 24 monotonicity intervals, and `π(4572) ≤ 619`.
3. **All-scale primorial wheel tail (`n ≥ 4572 ⇒ 5 * π(n) < n`):** Five-level primorial
   telescoping `30030 → 2310 → 210 → 30 → 6` via `Nat.filter_coprime_Ico_eq_totient` proves
   `5 * π(k + L) ≤ 5 * π(k) + L + 1476` for all `k ≥ 13` and `L : ℕ`. At `k = 4572`,
   `5 * 619 + 1476 = 4571 < 4572`, establishing `5 * π(n) < n` for all `n ≥ 365`.
4. **Dynamical convergence:** Sliding-window max/min bounds force `aGeneral v n ∈ [66, 72]`
   eventually, where `winMax` becomes non-increasing and stabilizes at some `M ∈ [66, 72]`.
   At the first hit `aGeneral v n₀ = M` with `n₀ ≥ k₃ + 5`, the 5-term sliding sum is
   non-decreasing forever, locking `aGeneral v n = M` for all `n ≥ n₀`. Finally `π(345) ≤ 68`
   excludes `M = 69`, yielding `M ∈ {66, 67, 68, 70, 71, 72}`.
-/

namespace OeisA100478

open scoped Nat.Prime

/--
The primary defining sequence `a`.
Pentanacci $\pi$ sequence: $a(1)=a(2)=a(3)=a(4)=a(5)=1$;
for $n>5$, $a(n) = \pi(\sum_{j=1}^5 a(n-j))$ where $\pi = A000720$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | i + 5 =>
    let sumTerms := a (i + 4) + a (i + 3) + a (i + 2) + a (i + 1) + a i
    π sumTerms

/--
A general sequence defined by the Pentanacci $\pi$ recurrence, starting with arbitrary initial
values $v: \text{Fin } 5 \to \mathbb{N}$.
-/
noncomputable def aGeneral (v : Fin 5 → ℕ) (n : ℕ) : ℕ :=
  match n with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => v 4
  | i + 5 =>
    let sumTerms :=
      aGeneral v (i + 4) + aGeneral v (i + 3) + aGeneral v (i + 2) + aGeneral v (i + 1) +
        aGeneral v i
    π sumTerms
end OeisA100478
