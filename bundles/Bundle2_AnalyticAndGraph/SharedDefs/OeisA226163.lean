/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Wilson

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #42 — OEIS A226163 (Zhi-Wei Sun's Legendre Matrix Determinant)

Unconditional Lean 4.36 proof matching upstream:
- `FormalConjectures/OEIS/226163.lean`
  - `OeisA226163.legendreMatrix`
  - `OeisA226163.a`
  - `OeisA226163.conjecture` (Point #42)

Proof overview (completely algebraic over `ℤ`, `ZMod p`, and `ℤ[X]`; zero Gauss sums or characters
are invoked in the proof itself; `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol` is imported
solely for the verbatim upstream `jacobiSym` constant in `legendreMatrix`):
1. For `n ≥ 2`, `p = Nat.nth Nat.Prime (n - 1)` is an odd prime with `m = (p - 1) / 2 ≥ 1` and
   `p % 4 = 1 ∨ p % 4 = 3`.
2. **Case `p % 4 = 3` (`det = 0`):**
   - Folding squares `k ↦ ±(k + 1)^2` into `{1, ..., m}` gives a bijection `φ : Perm (Fin m)`
     yielding Mordell's congruence `(m! : ZMod p) = ∏ r, legendreSym p (r + 1) = ε ∈ {±1}`.
   - Column-permuting `legendreMatrix p` by `φ` gives a column-wise hybrid of skew-symmetric
     `A i k = legendreSym p ((i+1)^2 - (k+1)^2)` on an odd-sized column set `P` and symmetric
     `B i k = legendreSym p ((i+1)^2 + (k+1)^2)` on `Pᶜ`, with `A * B = B * A` via the
     involution `k ↦ ±(i+1)(j+1)(k+1)⁻¹`.
   - Over `ℤ[X]`, `B_t = B.map C + X • 1` has `B_t.det.coeff m = 1 ≠ 0`, `K_t = B_t.adjugate * A_t`
     is skew-symmetric, `B_t * N_t = B_t.det • M_t`, `twoBlockTriangular_det'` gives `N_t.det = 0`,
     hence `M_t.det = 0`, and evaluation at `X = 0` gives `(legendreMatrix p).det = 0`.
3. **Case `p % 4 = 1` (`det ≠ 0`):**
   - Modulo `p`, Euler's criterion factors `M_p = V_row * D * V_col`, where `V_row` is a
     column-permuted Vandermonde matrix on distinct squares, `D` is invertible diagonal, and
     `V_col.det = U.det * (1 - c^(m + 1))`. By Wilson's theorem `c^2 = -1` and `m` is even,
     so `c^(m + 1) = ±c ≠ 1`, giving `M_p.det ≠ 0` and `(legendreMatrix p).det ≠ 0`.
-/

namespace OeisA226163

open Matrix Polynomial

/-- The $(p-1)/2$-by-$(p-1)/2$ matrix with $(i,j)$-entry being the Jacobi symbol
$\left(\frac{i^2 - \left(\frac{p-1}{2}\right)! j}{p}\right)$ for $1 \le i, j \le (p-1)/2$. -/
def legendreMatrix (p : ℕ) : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  let m : ℕ := (p - 1) / 2
  let C : ℤ := m.factorial
  fun i j =>
    let i' : ℤ := i.val + 1
    let j' : ℤ := j.val + 1
    jacobiSym (i' * i' - C * j') p

/-- Determinant of `legendreMatrix` for the $n$-th prime $p_n$. -/
noncomputable def a (n : ℕ) : ℤ :=
  (legendreMatrix (Nat.nth Nat.Prime (n - 1))).det
end OeisA226163
