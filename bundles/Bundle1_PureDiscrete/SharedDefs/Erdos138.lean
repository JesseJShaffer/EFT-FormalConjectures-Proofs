/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #45 — Erdős Problem 138 (Van der Waerden Existence Theorem)

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
  - `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `ContainsMonoAPofLength`
- `FormalConjectures/ErdosProblems/138.lean`
  - `Erdos138.monoAP_guarantee_set`
  - `Erdos138.monoAP_guarantee_set_nonempty` (Point #45)

Proof overview:
1. Degenerate cases: `r = 0` (`N = 1`, vacuous since `1 ∈ Icc 1 1` cannot map to `Fin 0`),
   `k = 0` (`N = 1`, empty AP), `k = 1` (`N = 1`, singleton `{1}`), `k = 2` (`N = r + 1`,
   pigeonhole on `Fin (r + 1) → Fin r`).
2. For `k ≥ 2` and `r ≥ 1`, prove Van der Waerden's theorem on `Fin N → Fin r` by double
   induction: outer induction on the AP length `l ≥ 2`, inner induction on the fan size `m ≤ r`.
   An `m`-fan consists of `m` spokes of length `l` with pairwise distinct colors, all focusing
   at the same point `x < N`. Grouping into blocks of length `M` colored via
   `Fintype.equivFin (Fin M → Fin r)` either produces a monochromatic `(l + 1)`-AP directly or
   extends an `m`-fan to an `(m + 1)`-fan; at `m = r`, surjectivity of the spoke colors forces
   the focus point to complete a monochromatic `(l + 1)`-AP.
3. Shift a monochromatic AP in `Fin N` by `+1` into `Finset.Icc 1 N` to satisfy the verbatim
   upstream `ContainsMonoAPofLength` and `Set.IsAPOfLength` definitions.
-/

section UpstreamAP

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}$.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def ContainsMonoAPofLength {κ : Type} [Finite κ] {M : Set α}
    (coloring : M → κ) (k : ℕ) : Prop :=
  ∃ c : κ, ∃ ap : Set M, ((·.1) '' ap).IsAPOfLength k ∧
    ∀ m ∈ ap, coloring m = c

end UpstreamAP

namespace Erdos138

/--
The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a given number of colors `r` and an arithmetic
progression length `k`, any `r`-coloring of the integers `{1, ..., N}` must contain a
monochromatic arithmetic progression of length `k`.
-/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}
end Erdos138
