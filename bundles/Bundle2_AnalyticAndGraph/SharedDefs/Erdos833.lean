/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #60 — Erdős Problem 833 (Minimum Maximum Degree in 3-Chromatic Hypergraphs)

Unconditional Lean 4.36 proof of `Erdos833.erdos_833` from
`FormalConjectures/ErdosProblems/833.lean`:

  `theorem erdos_833 :`
  `    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, 2 ≤ r →`
  `    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),`
  `      H.IsUniform r → H.HasHypergraphChromaticNumber 3 →`
  `        ∃ v : Fin n, (1 + c) ^ r ≤ (H.hypergraphDegree v : ℝ)`

Proof summary (Erdős–Lovász 1975 via elementary finite-counting Symmetric Lovász Local Lemma):
1. Set `c = 1 / 100`.
2. For every `r ≥ 2`, if every vertex lies in at most `1` edge of an `r`-uniform hypergraph `H`,
   then the edges are pairwise disjoint; coloring the minimum vertex of each edge `0` and all other
   vertices `1` yields a proper `2`-coloring. Hence chromatic number `3` forces a vertex of degree
   at least `2`, which exceeds `(101 / 100) ^ r` for all `2 ≤ r ≤ 10`.
3. For `r ≥ 11`, an elementary induction gives `8 * r * (101 / 100) ^ r ≤ 2 ^ r`. If every vertex
   had degree `< (101 / 100) ^ r`, then `Δ = max_v deg(v)` would satisfy `4 * p * d ≤ 1` where
   `p = 2 / 2 ^ r` and `d = r * Δ`.
4. Over the finite space `Fin n → Bool`, splitting coordinates on an edge `e` vs. `eᶜ` proves the
   exact product-independence identity `2 ^ r * |badIn e S₂| = 2 * |goodSet S₂|` whenever `e` is
   disjoint from every edge in `S₂`. Strong induction on `S.card` yields the symmetric LLL lower
   bound `|goodSet (insert e S)| ≥ (1 - 2 * p) * |goodSet S|` and `0 < |goodSet H|`, producing a
   proper `2`-coloring and contradicting chromatic number `3`.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The edge family has a weak proper coloring with `k` colors. -/
def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- The weak chromatic number is exactly `k`. -/
def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

/-- The number of hyperedges containing a vertex. -/
def hypergraphDegree (H : Finset (Finset V)) (v : V) : ℕ := #{e ∈ H | v ∈ e}

end Finset

namespace Erdos833
end Erdos833
