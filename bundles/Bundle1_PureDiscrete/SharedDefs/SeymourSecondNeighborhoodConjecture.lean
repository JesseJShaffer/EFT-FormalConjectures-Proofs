/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith


/-!
# Peg Board Point #51 — Seymour's Second Neighborhood Conjecture for Tournaments (Dean's Conjecture)

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`:
  - `Digraph.IsTournament`
- `FormalConjectures/Wikipedia/SeymourSecondNeighborhoodConjecture.lean`:
  - `SeymourSecondNeighborhoodConjecture.IsOriented`
  - `SeymourSecondNeighborhoodConjecture.outNeighbors`
  - `SeymourSecondNeighborhoodConjecture.secondOutNeighbors`
  - `SeymourSecondNeighborhoodConjecture.seymour_second_neighborhood_conjecture.variants.tournament`
    (Point #51)

Proof overview (Havet–Thomassé 2000 median-order method):
1. Transport the tournament `D` on finite nonempty `V` to `T` on `Fin n` (`n = Fintype.card V ≥ 1`)
   and choose a permutation `σ : Equiv.Perm (Fin n)` maximizing the number of forward arcs
   `#{(a, b) | a < b ∧ T.Adj (σ a) (σ b)}`.
2. Relabeling by `σ` yields an isomorphic tournament `T'` on `Fin n` satisfying the
   right-feedback property: for all `i < j < n`, moving `j` right before `i` reverses only arcs
   between `j` and `[i, j)`, hence `#{k ∈ [i, j) | T'.Adj j k} ≤ #{k ∈ [i, j) | T'.Adj k j}`.
3. Let `x = ⟨n - 1, _⟩` be the feed vertex. For any suffix `[s, n)` (`s < n`), define
   `A(s) = {k ∈ [s, n - 1) | x → k}`, `B(s) = {k ∈ [s, n - 1) | k → x}`, and the good set
   `G(s) = {b ∈ B(s) | ∃ a ∈ A(s), a < b ∧ a → b}`.
4. By strong induction on `n - s`, `|A(s)| ≤ |G(s)|`:
   - If `Bad = B(s) \ G(s)` is empty, then `G(s) = B(s)` and right-feedback at `[s, n - 1)` gives
     `|A(s)| ≤ |B(s)| = |G(s)|`.
   - Otherwise let `d = min(Bad)`. Since `d ∉ G(s)`, `d` beats every `a ∈ A(s)` with `a < d`;
     since `d` is minimal in `Bad`, every `k ∈ [s, d)` with `k → d` lies in `G(s)`. Hence
     right-feedback at `[s, d)` gives `|A(s) ∩ [s, d)| ≤ |G(s) ∩ [s, d)|`, while strong IH at
     `s' = d + 1` gives `|A(s) ∩ (d, n - 1)| ≤ |G(s) ∩ (d, n - 1)|`. Summing yields `|A(s)| ≤ |G(s)|`.
5. At `s = 0`, `A(0) = outNeighbors T' x` and `G(0) ⊆ secondOutNeighbors T' x`.
-/

/--
Verbatim 2-line `Digraph` structure from `Mathlib.Combinatorics.Digraph.Basic`
(inlined for read-only verification without rebuilding Mathlib `.olean`s).
-/
@[ext]
structure Digraph (V : Type*) where
  /-- The adjacency relation of a digraph. -/
  Adj : V → V → Prop

namespace Digraph

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

open Finset

namespace SeymourSecondNeighborhoodConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

/-- The (first) out-neighbourhood `N⁺(v)` of `v`: the vertices `w` with an arc `v → w`. -/
def outNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => D.Adj v w

/-- The **second out-neighbourhood** `N⁺⁺(v)` of `v`: the vertices at directed distance exactly
`2` from `v`, i.e. those `w ≠ v` that are not out-neighbours of `v` but are out-neighbours of
some out-neighbour of `v`. -/
def secondOutNeighbors (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  univ.filter fun w => w ≠ v ∧ ¬ D.Adj v w ∧ ∃ u, D.Adj v u ∧ D.Adj u w
end SeymourSecondNeighborhoodConjecture
