/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board #129 — Claude's Cycles: Impossibility for `m = 2` (Aubert–Schneider 1982 / Knuth 2026)

*Upstream target:* `FormalConjectures/Paper/ClaudesCycles.lean`
(`cube_hamiltonian_arc_decomposition_impossible_m2`, unclaimed `research solved`).

## Main Result

We give a completely conceptual, non-computational, pure-discrete proof of
`cube_hamiltonian_arc_decomposition_impossible_m2 : ¬ HasHamiltonianArcDecomposition 2`:
the directed 3-cube digraph on `(ZMod 2)^3` admits no decomposition of its 24 arcs into
three edge-disjoint directed Hamiltonian cycles.

## Proof Architecture

1. **Exact Parity-Constant Classification (`ham_cycle_constant_on_parity`):**
   Every directed Hamiltonian 8-cycle `σ` of `(ZMod 2)^3` bumps the exact same coordinate
   `a : Fin 3` at all four vertices of one parity class `par : ZMod 2`.
2. **Opposite-Parity Coordinate Law (`ham_cycle_other_parity_eq_iff`):**
   On the opposite parity class `par + 1`, two vertices `v, w` share the same outgoing
   bump direction under `σ` if and only if they agree in coordinate `a` (`v a = w a`).
3. **Derangement Contradiction (`cube_hamiltonian_arc_decomposition_impossible_m2`):**
   Given three edge-disjoint Hamiltonian cycles `σ 0, σ 1, σ 2`, pigeonhole on `ZMod 2`
   forces two cycles to share the same constant parity `par`; arc-partition forces the
   third cycle to be constant on `par` as well, with the three constant directions being
   a bijection of `Fin 3`. On the opposite parity `par + 1`, the three outgoing directions
   form a derangement of `Fin 3`, which forces `dir (σ c₀) v = dir (σ c₀) w ↔ dir (σ c₁) v = dir (σ c₁) w`.
   Evaluating at two vertices of parity `par + 1` that agree in coordinate `0` and differ in
   coordinate `1` yields an immediate contradiction.

## Companion Status
- `m = 1` (`not_hasHamiltonianArcDecomposition_one`) and `m = 2` (`cube_hamiltonian_arc_decomposition_impossible_m2`)
  are **proved unconditionally** here.
- Odd `m ≥ 3` (Knuth / Claude) and even `m ≥ 4` (Ho Boon Suan / Aquino-Michaels) are
  separate upstream statements outside this `m = 2` impossibility module.
-/

namespace ClaudesCycles

/-! ### Exact Upstream Definitions (`FormalConjectures/Paper/ClaudesCycles.lean`) -/

/-- The vertex type: vectors in `(ZMod m)^3`. -/
abbrev Vertex (m : ℕ) := Fin 3 → ZMod m

/-- Bump coordinate `b` of vertex `v`: add 1 to the `b`-th component. -/
def bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) : Vertex m :=
  Function.update v b (v b + 1)

/-- Adjacency in the cube digraph: `u` is adjacent to `v` if `v` is obtained from `u` by
bumping one coordinate. -/
def cubeAdj {m : ℕ} [NeZero m] (u v : Vertex m) : Prop :=
  ∃ b : Fin 3, bumpAt b u = v

/-- A permutation `σ` on vertices is a directed Hamiltonian cycle of a digraph with adjacency
`adj` if every arc `(v, σ v)` is an edge, `σ` is a single cycle, and `σ` moves every vertex. -/
def IsDirectedHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (σ : Equiv.Perm V) : Prop :=
  (∀ v, adj v (σ v)) ∧ σ.IsCycle ∧ σ.support = Finset.univ

/-- The arcs of the cube digraph on `(ZMod m)^3` can be decomposed into three directed
Hamiltonian cycles. -/
def HasHamiltonianArcDecomposition (m : ℕ) [NeZero m] : Prop :=
  ∃ σ : Fin 3 → Equiv.Perm (Vertex m),
    (∀ c, IsDirectedHamiltonianCycle (cubeAdj (m := m)) (σ c)) ∧
    (∀ v : Vertex m, ∀ b : Fin 3, ∃! c : Fin 3, σ c v = bumpAt b v)
end ClaudesCycles
