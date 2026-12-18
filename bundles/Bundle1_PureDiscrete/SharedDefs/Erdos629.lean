/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Points #35 & #37 — Erdős Problem 629 (Property B Equivalence & `n(2) = 6`)

Unconditional pure-discrete Lean 4.36 proofs matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/List.lean`
  - `SimpleGraph.IsKChoosable`, `SimpleGraph.listChromaticNumber`
- `FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`
  - `Finset.IsUniform`, `Finset.IsProperHypergraphColoring`, `Finset.HypergraphColorable`,
    `Finset.HasHypergraphChromaticNumber`, `Hypergraph.minChromaticEdges`
- `FormalConjectures/ErdosProblems/629.lean`
  - `Erdos629.n`, `Erdos629.n_le`
  - `Erdos629.erdos_629.variants.property_b` (Peg Board Point #35)
  - `Erdos629.erdos_629.variants.n_two` (Peg Board Point #37)
-/

namespace SimpleGraph

/--
A graph $G$ is $k$-choosable if for any assignment of a list of $k$ colours to each vertex of $G$
(perhaps different lists for different vertices) a colouring of each vertex by a colour on its list
can be chosen such that adjacent vertices receive distinct colours.
-/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
The list chromatic number $\chi_L(G)$, defined to be the minimal $k$ such that $G$ is
$k$-choosable. It is `0` if $G$ is not $k$-choosable for any $k$, which can only happen for an
infinite graph.
-/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

namespace Finset

/-- Every edge has exactly `r` vertices. -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring {V : Type*} (H : Finset (Finset V)) {C : Type*} (c : V → C) :
    Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The edge family has a weak proper coloring with `k` colors. -/
def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- The weak chromatic number is exactly `k`. -/
def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Hypergraph

/-- Minimum edge count for chromatic number `k`, with infinity when no such graph exists. -/
noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

end Hypergraph

namespace Erdos629

open SimpleGraph

/-- $n(k)$: the least number of vertices of a bipartite graph $G$ with $\chi_L(G) > k$.
Bipartite means `Colorable 2`, as in [ERT80], which asks for the least number of nodes of a
$2$-colorable graph that is not $k$-choosable. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}
end Erdos629
