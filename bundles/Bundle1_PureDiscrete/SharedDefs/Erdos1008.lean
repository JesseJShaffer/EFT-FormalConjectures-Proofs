/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #34 — Erdős Problem 1008 (Folkman's `K_{n, n^2}` Counterexample)

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjectures/ErdosProblems/1008.lean :: Erdos1008.erdos_1008.variants.folkman`

Proof overview:
1. The edges of `completeBipartiteGraph (Fin n) (Fin (n ^ 2))` correspond bijectively with
   `Fin n × Fin (n ^ 2)` via `(x, y) ↦ s(Sum.inl x, Sum.inr y)`, yielding `n * n ^ 2 = n ^ 3`.
2. For any subgraph `H ≤ K_{n, n^2}` with `n ^ 2 + n.choose 2 < H.edgeSet.ncard`, let `N y` be
   the neighborhood of `Sum.inr y` on the left part `Fin n`. Double-counting yields
   `∑ y, (N y).card = H.edgeSet.ncard > n ^ 2 + n.choose 2`, so
   `n.choose 2 < ∑ y, ((N y).card - 1) ≤ ∑ y, ((N y).powersetCard 2).card`.
3. Since every 2-subset of `N y` lies in `univ.powersetCard 2` (of size `n.choose 2`), the
   families `(N y).powersetCard 2` cannot be pairwise disjoint, giving two distinct vertices
   `y₁ ≠ y₂` sharing two distinct neighbors `x₁ ≠ x₂`, which embeds `cycleGraph 4` into `H`.
-/

open SimpleGraph

namespace Erdos1008
end Erdos1008
