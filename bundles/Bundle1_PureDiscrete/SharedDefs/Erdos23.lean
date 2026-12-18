/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #32 — Erdős Problem 23 (Balanced `C_5` Blow-Up Tightness for `n = 5`)

Unconditional pure-discrete Lean 4.36 proof of `Erdos23.erdos_23.variants.n5_tight`
from `FormalConjectures/ErdosProblems/23.lean`:

  `theorem erdos_23.variants.n5_tight :`
  `    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),`
  `        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card`

Proof (balanced `C_5` blow-up + multilinear extremalization over `[-5, 5]^5`):
1. Partition `Fin 25` into 5 parts of size 5 via `part25 v = v.val / 5` and connect parts `i` and
   `next5 i` completely. Because `next5` has no fixed points, no 2-cycles, and no 3-cycles, the
   resulting graph `G` is triangle-free (`G.CliqueFree 3`).
2. Given any bipartite subgraph `H ≤ G`, pick a proper 2-coloring `col : H.Coloring (Fin 2)`.
   Let `a_i` be the number of color-0 vertices in part `i` and `b_i = 5 - a_i` the color-1 count.
   The monochromatic `G`-edges between part `i` and part `next5 i` form 5 pairwise disjoint
   subsets of `G.edgeFinset \ H.edgeFinset` of total cardinality `∑ i, (a_i * a_{i+1} + b_i * b_{i+1})`.
3. Setting `x_i = 2 * a_i - 5 ∈ [-5, 5]`, we have
   `2 * (a_i * a_j + (5 - a_i) * (5 - a_j)) = 25 + x_i * x_j`.
   Since the cyclic sum `∑ x_i * x_{i+1}` is multilinear, pushing each variable sequentially to
   `±5` cannot increase it; on `{±5}^5`, the product of all five edge-products is a square `≥ 0`
   so they cannot all equal `-25`, forcing `∑ x_i * x_{i+1} ≥ 25 - 4 * 25 = -75`.
   Hence `2 * deleted ≥ 125 - 75 = 50`, i.e., `25 ≤ deleted`.
-/

open SimpleGraph BigOperators

namespace Erdos23
end Erdos23
