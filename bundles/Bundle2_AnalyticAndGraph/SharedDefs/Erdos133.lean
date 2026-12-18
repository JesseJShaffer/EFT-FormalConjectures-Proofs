/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #56 — Erdős Problem 133 (Moore Lower Bound on Diameter-2 Triangle-Free Graphs)

Unconditional Lean 4.36 proof of `Erdos133.erdos_133.variants.lower_bound` from
`FormalConjectures/ErdosProblems/133.lean`:

  `theorem erdos_133.variants.lower_bound : ∀ ε : ℝ, 0 < ε →`
  `    ∀ᶠ n : ℕ in atTop, (1 - ε) * √n ≤ f n`

Proof summary:
1. For `n ≥ 3`, the star graph `K_{1, n-1}` on `Fin n` (center `0` adjacent to all `i ≠ 0`) is
   triangle-free (`CliqueFree 3`), has extended diameter `2` (hence `diam = 2`), and has all
   vertex degrees `≤ n`. Thus the feasible set defining `f n` via `sInf` is nonempty for `n ≥ 3`.
2. For any graph `G : SimpleGraph (Fin n)` with `G.diam = 2` and maximum degree `≤ d`,
   `G.ediam = 2` gives a walk of length `≤ 2` from a fixed vertex `v₀` to every `w : Fin n`.
   Hence `Finset.univ` is covered by `{v₀}`, `N(v₀)`, and `⋃_{u ∈ N(v₀)} (N(u) \ {v₀})`.
   Since `v₀ ∈ N(u)` for each `u ∈ N(v₀)`, counting gives
   `n ≤ 1 + d + d * (d - 1) ≤ d ^ 2 + 1`.
3. Applying the Moore bound to `d = f n` (via `Nat.sInf_mem`) yields `n ≤ (f n) ^ 2 + 1` for
   all `n ≥ 3`. For `0 < ε < 1` and `n ≥ max 3 ⌈1 / (ε * (2 - ε))⌉`, we have
   `((1 - ε) * √n) ^ 2 ≤ n - 1 ≤ (f n : ℝ) ^ 2`, giving `(1 - ε) * √n ≤ f n`.
-/

open Filter SimpleGraph

namespace Erdos133

open scoped Classical in
/--
`f n` is the least possible maximum degree of a triangle-free graph on `n` vertices with
diameter `2`, i.e. the largest `f` such that every such graph has a vertex of degree `≥ f`.
-/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {d | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.diam = 2 ∧ ∀ v, G.degree v ≤ d}
end Erdos133
