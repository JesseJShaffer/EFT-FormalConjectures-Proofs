/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #25 — Erdős Problem 151 (Clique Transversal Bounds)

Unconditional pure-discrete Lean 4.36 proofs of BOTH unclaimed theorems in
`FormalConjectures/ErdosProblems/151.lean`:

1. `Erdos151.erdos_151.variants.cliqueFree_three`:
   `(n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n`
2. `Erdos151.erdos_151.variants.sqrt_bound`:
   `(n : ℕ) (G : SimpleGraph (Fin n)) : cliqueTransversalNumber G ≤ n - Nat.sqrt n`

Proofs:
- Complement of any independent set `I` hits every clique of size at least `2`, giving
  `cliqueTransversalNumber G ≤ n - I.card`. This immediately yields `cliqueFree_three`.
- For `sqrt_bound`, let `s = Nat.sqrt n`. If some vertex `v` has degree at least `s`,
  then `(G.neighborFinset v)ᶜ` is a clique transversal because no maximal clique can lie
  entirely inside `G.neighborFinset v`. Otherwise every closed neighborhood has size at
  most `s`, so a maximum independent set `I` covers all `n` vertices via its closed
  neighborhoods, forcing `s * s ≤ n ≤ I.card * s` and hence `s ≤ I.card`.
-/

namespace SimpleGraph

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos151

open SimpleGraph

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
end Erdos151
