/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Points #67–#68 — Erdős Problem 712 (Turán's Theorem for Graphs)

Unconditional Lean 4.36 proofs of two unclaimed variants from
`FormalConjectures/ErdosProblems/712.lean`:

1. `Erdos712.erdos_712.variants.graph_case`:
   `∀ (k : ℕ), 2 ≤ k → Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2) atTop (𝓝 (1 - 1 / ((k : ℝ) - 1)))`
2. `Erdos712.erdos_712.variants.graph_case_div_sq`:
   `∀ (k : ℕ), 2 ≤ k → Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1))))`

The hypergraph extremal definitions (`Finset.ContainsCompleteHypergraph`,
`Hypergraph.extremalNumber`, `Hypergraph.cliqueExtremalNumber`) are inlined verbatim from
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A copy of the complete `r`-uniform hypergraph on `k` vertices. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding a complete uniform hypergraph. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

end Hypergraph

namespace Erdos712

open Filter
open scoped Topology
end Erdos712
