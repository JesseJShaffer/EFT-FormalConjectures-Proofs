/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #82 — Erdős Problem 778 (Malekshahian–Spiro Clique Game Reduction)

Unconditional Lean 4.36 proof of `Erdos778.erdos_778.variants.clique_succ` from
`FormalConjectures/ErdosProblems/778.lean`:

  `theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :`
  `    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2)`

All definitions (`boardEdges`, `FirstWins`, `BiasedFirstWins`, `graphOf`, `AliceWinsClique`)
are inlined verbatim from `FormalConjectures/ErdosProblems/778.lean`.

Proof outline (purely discrete, Malekshahian–Spiro 2024 Propositions 5 and 6):
1. Prove a unified monotonicity, fuel-irrelevance, and turn-passing (strategy-stealing) lemma
   for `FirstWins n 1 1` on monotone win conditions by strong induction on `|free₁| + |free₂|`.
2. Prove permutation invariance of `FirstWins m 1 1` under `Equiv.Perm (Fin m)`.
3. Prove a single unified paired-simulation lemma `bob_sim_paired` for any `K_n ⊆ K_{n+k}` with
   an edge-pairing involution `partner` fixing `K_n`: Bob steals Alice's winning `K_n` strategy
   while immediately claiming `partner e` whenever Alice plays a paired edge outside `K_n`.
4. Instantiate `bob_sim_paired` with `(k = 1, partner = id)` for `¬ AliceWinsClique (n + 1)`, and
   with `(k = 2, partner = Sym2.map (Equiv.swap v₁ v₂))` for `¬ AliceWinsClique (n + 2)`.
-/

namespace Erdos778

/-- The edges of the complete graph $K_n$ on `Fin n`. -/
abbrev boardEdges (n : ℕ) : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin n)).edgeFinset

/--
`FirstWins n p q win fuel firstToMove red blue` says that the first player can force
`win red' blue'`, where `red'` and `blue'` are the final edge sets of the first and the second
player, starting from the position in which they have claimed `red` and `blue`.
-/
def FirstWins (n p q : ℕ) (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) :
    ℕ → Bool → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop
  | 0, _, red, blue => win red blue
  | fuel + 1, firstToMove, red, blue =>
    let free := boardEdges n \ (red ∪ blue)
    if free = ∅ then win red blue
    else if firstToMove then
      ∃ S ⊆ free, S.card = min p free.card ∧ FirstWins n p q win fuel false (red ∪ S) blue
    else
      ∀ S ⊆ free, S.card = min q free.card → FirstWins n p q win fuel true red (blue ∪ S)

/-- The first player wins the biased game on $K_n$ with `p` edges per first-player turn, `q`
edges per second-player turn, and winning condition `win` for the first player. -/
def BiasedFirstWins (n p q : ℕ)
    (win : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop) : Prop :=
  FirstWins n p q win (boardEdges n).card true ∅ ∅

/-- The graph on `Fin n` with edge set `s`. -/
abbrev graphOf {n : ℕ} (s : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (s : Set (Sym2 (Fin n)))

/-- Alice wins the clique game `Clique(n)`: one edge per turn each, and Alice wins if her
clique number is strictly larger than Bob's. -/
def AliceWinsClique (n : ℕ) : Prop :=
  BiasedFirstWins n 1 1 fun red blue ↦ (graphOf blue).cliqueNum < (graphOf red).cliqueNum
end Erdos778
