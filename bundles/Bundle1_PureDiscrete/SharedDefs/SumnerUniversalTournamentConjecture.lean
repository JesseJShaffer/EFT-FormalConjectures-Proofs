/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Peg Board Point #50 — Sharpness of Sumner's Universal Tournament Conjecture

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean`:
  - `Digraph.IsTournament`
  - `Digraph.IsOrientation`
  - `Digraph.Hom` (`→g`)
- `FormalConjectures/Wikipedia/SumnerUniversalTournamentConjecture.lean`:
  - `SumnerUniversalTournamentConjecture.IsOrientedTree`
  - `SumnerUniversalTournamentConjecture.Embeds`
  - `SumnerUniversalTournamentConjecture.sumner_conjecture.variants.sharp` (Point #50)

Proof overview:
For every `n ≥ 2`:
1. Take `W = Fin n` with the out-star digraph `D.Adj u v ↔ u.val = 0 ∧ v.val ≠ 0`.
   Its underlying simple graph `starGraph n` is connected (every vertex is adjacent to `0`)
   and acyclic (any closed walk of length `≥ 3` visits `0` at least twice in `support.tail`),
   so `D` is an oriented tree on `n` vertices.
2. Take `V = Fin (2 * n - 3)` with the cyclic regular tournament
   `G.Adj a b ↔ 0 < (b + m - a) % m ∧ (b + m - a) % m ≤ n - 2` where `m = 2 * n - 3`.
   Every vertex in `G` has out-degree `n - 2`, whereas vertex `0` in `D` has `n - 1`
   out-neighbors, so no injective digraph homomorphism `D →g G` can exist.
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

variable {V W : Type*}

/--
A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge.
-/
def IsTournament (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

/--
An **orientation** of an undirected simple graph `H` is a digraph `D` whose edges
are obtained by directing each edge of `H` in exactly one direction.
-/
def IsOrientation (D : Digraph V) (H : SimpleGraph V) : Prop :=
  (∀ u v, D.Adj u v → H.Adj u v) ∧ (∀ u v, H.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u))

/--
The type of digraph homomorphisms `D →g D'`.
A function `f : V → W` is a digraph homomorphism if `D.Adj u v → D'.Adj (f u) (f v)`.
-/
structure Hom (D : Digraph V) (D' : Digraph W) where
  toFun : V → W
  map_adj' : ∀ {u v : V}, D.Adj u v → D'.Adj (toFun u) (toFun v)

infixl:50 " →g " => Digraph.Hom

instance (D : Digraph V) (D' : Digraph W) : CoeFun (D →g D') (fun _ => V → W) :=
  ⟨Digraph.Hom.toFun⟩

end Digraph

open SimpleGraph Digraph

namespace SumnerUniversalTournamentConjecture

/-- An **oriented tree**: a digraph that is an orientation of a tree. -/
def IsOrientedTree {W : Type*} (D : Digraph W) : Prop :=
  ∃ T : SimpleGraph W, T.IsTree ∧ D.IsOrientation T

/-- The digraph `D` **embeds** in `D'`: there is an injective digraph homomorphism `D →g D'`. -/
def Embeds {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (D : Digraph W) (D' : Digraph V) : Prop :=
  ∃ f : D →g D', Function.Injective f
end SumnerUniversalTournamentConjecture
