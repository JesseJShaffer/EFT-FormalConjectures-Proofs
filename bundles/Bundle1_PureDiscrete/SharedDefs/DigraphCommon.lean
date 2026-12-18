/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Finset.Card

set_option autoImplicit false

@[expose] public section

/-- A directed graph on vertex type `V` (`FormalConjecturesForMathlib`). -/
@[ext]
structure Digraph (V : Type*) where
  /-- The adjacency relation of a digraph. -/
  Adj : V → V → Prop

namespace Digraph

/-- A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge. -/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph
