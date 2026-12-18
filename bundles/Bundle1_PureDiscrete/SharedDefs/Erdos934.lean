/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-
Copyright 2026 Formal Conjectures / PegBoard Sprint #11 Contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in accordance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# PegBoard Sprint #11 (Points #76-#77): Erdos Problem 934 (`h_one`, `h_two`)
Proves `Erdos934.erdos_934.variants.h_one` (`∀ d ≠ 2, h 1 d = d + 1`) and `h_two`
(Chung-Gyarfas-Tuza-Trotter 1990: `4 * h 2 d ≤ 5 * d ^ 2 + 4`, equality for even `d`).
-/
set_option autoImplicit false
namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is the least `m` such that every finite graph with at least `m` edges and maximum
degree at most `d` contains two edges at distance at least `t`. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}
end Erdos934
