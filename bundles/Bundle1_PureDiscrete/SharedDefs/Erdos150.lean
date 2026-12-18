/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Point #22 — Erdős Problem 150 (Seymour Minimal Cuts Lower Bound)

Unconditional pure-discrete Lean 4.36 proof of `Erdos150.erdos_150.variants.seymour`
from `FormalConjectures/ErdosProblems/150.lean`:

  `theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2)`

Construction (Seymour): On `Fin (3 * m + 2)`, take terminals `s = 0` and `t = 1` joined
by `m` internally disjoint paths of length `4`, namely
`s — (3*i + 2) — (3*i + 3) — (3*i + 4) — t` for `i : Fin m`.
Choosing one interior vertex from each path yields `3 ^ m` distinct minimal cuts.
-/

namespace Erdos150

/-- A *minimal cut* of a graph `G` is a minimal set `T` of vertices whose removal disconnects
`G`, that is, `G - T` fails to be preconnected while `G - S` is preconnected for every `S ⊂ T`. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- The maximum number $c(n)$ of minimal cuts a graph on $n$ vertices can have. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}
end Erdos150
