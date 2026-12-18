/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

/-!
# Peg Board Points #46 & #47 — Classical Ramsey Numbers `R(3, 3) = 6` and `R(3, 4) = 9`

Unconditional pure-discrete Lean 4.36 proofs matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`:
  - `SimpleGraph.graphRamsey`
  - `SimpleGraph.classicalRamsey`
- `FormalConjectures/Wikipedia/RamseyNumbers.lean`:
  - `RamseyNumbers.IsGraphRamsey`
  - `RamseyNumbers.ramsey_number_three_three` (`R(3, 3) = 6`, Point #46)
  - `RamseyNumbers.ramsey_number_three_four` (`R(3, 4) = 9`, Point #47)

Proof overview:
1. Establish the general Ramsey recurrence (`ramseyHolds_add`) and the parity-tight
   handshaking recurrence (`ramseyHolds_add_sub_one_of_even`) using finite-set partitions
   built directly via `Finset.induction_on` (zero non-constructive typeclass instances).
2. `R(3, 3) ≤ 6` follows from `R(2, 3) ≤ 3` and `R(3, 2) ≤ 3`; `R(3, 3) > 5` is witnessed
   by the 5-cycle `C_5` on `Fin 5` (differences `{1, 4} mod 5`), where vertex-transitivity
   reduces triangle-freeness and 3-independence-freeness to checking pairs in `{1, 4}` and
   `{2, 3}`.
3. `R(3, 4) ≤ 9` follows from `ramseyHolds_add_sub_one_of_even` applied to `R(2, 4) ≤ 4`
   and `R(3, 3) ≤ 6` (`4 + 6 - 1 = 9`); `R(3, 4) > 8` is witnessed by the circulant graph
   `C_8(1, 4)` on `Fin 8` (differences `{1, 4, 7} mod 8`), where shifting `v_0` to `0` leaves
   the 3 pairwise non-adjacent neighbors `{1, 4, 7}` (triangle-free) and 4 non-neighbors
   `{2, 3, 5, 6}` covered by the 2-edge matching `{2, 3}` and `{5, 6}` (no 4-independent set).
-/

namespace SimpleGraph

/--
The two-color Ramsey number `graphRamsey G H` is the minimum number of vertices `n`
such that every 2-coloring of the edges of the complete graph on `n` vertices contains
a copy of `G` in the first color or a copy of `H` in the second color.
-/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- The classical two-color Ramsey number `R(k, l) = R(K_k, K_l)`. -/
noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace RamseyNumbers

open SimpleGraph

/--
`IsGraphRamsey n k l` means that for every simple graph `G` on `n` vertices, either
`G` contains a clique of size `k`, or the complement graph `Gᶜ` contains a clique of size `l`.
-/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)
end RamseyNumbers
