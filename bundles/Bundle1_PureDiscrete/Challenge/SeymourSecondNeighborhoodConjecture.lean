/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import SharedDefs.SeymourSecondNeighborhoodConjecture

set_option autoImplicit false

section
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace SeymourSecondNeighborhoodConjecture

theorem seymour_second_neighborhood_conjecture.variants.tournament
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (hD : D.IsTournament) :
    ∃ v, (outNeighbors D v).card ≤ (secondOutNeighbors D v).card := by
  sorry

end SeymourSecondNeighborhoodConjecture
end
