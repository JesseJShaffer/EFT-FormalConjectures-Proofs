/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import SharedDefs.AgohGiuga
public import SharedDefs.ClaudesCycles
public import SharedDefs.DigraphCommon
public import SharedDefs.Erdos1008
public import SharedDefs.Erdos1189
public import SharedDefs.Erdos138
public import SharedDefs.Erdos150
public import SharedDefs.Erdos151
public import SharedDefs.Erdos23
public import SharedDefs.Erdos273
public import SharedDefs.Erdos291
public import SharedDefs.Erdos292
public import SharedDefs.Erdos602
public import SharedDefs.Erdos629
public import SharedDefs.Erdos723
public import SharedDefs.Erdos778
public import SharedDefs.Erdos934
public import SharedDefs.EswarathasanLevineConjecture
public import SharedDefs.Green22
public import SharedDefs.Mersenne
public import SharedDefs.OeisA100478
public import SharedDefs.RamseyNumbers
public import SharedDefs.RowlandSequence
public import SharedDefs.SeymourSecondNeighborhoodConjecture
public import SharedDefs.SumnerUniversalTournamentConjecture

set_option autoImplicit false

@[expose] public section

/-! ### AgohGiuga -/

section
namespace AgohGiuga

theorem agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga
    (a : ℕ) (ha : IsStrongGiuga a) : 9 ≤ a.primeFactors.card := by
  sorry

end AgohGiuga
end

/-! ### ClaudesCycles -/

section
namespace ClaudesCycles

theorem cube_hamiltonian_arc_decomposition_impossible_m2 :
    ¬ HasHamiltonianArcDecomposition 2 := by
  sorry

end ClaudesCycles
end

/-! ### Erdos1008 -/

section
open SimpleGraph
namespace Erdos1008

theorem erdos_1008.variants.folkman (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H := by
  sorry

end Erdos1008
end

/-! ### Erdos1189 -/

section
namespace Erdos1189

theorem erdos_1189.variants.simpson (M : Finset ℕ) (hM : IsIrreducibleCoveringSet M) :
    ∀ n ∈ M, n ≤ 2 ^ (M.card - 1) := by
  sorry

end Erdos1189
end

/-! ### Erdos138 -/

section
namespace Erdos138

theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  sorry

end Erdos138
end

/-! ### Erdos150 -/

section
namespace Erdos150

theorem erdos_150.variants.seymour (m : ℕ) : 3 ^ m ≤ maxMinimalCuts (3 * m + 2) := by
  sorry

end Erdos150
end

section
namespace Erdos150

theorem erdos_150.variants.erdos_nesetril :
    ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m := by
  sorry

end Erdos150
end

/-! ### Erdos151 -/

section
open SimpleGraph
namespace Erdos151

theorem erdos_151.variants.cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  sorry

end Erdos151
end

section
open SimpleGraph
namespace Erdos151

theorem erdos_151.variants.sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  sorry

end Erdos151
end

/-! ### Erdos23 -/

section
open SimpleGraph BigOperators
namespace Erdos23

open scoped Classical in
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  sorry

end Erdos23
end

/-! ### Erdos273 -/

section
open scoped Pointwise
namespace Erdos273

theorem erdos_273.variants.three : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  sorry

end Erdos273
end

/-! ### Erdos291 -/

section
open Nat Finset Set
namespace Erdos291

theorem erdos_291.parts.ii :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  sorry

end Erdos291
end

/-! ### Erdos292 -/

section
namespace Erdos292

theorem erdos_292.variants.mul : ∀ m ∈ A, ∀ n ∈ A, m * n ∈ A := by
  sorry

end Erdos292
end

section
namespace Erdos292

theorem erdos_292.variants.prime_pow : ∀ n ∈ A, ¬ IsPrimePow n := by
  sorry

end Erdos292
end

section
namespace Erdos292

theorem erdos_292.variants.two_mul : ∀ n ∈ A, 1 < n → 2 * n ∈ A := by
  sorry

end Erdos292
end

/-! ### Erdos602 -/

section
open Set
namespace Erdos602

theorem erdos_602.variants.countable_index :
    ∀ {α : Type*} (A : ℕ → Set α),
      (∀ i, (A i).Countable ∧ (A i).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
      (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
      HasPropertyB ℕ A := by
  sorry

end Erdos602
end

/-! ### Erdos629 -/

section
open SimpleGraph
namespace Erdos629

theorem erdos_629.variants.n_two : n 2 = 6 := by
  sorry

end Erdos629
end

/-! ### Erdos723 -/

section
open Configuration
namespace Erdos723

theorem erdos_723.variants.prime_power_is_projplane_order :
    ∀ n, IsPrimePow n → ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (pp : ProjectivePlane P L), pp.order = n := by
  sorry

end Erdos723
end

/-! ### Erdos778 -/

section
namespace Erdos778

theorem erdos_778.variants.clique_succ {n : ℕ} (hn : 2 ≤ n) (h : AliceWinsClique n) :
    ¬ AliceWinsClique (n + 1) ∧ ¬ AliceWinsClique (n + 2) := by
  sorry

end Erdos778
end

/-! ### Erdos934 -/

section
namespace Erdos934

theorem erdos_934.variants.h_one : ∀ d : ℕ, d ≠ 2 → h 1 d = d + 1 := by
  sorry

end Erdos934
end

section
namespace Erdos934

theorem erdos_934.variants.h_two :
    (∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) ∧
      ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4 := by
  sorry

end Erdos934
end

/-! ### EswarathasanLevineConjecture -/

section
namespace EswarathasanLevineConjecture

theorem eswarathasan_levine_three_elements_subset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ) ⊆ harmonicNumDivisibleSet p := by
  sorry

end EswarathasanLevineConjecture
end

/-! ### Green22 -/

section
open Finset
namespace Green22

theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →
    ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  sorry

end Green22
end

/-! ### Mersenne -/

section
namespace Mersenne

theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  sorry

end Mersenne
end

/-! ### OeisA100478 -/

section
open scoped Nat.Prime
namespace OeisA100478

theorem conjecture:
  ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ),
  ∀ᶠ n in Filter.atTop, aGeneral v n = c := by
  sorry

end OeisA100478
end

/-! ### RamseyNumbers -/

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_three_three : R(3, 3) = 6 := by
  sorry

end RamseyNumbers
end

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_three_four : R(3, 4) = 9 := by
  sorry

end RamseyNumbers
end

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_three_five : R(3, 5) = 14 := by
  sorry

end RamseyNumbers
end

section
open SimpleGraph
local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l
namespace RamseyNumbers

theorem ramsey_number_four_four : R(4, 4) = 18 := by
  sorry

end RamseyNumbers
end

/-! ### RowlandSequence -/

section
namespace RowlandSequence

theorem rowland_diff_eq_one_or_prime {n : ℕ} (hn : 2 ≤ n) :
    rowlandDiff n = 1 ∨ (rowlandDiff n).Prime := by
  sorry

end RowlandSequence
end

/-! ### SeymourSecondNeighborhoodConjecture -/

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

/-! ### SumnerUniversalTournamentConjecture -/

section
open SimpleGraph Digraph
namespace SumnerUniversalTournamentConjecture

theorem sumner_conjecture.variants.sharp (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Digraph W) (_ : DecidableRel D.Adj),
      Fintype.card W = n ∧ IsOrientedTree D ∧
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : Digraph V) (_ : DecidableRel G.Adj),
        Fintype.card V = 2 * n - 3 ∧ G.IsTournament ∧ ¬ Embeds D G := by
  sorry

end SumnerUniversalTournamentConjecture
end
