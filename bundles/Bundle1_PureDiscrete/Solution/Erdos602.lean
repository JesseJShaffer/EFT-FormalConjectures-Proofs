/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Data.Set.Card
public import SharedDefs.Erdos602

set_option autoImplicit false

@[expose] public section

open Set
namespace Erdos602

/--
**Countable index set case.**

If the index set is countable, the answer is yes, and the intersection
condition is unnecessary. This is Bernstein's Lemma:
every countable system of infinite sets has Property B.
-/
theorem erdos_602.variants.countable_index :
    ∀ {α : Type*} (A : ℕ → Set α),
      (∀ i, (A i).Countable ∧ (A i).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
      (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
      HasPropertyB ℕ A := by
  intro α A hCI hFin _hNcard
  have hPair : ∀ n : ℕ, ∃ a b : α,
      a ∈ A n ∧ (∀ i < n, a ∉ A i) ∧
      b ∈ A n ∧ (∀ i < n, b ∉ A i) ∧ a ≠ b := by
    intro n
    let B : Set α := ⋃ i ∈ (Finset.range n : Set ℕ), (A n ∩ A i)
    have hB_fin : B.Finite := by
      have hsub : ∀ s : Finset ℕ, (∀ i ∈ s, i < n) → (⋃ i ∈ (s : Set ℕ), (A n ∩ A i)).Finite := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · intro _
          simp only [Finset.coe_empty, Set.biUnion_empty]
          exact Set.finite_empty
        · intro k s' _ ih hk
          rw [Finset.coe_insert, Set.biUnion_insert]
          have hkn : k < n := hk k (Finset.mem_insert_self k s')
          have hs' : ∀ i ∈ s', i < n := fun i hi => hk i (Finset.mem_insert_of_mem hi)
          exact (hFin n k (Nat.ne_of_gt hkn)).union (ih hs')
      exact hsub (Finset.range n) (fun i hi => Finset.mem_range.mp hi)
    have hP_inf : (A n \ B).Infinite := (hCI n).2.sdiff hB_fin
    obtain ⟨a, haP⟩ := hP_inf.nonempty
    have hP2_inf : ((A n \ B) \ {a}).Infinite := hP_inf.sdiff (Set.finite_singleton a)
    obtain ⟨b, ⟨hbP, hba⟩⟩ := hP2_inf.nonempty
    have hmem_avoid : ∀ x ∈ A n \ B, x ∈ A n ∧ ∀ i < n, x ∉ A i := by
      intro x ⟨hxA, hxnotB⟩
      refine ⟨hxA, fun i hi hxAi => hxnotB ?_⟩
      exact Set.mem_biUnion (Finset.mem_range.mpr hi) ⟨hxA, hxAi⟩
    obtain ⟨haA, haAvoid⟩ := hmem_avoid a haP
    obtain ⟨hbA, hbAvoid⟩ := hmem_avoid b hbP
    have hab : a ≠ b := fun h => hba (Set.mem_singleton_iff.mpr h.symm)
    exact ⟨a, b, haA, haAvoid, hbA, hbAvoid, hab⟩
  let a : ℕ → α := fun n => Exists.choose (hPair n)
  let b : ℕ → α := fun n => Exists.choose (Exists.choose_spec (hPair n))
  have hspec : ∀ n : ℕ,
      a n ∈ A n ∧ (∀ i < n, a n ∉ A i) ∧
      b n ∈ A n ∧ (∀ i < n, b n ∉ A i) ∧ a n ≠ b n :=
    fun n => Exists.choose_spec (Exists.choose_spec (hPair n))
  have hdisj : ∀ m n : ℕ, a m ≠ b n := by
    intro m n hEq
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hbm : b n ∈ A m := hEq ▸ (hspec m).1
      exact (hspec n).2.2.2.1 m hlt hbm
    · exact (hspec m).2.2.2.2 hEq
    · have han : a m ∈ A n := hEq.symm ▸ (hspec n).2.2.1
      exact (hspec m).2.1 n hgt han
  let f : α → Fin 2 := fun x => @ite (Fin 2) (∃ m : ℕ, x = a m) (Classical.propDecidable _) 0 1
  refine ⟨f, fun n hMono => ?_⟩
  have hfa : f (a n) = 0 := by
    change (@ite (Fin 2) (∃ m : ℕ, a n = a m) (Classical.propDecidable _) 0 1) = 0
    cases Classical.propDecidable (∃ m : ℕ, a n = a m) with
    | isTrue _ => rfl
    | isFalse h => exact False.elim (h ⟨n, rfl⟩)
  have hfb : f (b n) = 1 := by
    change (@ite (Fin 2) (∃ m : ℕ, b n = a m) (Classical.propDecidable _) 0 1) = 1
    cases Classical.propDecidable (∃ m : ℕ, b n = a m) with
    | isTrue h =>
      obtain ⟨m, hm⟩ := h
      exact False.elim (hdisj m n hm.symm)
    | isFalse _ => rfl
  have hEq : f (a n) = f (b n) := hMono (a n) (hspec n).1 (b n) (hspec n).2.2.1
  rw [hfa, hfb] at hEq
  exact Nat.zero_ne_one (congrArg Fin.val hEq)

end Erdos602
