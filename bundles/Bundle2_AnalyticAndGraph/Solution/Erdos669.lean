/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SharedDefs.Erdos669

set_option autoImplicit false

@[expose] public section

open scoped EuclideanGeometry
namespace Erdos669

section OrchardKTwo

private noncomputable def pairSpan (pair : Finset ℝ²) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ (pair : Set ℝ²)

private lemma determined_lines_subset_image_powersetCard (S : Finset ℝ²) :
    { affineSpan ℝ {p, q} | (p ∈ (S : Set ℝ²)) (q ∈ (S : Set ℝ²)) (_ : p ≠ q) } ⊆
      pairSpan '' ((S.powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)) := by
  rintro L ⟨p, hp, q, hq, hpq, rfl⟩
  refine ⟨{p, q}, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair hpq⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_coe.mp hp
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_coe.mp hq
  · simp only [pairSpan, Finset.coe_pair]

private lemma ncard_le_choose_two_of_subset_determined (S : Finset ℝ²)
    (T : Set (AffineSubspace ℝ ℝ²))
    (hT : T ⊆ { affineSpan ℝ {p, q} | (p ∈ (S : Set ℝ²)) (q ∈ (S : Set ℝ²)) (_ : p ≠ q) }) :
    T.ncard ≤ S.card.choose 2 := by
  have hsub := hT.trans (determined_lines_subset_image_powersetCard S)
  have hfin : ((S.powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)).Finite :=
    (S.powersetCard 2).finite_toSet
  have hle1 : T.ncard ≤
      (pairSpan '' ((S.powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²))).ncard :=
    Set.ncard_le_ncard hsub (hfin.image pairSpan)
  have hle2 : (pairSpan '' ((S.powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²))).ncard ≤
      ((S.powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)).ncard :=
    Set.ncard_image_le hfin
  have hcard : ((S.powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)).ncard =
      S.card.choose 2 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard]
  exact (hle1.trans hle2).trans hcard.le

private noncomputable def parabolaPt (x : ℝ) : ℝ² :=
  WithLp.toLp 2 (fun i : Fin 2 => if i.1 = 0 then x else x ^ 2)

private lemma parabolaPt_zero (x : ℝ) : parabolaPt x 0 = x := rfl

private lemma parabolaPt_one (x : ℝ) : parabolaPt x 1 = x ^ 2 := rfl

private lemma parabolaPt_injective : Function.Injective parabolaPt := by
  intro x y hxy
  have h0 : parabolaPt x 0 = parabolaPt y 0 := congrArg (fun v : ℝ² => v 0) hxy
  exact h0

private lemma parabola_mem_affineSpan_pair {a b c : ℝ}
    (hc : parabolaPt c ∈ affineSpan ℝ ({parabolaPt a, parabolaPt b} : Set ℝ²)) :
    c = a ∨ c = b := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hc
  obtain ⟨t, ht⟩ := hc
  have h0 : (1 - t) * a + t * b = c := by
    have hcoord := congrArg (fun v : ℝ² => v 0) ht
    simpa [AffineMap.lineMap_apply_module, parabolaPt_zero] using hcoord
  have h1 : (1 - t) * a ^ 2 + t * b ^ 2 = c ^ 2 := by
    have hcoord := congrArg (fun v : ℝ² => v 1) ht
    simpa [AffineMap.lineMap_apply_module, parabolaPt_one] using hcoord
  have hprod : (c - a) * (c - b) = 0 := by
    calc (c - a) * (c - b)
        = (c ^ 2 - a ^ 2) - (c - a) * (b + a) := by ring
      _ = (((1 - t) * a ^ 2 + t * b ^ 2) - a ^ 2) -
          (((1 - t) * a + t * b) - a) * (b + a) := by rw [← h1, ← h0]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with hca | hcb
  · left
    exact sub_eq_zero.mp hca
  · right
    exact sub_eq_zero.mp hcb

private noncomputable def parabolaSet (n : ℕ) : Finset ℝ² :=
  (Finset.range n).image (fun k : ℕ => parabolaPt (k : ℝ))

private lemma parabolaSet_card (n : ℕ) : (parabolaSet n).card = n := by
  unfold parabolaSet
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro x y hxy
    exact Nat.cast_injective (parabolaPt_injective hxy)

private lemma parabolaSet_inter_affineSpan_pair (n : ℕ) {p q : ℝ²}
    (hp : p ∈ (parabolaSet n : Set ℝ²)) (hq : q ∈ (parabolaSet n : Set ℝ²)) :
    (↑(affineSpan ℝ ({p, q} : Set ℝ²)) : Set ℝ²) ∩ (parabolaSet n : Set ℝ²) = {p, q} := by
  obtain ⟨kp, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
  obtain ⟨kq, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
  ext r
  constructor
  · rintro ⟨hrSpan, hrS⟩
    obtain ⟨kr, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hrS)
    rcases parabola_mem_affineSpan_pair hrSpan with h1 | h2
    · left
      rw [h1]
    · right
      rw [h2]
      exact Set.mem_singleton _
  · rintro (rfl | rfl)
    · exact ⟨subset_affineSpan ℝ _ (Set.mem_insert _ _), hp⟩
    · exact ⟨subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hq⟩

private lemma parabolaSet_pairSpan_inter (n : ℕ) {pair : Finset ℝ²}
    (hpair : pair ∈ (parabolaSet n).powersetCard 2) :
    (↑(pairSpan pair) : Set ℝ²) ∩ (parabolaSet n : Set ℝ²) = (pair : Set ℝ²) := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  have hp : p ∈ (parabolaSet n : Set ℝ²) := Finset.mem_coe.mpr (hsub (Finset.mem_insert_self p {q}))
  have hq : q ∈ (parabolaSet n : Set ℝ²) :=
    Finset.mem_coe.mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
  simpa only [pairSpan, Finset.coe_pair] using parabolaSet_inter_affineSpan_pair n hp hq

private lemma parabolaSet_pairSpan_injOn (n : ℕ) :
    Set.InjOn pairSpan (((parabolaSet n).powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)) := by
  intro u hu v hv huv
  have hcu : (u : Set ℝ²) = (v : Set ℝ²) := by
    rw [← parabolaSet_pairSpan_inter n (Finset.mem_coe.mp hu), huv,
      parabolaSet_pairSpan_inter n (Finset.mem_coe.mp hv)]
  exact Finset.coe_injective hcu

private lemma parabolaSet_linesExactly_eq (n : ℕ) :
    EuclideanGeometry.linesWithPointsFor 2 (parabolaSet n : Set ℝ²) =
      pairSpan '' (((parabolaSet n).powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)) := by
  ext L
  constructor
  · rintro ⟨hdet, -⟩
    exact determined_lines_subset_image_powersetCard (parabolaSet n) hdet
  · rintro ⟨pair, hpair, rfl⟩
    have hpair' := Finset.mem_coe.mp hpair
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair'
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : p ∈ (parabolaSet n : Set ℝ²) := Finset.mem_coe.mpr (hsub (Finset.mem_insert_self p {q}))
    have hq : q ∈ (parabolaSet n : Set ℝ²) :=
      Finset.mem_coe.mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    refine ⟨⟨p, hp, q, hq, hpq, by simp only [pairSpan, Finset.coe_pair]⟩, ?_⟩
    rw [parabolaSet_pairSpan_inter n hpair', Set.ncard_coe_finset, Finset.card_pair hpq]

private lemma parabolaSet_linesAtLeast_eq (n : ℕ) :
    linesWithAtLeastPointsFor 2 (parabolaSet n : Set ℝ²) =
      pairSpan '' (((parabolaSet n).powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)) := by
  ext L
  constructor
  · rintro ⟨hdet, -⟩
    exact determined_lines_subset_image_powersetCard (parabolaSet n) hdet
  · rintro ⟨pair, hpair, rfl⟩
    have hpair' := Finset.mem_coe.mp hpair
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hpair'
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hp : p ∈ (parabolaSet n : Set ℝ²) := Finset.mem_coe.mpr (hsub (Finset.mem_insert_self p {q}))
    have hq : q ∈ (parabolaSet n : Set ℝ²) :=
      Finset.mem_coe.mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    refine ⟨⟨p, hp, q, hq, hpq, by simp only [pairSpan, Finset.coe_pair]⟩, ?_⟩
    rw [parabolaSet_pairSpan_inter n hpair', Set.ncard_coe_finset, Finset.card_pair hpq]

private lemma parabolaSet_image_ncard (n : ℕ) :
    (pairSpan '' (((parabolaSet n).powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²))).ncard =
      n.choose 2 := by
  have hfin : (((parabolaSet n).powersetCard 2 : Finset (Finset ℝ²)) : Set (Finset ℝ²)).Finite :=
    ((parabolaSet n).powersetCard 2).finite_toSet
  rw [(Set.ncard_image_iff hfin).mpr (parabolaSet_pairSpan_injOn n), Set.ncard_coe_finset,
    Finset.card_powersetCard, parabolaSet_card n]

end OrchardKTwo

/--
$f_2(n)=F_2(n)=\binom{n}{2}$.
-/
theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨parabolaSet n, parabolaSet_card n, ?_⟩, ?_⟩
    · rw [parabolaSet_linesExactly_eq, parabolaSet_image_ncard]
    · rintro m ⟨S, rfl, rfl⟩
      exact ncard_le_choose_two_of_subset_determined S _ (fun L hL => hL.1)
  · apply IsGreatest.csSup_eq
    refine ⟨⟨parabolaSet n, parabolaSet_card n, ?_⟩, ?_⟩
    · rw [parabolaSet_linesAtLeast_eq, parabolaSet_image_ncard]
    · rintro m ⟨S, rfl, rfl⟩
      exact ncard_le_choose_two_of_subset_determined S _ (fun L hL => hL.1)

end Erdos669
