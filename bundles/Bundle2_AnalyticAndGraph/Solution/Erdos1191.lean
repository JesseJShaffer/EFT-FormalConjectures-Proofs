/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SharedDefs.Erdos1191

set_option autoImplicit false

@[expose] public section

open scoped Classical
section ErdosSidonCore

noncomputable def finA (A : Set ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (· ∈ A)

lemma coe_finA (A : Set ℕ) (x : ℕ) : (finA A x : Set ℕ) = A ∩ Set.Icc 1 x := by
  ext n
  simp only [Finset.mem_coe, finA, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
    Set.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩

lemma card_finA_eq_ncard (A : Set ℕ) (x : ℕ) :
    (finA A x).card = (A ∩ Set.Icc 1 x).ncard := by
  rw [← coe_finA, Set.ncard_coe_finset]

lemma sidon_eq_of_sub {A : Set ℕ} (hAsid : IsSidon A)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : b₁ < a₁) (h₂ : b₂ < a₂) (heq : a₁ - b₁ = a₂ - b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by
    calc
      a₁ + b₂ = (a₁ - b₁ + b₁) + b₂ := by rw [Nat.sub_add_cancel h₁.le]
      _ = (a₂ - b₂ + b₂) + b₁ := by rw [heq]; ring
      _ = a₂ + b₁ := by rw [Nat.sub_add_cancel h₂.le]
  rcases hAsid a₁ ha₁ a₂ ha₂ b₂ hb₂ b₁ hb₁ hsum with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact ⟨rfl, rfl⟩
  · exact (lt_irrefl a₁ h₁).elim

lemma two_mul_orderedPairs_add_card (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter (fun p => p.2 < p.1)).card + S.card = S.card ^ 2 := by
  let ltSet := (S ×ˢ S).filter (fun p => p.2 < p.1)
  let gtSet := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let eqSet := (S ×ˢ S).filter (fun p => p.1 = p.2)
  have hgt_eq : gtSet = ltSet.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.swap]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩
      exact ⟨(b, a), ⟨⟨hb, ha⟩, hlt⟩, rfl⟩
    · rintro ⟨⟨c, d⟩, ⟨⟨hc, hd⟩, hlt⟩, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨hd, hc⟩, hlt⟩
  have hgt_card : gtSet.card = ltSet.card := by
    rw [hgt_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have heq_set : eqSet = S.image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp only [eqSet, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨c, hc, h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨⟨hc, hc⟩, rfl⟩
  have heq_card : eqSet.card = S.card := by
    rw [heq_set, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hunion : S ×ˢ S = (ltSet ∪ gtSet) ∪ eqSet := by
    ext ⟨a, b⟩
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inl ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint ltSet gtSet := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp1 hp2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h | h
    · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
    · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
  have htot : (S ×ˢ S).card = ltSet.card + gtSet.card + eqSet.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  rw [Finset.card_product, hgt_card, heq_card] at htot
  rw [sq, htot]
  ring

lemma sidon_trivial_bound {A : Set ℕ} (hAsid : IsSidon A) {x : ℕ} (hx : 1 ≤ x) :
    ((finA A x).card : ℝ) ≤ 3 * Real.sqrt (x : ℝ) := by
  let S := finA A x
  let P := (S ×ˢ S).filter (fun p => p.2 < p.1)
  have hcardP : P.card ≤ x := by
    have himg : P.image (fun p => p.1 - p.2) ⊆ Finset.Icc 1 x := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hp, rfl⟩
      have hmem := Finset.mem_filter.mp hp
      have ha_le : a ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmem.1).1).1).2
      have hlt : b < a := hmem.2
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, (Nat.sub_le a b).trans ha_le⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (P : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have hm₁ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      have hm₂ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      have ha₁ : a₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₁.1).1).2
      have hb₁ : b₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₁.1).2).2
      have ha₂ : a₂ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₂.1).1).2
      have hb₂ : b₂ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₂.1).2).2
      rcases sidon_eq_of_sub hAsid ha₁ hb₁ ha₂ hb₂ hm₁.2 hm₂.2 heq with ⟨rfl, rfl⟩
      rfl
    calc
      P.card = (P.image (fun p => p.1 - p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 x).card := Finset.card_le_card himg
      _ = x := by simp
  have hsq_nat : S.card ^ 2 ≤ 2 * x + S.card := by
    have h := two_mul_orderedPairs_add_card S
    have : 2 * P.card + S.card = S.card ^ 2 := h
    linarith
  have hsq_real : (S.card : ℝ) ^ 2 ≤ 2 * (x : ℝ) + (S.card : ℝ) := by
    exact_mod_cast hsq_nat
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hxR
  have hsqrt_sq : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt (by linarith)
  have hle_two_add : (S.card : ℝ) ≤ 2 * Real.sqrt (x : ℝ) + 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : 2 * Real.sqrt (x : ℝ) < (S.card : ℝ) - 1 := by linarith
    have h2 : (2 * Real.sqrt (x : ℝ)) ^ 2 < ((S.card : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith
  linarith

noncomputable def blk (A : Set ℕ) (m k : ℕ) : Finset ℕ :=
  (Finset.Ioc (k * m) ((k + 1) * m)).filter (· ∈ A)

lemma blk_disjoint (A : Set ℕ) (m : ℕ) :
    Pairwise (fun k₁ k₂ => Disjoint (blk A m k₁) (blk A m k₂)) := by
  intro k₁ k₂ hne
  refine Finset.disjoint_left.mpr ?_
  intro x hx₁ hx₂
  have h₁ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx₁).1
  have h₂ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx₂).1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : k₁ + 1 ≤ k₂ := hlt
    have hmul : (k₁ + 1) * m ≤ k₂ * m := Nat.mul_le_mul_right m hstep
    exact not_lt_of_ge (h₁.2.trans hmul) h₂.1
  · have hstep : k₂ + 1 ≤ k₁ := hgt
    have hmul : (k₂ + 1) * m ≤ k₁ * m := Nat.mul_le_mul_right m hstep
    exact not_lt_of_ge (h₂.2.trans hmul) h₁.1

lemma sum_blk_sq_le {A : Set ℕ} (hAsid : IsSidon A) {m K : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.Ico 1 (2 ^ K), (blk A m k).card ^ 2 ≤
      2 * m + (finA A (2 ^ K * m)).card := by
  let idx := Finset.Ico 1 (2 ^ K)
  let pairFn : ℕ → Finset (ℕ × ℕ) := fun k => ((blk A m k) ×ˢ (blk A m k)).filter (fun p => p.2 < p.1)
  let allPairs : Finset (ℕ × ℕ) := idx.biUnion pairFn
  have hpair_disj : Set.PairwiseDisjoint (idx : Set ℕ) pairFn := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp₁ hp₂
    have h1 : p.1 ∈ blk A m k₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have h2 : p.1 ∈ blk A m k₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    exact Finset.disjoint_left.mp (blk_disjoint A m hne) h1 h2
  have hall_card : allPairs.card = ∑ k ∈ idx, (pairFn k).card :=
    Finset.card_biUnion hpair_disj
  have hall_le_m : allPairs.card ≤ m := by
    have himg : allPairs.image (fun p => p.1 - p.2) ⊆ Finset.Icc 1 m := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
      have hfilt := Finset.mem_filter.mp hpk
      have ha := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hfilt.1).1).1
      have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hfilt.1).2).1
      refine Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hfilt.2, ?_⟩
      have h1 : a ≤ (k + 1) * m := ha.2
      have h2 : k * m ≤ b := hb.1.le
      have h3 : a - b ≤ (k + 1) * m - k * m :=
        (Nat.sub_le_sub_right h1 b).trans (Nat.sub_le_sub_left h2 ((k + 1) * m))
      have h4 : (k + 1) * m - k * m = m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      exact h4 ▸ h3
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (allPairs : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp h₁) with ⟨k₁, _, hp₁⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp h₂) with ⟨k₂, _, hp₂⟩
      have hm₁ := Finset.mem_filter.mp hp₁
      have hm₂ := Finset.mem_filter.mp hp₂
      have ha₁ : a₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₁.1).1).2
      have hb₁ : b₁ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₁.1).2).2
      have ha₂ : a₂ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₂.1).1).2
      have hb₂ : b₂ ∈ A := (Finset.mem_filter.mp (Finset.mem_product.mp hm₂.1).2).2
      rcases sidon_eq_of_sub hAsid ha₁ hb₁ ha₂ hb₂ hm₁.2 hm₂.2 heq with ⟨rfl, rfl⟩
      rfl
    calc
      allPairs.card = (allPairs.image (fun p => p.1 - p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 m).card := Finset.card_le_card himg
      _ = m := by simp
  have hblk_disj : Set.PairwiseDisjoint (idx : Set ℕ) (blk A m) :=
    fun _ _ _ _ hne => blk_disjoint A m hne
  have hsum_blk_le : ∑ k ∈ idx, (blk A m k).card ≤ (finA A (2 ^ K * m)).card := by
    rw [← Finset.card_biUnion hblk_disj]
    refine Finset.card_le_card ?_
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    have hmem := Finset.mem_filter.mp hxk
    have hIoc := Finset.mem_Ioc.mp hmem.1
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : k + 1 ≤ 2 ^ K := (Finset.mem_Ico.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hmem.2⟩
    · have hkm : 1 ≤ k * m := Nat.mul_pos hk1 hm
      exact hkm.trans hIoc.1.le
    · exact hIoc.2.trans (Nat.mul_le_mul_right m hk2)
  have hsum_sq :
      ∑ k ∈ idx, (blk A m k).card ^ 2 =
        2 * allPairs.card + ∑ k ∈ idx, (blk A m k).card := by
    rw [hall_card, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (two_mul_orderedPairs_add_card (blk A m k)).symm
  linarith

lemma sum_shell_blk_eq_diff (A : Set ℕ) {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (blk A m k).card) +
        (finA A (2 ^ j * m)).card =
      (finA A (2 ^ (j + 1) * m)).card := by
  let shell := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hdisj : Set.PairwiseDisjoint (shell : Set ℕ) (blk A m) :=
    fun _ _ _ _ hne => blk_disjoint A m hne
  have hunion : shell.biUnion (blk A m) ∪ finA A (2 ^ j * m) = finA A (2 ^ (j + 1) * m) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, blk, finA, Finset.mem_filter,
      Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_Icc, shell]
    constructor
    · rintro (⟨k, ⟨hk1, hk2⟩, ⟨hkm1, hkm2⟩, hxA⟩ | ⟨⟨hx1, hx2⟩, hxA⟩)
      · refine ⟨⟨?_, ?_⟩, hxA⟩
        · have h1 : 1 ≤ k * m := Nat.mul_pos (lt_of_lt_of_le (Nat.two_pow_pos j) hk1) hm
          exact h1.trans hkm1.le
        · exact hkm2.trans (Nat.mul_le_mul_right m hk2)
      · refine ⟨⟨hx1, hx2.trans ?_⟩, hxA⟩
        exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
    · rintro ⟨⟨hx1, hx2⟩, hxA⟩
      by_cases hle : x ≤ 2 ^ j * m
      · exact Or.inr ⟨⟨hx1, hle⟩, hxA⟩
      · left
        have hgt : 2 ^ j * m < x := lt_of_not_ge hle
        set q := (x - 1) / m
        have hq_lo : q * m < x := by
          have hmul : q * m ≤ x - 1 := by
            rw [Nat.mul_comm]
            exact Nat.mul_div_le (x - 1) m
          exact Nat.lt_of_le_pred hx1 hmul
        have hq_hi : x ≤ (q + 1) * m := by
          have h1 : x - 1 < (q + 1) * m := by
            have hlt : x - 1 < q * m + m := Nat.lt_div_mul_add (a := x - 1) hm
            have heq : q * m + m = (q + 1) * m := by ring
            exact heq ▸ hlt
          have h2 : x - 1 + 1 ≤ (q + 1) * m := h1
          rwa [Nat.sub_add_cancel hx1] at h2
        have hq_ge : 2 ^ j ≤ q := by
          have h1 : 2 ^ j * m ≤ x - 1 := Nat.le_sub_one_of_lt hgt
          have h2 : (2 ^ j * m) / m ≤ (x - 1) / m := Nat.div_le_div_right h1
          rwa [Nat.mul_div_cancel _ hm] at h2
        have hq_lt : q < 2 ^ (j + 1) := by
          by_contra hge
          push Not at hge
          have h1 : 2 ^ (j + 1) * m ≤ q * m := Nat.mul_le_mul_right m hge
          exact not_lt_of_ge (hx2.trans h1) hq_lo
        exact ⟨q, ⟨hq_ge, hq_lt⟩, ⟨hq_lo, hq_hi⟩, hxA⟩
  have hdisj_union : Disjoint (shell.biUnion (blk A m)) (finA A (2 ^ j * m)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨k, hk, hxk⟩
    have hlo : k * m < x := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxk).1).1
    have hhi : x ≤ 2 ^ j * m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2).1).2
    have hkm : 2 ^ j * m ≤ k * m := Nat.mul_le_mul_right m (Finset.mem_Ico.mp hk).1
    exact not_lt_of_ge (hhi.trans hkm) hlo
  rw [← Finset.card_biUnion hdisj, ← Finset.card_union_of_disjoint hdisj_union, hunion]

lemma sum_dyadic_shells_eq {f : ℕ → ℕ} (K : ℕ) :
    ∑ j ∈ Finset.range K, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f k =
      ∑ k ∈ Finset.Ico 1 (2 ^ K), f k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K)
    exact Finset.sum_Ico_consecutive f h1 h2

lemma abel_sum_identity (a : ℕ → ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∀ K : ℕ, 1 ≤ K →
      ∑ j ∈ Finset.range K, (a (j + 1) - a j) / r ^ j =
        a K / r ^ (K - 1) - a 0 + (r - 1) * ∑ j ∈ Finset.Ico 1 K, a j / r ^ j := by
  intro K hK
  induction K with
  | zero => exact (Nat.not_succ_le_zero 0 hK).elim
  | succ K ih =>
    cases K with
    | zero =>
      simp
    | succ K' =>
      set n := K' + 1
      have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le K')
      have hIco : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        constructor
        · intro ⟨h1, h2⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h2) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, hlt⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hn, Nat.lt_succ_self n⟩
          · exact ⟨h1, Nat.lt_succ_of_lt h2⟩
      have hnotmem : n ∉ Finset.Ico 1 n := by simp
      rw [Finset.sum_range_succ, ih hn, hIco, Finset.sum_insert hnotmem]
      have hpow : r ^ n = r * r ^ (n - 1) := by
        have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
        conv_lhs => rw [← hsub, pow_succ, mul_comm]
      have hr_pow : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr
      have hr_pown : r ^ n ≠ 0 := pow_ne_zero _ hr
      have hstep :
          a n / r ^ (n - 1) + (a (n + 1) - a n) / r ^ n =
            a (n + 1) / r ^ n + (r - 1) * (a n / r ^ n) := by
        rw [hpow]
        field_simp [hr, hr_pow]
        ring
      have hsub_eq : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hsub_eq]
      linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
  linarith

lemma sidon_frequently_le {A : Set ℕ} (hAsid : IsSidon A) :
    ∃ᶠ x : ℕ in Filter.atTop,
      ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
        Real.log (x : ℝ) ^ (1 / 2 : ℝ) ≤ 30 := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  rcases Filter.eventually_atTop.mp hnot with ⟨X₀, hX₀⟩
  set K : ℕ := max X₀ 9
  have hK_ge9 : 9 ≤ K := le_max_right X₀ 9
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) hK_ge9
  have hK_ge1 : 1 ≤ K := hK_pos
  set m : ℕ := 2 ^ K
  have hm_pos : 0 < m := Nat.two_pow_pos K
  have hm_ge_X0 : X₀ ≤ m := by
    have h1 : X₀ ≤ K := le_max_left X₀ 9
    have h2 : K < 2 ^ K := Nat.lt_two_pow_self
    exact h1.trans h2.le
  let N : ℕ → ℕ := fun j => ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (blk A m k).card
  let a : ℕ → ℝ := fun j => ((finA A (2 ^ j * m)).card : ℝ)
  have hN_eq : ∀ j : ℕ, (N j : ℝ) = a (j + 1) - a j := by
    intro j
    have h := sum_shell_blk_eq_diff A hm_pos j
    have hR : (N j : ℝ) + a j = a (j + 1) := by
      dsimp only [N, a]
      exact_mod_cast h
    linarith
  have hsum_blk : ∑ k ∈ Finset.Ico 1 (2 ^ K), ((blk A m k).card : ℝ) ^ 2 ≤ 5 * (m : ℝ) := by
    have hnat := sum_blk_sq_le hAsid hm_pos (K := K)
    have hnatR :
        ∑ k ∈ Finset.Ico 1 (2 ^ K), ((blk A m k).card : ℝ) ^ 2 ≤
          2 * (m : ℝ) + ((finA A (2 ^ K * m)).card : ℝ) := by
      exact_mod_cast hnat
    have htriv : ((finA A (2 ^ K * m)).card : ℝ) ≤ 3 * (m : ℝ) := by
      have hm2_pos : 1 ≤ 2 ^ K * m := Nat.mul_pos (Nat.two_pow_pos K) hm_pos
      have h := sidon_trivial_bound hAsid hm2_pos
      have hsq : Real.sqrt ((2 ^ K * m : ℕ) : ℝ) = (m : ℝ) := by
        have heq : ((2 ^ K * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
          simp only [m, Nat.cast_mul, sq]
        rw [heq, Real.sqrt_sq (Nat.cast_nonneg m)]
      linarith
    linarith
  have hsum_Nsq : ∑ j ∈ Finset.range K, (N j : ℝ) ^ 2 / (2 : ℝ) ^ j ≤ 5 * (m : ℝ) := by
    have hterm :
        ∀ j ∈ Finset.range K,
          (N j : ℝ) ^ 2 / (2 : ℝ) ^ j ≤
            ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ((blk A m k).card : ℝ) ^ 2 := by
      intro j _
      have hcs :=
        sq_sum_le_card_mul_sum_sq (s := Finset.Ico (2 ^ j) (2 ^ (j + 1)))
          (f := fun k => ((blk A m k).card : ℝ))
      have hcard : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card = 2 ^ j := by
        rw [Nat.card_Ico]
        have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
        rw [h2, Nat.add_sub_cancel_left]
      have hsum_cast :
          ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ((blk A m k).card : ℝ) = (N j : ℝ) := by
        simp [N]
      rw [hsum_cast, hcard, Nat.cast_pow, Nat.cast_ofNat] at hcs
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      exact (div_le_iff₀ h2pos).mpr (by linarith)
    calc
      ∑ j ∈ Finset.range K, (N j : ℝ) ^ 2 / (2 : ℝ) ^ j
          ≤ ∑ j ∈ Finset.range K,
              ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ((blk A m k).card : ℝ) ^ 2 :=
            Finset.sum_le_sum hterm
      _ = ∑ k ∈ Finset.Ico 1 (2 ^ K), ((blk A m k).card : ℝ) ^ 2 := by
            have hnat := sum_dyadic_shells_eq (f := fun k => (blk A m k).card ^ 2) K
            exact_mod_cast hnat
      _ ≤ 5 * (m : ℝ) := hsum_blk
  set r : ℝ := Real.sqrt 2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set S : ℝ := ∑ j ∈ Finset.range K, (N j : ℝ) / r ^ j
  have hS_sq_upper : S ^ 2 ≤ 5 * (K : ℝ) * (m : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range K) (f := fun j => (N j : ℝ) / r ^ j)
    rw [Finset.card_range] at hcs
    have hsq_eq :
        ∑ j ∈ Finset.range K, ((N j : ℝ) / r ^ j) ^ 2 =
          ∑ j ∈ Finset.range K, (N j : ℝ) ^ 2 / (2 : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, ← pow_mul, mul_comm j 2, pow_mul, hr_sq]
    rw [hsq_eq] at hcs
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  have hS_abel :
      S = a K / r ^ (K - 1) - a 0 + (r - 1) * ∑ j ∈ Finset.Ico 1 K, a j / r ^ j := by
    have h1 : S = ∑ j ∈ Finset.range K, (a (j + 1) - a j) / r ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [hN_eq j]
    rw [h1]
    exact abel_sum_identity a hr_pos.ne' K hK_ge1
  have ha0_le : a 0 ≤ 3 * Real.sqrt (m : ℝ) := by
    have h := sidon_trivial_bound hAsid hm_pos
    simpa [a] using h
  have haK_nonneg : 0 ≤ a K / r ^ (K - 1) := by
    have haK0 : 0 ≤ a K := Nat.cast_nonneg _
    positivity
  have hterm_lower :
      ∀ j ∈ Finset.Ico 1 K,
        30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)) ≤ a j / r ^ j := by
    intro j hj
    set x := 2 ^ j * m
    have hx_ge_X0 : X₀ ≤ x := by
      have h1 : m ≤ x := Nat.le_mul_of_pos_left m (Nat.two_pow_pos j)
      exact hm_ge_X0.trans h1
    have hx_gt : 30 < ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) *
        Real.log (x : ℝ) ^ (1 / 2 : ℝ) := lt_of_not_ge (hX₀ x hx_ge_X0)
    have hncard : ((A ∩ Set.Icc 1 x).ncard : ℝ) = a j := by
      simp [a, card_finA_eq_ncard, x]
    rw [hncard] at hx_gt
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have : 0 < x := Nat.mul_pos (Nat.two_pow_pos j) hm_pos
      exact_mod_cast this
    have hx_gt_one : (1 : ℝ) < (x : ℝ) := by
      have h2j : 2 ≤ 2 ^ j := by
        have h1j : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) h1j
      have h2x : 2 ≤ x := le_trans h2j (Nat.le_mul_of_pos_right _ hm_pos)
      have h1x : 1 < x := lt_of_lt_of_le (by norm_num) h2x
      exact_mod_cast h1x
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt_one
    have hlog_le : Real.log (x : ℝ) ≤ 2 * (K : ℝ) := by
      have hx_pow : (x : ℝ) = (2 : ℝ) ^ (j + K) := by
        have hxnat : x = 2 ^ (j + K) := by
          simp [x, m, pow_add]
        rw [hxnat]
        norm_cast
      rw [hx_pow, Real.log_pow]
      have hj_lt : j < K := (Finset.mem_Ico.mp hj).2
      have hsum_le : ((j + K : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
        have hnat : j + K ≤ 2 * K := by linarith
        exact_mod_cast hnat
      have hlt1 : Real.log 2 ≤ 1 := log_two_lt_one.le
      have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith
    have hsqrt_x : (x : ℝ) ^ (1 / 2 : ℝ) = r ^ j * Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hxR : (x : ℝ) = (2 : ℝ) ^ j * (m : ℝ) := by
        simp [x]
      rw [hxR, Real.sqrt_mul (by positivity)]
      have hrpow : Real.sqrt ((2 : ℝ) ^ j) = r ^ j := by
        rw [← hr_sq, ← pow_mul, mul_comm 2 j, pow_mul, Real.sqrt_sq (by positivity)]
      rw [hrpow]
    have hsqrt_log_le : Real.log (x : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * (K : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hlog_le
    have hsqrt_log_pos : 0 < Real.log (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_pos.mpr hlog_pos
    have hrj_pos : 0 < r ^ j := pow_pos hr_pos j
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm_pos)
    have hden_pos : 0 < Real.sqrt (2 * (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [hsqrt_x] at hx_gt
    have h1 : 30 * (r ^ j * Real.sqrt (m : ℝ)) < a j * Real.log (x : ℝ) ^ (1 / 2 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hx_gt (mul_pos hrj_pos hsm_pos)
      have hcancel :
          a j / (r ^ j * Real.sqrt (m : ℝ)) * Real.log (x : ℝ) ^ (1 / 2 : ℝ) *
              (r ^ j * Real.sqrt (m : ℝ)) =
            a j * Real.log (x : ℝ) ^ (1 / 2 : ℝ) := by
        field_simp [hrj_pos.ne', hsm_pos.ne']
      linarith
    have h2 : a j * Real.log (x : ℝ) ^ (1 / 2 : ℝ) ≤ a j * Real.sqrt (2 * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_log_le (Nat.cast_nonneg _)
    have h3 : 30 * (r ^ j * Real.sqrt (m : ℝ)) ≤ a j * Real.sqrt (2 * (K : ℝ)) :=
      h1.le.trans h2
    rw [div_le_div_iff₀ hden_pos hrj_pos]
    linarith
  have hsum_lower :
      ((K : ℝ) - 1) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) ≤
        ∑ j ∈ Finset.Ico 1 K, a j / r ^ j := by
    calc
      ((K : ℝ) - 1) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)))
          = ∑ _j ∈ Finset.Ico 1 K, (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hK_ge1, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.Ico 1 K, a j / r ^ j := Finset.sum_le_sum hterm_lower
  have hr_gt : (7 : ℝ) / 5 < r := by
    have h1 : ((7 : ℝ) / 5) ^ 2 < r ^ 2 := by rw [hr_sq]; norm_num
    nlinarith
  have hr_sub_ge : (2 : ℝ) / 5 ≤ r - 1 := by linarith
  have hK_real_ge9 : (9 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge9
  have hsqrtK_ge3 : (3 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hK_real_ge9
  have hsqrt2K : Real.sqrt (2 * (K : ℝ)) = r * Real.sqrt (K : ℝ) :=
    Real.sqrt_mul (by norm_num) (K : ℝ)
  have hS_lower : 3 * Real.sqrt (K : ℝ) * Real.sqrt (m : ℝ) ≤ S := by
    have hK_half : (K : ℝ) / 2 ≤ (K : ℝ) - 1 := by linarith
    have hsm_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have hsK_pos : 0 < Real.sqrt (K : ℝ) := by linarith
    have h2K_pos : 0 < Real.sqrt (2 * (K : ℝ)) := by rw [hsqrt2K]; positivity
    have hprod_ge :
        4 * Real.sqrt (K : ℝ) * Real.sqrt (m : ℝ) ≤
          (r - 1) * (((K : ℝ) - 1) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)))) := by
      have hbase_nn : 0 ≤ 30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)) := by positivity
      have h1 :
          (2 / 5 : ℝ) * (((K : ℝ) / 2) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)))) ≤
            (r - 1) * (((K : ℝ) - 1) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)))) := by
        have hinner :
            ((K : ℝ) / 2) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) ≤
              ((K : ℝ) - 1) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hK_half hbase_nn
        have hinner_nn : 0 ≤ ((K : ℝ) / 2) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ))) := by
          positivity
        exact mul_le_mul hr_sub_ge hinner hinner_nn (by linarith)
      have h2 :
          (2 / 5 : ℝ) * (((K : ℝ) / 2) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)))) =
            (6 / r) * Real.sqrt (K : ℝ) * Real.sqrt (m : ℝ) := by
        rw [hsqrt2K]
        have hsK_sq : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (by linarith)
        field_simp [hr_pos.ne', hsK_pos.ne']
        nlinarith [hsK_sq]
      have h6_div_r : (4 : ℝ) ≤ 6 / r := by
        rw [le_div_iff₀ hr_pos]
        have hr_lt : r < 3 / 2 := by nlinarith [hr_sq]
        linarith
      have h3 :
          4 * Real.sqrt (K : ℝ) * Real.sqrt (m : ℝ) ≤
            (6 / r) * Real.sqrt (K : ℝ) * Real.sqrt (m : ℝ) := by
        nlinarith [mul_nonneg hsK_pos.le hsm_nn]
      linarith
    have h4 :
        (r - 1) * (((K : ℝ) - 1) * (30 * Real.sqrt (m : ℝ) / Real.sqrt (2 * (K : ℝ)))) ≤
          (r - 1) * ∑ j ∈ Finset.Ico 1 K, a j / r ^ j :=
      mul_le_mul_of_nonneg_left hsum_lower (by linarith)
    nlinarith [hS_abel, ha0_le, haK_nonneg, hsqrtK_ge3, hsm_nn]
  have hS_sq_lower : 9 * (K : ℝ) * (m : ℝ) ≤ S ^ 2 := by
    have hnn : 0 ≤ 3 * Real.sqrt (K : ℝ) * Real.sqrt (m : ℝ) := by positivity
    have hsq := mul_self_le_mul_self hnn hS_lower
    have hsqK : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    have hsqm : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
    nlinarith
  have hKm_pos : (0 : ℝ) < (K : ℝ) * (m : ℝ) := by positivity
  linarith

end ErdosSidonCore

namespace Erdos1191

open Filter Real

/--
Erdős proved that if $A$ is an infinite Sidon set then
$$\liminf_{x\to \infty} \frac{\lvert A\cap [1,x]\rvert}{x^{1/2}}(\log x)^{1/2}\leq c$$
for some constant $c>0$ (here $c = 30$).
-/
theorem erdos_1191.variants.liminf_le {A : Set ℕ} (_hAinf : A.Infinite) (hAsid : IsSidon A) :
    ∃ c > (0 : ℝ), liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ .Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ (1 / 2 : ℝ))) atTop ≤
        ENNReal.ofReal c := by
  refine ⟨30, by norm_num, ?_⟩
  have hfreq :
      ∃ᶠ x : ℕ in atTop,
        ENNReal.ofReal
            ((A ∩ Set.Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * log (x : ℝ) ^ (1 / 2 : ℝ)) ≤
          ENNReal.ofReal 30 :=
    (sidon_frequently_le hAsid).mono (fun _ hx => ENNReal.ofReal_le_ofReal hx)
  exact Filter.liminf_le_of_frequently_le' hfreq

end Erdos1191
