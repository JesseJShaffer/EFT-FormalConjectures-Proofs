/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SharedDefs.Erdos1194
public import Solution.Erdos1191

set_option autoImplicit false

@[expose] public section

open Filter
namespace Erdos1194

private lemma isSidon_of_isPerfectDifferenceSetInt {A : Set ℕ}
    (hA : IsPerfectDifferenceSetInt A) : IsSidon A := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  by_cases h1 : i₁ = j₁
  · left
    exact ⟨h1, Nat.add_left_cancel (h1 ▸ hsum)⟩
  · by_cases h2 : i₁ = j₂
    · right
      have hi₂j₁ : i₂ = j₁ := by linarith
      exact ⟨h2, hi₂j₁⟩
    · have hj₂i₂ : j₂ ≠ i₂ := by
        intro heq
        exact h1 (Nat.add_right_cancel (heq ▸ hsum))
      have hp₁ : (i₁, j₁) ∈ A.offDiag := Set.mem_offDiag.mpr ⟨hi₁, hj₁, h1⟩
      have hp₂ : (j₂, i₂) ∈ A.offDiag := Set.mem_offDiag.mpr ⟨hj₂, hi₂, hj₂i₂⟩
      have hdiff : ((i₁ : ZMod 0) - (j₁ : ZMod 0)) = ((j₂ : ZMod 0) - (i₂ : ZMod 0)) := by
        change ((i₁ : ℤ) - (j₁ : ℤ)) = ((j₂ : ℤ) - (i₂ : ℤ))
        have hsumZ : (i₁ : ℤ) + (i₂ : ℤ) = (j₁ : ℤ) + (j₂ : ℤ) := by exact_mod_cast hsum
        linarith
      have heq := hA.2.injOn hp₁ hp₂ hdiff
      exact (h2 (congrArg Prod.fst heq)).elim

private lemma exists_isLargerElement_of_pos {A : Set ℕ}
    (hA : IsPerfectDifferenceSetInt A) {n : ℕ} (hn : 0 < n) :
    ∃ a, IsLargerElement A n a := by
  have hnZ : (n : ZMod 0) ∈ {x : ZMod 0 | x ≠ 0} := by
    change ((n : ℤ) ≠ 0)
    exact Int.natCast_ne_zero.mpr hn.ne'
  obtain ⟨⟨a, b⟩, hab_mem, hab_eq⟩ := hA.2.surjOn hnZ
  rcases Set.mem_offDiag.mp hab_mem with ⟨ha, hb, _⟩
  refine ⟨a, ha, b, hb, ?_⟩
  have hZ : (a : ℤ) - (b : ℤ) = (n : ℤ) := hab_eq
  have hZ' : (a : ℤ) = ((b + n : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Int.ofNat.inj hZ'

/--
Erdős [Er80, p. 100]: for every perfect difference set $A$ over $\mathbb{Z}$ and every $C : \mathbb{R}$,
$a_n \geq C n$ for infinitely many $n$.
-/
theorem erdos_1194.variants.limsup_eq_top :
    ∀ A : Set ℕ, IsPerfectDifferenceSetInt A → ∀ C : ℝ, HasLargeElement A (fun n ↦ C * n) := by
  intro A hA C
  by_contra hnot
  rw [HasLargeElement, Filter.not_frequently] at hnot
  rcases Filter.eventually_atTop.mp hnot with ⟨N₀, hN₀⟩
  set M : ℕ := max (Nat.ceil C) 1
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1)
  have hC_le_M : C ≤ (M : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_left (Nat.ceil C) 1)
  set N₁ : ℕ := max N₀ 1
  have hN₁_ge1 : 1 ≤ N₁ := le_max_right N₀ 1
  have hlower : ∀ x : ℕ, 4 * M * (N₁ + 1) ≤ x →
      (x : ℝ) / (4 * (M : ℝ)) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 := by
    intro x hx
    open scoped Classical in
    have hsub :
        Finset.Icc N₁ (x / M) ⊆ ((finA A x) ×ˢ (finA A x)).image (fun p => p.1 - p.2) := by
      intro n hn
      have hn1 : N₁ ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : n ≤ x / M := (Finset.mem_Icc.mp hn).2
      have hn_pos : 0 < n := lt_of_lt_of_le hN₁_ge1 hn1
      obtain ⟨a, haA, b, hbA, hab⟩ := exists_isLargerElement_of_pos hA hn_pos
      have hn_ge_N0 : N₀ ≤ n := (le_max_left N₀ 1).trans hn1
      have ha_lt : (a : ℝ) < C * (n : ℝ) := by
        have hall := hN₀ n hn_ge_N0
        push Not at hall
        exact hall a ⟨haA, b, hbA, hab⟩
      have ha_le_Mn : a ≤ M * n := by
        have hR : (a : ℝ) ≤ (M : ℝ) * (n : ℝ) :=
          ha_lt.le.trans (mul_le_mul_of_nonneg_right hC_le_M (Nat.cast_nonneg n))
        exact_mod_cast hR
      have ha_le_x : a ≤ x := ha_le_Mn.trans ((Nat.mul_le_mul_left M hn2).trans (Nat.mul_div_le x M))
      have hb_le_x : b ≤ x := (hab ▸ Nat.le_add_right b n).trans ha_le_x
      have ha_ge1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => hA.1 (h0 ▸ haA))
      have hb_ge1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => hA.1 (h0 ▸ hbA))
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_ge1, ha_le_x⟩, haA⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_ge1, hb_le_x⟩, hbA⟩
      · rw [hab, Nat.add_sub_cancel_left]
    have hcard_le : (Finset.Icc N₁ (x / M)).card ≤ (finA A x).card ^ 2 := by
      calc
        (Finset.Icc N₁ (x / M)).card
            ≤ (((finA A x) ×ˢ (finA A x)).image (fun p => p.1 - p.2)).card :=
              Finset.card_le_card hsub
        _ ≤ ((finA A x) ×ˢ (finA A x)).card := Finset.card_image_le
        _ = (finA A x).card ^ 2 := by rw [Finset.card_product, sq]
    have hdiv_ge : 4 * (N₁ + 1) ≤ x / M := by
      have h1 : (4 * M * (N₁ + 1)) / M ≤ x / M := Nat.div_le_div_right hx
      have h2 : 4 * M * (N₁ + 1) = (4 * (N₁ + 1)) * M := by ring
      rw [h2, Nat.mul_div_cancel _ hM_pos] at h1
      exact h1
    have hcard_Icc : (Finset.Icc N₁ (x / M)).card = x / M + 1 - N₁ := Nat.card_Icc N₁ (x / M)
    have hnat_lb : x ≤ 4 * M * (finA A x).card ^ 2 := by
      have hmod : x ≤ M * (x / M) + M := by
        have hlt := Nat.lt_div_mul_add (a := x) hM_pos
        rw [Nat.mul_comm] at hlt
        exact hlt.le
      have hsub_ge : x / M ≤ 2 * (x / M + 1 - N₁) := by
        have hN_le : N₁ ≤ x / M + 1 := by linarith
        have hadd : (x / M + 1 - N₁) + N₁ = x / M + 1 := Nat.sub_add_cancel hN_le
        linarith
      have hstep : x / M + 1 ≤ 4 * (x / M + 1 - N₁) := by
        have hN_le : N₁ ≤ x / M + 1 := by linarith
        have hadd : (x / M + 1 - N₁) + N₁ = x / M + 1 := Nat.sub_add_cancel hN_le
        linarith
      have h4M : x ≤ 4 * M * (x / M + 1 - N₁) := by
        have h1 : x ≤ M * (x / M + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          exact hmod
        calc
          x ≤ M * (x / M + 1) := h1
          _ ≤ M * (4 * (x / M + 1 - N₁)) := Nat.mul_le_mul_left M hstep
          _ = 4 * M * (x / M + 1 - N₁) := by ring
      rw [← hcard_Icc] at h4M
      exact h4M.trans (Nat.mul_le_mul_left (4 * M) hcard_le)
    rw [← card_finA_eq_ncard]
    have hR : (x : ℝ) ≤ 4 * (M : ℝ) * ((finA A x).card : ℝ) ^ 2 := by exact_mod_cast hnat_lb
    have h4M_pos : (0 : ℝ) < 4 * (M : ℝ) := by positivity
    exact (div_le_iff₀ h4M_pos).mpr (by linarith)
  have hfreq := sidon_frequently_le (isSidon_of_isPerfectDifferenceSetInt hA)
  set X_cut : ℕ := max (4 * M * (N₁ + 1)) (Nat.ceil (Real.exp (3601 * (M : ℝ))) + 2)
  rcases (Filter.frequently_atTop.mp hfreq) X_cut with ⟨x, hx_ge, hx_bound⟩
  have hx_ge1 : 4 * M * (N₁ + 1) ≤ x := (le_max_left _ _).trans hx_ge
  have hx_ge2 : Nat.ceil (Real.exp (3601 * (M : ℝ))) + 2 ≤ x := (le_max_right _ _).trans hx_ge
  have hx_pos : (0 : ℝ) < (x : ℝ) := by
    have : 2 ≤ x := (Nat.le_add_left 2 _).trans hx_ge2
    have : 0 < x := lt_of_lt_of_le (by norm_num) this
    exact_mod_cast this
  have hlog_gt : 3601 * (M : ℝ) < Real.log (x : ℝ) := by
    have hexp_lt : Real.exp (3601 * (M : ℝ)) < (x : ℝ) := by
      have hceil : Real.exp (3601 * (M : ℝ)) ≤ (Nat.ceil (Real.exp (3601 * (M : ℝ))) : ℝ) :=
        Nat.le_ceil _
      have hlt : (Nat.ceil (Real.exp (3601 * (M : ℝ))) : ℝ) < (x : ℝ) := by
        have hnat : Nat.ceil (Real.exp (3601 * (M : ℝ))) < x := by linarith
        exact_mod_cast hnat
      exact lt_of_le_of_lt hceil hlt
    exact (Real.lt_log_iff_exp_lt hx_pos).mpr hexp_lt
  have hlog_pos : 0 < Real.log (x : ℝ) := by
    have hM_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    linarith
  have hsq_upper : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 ≤ 900 * (x : ℝ) / Real.log (x : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hx_bound
    have hsx : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr hx_pos
    have hsl : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have h1 : ((A ∩ Set.Icc 1 x).ncard : ℝ) * Real.sqrt (Real.log (x : ℝ)) ≤
        30 * Real.sqrt (x : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hx_bound hsx.le
      have hcancel :
          ((A ∩ Set.Icc 1 x).ncard : ℝ) / Real.sqrt (x : ℝ) * Real.sqrt (Real.log (x : ℝ)) *
              Real.sqrt (x : ℝ) =
            ((A ∩ Set.Icc 1 x).ncard : ℝ) * Real.sqrt (Real.log (x : ℝ)) := by
        field_simp [hsx.ne']
      linarith
    have hnn : 0 ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) * Real.sqrt (Real.log (x : ℝ)) := by positivity
    have hsq := mul_self_le_mul_self hnn h1
    have hsq_x : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt hx_pos.le
    have hsq_l : Real.sqrt (Real.log (x : ℝ)) ^ 2 = Real.log (x : ℝ) := Real.sq_sqrt hlog_pos.le
    have h2 : ((A ∩ Set.Icc 1 x).ncard : ℝ) ^ 2 * Real.log (x : ℝ) ≤ 900 * (x : ℝ) := by
      nlinarith
    exact (le_div_iff₀ hlog_pos).mpr h2
  have hsq_lower := hlower x hx_ge1
  have hchain : (x : ℝ) / (4 * (M : ℝ)) ≤ 900 * (x : ℝ) / Real.log (x : ℝ) :=
    hsq_lower.trans hsq_upper
  have h4M_pos : (0 : ℝ) < 4 * (M : ℝ) := by positivity
  have hcross : (x : ℝ) * Real.log (x : ℝ) ≤ 900 * (x : ℝ) * (4 * (M : ℝ)) :=
    (div_le_div_iff₀ h4M_pos hlog_pos).mp hchain
  have hlog_le : Real.log (x : ℝ) ≤ 3600 * (M : ℝ) := by
    have : (x : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) * (3600 * (M : ℝ)) := by linarith
    exact le_of_mul_le_mul_left this hx_pos
  have hM_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  linarith

end Erdos1194
