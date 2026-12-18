/-
Copyright (c) 2026 Jesse J. Shaffer I. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse J. Shaffer I
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

@[expose] public section

/-!
# Self-Contained Mathlib-Only Support Slice for Colton's Conjecture (`OEIS A111291`)

Provides the exact 18 external EFT definitions and lemmas referenced by the 28 `ColtonClosure`
modules (`lcmAnchorNat`, `chebyshev_psi_eq_log_lcmAnchor`, and `gpfOf` divisibility rules) using
100% pure Mathlib.
-/

namespace ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge

/-- Cumulative compressed LCM anchor `L_0 = 1`, `L_{m+1} = lcm(L_m, m + 1) = lcm(1..m+1)`. -/
def lcmAnchorNat : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.lcm (lcmAnchorNat m) (m + 1)

theorem lcmAnchorNat_pos : ∀ m : ℕ, 0 < lcmAnchorNat m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.lcm_pos (lcmAnchorNat_pos m) (Nat.succ_pos m)

end ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge

namespace ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

open scoped Classical BigOperators
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge

abbrev lcmAnchor : ℕ → ℕ := lcmAnchorNat

theorem lcmAnchor_succ (B : ℕ) : lcmAnchor (B + 1) = Nat.lcm (lcmAnchor B) (B + 1) := rfl

theorem lcmAnchor_pos (B : ℕ) : 0 < lcmAnchor B := lcmAnchorNat_pos B

theorem dvd_lcmAnchor_of_le {k B : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) : k ∣ lcmAnchor B := by
  induction B with
  | zero => linarith
  | succ m ih =>
    by_cases heq : k = m + 1
    · rw [heq]; exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (ih (Nat.le_of_lt_succ (lt_of_le_of_ne hkB heq))) (Nat.dvd_lcm_left _ _)

theorem f0342_lcmAnchor_no_jump_of_coprime_split {n u v : ℕ}
    (hu : 1 < u) (hv : 1 < v) (hcop : Nat.Coprime u v) (hprod : n + 1 = u * v) :
    lcmAnchor (n + 1) = lcmAnchor n := by
  have hu_le : u ≤ n := by nlinarith
  have hv_le : v ≤ n := by nlinarith
  have hdu : u ∣ lcmAnchor n := dvd_lcmAnchor_of_le (by linarith) hu_le
  have hdv : v ∣ lcmAnchor n := dvd_lcmAnchor_of_le (by linarith) hv_le
  have hduv : n + 1 ∣ lcmAnchor n := by rw [hprod]; exact hcop.mul_dvd_of_dvd_of_dvd hdu hdv
  rw [lcmAnchor_succ]
  exact Nat.lcm_eq_left hduv

theorem f0342_lcmAnchor_prime_power_jump {n p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hpow : n + 1 = p ^ a) :
    lcmAnchor (n + 1) = p * lcmAnchor n := by
  have hnot_dvd : ¬ p ^ a ∣ lcmAnchor n := by
    intro hdvd
    have haux : ∀ m ≤ n, ¬ p ^ a ∣ lcmAnchor m := by
      intro m hm
      induction m with
      | zero =>
        intro h1
        have hle1 : p ^ a ≤ 1 := Nat.le_of_dvd (by norm_num) h1
        have hge2 : 2 ≤ p ^ a := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
        linarith
      | succ r ih =>
        intro hd
        have hlt : r + 1 < p ^ a := by linarith [hm]
        have hnot_r1 : ¬ p ^ a ∣ r + 1 := fun h => not_lt_of_ge (Nat.le_of_dvd (Nat.succ_pos r) h) hlt
        have hnot_r : ¬ p ^ a ∣ lcmAnchor r := ih (Nat.le_of_succ_le hm)
        rw [lcmAnchor_succ] at hd
        have hr_ne : lcmAnchor r ≠ 0 := Nat.ne_of_gt (lcmAnchor_pos r)
        have hs_ne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        set k₁ := (lcmAnchor r).factorization p
        set k₂ := (r + 1).factorization p
        have hk₁_lt : k₁ < a := by
          by_contra hge
          exact hnot_r ((hp.pow_dvd_iff_le_factorization hr_ne).mpr (Nat.le_of_not_lt hge))
        have hk₂_lt : k₂ < a := by
          by_contra hge
          exact hnot_r1 ((hp.pow_dvd_iff_le_factorization hs_ne).mpr (Nat.le_of_not_lt hge))
        have hmin_gcd : p ^ min k₁ k₂ ∣ Nat.gcd (lcmAnchor r) (r + 1) :=
          Nat.dvd_gcd
            (dvd_trans (Nat.pow_dvd_pow p (min_le_left k₁ k₂)) (Nat.ordProj_dvd (lcmAnchor r) p))
            (dvd_trans (Nat.pow_dvd_pow p (min_le_right k₁ k₂)) (Nat.ordProj_dvd (r + 1) p))
        have hprod_dvd : p ^ (min k₁ k₂ + a) ∣ lcmAnchor r * (r + 1) := by
          rw [pow_add, ← Nat.gcd_mul_lcm (lcmAnchor r) (r + 1)]
          exact Nat.mul_dvd_mul hmin_gcd hd
        have hle_sum : min k₁ k₂ + a ≤ (lcmAnchor r * (r + 1)).factorization p :=
          (hp.pow_dvd_iff_le_factorization (mul_ne_zero hr_ne hs_ne)).mp hprod_dvd
        rw [Nat.factorization_mul hr_ne hs_ne, Finsupp.add_apply] at hle_sum
        have hminmax : min k₁ k₂ + max k₁ k₂ = k₁ + k₂ := min_add_max k₁ k₂
        have hmax_lt : max k₁ k₂ < a := max_lt hk₁_lt hk₂_lt
        linarith
    exact haux n (le_refl n) hdvd
  have hprev_dvd : p ^ (a - 1) ∣ lcmAnchor n := by
    rcases Nat.eq_or_lt_of_le ha with ha1 | ha1
    · subst ha1; simp
    · have hlt : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt (by linarith) Nat.zero_lt_one)
      exact dvd_lcmAnchor_of_le (pow_pos hp.pos _) (by linarith)
  have hpa_dvd : p ^ a ∣ p * lcmAnchor n := by
    have hmul : p ^ a = p * p ^ (a - 1) := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      conv_lhs => rw [ha_eq, pow_succ, mul_comm]
    rw [hmul]
    exact Nat.mul_dvd_mul_left p hprev_dvd
  rw [lcmAnchor_succ]
  apply Nat.dvd_antisymm
  · refine Nat.lcm_dvd (dvd_mul_left (lcmAnchor n) p) ?_
    rw [hpow]; exact hpa_dvd
  · rw [hpow]
    have hcop_gcd : Nat.gcd (lcmAnchor n) (p ^ a) = p ^ (a - 1) := by
      have hdiv_pa : Nat.gcd (lcmAnchor n) (p ^ a) ∣ p ^ a := Nat.gcd_dvd_right _ _
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdiv_pa
      rw [hk_eq]
      have hk_lt : k < a := by
        by_contra hge
        have hka : k = a := le_antisymm hk_le (Nat.le_of_not_lt hge)
        rw [hka] at hk_eq
        exact hnot_dvd (hk_eq ▸ Nat.gcd_dvd_left _ _)
      have hge_prev : a - 1 ≤ k := by
        have hprev_gcd : p ^ (a - 1) ∣ p ^ k := by
          rw [← hk_eq]
          exact Nat.dvd_gcd hprev_dvd (Nat.pow_dvd_pow p (Nat.sub_le a 1))
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hprev_gcd
      have hkeq : k = a - 1 := le_antisymm (Nat.le_sub_one_of_lt hk_lt) hge_prev
      rw [hkeq]
    have hpa_split : p ^ a = p ^ (a - 1) * p := by
      have ha_eq : a = (a - 1) + 1 := (Nat.sub_add_cancel ha).symm
      conv_lhs => rw [ha_eq, pow_succ]
    have hmul_eq : p ^ (a - 1) * Nat.lcm (lcmAnchor n) (p ^ a) = p ^ (a - 1) * (lcmAnchor n * p) := by
      calc p ^ (a - 1) * Nat.lcm (lcmAnchor n) (p ^ a)
          = Nat.gcd (lcmAnchor n) (p ^ a) * Nat.lcm (lcmAnchor n) (p ^ a) := by rw [hcop_gcd]
        _ = lcmAnchor n * p ^ a := Nat.gcd_mul_lcm _ _
        _ = lcmAnchor n * (p ^ (a - 1) * p) := by rw [hpa_split]
        _ = p ^ (a - 1) * (lcmAnchor n * p) := by ring
    have hcancel : Nat.lcm (lcmAnchor n) (p ^ a) = lcmAnchor n * p :=
      mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hmul_eq
    rw [hcancel, mul_comm]

private theorem exists_coprime_split_of_not_primePow {m : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ IsPrimePow m) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ Nat.Coprime u v ∧ m = u * v := by
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by linarith)
  set k := m.factorization p
  have hk1 : 1 ≤ k := by
    have hd : p ∣ m := Nat.minFac_dvd m
    exact (hp.pow_dvd_iff_le_factorization (by linarith : m ≠ 0)).mp (show p ^ 1 ∣ m by simpa using hd)
  set u := p ^ k
  set v := m / u
  have hu_dvd : u ∣ m := Nat.ordProj_dvd m p
  have hmul : u * v = m := Nat.mul_div_cancel' hu_dvd
  have hu_gt1 : 1 < u := lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by linarith) p)
  have hv_gt1 : 1 < v := by
    by_contra hle
    have hvle1 : v ≤ 1 := le_of_not_gt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvle1 with hv0 | hv1
    · rw [hv0, mul_zero] at hmul; linarith
    · rw [hv1, mul_one] at hmul
      exact hnp (hmul ▸ hp.isPrimePow.pow (by linarith))
  have hp_ndvd_v : ¬ p ∣ v := by
    intro hdv
    have hsucc : p ^ (k + 1) ∣ m := by
      rw [← hmul, pow_succ]
      exact Nat.mul_dvd_mul_left u hdv
    have := (hp.pow_dvd_iff_le_factorization (by linarith : m ≠ 0)).mp hsucc
    linarith
  have hcop : Nat.Coprime u v :=
    (hp.coprime_iff_not_dvd.mpr hp_ndvd_v).pow_left k
  exact ⟨u, v, hu_gt1, hv_gt1, hcop, hmul.symm⟩

theorem log_lcmAnchor_eq_sum_vonMangoldt (B : ℕ) :
    Real.log (lcmAnchor B : ℝ) = ∑ n ∈ Finset.Icc 1 B, ArithmeticFunction.vonMangoldt n := by
  induction B with
  | zero =>
    simp [lcmAnchor, lcmAnchorNat]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.succ_pos m, le_rfl⟩
        · exact ⟨h1, Nat.le_succ_of_le h2⟩
    have hnmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnmem, ← ih]
    by_cases hpp : IsPrimePow (m + 1)
    · rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, a, hp, ha_pos, hpow⟩ := hpp
      have hjump : lcmAnchor (m + 1) = p * lcmAnchor m :=
        f0342_lcmAnchor_prime_power_jump hp ha_pos hpow.symm
      have hvm : ArithmeticFunction.vonMangoldt (m + 1) = Real.log (p : ℝ) := by
        rw [← hpow, ArithmeticFunction.vonMangoldt_apply_pow (by linarith),
            ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hL_ne : (lcmAnchor m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (lcmAnchor_pos m))
      rw [hjump, hvm, Nat.cast_mul, Real.log_mul hp_ne hL_ne]
    · have hvm : ArithmeticFunction.vonMangoldt (m + 1) = 0 := by
        simp [ArithmeticFunction.vonMangoldt_apply, hpp]
      rw [hvm, zero_add]
      by_cases hm0 : m = 0
      · subst hm0; simp [lcmAnchor, lcmAnchorNat, Nat.lcm_self]
      · obtain ⟨u, v, hu, hv, hcop, hprod⟩ :=
          exists_coprime_split_of_not_primePow (by linarith [Nat.pos_of_ne_zero hm0] : 2 ≤ m + 1) hpp
        rw [f0342_lcmAnchor_no_jump_of_coprime_split hu hv hcop hprod]

theorem chebyshev_psi_eq_log_lcmAnchor (n : ℕ) :
    Chebyshev.psi (n : ℝ) = Real.log (lcmAnchor n : ℝ) := by
  have hvm0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
    ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr fun ⟨p, k, hp, _, h⟩ =>
      absurd h (pow_ne_zero k hp.ne_zero)
  have hIcc : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    constructor
    · intro ⟨_, h2⟩
      rcases Nat.eq_zero_or_pos x with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr ⟨hpos, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, Nat.zero_le n⟩
      · exact ⟨Nat.zero_le x, h2⟩
  have hn0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [log_lcmAnchor_eq_sum_vonMangoldt n, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    hIcc, Finset.sum_insert hn0, hvm0, zero_add]

end ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

namespace ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules

def primeSupportFinset (n : ℕ) : Finset ℕ := n.primeFactors
def eDepthExec (n p : ℕ) : ℕ := n.factorization p
def gpfOf (n : ℕ) : ℕ := if h : (primeSupportFinset n).Nonempty then (primeSupportFinset n).max' h else 1
def gpfCofactor (n : ℕ) : ℕ := n / gpfOf n
def gpfShellPrecursor (n : ℕ) : ℕ := n / (gpfOf n ^ eDepthExec n (gpfOf n))

theorem mem_primeSupportFinset_iff {n p : ℕ} (hn : 1 ≤ n) :
    p ∈ primeSupportFinset n ↔ Nat.Prime p ∧ p ∣ n := by
  unfold primeSupportFinset
  rw [Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, hd⟩, fun ⟨hp, hd⟩ => ⟨hp, hd, Nat.ne_of_gt hn⟩⟩

theorem primeSupport_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) : (primeSupportFinset n).Nonempty :=
  ⟨n.minFac, (mem_primeSupportFinset_iff (by linarith)).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩

theorem mem_primeSupport_le_gpfOf {n p : ℕ} (hp : p ∈ primeSupportFinset n) : p ≤ gpfOf n := by
  unfold gpfOf; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.le_max' _ p hp

theorem gpfOf_mem_primeSupport {n : ℕ} (hn : 2 ≤ n) : gpfOf n ∈ primeSupportFinset n := by
  have hne := primeSupport_nonempty_of_two_le hn
  unfold gpfOf; rw [dite_eq_left hne]; exact Finset.max'_mem _ hne

theorem gpfOf_prime_and_dvd {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (gpfOf n) ∧ gpfOf n ∣ n ∧ gpfOf n * gpfCofactor n = n ∧
    gpfCofactor n = gpfShellPrecursor n * (gpfOf n) ^ (eDepthExec n (gpfOf n) - 1) := by
  have hn1 : 1 ≤ n := by linarith
  obtain ⟨hg_pr, hg_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp (gpfOf_mem_primeSupport hn)
  have hmul : gpfOf n * gpfCofactor n = n := Nat.mul_div_cancel' hg_dvd
  have hdv : (gpfOf n) ^ eDepthExec n (gpfOf n) ∣ n := Nat.ordProj_dvd n (gpfOf n)
  have hv1 : 1 ≤ eDepthExec n (gpfOf n) :=
    (hg_pr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn1)).mp (by simpa using hg_dvd)
  refine ⟨hg_pr, hg_dvd, hmul, mul_left_cancel₀ hg_pr.ne_zero ?_⟩
  calc gpfOf n * gpfCofactor n
      = (gpfOf n) ^ eDepthExec n (gpfOf n) * gpfShellPrecursor n :=
        hmul.trans (Nat.mul_div_cancel' hdv).symm
    _ = (gpfOf n * (gpfOf n) ^ (eDepthExec n (gpfOf n) - 1)) * gpfShellPrecursor n := by
        conv_lhs => rw [← Nat.sub_add_cancel hv1, pow_succ']
    _ = gpfOf n * (gpfShellPrecursor n * (gpfOf n) ^ (eDepthExec n (gpfOf n) - 1)) := by ring

end ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
