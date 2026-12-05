module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A generalization
   of Iseki Formula and the transformation of $\theta_1(z, \tau)$", arXiv:2209.01131,
   https://arxiv.org/abs/2209.01131, DOI: https://doi.org/10.46298/hrj.2023.10912. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01131.GeneralizedIsekiBasic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Generalized Iseki Functional Equation: Fourier Uniqueness and Theorem 1

Formalization of Theorem 1 (Eq. 2 / Eqs. 9–12), its three-variable specialization at $\theta = 0$,
and the boundary identity (Eq. 20) from Maher Me'meh and Ali Saraeb, *"A generalization of Iseki
Formula and the transformation of $\theta_1(z, \tau)$"* (`arXiv:2209.01131v1`).
-/

@[expose] public section

namespace Papers.arxiv_2209_01131

open scoped Topology
open Complex Filter MeasureTheory

/-! ### Section 4: Fourier Uniqueness and Theorem 1 (Eqs. 9–12, Eq. 2) -/

private noncomputable def iseki3 (x y : ℝ) (w : ℂ) : ℂ := isekiGenLambda x y w 0

private lemma isekiGenLambda_eq_iseki3 (α β θ : ℝ) (w : ℂ) :
    isekiGenLambda α β w (θ : ℂ) = iseki3 α (β + θ) w := by
  simp only [iseki3, isekiGenLambda_def]; congr 2; ext n
  rw [exp_term_left_eq, exp_term_right_eq]; congr 2 <;>
    (simp only [e2pi_def, ← Complex.exp_add]; congr 1; exact cexp_eq_of_eq (by push_cast; ring))

private lemma isekiGenLambda_dual_eq_iseki3 (α β θ : ℝ) (w : ℂ) :
    isekiGenLambda (1 - β) α w⁻¹ (-Complex.I * (θ : ℂ) / w) = iseki3 (1 - (β + θ)) α w⁻¹ := by
  simp only [iseki3, isekiGenLambda_def]; congr 2; ext n
  rw [exp_dual_left_eq, exp_dual_right_eq]; congr 2 <;>
    (simp only [e2pi_def, ← Complex.exp_add]; congr 1; exact cexp_eq_of_eq (by push_cast; ring))

private lemma isekiGenG0_eq_bernoulliFun (α β θ : ℝ) (w : ℂ) :
    isekiGenG0 α β w (θ : ℂ) =
      (Real.pi : ℂ) / w * (bernoulliFun 2 (β + θ) : ℂ) -
        (Real.pi : ℂ) * w * (bernoulliFun 2 α : ℂ) +
        2 * Real.pi * Complex.I * (bernoulliFun 1 α : ℂ) * (bernoulliFun 1 (β + θ) : ℂ) := by
  simp only [isekiGenG0_def, aeval_bernoulli_two, aeval_bernoulli_one, bernoulliFun_two,
    bernoulliFun_one]
  push_cast; ring

private lemma integral_exp_mul_one {c : ℂ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ)) = (Complex.exp c - 1) / c := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t :=
    fun t _ => by
      convert (hasDerivAt_cexp_const_mul c t).div_const c using 1
      rw [mul_div_cancel_right₀ _ hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_cexp_const_mul c).intervalIntegrable 0 1)]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

private lemma integral_real_exp_neg_mul {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (-c * t) = (1 - Real.exp (-c)) / c := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -Real.exp (-c * s) / c) (Real.exp (-c * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-c * t)).comp t ((hasDerivAt_id t).const_mul (-c))
    convert h1.neg.div_const c using 1; field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.exp_zero]; ring

private lemma integral_real_exp_neg_mul_one_sub {c : ℝ} (hc : c ≠ 0) :
    ∫ t in (0 : ℝ)..1, Real.exp (-c * (1 - t)) = (1 - Real.exp (-c)) / c := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Real.exp (-c * (1 - s)) / c) (Real.exp (-c * (1 - t))) t :=
    fun t _ => by
      have hsub : HasDerivAt (fun s : ℝ => -c * (1 - s)) c t := by
        convert ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (-c) using 1
        · simp only [id_eq]
        · ring
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-c * (1 - s)))
          (Real.exp (-c * (1 - t)) * c) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c * (1 - t))).comp t hsub
      convert h1.div_const c using 1; field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 1)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]; ring

private lemma integral_e2pi_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, e2pi ((m : ℂ) * (t : ℂ)) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm, e2pi_def]
  · have hc : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hm]
    have heq : (fun t : ℝ => e2pi ((m : ℂ) * (t : ℂ))) =
        fun t : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (t : ℂ)) :=
      funext fun t => by simp only [e2pi_def]; exact cexp_eq_of_eq (by ring)
    rw [heq, integral_exp_mul_one hc]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        ring, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp]

private noncomputable def logTerm (γ x : ℝ) (w : ℂ) (n : ℕ) : ℂ :=
  Complex.log (1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w))

private lemma iseki3_eq_tsum (x y : ℝ) (w : ℂ) :
    iseki3 x y w = -∑' n : ℕ, (logTerm y x w n + logTerm (-y) (1 - x) w n) := by
  simp only [iseki3, isekiGenLambda_def, logTerm]; congr 2; ext n
  have hL := exp_term_left_eq x y 0 w n; have hR := exp_term_right_eq x y 0 w n
  simp only [Complex.ofReal_zero, add_zero] at hL hR
  rw [hL, hR, Complex.ofReal_neg]; congr 4; exact cexp_eq_of_eq (by push_cast; ring)

private lemma iseki3_dual_continuous {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) : Continuous (fun t : ℝ => iseki3 (1 - y) t w⁻¹) := by
  have hw' := inv_re_pos hw
  simp_rw [iseki3_eq_tsum (1 - y) _ w⁻¹]
  set c : ℝ := min (1 - y) y; have hc0 : 0 < c := lt_min (sub_pos.mpr hy1) hy0
  set r0 : ℝ := Real.exp (-2 * Real.pi * c * w⁻¹.re)
  have hc1 : ∀ n : ℕ, Continuous fun t : ℝ =>
      1 - e2pi (t : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + (1 - y : ℝ)) * w⁻¹) := fun _ =>
    continuous_const.sub ((continuous_cexp_const_mul _).mul continuous_const)
  have hc2 : ∀ n : ℕ, Continuous fun t : ℝ =>
      1 - e2pi ((-t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + y) * w⁻¹) := fun _ => by
    simp_rw [fun t : ℝ => show e2pi ((-t : ℝ) : ℂ) =
      Complex.exp ((-2 * Real.pi * Complex.I) * (t : ℂ)) by
        simp only [e2pi_def]; exact cexp_eq_of_eq (by push_cast; ring)]
    exact continuous_const.sub ((continuous_cexp_const_mul _).mul continuous_const)
  refine Continuous.neg (continuous_tsum
    (u := fun n : ℕ => 2 * (r0 * (1 - r0)⁻¹ * Real.exp (-2 * Real.pi * w⁻¹.re) ^ n))
    (fun n => (continuous_log_of_slitPlane (hc1 n)
      (fun t => slitPlane_one_sub_e2pi_exp_shift (sub_pos.mpr hy1) t hw' n)).add
      ((continuous_log_of_slitPlane (hc2 n)
        (fun t => slitPlane_one_sub_e2pi_exp_shift hy0 (-t) hw' n)).congr fun t => by
          simp only [logTerm]; congr 3; exact cexp_eq_of_eq (by push_cast; ring)))
    (((summable_geometric_of_lt_one (Real.exp_nonneg _)
      (exp_neg_two_pi_re_lt_one hw')).mul_left _).mul_left 2)
    (fun n t => (norm_add_le _ _).trans <| by
      have h1 := norm_log_e2pi_exp_shift_le hc0 (min_le_left _ _) t hw' n
      have h2 := norm_log_e2pi_exp_shift_le hc0 (min_le_right _ _) (-t) hw' n
      have harg : logTerm (-t) (1 - (1 - y)) w⁻¹ n = logTerm (-t) y w⁻¹ n := by
        simp only [logTerm]; congr 3; exact cexp_eq_of_eq (by push_cast; ring)
      have h2' : ‖logTerm (-t) (1 - (1 - y)) w⁻¹ n‖ ≤ r0 * (1 - r0)⁻¹ *
          Real.exp (-2 * Real.pi * w⁻¹.re) ^ n := by rw [harg]; exact h2
      simp only [logTerm] at h2' ⊢; linarith))

private lemma iseki3_split_zero {t y : ℝ} (_ht0 : 0 ≤ t) (_ht1 : t ≤ 1) {w : ℂ} (hw : 0 < w.re) :
    iseki3 t y w = -(logTerm y t w 0 + logTerm (-y) (1 - t) w 0 +
      ∑' n : ℕ, (logTerm y (t + 1) w n + logTerm (-y) (2 - t) w n)) := by
  have h1 := summable_log_exp_shift (γ := y) (by linarith : 0 < t + 1) hw
  have h2 := summable_log_exp_shift (γ := -y) (by linarith : 0 < 2 - t) hw
  have hs : Summable (fun n : ℕ => logTerm y t w (n + 1) + logTerm (-y) (1 - t) w (n + 1)) := by
    convert h1.add h2 using 2 with n
    simp only [logTerm]; congr 4 <;> exact cexp_eq_of_eq (by push_cast; ring)
  rw [iseki3_eq_tsum, ((summable_nat_add_iff 1).mp hs).tsum_eq_zero_add]
  congr 1
  have htail : ∑' b : ℕ, (logTerm y t w (b + 1) + logTerm (-y) (1 - t) w (b + 1)) =
      ∑' n : ℕ, (logTerm y (t + 1) w n + logTerm (-y) (2 - t) w n) :=
    tsum_congr fun n => by
      simp only [logTerm]; congr 2 <;> (congr 2; exact cexp_eq_of_eq (by push_cast; ring))
  rw [htail]

private lemma iseki3_continuousOn_Icc {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) : ContinuousOn (fun t : ℝ => iseki3 t y w) (Set.Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hrew : (Set.Icc (0 : ℝ) 1).domRestrict (fun t : ℝ => iseki3 t y w) =
      fun t : Set.Icc (0 : ℝ) 1 => -(logTerm y t.1 w 0 + logTerm (-y) (1 - t.1) w 0 +
        ∑' n : ℕ, (logTerm y (t.1 + 1) w n + logTerm (-y) (2 - t.1) w n)) :=
    funext fun t => iseki3_split_zero t.2.1 t.2.2 hw
  rw [hrew]
  have hslit1 : ∀ t : Set.Icc (0 : ℝ) 1,
      1 - e2pi (y : ℂ) * Complex.exp (-2 * Real.pi * ((0 : ℕ) + t.1) * w) ∈ Complex.slitPlane :=
    fun t => by
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [← ht0]; simpa using one_sub_e2pi_mem_slitPlane hy0 hy1
      · exact slitPlane_one_sub_e2pi_exp_shift ht0 y hw 0
  have hslit2 : ∀ t : Set.Icc (0 : ℝ) 1,
      1 - e2pi ((-y : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((0 : ℕ) + (1 - t.1 : ℝ)) * w) ∈
        Complex.slitPlane := fun t => by
    rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · rw [ht1, sub_self]; simpa using one_sub_e2pi_neg_mem_slitPlane hy0 hy1
    · exact slitPlane_one_sub_e2pi_exp_shift (sub_pos.mpr ht1) (-y) hw 0
  set q : ℝ := Real.exp (-2 * Real.pi * w.re)
  have hcexp_s : ∀ (a b : ℂ), Continuous fun t : Set.Icc (0 : ℝ) 1 =>
      1 - a * Complex.exp (b * (t.1 : ℂ)) := fun a b =>
    continuous_const.sub
      (continuous_const.mul ((continuous_cexp_const_mul b).comp continuous_subtype_val))
  have hg1 : Continuous fun t : Set.Icc (0 : ℝ) 1 =>
      1 - e2pi (y : ℂ) * Complex.exp (-2 * Real.pi * ((0 : ℕ) + t.1) * w) := by
    convert hcexp_s (e2pi (y : ℂ)) (-2 * Real.pi * w) using 2 with t; congr 2
    exact cexp_eq_of_eq (by push_cast; ring)
  have hg2 : Continuous fun t : Set.Icc (0 : ℝ) 1 =>
      1 - e2pi ((-y : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((0 : ℕ) + (1 - t.1 : ℝ)) * w) := by
    convert hcexp_s (e2pi ((-y : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * w)) (2 * Real.pi * w) using 2
      with t
    rw [mul_assoc (e2pi _), ← Complex.exp_add]; congr 2
    exact cexp_eq_of_eq (by push_cast; ring)
  have hgn1 : ∀ n : ℕ, Continuous fun t : Set.Icc (0 : ℝ) 1 =>
      1 - e2pi (y : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + (t.1 + 1 : ℝ)) * w) :=
    fun n => by
      convert hcexp_s (e2pi (y : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w))
        (-2 * Real.pi * w) using 2 with t
      rw [mul_assoc (e2pi _), ← Complex.exp_add]; congr 2
      exact cexp_eq_of_eq (by push_cast; ring)
  have hgn2 : ∀ n : ℕ, Continuous fun t : Set.Icc (0 : ℝ) 1 =>
      1 - e2pi ((-y : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + (2 - t.1 : ℝ)) * w) :=
    fun n => by
      convert hcexp_s (e2pi ((-y : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + 2) * w))
        (2 * Real.pi * w) using 2 with t
      rw [mul_assoc (e2pi _), ← Complex.exp_add]; congr 2
      exact cexp_eq_of_eq (by push_cast; ring)
  refine Continuous.neg (((continuous_log_of_slitPlane hg1 hslit1).add
    (continuous_log_of_slitPlane hg2 hslit2)).add
    (continuous_tsum (u := fun n : ℕ => 2 * (q * (1 - q)⁻¹ * q ^ n))
      (fun n => (continuous_log_of_slitPlane (hgn1 n)
        (fun t => slitPlane_one_sub_e2pi_exp_shift (by have := t.2.1; linarith) y hw n)).add
        (continuous_log_of_slitPlane (hgn2 n)
          (fun t => slitPlane_one_sub_e2pi_exp_shift (by have := t.2.2; linarith) (-y) hw n)))
      (((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (exp_neg_two_pi_re_lt_one hw)).mul_left _).mul_left 2)
      (fun n t => (norm_add_le _ _).trans <| by
        have ht0 := t.2.1; have ht1 := t.2.2
        have h1 : ‖logTerm y (t.1 + 1) w n‖ ≤ q * (1 - q)⁻¹ * q ^ n := by
          simpa only [mul_one, logTerm] using
            norm_log_e2pi_exp_shift_le zero_lt_one (by linarith) y hw n
        have h2 : ‖logTerm (-y) (2 - t.1) w n‖ ≤ q * (1 - q)⁻¹ * q ^ n := by
          simpa only [mul_one, logTerm] using
            norm_log_e2pi_exp_shift_le zero_lt_one (by linarith) (-y) hw n
        linarith)))

private lemma iseki3_sub_one_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) :
    iseki3 1 y w - iseki3 0 y w = 2 * Real.pi * Complex.I * (bernoulliFun 1 y : ℂ) := by
  rw [iseki3_split_zero zero_le_one le_rfl hw, iseki3_split_zero le_rfl zero_le_one hw]
  have hs_y2 := summable_log_exp_shift (γ := y) (by norm_num : (0 : ℝ) < (1 : ℝ) + 1) hw
  have hs_ny1 := summable_log_exp_shift (γ := -y) (by norm_num : (0 : ℝ) < 2 - (1 : ℝ)) hw
  have hs_y1 := summable_log_exp_shift (γ := y) (by norm_num : (0 : ℝ) < (0 : ℝ) + 1) hw
  have hs_ny2 := summable_log_exp_shift (γ := -y) (by norm_num : (0 : ℝ) < 2 - (0 : ℝ)) hw
  simp only [logTerm]
  rw [hs_y2.tsum_add hs_ny1, hs_y1.tsum_add hs_ny2, hs_ny1.tsum_eq_zero_add, hs_y1.tsum_eq_zero_add]
  have hty : ∑' n : ℕ, Complex.log (1 - e2pi (y : ℂ) *
      Complex.exp (-2 * Real.pi * ((n : ℂ) + ((1 : ℝ) + 1 : ℝ)) * w)) =
      ∑' b : ℕ, Complex.log (1 - e2pi (y : ℂ) *
        Complex.exp (-2 * Real.pi * (((b + 1 : ℕ) : ℂ) + ((0 : ℝ) + 1 : ℝ)) * w)) :=
    tsum_congr fun n => by congr 3; exact cexp_eq_of_eq (by push_cast; ring)
  have htny : ∑' b : ℕ, Complex.log (1 - e2pi ((-y : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * (((b + 1 : ℕ) : ℂ) + ((2 - (1 : ℝ) : ℝ) : ℂ)) * w)) =
      ∑' n : ℕ, Complex.log (1 - e2pi ((-y : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + ((2 - (0 : ℝ) : ℝ) : ℂ)) * w)) :=
    tsum_congr fun n => by congr 3; exact cexp_eq_of_eq (by push_cast; ring)
  rw [hty, htny]
  simp only [Nat.cast_zero, zero_add, Complex.ofReal_one, Complex.ofReal_zero, sub_self,
    sub_zero, mul_one, mul_zero, zero_mul, Complex.exp_zero, Complex.ofReal_neg]
  rw [show ((2 - (1 : ℝ) : ℝ) : ℂ) = 1 by norm_num, mul_one]
  linear_combination -(log_one_sub_e2pi_sub_conj hy0 hy1)

private lemma integral_Ioc_tsum_sub {F1 F2 : ℕ → ℝ → ℂ}
    (hF1 : ∀ m, Continuous (F1 m)) (hF2 : ∀ m, Continuous (F2 m))
    {g1 g2 : ℕ → ℝ} (hg1 : Summable g1) (hg2 : Summable g2)
    (hb1 : ∀ m, ∫ t in Set.Ioc (0 : ℝ) 1, ‖F1 m t‖ ≤ g1 m)
    (hb2 : ∀ m, ∫ t in Set.Ioc (0 : ℝ) 1, ‖F2 m t‖ ≤ g2 m) :
    ∫ t in (0 : ℝ)..1, ∑' m : ℕ, (F1 m t - F2 m t) =
      ∑' m : ℕ, ∫ t in (0 : ℝ)..1, (F1 m t - F2 m t) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have h1i : ∀ m, Integrable (F1 m) μ := fun m => (hF1 m).integrableOn_Ioc
  have h2i : ∀ m, Integrable (F2 m) μ := fun m => (hF2 m).integrableOn_Ioc
  have hsum : Summable (fun m : ℕ => ∫ t, ‖F1 m t - F2 m t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (hg1.add hg2)
    calc ∫ t, ‖F1 m t - F2 m t‖ ∂μ
        ≤ ∫ t, (‖F1 m t‖ + ‖F2 m t‖) ∂μ :=
          MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((h1i m).norm.add (h2i m).norm) (ae_of_all _ fun _ => norm_sub_le _ _)
      _ = (∫ t, ‖F1 m t‖ ∂μ) + ∫ t, ‖F2 m t‖ ∂μ :=
          MeasureTheory.integral_add (h1i m).norm (h2i m).norm
      _ ≤ g1 m + g2 m := add_le_add (hb1 m) (hb2 m)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [Pi.sub_apply] using
    (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun m => (h1i m).sub (h2i m)) hsum).symm

private lemma norm_lambert_ratio_le {w : ℂ} (hw : 0 < w.re) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (m : ℕ) (x : ℝ) :
    ‖lambertRatio (s : ℂ) x w m‖ ≤
      (1 - Real.exp (-2 * Real.pi * w.re))⁻¹ *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (if s = 1 then x else 1 - x) * w.re) := by
  set q : ℝ := Real.exp (-2 * Real.pi * w.re)
  have h1q : 0 < 1 - q := sub_pos.mpr (exp_neg_two_pi_re_lt_one hw)
  simp only [lambertRatio_def]
  rcases hs with rfl | rfl
  · simp only [↓reduceIte, Complex.ofReal_one]
    have hnum : ‖Complex.exp (-(1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w)‖ =
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x * w.re) := by
      rw [show -(1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w =
        ((-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * w by push_cast; ring, norm_exp_real_mul]
    have hden : 1 - q ≤ ‖1 - Complex.exp (-(1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ := by
      convert one_sub_exp_nat_neg_norm_ge hw m using 3; exact cexp_eq_of_eq (by ring)
    rw [norm_div, hnum, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1q hden) (Real.exp_nonneg _)
  · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
    have hnum : ‖Complex.exp (-(-1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w)‖ =
        Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x * w.re) := by
      rw [show -(-1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w =
        ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * w by push_cast; ring, norm_exp_real_mul]
    have hden : (1 - q) * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) ≤
        ‖1 - Complex.exp (-(-1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ := by
      convert one_sub_exp_nat_pos_norm_ge hw m using 3; exact cexp_eq_of_eq (by ring)
    rw [norm_div, hnum]
    calc Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x * w.re) /
          ‖1 - Complex.exp (-(-1 : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖
        ≤ Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * x * w.re) /
            ((1 - q) * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re)) :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden
      _ = (1 - q)⁻¹ * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (1 - x) * w.re) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma re_nat_mul_add_I_mul_int (m : ℕ) (w : ℂ) (k : ℤ) :
    (((m + 1 : ℕ) : ℂ) * w + Complex.I * (k : ℂ)).re = ((m + 1 : ℕ) : ℝ) * w.re := by
  simp [Complex.mul_re]

private lemma re_nat_mul_sub_I_mul_int (m : ℕ) (w : ℂ) (k : ℤ) :
    (((m + 1 : ℕ) : ℂ) * w - Complex.I * (k : ℂ)).re = ((m + 1 : ℕ) : ℝ) * w.re := by
  simp [Complex.mul_re]

private lemma norm_e2pi_int_mul (n : ℤ) (t : ℝ) : ‖e2pi ((n : ℂ) * (t : ℂ))‖ = 1 := by
  rw [← Complex.ofReal_intCast]; exact norm_e2pi_real_mul (n : ℝ) t

private lemma integral_cexp_shift_mode {w : ℂ} (hw : 0 < w.re) {s : ℂ} (hs : s = 1 ∨ s = -1)
    (m : ℕ) (k : ℤ) :
    ∫ t in (0 : ℝ)..1,
      lambertRatio s t w m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
    s / (2 * Real.pi * (((m + 1 : ℕ) : ℂ) * w + s * Complex.I * (k : ℂ))) := by
  set M : ℂ := ((m + 1 : ℕ) : ℂ)
  let c : ℂ := -s * 2 * Real.pi * M * w - 2 * Real.pi * Complex.I * (k : ℂ)
  have hc_ne : c ≠ 0 := ne_zero_of_re_ne (by
    rcases hs with rfl | rfl
    · have : c.re = -2 * Real.pi * (((m + 1 : ℕ) : ℝ) * w.re) := by
        simp [c, M, Complex.mul_re]; ring
      rw [this]; nlinarith [show 0 < 2 * Real.pi * (((m + 1 : ℕ) : ℝ) * w.re) by positivity]
    · have : c.re = 2 * Real.pi * (((m + 1 : ℕ) : ℝ) * w.re) := by
        simp [c, M, Complex.mul_re]; ring
      rw [this]; positivity)
  have hfun : (fun t : ℝ =>
      lambertRatio s t w m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ => (1 - Complex.exp (-s * 2 * Real.pi * M * w))⁻¹ * Complex.exp (c * (t : ℂ)) := by
    ext t; simp only [lambertRatio_def]
    have hexp : Complex.exp (-s * 2 * Real.pi * M * (t : ℂ) * w) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = Complex.exp (c * (t : ℂ)) := by
      rw [← Complex.exp_add]; exact cexp_eq_of_eq (by simp only [c]; ring)
    rw [div_eq_mul_inv, mul_comm _ (_⁻¹), mul_assoc, hexp]
  rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_one hc_ne]
  have hexp_c : Complex.exp c = Complex.exp (-s * 2 * Real.pi * M * w) := by
    rw [show c = -s * 2 * Real.pi * M * w + (-k : ℤ) * (2 * Real.pi * Complex.I) by
      simp only [c, Int.cast_neg]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set q : ℝ := Real.exp (-2 * Real.pi * w.re)
  have h1q : 0 < 1 - q := sub_pos.mpr (exp_neg_two_pi_re_lt_one hw)
  have hden_ne : 1 - Complex.exp (-s * 2 * Real.pi * M * w) ≠ 0 := by
    rcases hs with rfl | rfl
    · intro h0; have := one_sub_exp_nat_neg_norm_ge hw m
      have heq : 1 - Complex.exp (-(1 : ℂ) * 2 * Real.pi * M * w) =
          1 - Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w) := by
        congr 1; exact cexp_eq_of_eq (by simp only [M]; ring)
      rw [heq] at h0; rw [h0, norm_zero] at this; linarith
    · intro h0; have := one_sub_exp_nat_pos_norm_ge hw m
      have heq : 1 - Complex.exp (-(-1 : ℂ) * 2 * Real.pi * M * w) =
          1 - Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w) := by
        congr 1; exact cexp_eq_of_eq (by simp only [M]; ring)
      rw [heq] at h0; rw [h0, norm_zero] at this
      have : 0 < (1 - q) * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) := by positivity
      linarith
  have hden2 : M * w + s * Complex.I * (k : ℂ) ≠ 0 := ne_zero_of_re_ne (by
    rcases hs with rfl | rfl
    · simpa [M, one_mul, re_nat_mul_add_I_mul_int] using
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hw.ne'
    · simpa [M, neg_mul, one_mul, ← sub_eq_add_neg, re_nat_mul_sub_I_mul_int] using
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hw.ne')
  have hc_eq : c = -s * 2 * Real.pi * (M * w + s * Complex.I * (k : ℂ)) := by
    rcases hs with rfl | rfl <;> (simp only [c]; ring)
  have hrat : (Complex.exp (-s * 2 * Real.pi * M * w) - 1) /
      (1 - Complex.exp (-s * 2 * Real.pi * M * w)) = -1 := by rw [div_eq_iff hden_ne]; ring
  rw [hexp_c, hc_eq]
  calc (1 - Complex.exp (-s * 2 * Real.pi * M * w))⁻¹ *
        ((Complex.exp (-s * 2 * Real.pi * M * w) - 1) /
          (-s * 2 * Real.pi * (M * w + s * Complex.I * (k : ℂ))))
      = ((Complex.exp (-s * 2 * Real.pi * M * w) - 1) /
          (1 - Complex.exp (-s * 2 * Real.pi * M * w))) *
        (1 / (-s * 2 * Real.pi * (M * w + s * Complex.I * (k : ℂ)))) := by ring
    _ = _ := by rw [hrat]; rcases hs with rfl | rfl <;> field_simp [hden2, Real.pi_ne_zero]

private lemma iseki3_eq_lambert {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {w : ℂ} (hw : 0 < w.re) :
    iseki3 x y w =
      ∑' m : ℕ,
        (e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) * lambertRatio 1 x w m -
         e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ))) / ((m + 1 : ℕ) : ℂ) * lambertRatio (-1) x w m) := by
  have hl := isekiGenLambda_eq_lambert (β := y) (θ := 0) hx0 hx1 hw
  simp only [Complex.ofReal_zero, add_zero] at hl
  set q : ℝ := Real.exp (-2 * Real.pi * w.re)
  have hbound : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      Summable (fun m : ℕ =>
        e2pi ((s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) *
          lambertRatio (s : ℂ) x w m) := by
    intro s hs; set c : ℝ := if s = 1 then x else 1 - x
    have hc0 : 0 < c := by
      rcases hs with rfl | rfl
      · simpa [c] using hx0
      · simp [c, show (-1 : ℝ) ≠ 1 by norm_num, sub_pos.mpr hx1]
    have hrc : Real.exp (-2 * Real.pi * c * w.re) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [show 0 < 2 * Real.pi * c * w.re by positivity]
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (Real.exp_nonneg _) hrc).comp_injective
        (add_left_injective 1)).mul_left ((1 - q)⁻¹)) fun m => ?_
    have he : ‖e2pi ((s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ))‖ = 1 := by
      rw [show (s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ) =
        ((s * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y : ℂ) by push_cast; ring]
      exact norm_e2pi_real_mul _ y
    have hden : 1 ≤ ‖((m + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m
    rw [norm_mul, norm_div, he, one_div]
    calc ‖((m + 1 : ℕ) : ℂ)‖⁻¹ * _
        ≤ 1 * ((1 - q)⁻¹ * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * c * w.re)) :=
          mul_le_mul (inv_le_one_of_one_le₀ hden) (norm_lambert_ratio_le hw hs m x)
            (norm_nonneg _) zero_le_one
      _ = (1 - q)⁻¹ * (Real.exp (-2 * Real.pi * c * w.re)) ^ (m + 1) := by
          rw [one_mul, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hs1 : Summable (fun m : ℕ =>
      e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) * lambertRatio 1 x w m) := by
    convert hbound 1 (Or.inl rfl) using 2 with m; simp only [Complex.ofReal_one, one_mul]
  have hs2 : Summable (fun m : ℕ =>
      e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ))) / ((m + 1 : ℕ) : ℂ) * lambertRatio (-1) x w m) := by
    convert hbound (-1) (Or.inr rfl) using 2 with m
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
  have heq1 : ∀ m : ℕ,
      e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) * lambertRatio 1 x w m =
      Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) *
        (Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w) /
          (1 - Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))) := fun m => by
    simp only [e2pi_def, lambertRatio_def]; congr 1
    · congr 1; exact cexp_eq_of_eq (by ring)
    · congr 1
      · exact cexp_eq_of_eq (by ring)
      · congr 1; exact cexp_eq_of_eq (by ring)
  have heq2 : ∀ m : ℕ,
      e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ))) / ((m + 1 : ℕ) : ℂ) * lambertRatio (-1) x w m =
      Complex.exp (-2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) *
        (Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w) /
          (1 - Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))) := fun m => by
    simp only [e2pi_def, lambertRatio_def]; congr 1
    · congr 1; exact cexp_eq_of_eq (by ring)
    · congr 1
      · exact cexp_eq_of_eq (by ring)
      · congr 1; exact cexp_eq_of_eq (by ring)
  change isekiGenLambda x y w 0 = _
  rw [hl, ← (hs1.congr heq1).tsum_sub (hs2.congr heq2)]
  exact tsum_congr fun m => by rw [heq1 m, heq2 m]

private noncomputable def modePair (y : ℝ) (w : ℂ) (k : ℤ) (m : ℕ) : ℂ :=
  e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) /
      (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * w + Complex.I * (k : ℂ))) +
    e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ))) /
      (((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) * w - Complex.I * (k : ℂ)))

private lemma fourierCoeff_iseki3_first {y : ℝ} (_hy0 : 0 < y) (_hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) (k : ℤ) :
    ∫ t in (0 : ℝ)..1, iseki3 t y w * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      1 / (2 * Real.pi) * ∑' m : ℕ, modePair y w k m := by
  let F : ℝ → ℕ → ℝ → ℂ := fun s m t =>
    e2pi ((s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) *
      lambertRatio (s : ℂ) t w m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
  set q : ℝ := Real.exp (-2 * Real.pi * w.re)
  set C : ℝ := (1 - q)⁻¹ / (2 * Real.pi * w.re)
  have h1q : 0 < 1 - q := sub_pos.mpr (exp_neg_two_pi_re_lt_one hw)
  have hnum_k : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 :=
    fun t => by
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) =
        2 * Real.pi * Complex.I * (((-(k : ℝ) : ℝ) : ℂ) * (t : ℂ)) by push_cast; ring]
      exact norm_e2pi_real_mul (-(k : ℝ)) t
  have hF_bound : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ m t, ‖F s m t‖ ≤
      ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (if s = 1 then t else 1 - t) * w.re) :=
    fun s hs m t => by
      have he : ‖e2pi ((s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show (s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ) =
          ((s * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (y : ℂ) by push_cast; ring]
        exact norm_e2pi_real_mul _ y
      have hre_eq : Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) *
            (if s = 1 then t else 1 - t) * w.re) =
          Real.exp ((-2 * Real.pi * ((m + 1 : ℕ) : ℝ) *
            (if s = 1 then t else 1 - t)) * w.re) := by
        congr 1
      calc ‖F s m t‖
          = (1 / ((m + 1 : ℕ) : ℝ)) * ‖lambertRatio (s : ℂ) t w m‖ := by
            simp only [F, norm_mul, norm_div, he, hnum_k, Complex.norm_natCast, mul_one]
        _ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * ((1 - q)⁻¹ *
              Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) *
                (if s = 1 then t else 1 - t) * w.re)) :=
            mul_le_mul_of_nonneg_left (norm_lambert_ratio_le hw hs m t) (by positivity)
        _ = ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
              Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) *
                (if s = 1 then t else 1 - t) * w.re) := by rw [hre_eq]; ring
  have hF_cont : ∀ (s : ℝ) (m : ℕ), Continuous (F s m) := fun s m => by
    have h : F s m = fun t : ℝ =>
        (e2pi ((s : ℂ) * ((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ) /
          (1 - Complex.exp (-(s : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))) *
        Complex.exp ((-(s : ℂ) * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w -
          2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ)) := by
      ext t; dsimp only [F, lambertRatio_def]; simp only [div_eq_mul_inv]
      rw [mul_comm (Complex.exp _) (_⁻¹), ← mul_assoc (e2pi _ * _),
        mul_assoc (_ * _ * _), ← Complex.exp_add]; congr 1; exact cexp_eq_of_eq (by ring)
    rw [h]; exact continuous_const.mul (continuous_cexp_const_mul _)
  have hb : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ m : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖F s m t‖ ≤ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := fun s hs m => by
    have hM_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2piM : 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re ≠ 0 := by positivity
    have hnum : 1 - Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re)) ≤ 1 := by
      linarith [Real.exp_pos (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re))]
    have hb_int : ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
        ((1 - Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re))) /
          (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re)) ≤ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      calc _ ≤ ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
              (1 / (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re)) := by gcongr
        _ = C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by simp only [C]; field_simp [hM_pos.ne', h2piM]
    rcases hs with rfl | rfl
    · have hc1 : Continuous fun t : ℝ => ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
          Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) * t) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      calc ∫ t in Set.Ioc (0 : ℝ) 1, ‖F 1 m t‖
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
              Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) * t) :=
            MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              hc1.integrableOn_Ioc (ae_of_all _ fun t => by
                have h := hF_bound 1 (Or.inl rfl) m t; simp only [↓reduceIte] at h
                exact h.trans_eq (by congr 2; ring))
        _ = ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
              ∫ t in (0 : ℝ)..1, Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) * t) := by
            rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
        _ ≤ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
            rw [integral_real_exp_neg_mul (by positivity)]; exact hb_int
    · have hc2 : Continuous fun t : ℝ => ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
          Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) * (1 - t)) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))
      calc ∫ t in Set.Ioc (0 : ℝ) 1, ‖F (-1) m t‖
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
              Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) * (1 - t)) :=
            MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              hc2.integrableOn_Ioc (ae_of_all _ fun t => by
                have h := hF_bound (-1) (Or.inr rfl) m t
                simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at h
                exact h.trans_eq (by congr 2; ring))
        _ = ((1 - q)⁻¹ / ((m + 1 : ℕ) : ℝ)) *
              ∫ t in (0 : ℝ)..1,
                Real.exp (-(2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) * (1 - t)) := by
            rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
        _ ≤ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
            rw [integral_real_exp_neg_mul_one_sub (by positivity)]; exact hb_int
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      iseki3 t y w * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        ∑' m : ℕ, (F 1 m t - F (-1) m t) := by
    have hIoo : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
      have hdiff : Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ {(1 : ℝ)} := fun t ⟨⟨ht0, ht1⟩, hnot⟩ =>
        Set.mem_singleton_iff.mpr (le_antisymm ht1 (by by_contra h; exact hnot ⟨ht0, not_le.mp h⟩))
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono_null (fun t ⟨h1, h2⟩ => hdiff ⟨h2, h1⟩) (measure_singleton 1)
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    rw [iseki3_eq_lambert ht0 ht1 hw, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [F, lambertRatio_def]; simp only [Complex.ofReal_one, Complex.ofReal_neg, neg_mul,
      one_mul, neg_neg]
    ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_congr_ae hae,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_tsum_sub (hF_cont 1) (hF_cont (-1))
      ((summable_one_div_add_sq 1).mul_left C) ((summable_one_div_add_sq 1).mul_left C)
      (hb 1 (Or.inl rfl)) (hb (-1) (Or.inr rfl))]
  have hterm_int : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, (F 1 m t - F (-1) m t) =
      1 / (2 * Real.pi) * modePair y w k m := fun m => by
    rw [intervalIntegral.integral_sub ((hF_cont 1 m).intervalIntegrable 0 1)
      ((hF_cont (-1) m).intervalIntegrable 0 1)]
    have e1 := integral_cexp_shift_mode hw (Or.inl rfl) m k
    have e2 := integral_cexp_shift_mode hw (Or.inr rfl) m k
    have h1' : ∫ t in (0 : ℝ)..1, F 1 m t =
        (e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ)) *
          (1 / (2 * Real.pi * (((m + 1 : ℕ) : ℂ) * w + 1 * Complex.I * (k : ℂ)))) := by
      have hf : F 1 m = fun t : ℝ => (e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) / ((m + 1 : ℕ) : ℂ)) *
          (lambertRatio 1 t w m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
        ext t; dsimp only [F]; simp only [Complex.ofReal_one, one_mul]; rw [mul_assoc]
      rw [hf, intervalIntegral.integral_const_mul, e1]
    have h2' : ∫ t in (0 : ℝ)..1, F (-1) m t =
        (e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ))) / ((m + 1 : ℕ) : ℂ)) *
          (-1 / (2 * Real.pi * (((m + 1 : ℕ) : ℂ) * w + (-1 : ℂ) * Complex.I * (k : ℂ)))) := by
      have hf : F (-1) m = fun t : ℝ =>
          (e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ))) / ((m + 1 : ℕ) : ℂ)) *
          (lambertRatio (-1) t w m * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) :=
            by
        ext t; dsimp only [F]; simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul]
        rw [mul_assoc]
      rw [hf, intervalIntegral.integral_const_mul, e2]
    rw [h1', h2']
    have hM_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hd1 : ((m + 1 : ℕ) : ℂ) * w + Complex.I * (k : ℂ) ≠ 0 := ne_zero_of_re_ne (by
      rw [re_nat_mul_add_I_mul_int]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hw.ne')
    have hd2 : ((m + 1 : ℕ) : ℂ) * w - Complex.I * (k : ℂ) ≠ 0 := ne_zero_of_re_ne (by
      rw [re_nat_mul_sub_I_mul_int]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hw.ne')
    simp only [modePair, one_mul, neg_mul, ← sub_eq_add_neg]
    field_simp [hM_ne, hd1, hd2, Real.pi_ne_zero]; ring
  simp_rw [hterm_int]; rw [tsum_mul_left]

private lemma fourierCoeff_iseki3_second {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) (k : ℤ) :
    ∫ t in (0 : ℝ)..1, iseki3 (1 - y) t w⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 0
      else (1 / (k : ℂ)) *
        (Complex.exp (-2 * Real.pi * (k : ℂ) * ((1 - y : ℝ) : ℂ) * w⁻¹) /
          (1 - Complex.exp (-2 * Real.pi * (k : ℂ) * w⁻¹))) := by
  have hw' := inv_re_pos hw
  let G1 : ℕ → ℝ → ℂ := fun m t =>
    e2pi ((((m + 1 : ℕ) : ℤ) - k : ℤ) * (t : ℂ)) *
      ((1 / ((m + 1 : ℕ) : ℂ)) * lambertRatio 1 (1 - y) w⁻¹ m)
  let G2 : ℕ → ℝ → ℂ := fun m t =>
    e2pi ((-((m + 1 : ℕ) : ℤ) - k : ℤ) * (t : ℂ)) *
      ((1 / ((m + 1 : ℕ) : ℂ)) * lambertRatio (-1) (1 - y) w⁻¹ m)
  set r0 : ℝ := Real.exp (-2 * Real.pi * w⁻¹.re)
  set q1 : ℝ := Real.exp (-2 * Real.pi * (1 - y) * w⁻¹.re)
  set q2 : ℝ := Real.exp (-2 * Real.pi * y * w⁻¹.re)
  have hq1_1 : q1 < 1 := by
    rw [Real.exp_lt_one_iff]; have : 0 < 1 - y := sub_pos.mpr hy1
    linarith [show 0 < 2 * Real.pi * (1 - y) * w⁻¹.re by positivity]
  have hq2_1 : q2 < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [show 0 < 2 * Real.pi * y * w⁻¹.re by positivity]
  have hden_m : ∀ m : ℕ, 1 / ‖((m + 1 : ℕ) : ℂ)‖ ≤ 1 := fun m => by
    rw [one_div]; exact inv_le_one_of_one_le₀
      (by rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos m)
  have hG1_bound : ∀ m t, ‖G1 m t‖ ≤ (1 - r0)⁻¹ * q1 ^ (m + 1) := fun m t => by
    have hr := norm_lambert_ratio_le hw' (Or.inl rfl) m (1 - y)
    simp only [↓reduceIte, Complex.ofReal_one] at hr
    rw [show Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (1 - y) * w⁻¹.re) = q1 ^ (m + 1) by
      simp only [q1, ← Real.exp_nat_mul]; exact congr_arg Real.exp (by push_cast; ring)] at hr
    simp only [G1, norm_mul, norm_e2pi_int_mul, one_mul, norm_div (1 : ℂ), norm_one]
    exact (mul_le_mul (hden_m m) hr (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hG2_bound : ∀ m t, ‖G2 m t‖ ≤ (1 - r0)⁻¹ * q2 ^ (m + 1) := fun m t => by
    have hr := norm_lambert_ratio_le hw' (Or.inr rfl) m (1 - y)
    simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one,
      sub_sub_cancel] at hr
    rw [show Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * y * w⁻¹.re) = q2 ^ (m + 1) by
      simp only [q2, ← Real.exp_nat_mul]; exact congr_arg Real.exp (by push_cast; ring)] at hr
    simp only [G2, norm_mul, norm_e2pi_int_mul, one_mul, norm_div (1 : ℂ), norm_one]
    exact (mul_le_mul (hden_m m) hr (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hlam : ∀ t : ℝ, iseki3 (1 - y) t w⁻¹ *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      ∑' m : ℕ, (G1 m t - G2 m t) := fun t => by
    rw [iseki3_eq_lambert (sub_pos.mpr hy1) (sub_lt_self 1 hy0) hw', ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [G1, G2, e2pi_def]; rw [sub_mul]; refine congr_arg₂ (· - ·) ?_ ?_ <;>
      (simp only [div_eq_mul_inv, one_mul];
       rw [mul_assoc (Complex.exp _), mul_comm (Complex.exp _),
         mul_assoc (((m + 1 : ℕ) : ℂ)⁻¹ * _), ← Complex.exp_add, mul_comm _ (Complex.exp _)];
       exact congr_arg₂ (· * ·) (cexp_eq_of_eq (by push_cast; ring)) rfl)
  simp_rw [hlam]
  have hcexp_z : ∀ n : ℤ, Continuous fun t : ℝ => e2pi ((n : ℂ) * (t : ℂ)) := fun n => by
    simp_rw [fun t : ℝ => show e2pi ((n : ℂ) * (t : ℂ)) =
      Complex.exp ((2 * Real.pi * Complex.I * (n : ℂ)) * (t : ℂ)) by
        simp only [e2pi_def]; exact cexp_eq_of_eq (by ring)]
    exact continuous_cexp_const_mul _
  have hG1_cont : ∀ m : ℕ, Continuous (G1 m) := fun m =>
    (hcexp_z (((m + 1 : ℕ) : ℤ) - k : ℤ)).mul continuous_const
  have hG2_cont : ∀ m : ℕ, Continuous (G2 m) := fun m =>
    (hcexp_z (-((m + 1 : ℕ) : ℤ) - k : ℤ)).mul continuous_const
  have hIoc_const : ∀ (c : ℝ), ∫ _ in Set.Ioc (0 : ℝ) 1, c = c := fun c => by simp [Measure.real]
  rw [integral_Ioc_tsum_sub hG1_cont hG2_cont
    (((summable_geometric_of_lt_one (Real.exp_nonneg _) hq1_1).comp_injective
      (add_left_injective 1)).mul_left _)
    (((summable_geometric_of_lt_one (Real.exp_nonneg _) hq2_1).comp_injective
      (add_left_injective 1)).mul_left _)
    (fun m => (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const _) (ae_of_all _ fun t => hG1_bound m t)).trans_eq (hIoc_const _))
    (fun m => (MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrable_const _) (ae_of_all _ fun t => hG2_bound m t)).trans_eq (hIoc_const _))]
  have hev : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, (G1 m t - G2 m t) =
      (if ((m + 1 : ℕ) : ℤ) = k then
        (1 / (k : ℂ)) * (Complex.exp (-2 * Real.pi * (k : ℂ) * ((1 - y : ℝ) : ℂ) * w⁻¹) /
          (1 - Complex.exp (-2 * Real.pi * (k : ℂ) * w⁻¹))) else 0) -
      (if -((m + 1 : ℕ) : ℤ) = k then
        -((1 / (k : ℂ)) * (Complex.exp (-2 * Real.pi * (k : ℂ) * ((1 - y : ℝ) : ℂ) * w⁻¹) /
          (1 - Complex.exp (-2 * Real.pi * (k : ℂ) * w⁻¹)))) else 0) := fun m => by
    rw [intervalIntegral.integral_sub
      ((hG1_cont m).intervalIntegrable 0 1) ((hG2_cont m).intervalIntegrable 0 1)]
    simp only [G1, G2, lambertRatio_def, intervalIntegral.integral_mul_const, integral_e2pi_int]
    congr 1
    · split_ifs with h1 h2 h2
      · rw [show ((m + 1 : ℕ) : ℂ) = (k : ℂ) by exact_mod_cast h2, one_mul]
        refine congr_arg₂ (· * ·) rfl (congr_arg₂ (· / ·) ?_ ?_)
        · exact cexp_eq_of_eq (by ring)
        · exact congr_arg₂ (· - ·) rfl (cexp_eq_of_eq (by ring))
      · exact False.elim (h2 (sub_eq_zero.mp h1))
      · exact False.elim (h1 (sub_eq_zero.mpr h2))
      · ring
    · split_ifs with h1 h2 h2
      · have hk : ((m + 1 : ℕ) : ℂ) = -(k : ℂ) := by
          simpa using (by exact_mod_cast (neg_eq_iff_eq_neg.mp h2) :
            (((m + 1 : ℕ) : ℤ) : ℂ) = ((-k : ℤ) : ℂ))
        have hkC : (k : ℂ) ≠ 0 := fun h => by have : k = 0 := Int.cast_eq_zero.mp h; omega
        rw [hk]; field_simp [hkC]
      · exact False.elim (h2 (sub_eq_zero.mp h1))
      · exact False.elim (h1 (sub_eq_zero.mpr h2))
      · ring
  simp_rw [hev]
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -((r + 1 : ℕ) : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [tsum_eq_single r fun m hm => by
      simp only [Nat.cast_add, Nat.cast_one]; split_ifs <;> first | omega | simp]
    simp only [Nat.cast_add, Nat.cast_one]; split_ifs <;> first | omega | simp
  · simp
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = ((r + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [tsum_eq_single r fun m hm => by
      simp only [Nat.cast_add, Nat.cast_one]; split_ifs <;> first | omega | simp]
    simp only [Nat.cast_add, Nat.cast_one]; split_ifs <;> first | omega | simp

private lemma integral_ofReal_cexp_mode {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      -1 / (2 * Real.pi * Complex.I * (k : ℂ)) := by
  let c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hk]
  let F : ℝ → ℂ := fun t => ((t : ℂ) / c - 1 / c ^ 2) * Complex.exp (c * (t : ℂ))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((t : ℂ) * Complex.exp (c * (t : ℂ))) t := fun t _ =>
    (((Complex.ofRealCLM.hasDerivAt (x := t)).div_const c).sub_const (1 / c ^ 2) |>.mul
      (hasDerivAt_cexp_const_mul c t)).congr_deriv
      (by dsimp only [c]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one];
          field_simp [hc]; ring)
  have hexp_c : Complex.exp c = 1 := by
    rw [show c = (-k : ℤ) * (2 * Real.pi * Complex.I) by simp only [c, Int.cast_neg]; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [show (fun t : ℝ => (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ => (t : ℂ) * Complex.exp (c * (t : ℂ)) by ext t; simp only [c],
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_ofReal.mul (continuous_cexp_const_mul c)).intervalIntegrable 0 1)]
  dsimp only [F]; simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, hexp_c]
  dsimp only [c]; field_simp [hc, Real.pi_ne_zero, Complex.I_ne_zero]; ring

private lemma integral_ofReal_sq_cexp_mode {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      -1 / (2 * Real.pi * Complex.I * (k : ℂ)) -
        2 / (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 := by
  let c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hk]
  let F : ℝ → ℂ := fun t =>
    ((t : ℂ) ^ 2 / c - 2 * (t : ℂ) / c ^ 2 + 2 / c ^ 3) * Complex.exp (c * (t : ℂ))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((t : ℂ) ^ 2 * Complex.exp (c * (t : ℂ))) t := fun t _ => by
    have ht := Complex.ofRealCLM.hasDerivAt (x := t)
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (t : ℂ)).comp t ht
    exact (((((h2.div_const c).sub ((ht.const_mul (2 : ℂ)).div_const (c ^ 2))).add_const
      (2 / c ^ 3))).mul (hasDerivAt_cexp_const_mul c t)).congr_deriv
      (by simp only [c, Complex.ofRealCLM_apply, Complex.ofReal_one, Pi.sub_apply];
          field_simp [hc]; ring)
  have hexp_c : Complex.exp c = 1 := by
    rw [show c = (-k : ℤ) * (2 * Real.pi * Complex.I) by simp only [c, Int.cast_neg]; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [show (fun t : ℝ => (t : ℂ) ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      fun t : ℝ => (t : ℂ) ^ 2 * Complex.exp (c * (t : ℂ)) by ext t; simp only [c],
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((Complex.continuous_ofReal.pow 2).mul
        (continuous_cexp_const_mul c)).intervalIntegrable 0 1)]
  dsimp only [F]; simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, hexp_c]
  dsimp only [c]; field_simp [hc, Real.pi_ne_zero, Complex.I_ne_zero]; ring

private lemma fourierCoeff_poly_term (y : ℝ) (w : ℂ) (k : ℤ) :
    ∫ t in (0 : ℝ)..1,
      ((Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
       (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
       2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then (Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ)
      else -w / (2 * Real.pi * (k : ℂ) ^ 2) - (bernoulliFun 1 y : ℂ) / (k : ℂ) := by
  by_cases hk : k = 0
  · simp only [hk, ite_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    let F : ℝ → ℂ := fun t => (Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) * (t : ℂ) -
      (Real.pi : ℂ) * w * ((t : ℂ) ^ 3 / 3 - (t : ℂ) ^ 2 / 2 + (t : ℂ) / 6) +
      2 * Real.pi * Complex.I * ((t : ℂ) ^ 2 / 2 - (t : ℂ) / 2) * (bernoulliFun 1 y : ℂ)
    have ht_c := Complex.continuous_ofReal
    have hcont : Continuous fun t : ℝ => (Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
        (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
        2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ) :=
      (continuous_const.sub (continuous_const.mul
        (((ht_c.pow 2).sub ht_c).add continuous_const))).add
        ((continuous_const.mul (ht_c.sub continuous_const)).mul continuous_const)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
          (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
          2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ)) t := fun t _ => by
      have ht := Complex.ofRealCLM.hasDerivAt (x := t)
      have hp1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 2 / 2 - (s : ℂ) / 2) ((t : ℂ) - 1 / 2) t :=
        ((((hasDerivAt_pow 2 (t : ℂ)).comp t ht).div_const 2).sub (ht.div_const 2)).congr_deriv
          (by simp)
      have hp2 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3 / 3 - (s : ℂ) ^ 2 / 2 + (s : ℂ) / 6)
          ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) t :=
        (((((hasDerivAt_pow 3 (t : ℂ)).comp t ht).div_const 3).sub
          (((hasDerivAt_pow 2 (t : ℂ)).comp t ht).div_const 2)).add (ht.div_const 6)).congr_deriv
          (by simp)
      exact (((ht.const_mul _).sub (hp2.const_mul _)).add
        ((hp1.const_mul _).mul_const _)).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp only [F, Complex.ofReal_one, Complex.ofReal_zero]; ring
  · simp only [hk, ite_false]
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hexp : Continuous fun t : ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := continuous_cexp_const_mul _
    have hi0 := hexp.intervalIntegrable (μ := volume) 0 1
    have hi1 := (Complex.continuous_ofReal.mul hexp).intervalIntegrable (μ := volume) 0 1
    have hi2 := ((Complex.continuous_ofReal.pow 2).mul hexp).intervalIntegrable (μ := volume) 0 1
    set A : ℂ := (Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) - (Real.pi : ℂ) * w / 6 -
      Real.pi * Complex.I * (bernoulliFun 1 y : ℂ)
    set B : ℂ := (Real.pi : ℂ) * w + 2 * Real.pi * Complex.I * (bernoulliFun 1 y : ℂ)
    set C : ℂ := -(Real.pi : ℂ) * w
    have hrew : (fun t : ℝ => ((Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
         (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
         2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
        fun t : ℝ => A * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) +
          B * ((t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) +
          C * ((t : ℂ) ^ 2 * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) := by
      ext t; simp only [A, B, C]; ring
    have h0 :
        ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = 0 := by
      have h := integral_e2pi_int (-k)
      simp only [neg_eq_zero, hk, ite_false, e2pi_def, Int.cast_neg] at h
      rw [← h]; congr 1; ext t; exact cexp_eq_of_eq (by ring)
    have hadd1 := intervalIntegral.integral_add
      ((hi0.const_mul A).add (hi1.const_mul B)) (hi2.const_mul C)
    have hadd2 := intervalIntegral.integral_add (hi0.const_mul A) (hi1.const_mul B)
    simp only [Pi.mul_apply, Pi.pow_apply] at hadd1 hadd2
    rw [hrew, hadd1, hadd2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h0, integral_ofReal_cexp_mode hk,
      integral_ofReal_sq_cexp_mode hk]
    simp only [A, B, C, mul_zero, zero_add]
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hkC]
    ring_nf; simp only [Complex.I_sq]; ring

private noncomputable def isekiDiffPoly (y : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  iseki3 t y w - iseki3 (1 - y) t w⁻¹ -
    ((Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
     (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
     2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ))

private lemma isekiPoly_continuous (y : ℝ) (w : ℂ) :
    Continuous fun t : ℝ =>
      (Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
      (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
      2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ) :=
  (continuous_const.sub (continuous_const.mul
    (((Complex.continuous_ofReal.pow 2).sub Complex.continuous_ofReal).add continuous_const))).add
    ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).mul continuous_const)

private lemma isekiDiffPoly_periodic {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) : isekiDiffPoly y w 0 = isekiDiffPoly y w 1 := by
  have hdiff := iseki3_sub_one_zero hy0 hy1 hw
  have hdual : iseki3 (1 - y) 1 w⁻¹ = iseki3 (1 - y) 0 w⁻¹ := by
    simp only [iseki3, isekiGenLambda_def]; congr 2; ext n
    have he1 : Complex.exp (-2 * Real.pi * (((n : ℂ) + (1 - y : ℝ)) * w⁻¹ - Complex.I * (1 : ℝ))) =
        Complex.exp (-2 * Real.pi * (((n : ℂ) + (1 - y : ℝ)) * w⁻¹ - Complex.I * (0 : ℝ))) := by
      rw [show -2 * (Real.pi : ℂ) * (((n : ℂ) + (1 - y : ℝ)) * w⁻¹ - Complex.I * (1 : ℝ)) =
        -2 * Real.pi * (((n : ℂ) + (1 - y : ℝ)) * w⁻¹ - Complex.I * (0 : ℝ)) +
          (1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have he2 :
        Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - (1 - y : ℝ)) * w⁻¹ + Complex.I * (1 : ℝ))) =
        Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - (1 - y : ℝ)) * w⁻¹ + Complex.I * (0 : ℝ))) := by
      rw [show -2 * (Real.pi : ℂ) * (((n : ℂ) + 1 - (1 - y : ℝ)) * w⁻¹ + Complex.I * (1 : ℝ)) =
        -2 * Real.pi * (((n : ℂ) + 1 - (1 - y : ℝ)) * w⁻¹ + Complex.I * (0 : ℝ)) +
          (-1 : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he1, he2]
  simp only [isekiDiffPoly, hdual, Complex.ofReal_zero, Complex.ofReal_one]
  linear_combination -hdiff

private lemma isekiDiffPoly_continuousOn {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) : ContinuousOn (isekiDiffPoly y w) (Set.Icc 0 1) :=
  ((iseki3_continuousOn_Icc hy0 hy1 hw).sub
    (iseki3_dual_continuous hy0 hy1 hw).continuousOn).sub (isekiPoly_continuous y w).continuousOn

private lemma fourierCoeff_isekiDiffPoly_zero_mode {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) :
    1 / (2 * Real.pi) * ∑' m : ℕ, modePair y w 0 m -
      (Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) = 0 := by
  have hw0 : w ≠ 0 := ne_zero_of_re_ne hw.ne'
  have hshift := hasSum_one_div_pow_fourier_bernoulli (p := 2) (by decide) hy0.le hy1.le
  simp only [even_two, Even.neg_pow, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat] at hshift
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = (bernoulliFun 2 y : ℂ) := ⟨_, rfl⟩
  rw [← hB] at hshift ⊢
  have hsum_val : ∑' m : ℕ,
        (e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) + e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ)))) /
          ((m + 1 : ℕ) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) ^ 2 * B := by
    rw [hshift.tsum_eq]; linear_combination -2 * (Real.pi : ℂ) ^ 2 * B * Complex.I_sq
  have hrew_m : ∑' m : ℕ, modePair y w 0 m = w⁻¹ * ∑' m : ℕ,
        (e2pi (((m + 1 : ℕ) : ℂ) * (y : ℂ)) + e2pi (-(((m + 1 : ℕ) : ℂ) * (y : ℂ)))) /
          ((m + 1 : ℕ) : ℂ) ^ 2 := by
    rw [← tsum_mul_left]; congr 1; ext m; simp only [modePair, Int.cast_zero, mul_zero, add_zero,
      sub_zero]; ring
  rw [hrew_m, hsum_val, show 1 / (2 * (Real.pi : ℂ)) * (w⁻¹ * (2 * (Real.pi : ℂ) ^ 2 * B)) =
    (Real.pi : ℂ) / w * B by field_simp [hw0, Real.pi_ne_zero], sub_self]

private lemma fourierCoeff_isekiDiffPoly_nonzero_mode {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) {k : ℤ} (hk0 : k ≠ 0) :
    1 / (2 * Real.pi) * ∑' m : ℕ, modePair y w k m -
      (1 / (k : ℂ)) *
        (Complex.exp (-2 * Real.pi * (k : ℂ) * (1 - y : ℝ) * w⁻¹) /
          (1 - Complex.exp (-2 * Real.pi * (k : ℂ) * w⁻¹))) -
      (-w / (2 * Real.pi * (k : ℂ) ^ 2) - (bernoulliFun 1 y : ℂ) / (k : ℂ)) = 0 := by
  have hw0 : w ≠ 0 := ne_zero_of_re_ne hw.ne'
  have hw' := inv_re_pos hw; have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
  set z : ℂ := -(k : ℂ) * w⁻¹
  have hz : z.re ≠ 0 := by
    rw [show z.re = -(k : ℝ) * w⁻¹.re by simp [z, Complex.mul_re]]
    exact mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk0)) hw'.ne'
  have hpf := fourier_partial_fraction_kernel (sub_pos.mpr hy1) (sub_lt_self 1 hy0) hz
  have hsum_rel : -(z / (2 * Real.pi)) * ∑' m : ℕ, pfPair (1 - y) z m =
      (k : ℂ) / (2 * Real.pi) * ∑' m : ℕ, modePair y w k m := by
    rw [← tsum_mul_left, ← tsum_mul_left]; congr 1; ext m; set M : ℂ := ((m + 1 : ℕ) : ℂ)
    have he_a : e2pi (M * ((1 - y : ℝ) : ℂ)) = e2pi (-(M * (y : ℂ))) := by
      rw [show M * ((1 - y : ℝ) : ℂ) = (((m + 1 : ℕ) : ℤ) : ℂ) + -(M * (y : ℂ)) by
        simp only [M]; push_cast; ring, e2pi_add, e2pi_int, one_mul]
    have he_b : e2pi (-(M * ((1 - y : ℝ) : ℂ))) = e2pi (M * (y : ℂ)) := by
      rw [show -(M * ((1 - y : ℝ) : ℂ)) = ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℂ) + M * (y : ℂ) by
        simp only [M, Int.cast_neg]; push_cast; ring, e2pi_add, e2pi_int, one_mul]
    have hM_ne : M ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hd1 : M + z * Complex.I ≠ 0 := ne_zero_of_im_ne (by simpa [M] using hz)
    have hd2 : M - z * Complex.I ≠ 0 := ne_zero_of_im_ne (by simpa [M] using hz)
    have hd3 : M * w + Complex.I * (k : ℂ) ≠ 0 := ne_zero_of_re_ne (by
      rw [re_nat_mul_add_I_mul_int]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hw.ne')
    have hd4 : M * w - Complex.I * (k : ℂ) ≠ 0 := ne_zero_of_re_ne (by
      rw [re_nat_mul_sub_I_mul_int]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hw.ne')
    simp only [pfPair_def, modePair]; rw [he_a, he_b]; simp only [z, M] at hd1 hd2 ⊢
    field_simp [hM_ne, hd1, hd2, hd3, hd4, hw0, Real.pi_ne_zero]; ring
  rw [show 1 / (2 * Real.pi * z) = -w / (2 * Real.pi * (k : ℂ)) by
      simp only [z]; field_simp [hw0, Real.pi_ne_zero, hkC],
    show 2 * Real.pi * z * ((1 - y : ℝ) : ℂ) = -2 * Real.pi * (k : ℂ) * (1 - y : ℝ) * w⁻¹ by
      simp only [z]; ring,
    show 2 * Real.pi * z = -2 * Real.pi * (k : ℂ) * w⁻¹ by simp only [z]; ring,
    show (bernoulliFun 1 (1 - y) : ℂ) = -(bernoulliFun 1 y : ℂ) by
      simp only [bernoulliFun_one]; push_cast; ring, hsum_rel] at hpf
  have hdiv_k := congr_arg (fun u : ℂ => u / (k : ℂ)) hpf
  have hleft : (Complex.exp (-2 * Real.pi * (k : ℂ) * (1 - y : ℝ) * w⁻¹) /
          (1 - Complex.exp (-2 * Real.pi * (k : ℂ) * w⁻¹)) +
        -w / (2 * Real.pi * (k : ℂ)) + -(bernoulliFun 1 y : ℂ)) / (k : ℂ) =
      (1 / (k : ℂ)) * (Complex.exp (-2 * Real.pi * (k : ℂ) * (1 - y : ℝ) * w⁻¹) /
        (1 - Complex.exp (-2 * Real.pi * (k : ℂ) * w⁻¹))) -
        w / (2 * Real.pi * (k : ℂ) ^ 2) - (bernoulliFun 1 y : ℂ) / (k : ℂ) := by
    field_simp [hkC, Real.pi_ne_zero]; ring
  have hright : ((k : ℂ) / (2 * Real.pi) * ∑' m : ℕ, modePair y w k m) / (k : ℂ) =
      1 / (2 * Real.pi) * ∑' m : ℕ, modePair y w k m := by
    rw [div_eq_mul_inv, mul_comm ((k : ℂ) / (2 * Real.pi)), mul_assoc, mul_comm (∑' _ : ℕ, _)]
    congr 1; field_simp [hkC, Real.pi_ne_zero]
  rw [hleft, hright] at hdiv_k; linear_combination -hdiv_k

private lemma isekiDiffPoly_eq_zero {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    {w : ℂ} (hw : 0 < w.re) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    isekiDiffPoly y w α = 0 := by
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 (isekiDiffPoly y w),
     AddCircle.liftIco_zero_continuous (isekiDiffPoly_periodic hy0 hy1 hw)
       (isekiDiffPoly_continuousOn hy0 hy1 hw)⟩
  have hfc_zero : ∀ k : ℤ, fourierCoeff F k = 0 := fun k => by
    have hexp_cont : Continuous fun t : ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := continuous_cexp_const_mul _
    have hi1 := ((iseki3_continuousOn_Icc hy0 hy1 hw).mul
      hexp_cont.continuousOn).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hi2 :=
      ((iseki3_dual_continuous hy0 hy1 hw).mul hexp_cont).intervalIntegrable (μ := volume) 0 1
    have hi3 := ((isekiPoly_continuous y w).mul hexp_cont).intervalIntegrable (μ := volume) 0 1
    have hfc : fourierCoeff F k = ∫ t in (0 : ℝ)..1,
        isekiDiffPoly y w t * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
      change fourierCoeff (AddCircle.liftIco 1 0 (isekiDiffPoly y w)) k = _
      rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
      simp only [one_div, zero_add, sub_zero, inv_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [fourier_coe_apply]
      simp only [smul_eq_mul, Int.cast_neg, zero_add, sub_zero, Complex.ofReal_one, div_one]
      rw [mul_comm]; congr 1; exact cexp_eq_of_eq (by ring)
    have hsub_fun : (fun t : ℝ => isekiDiffPoly y w t *
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) = fun t : ℝ =>
        (iseki3 t y w * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) -
         iseki3 (1 - y) t w⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) -
        ((Real.pi : ℂ) / w * (bernoulliFun 2 y : ℂ) -
         (Real.pi : ℂ) * w * ((t : ℂ) ^ 2 - (t : ℂ) + 1 / 6) +
         2 * Real.pi * Complex.I * ((t : ℂ) - 1 / 2) * (bernoulliFun 1 y : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
      ext t; dsimp only [isekiDiffPoly]; ring
    have hsub1 := intervalIntegral.integral_sub (hi1.sub hi2) hi3
    have hsub2 := intervalIntegral.integral_sub hi1 hi2
    simp only [Pi.mul_apply] at hsub1 hsub2
    rw [hfc, hsub_fun, hsub1, hsub2, fourierCoeff_iseki3_first hy0 hy1 hw k,
      fourierCoeff_iseki3_second hy0 hy1 hw k, fourierCoeff_poly_term y w k]
    by_cases hk0 : k = 0
    · subst hk0; simp only [ite_true, Int.cast_zero, mul_zero, sub_zero]
      exact fourierCoeff_isekiDiffPoly_zero_mode hy0 hy1 hw
    · simp only [hk0, ite_false]
      exact fourierCoeff_isekiDiffPoly_nonzero_mode hy0 hy1 hw hk0
  have hpoint := has_pointwise_sum_fourier_series_of_summable
    (summable_zero.congr fun k => (hfc_zero k).symm) (α : AddCircle (1 : ℝ))
  have hl : F (α : AddCircle (1 : ℝ)) = isekiDiffPoly y w α :=
    AddCircle.liftIco_coe_apply (f := isekiDiffPoly y w) (a := (0 : ℝ)) (p := 1)
      (by rw [zero_add]; exact ⟨hα0.le, hα1⟩)
  rw [← hl]; exact hpoint.unique (by simp [hfc_zero])

/-- **Theorem 1** of Me'meh–Saraeb (Eq. 2):
For $\mathrm{Re}(w) > 0$, $0 < \alpha < 1$, $\theta \in \mathbb{R}$, and $0 < \beta + \theta < 1$,
$$\Lambda(\alpha, \beta, w, \theta) = \Lambda(1 - \beta, \alpha, w^{-1}, -i\theta/w)
+ g_0(\alpha, \beta, w, \theta).$$ -/
theorem theorem_1 {α β θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβθ0 : 0 < β + θ) (hβθ1 : β + θ < 1) {w : ℂ} (hw : 0 < w.re) :
    isekiGenLambda α β w (θ : ℂ) =
      isekiGenLambda (1 - β) α w⁻¹ (-Complex.I * (θ : ℂ) / w) +
        isekiGenG0 α β w (θ : ℂ) := by
  rw [isekiGenLambda_eq_iseki3, isekiGenLambda_dual_eq_iseki3, isekiGenG0_eq_bernoulliFun]
  have hf := isekiDiffPoly_eq_zero hβθ0 hβθ1 hw hα0 hα1
  have hB1 : (bernoulliFun 1 α : ℂ) = (α : ℂ) - 1 / 2 := by rw [bernoulliFun_one]; push_cast; ring
  have hB2 : (bernoulliFun 2 α : ℂ) = (α : ℂ) ^ 2 - (α : ℂ) + 1 / 6 := by
    rw [bernoulliFun_two]; push_cast; ring
  rw [hB1, hB2]; dsimp only [isekiDiffPoly] at hf; linear_combination hf

/-! ### Section 5: Specializations, Boundary Limit Eq. 20, and Non-Vacuity -/

/-- Three-variable Iseki functional equation obtained by specializing `theorem_1` to $\theta = 0$
(Me'meh–Saraeb, Section 1). -/
theorem iseki_three_var_specialization {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {w : ℂ} (hw : 0 < w.re) :
    isekiGenLambda α β w 0 =
      isekiGenLambda (1 - β) α w⁻¹ 0 + isekiGenG0 α β w 0 := by
  have h := theorem_1 (θ := 0) hα0 hα1 (by simpa using hβ0) (by simpa using hβ1) hw
  simpa using h

private lemma tendsto_tsum_logTerm_shift {a₀ γ c : ℝ} (hc0 : 0 < c) {w : ℂ} (hw : 0 < w.re)
    (hslit : ∀ n : ℕ,
      1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + a₀) * w) ∈ Complex.slitPlane)
    {a : ℕ → ℝ} (ha_lim : Tendsto a atTop (𝓝 a₀)) (ha_ge : ∀ k : ℕ, c ≤ a k) :
    Tendsto (fun k : ℕ => ∑' n : ℕ, logTerm γ (a k) w n) atTop
      (𝓝 (∑' n : ℕ, logTerm γ a₀ w n)) := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * c * w.re)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ => r0 * (1 - r0)⁻¹ * Real.exp (-2 * Real.pi * w.re) ^ n)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) (exp_neg_two_pi_re_lt_one hw)).mul_left _)
    (fun n => ?_) ?_
  · have hg : Continuous fun x : ℝ =>
        1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w) := by
      have hrew : (fun x : ℝ => 1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)) =
          fun x : ℝ => 1 - (e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * (n : ℂ) * w)) *
            Complex.exp ((-2 * Real.pi * w) * (x : ℂ)) := by
        ext x; rw [mul_assoc (e2pi _), ← Complex.exp_add]; congr 2; exact cexp_eq_of_eq (by ring)
      rw [hrew]; exact continuous_const.sub (continuous_const.mul (continuous_cexp_const_mul _))
    exact (continuousAt_log_of_slitPlane hg.continuousAt (hslit n)).tendsto.comp ha_lim
  · filter_upwards with k n; exact norm_log_e2pi_exp_shift_le hc0 (ha_ge k) γ hw n

private lemma tendsto_tsum_logTerm_phase {a γ₀ : ℝ} (ha0 : 0 < a) {w : ℂ} (hw : 0 < w.re)
    (hslit : ∀ n : ℕ,
      1 - e2pi (γ₀ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + a) * w) ∈ Complex.slitPlane)
    {γ : ℕ → ℝ} (hγ_lim : Tendsto γ atTop (𝓝 γ₀)) :
    Tendsto (fun k : ℕ => ∑' n : ℕ, logTerm (γ k) a w n) atTop
      (𝓝 (∑' n : ℕ, logTerm γ₀ a w n)) := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * a * w.re)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n : ℕ => r0 * (1 - r0)⁻¹ * Real.exp (-2 * Real.pi * w.re) ^ n)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) (exp_neg_two_pi_re_lt_one hw)).mul_left _)
    (fun n => ?_) ?_
  · have hg : Continuous fun y : ℝ =>
        1 - e2pi (y : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + a) * w) :=
      continuous_const.sub ((continuous_cexp_const_mul _).mul continuous_const)
    exact (continuousAt_log_of_slitPlane hg.continuousAt (hslit n)).tendsto.comp hγ_lim
  · filter_upwards with k n; exact norm_log_e2pi_exp_shift_le ha0 le_rfl (γ k) hw n

/-- Boundary functional equation at $\beta = 0, \alpha \to 1^-$ (Me'meh–Saraeb, Eq. 20):
for $0 < \theta < 1$ and $\mathrm{Re}(w) > 0$,
$$\sum_{n=0}^{\infty} \log\left(1 - e^{\frac{2\pi\theta}{w}} e^{-\frac{2\pi(n+1)}{w}}\right)
+ \sum_{n=0}^{\infty} \log\left(1 - e^{-\frac{2\pi\theta}{w}} e^{-\frac{2\pi n}{w}}\right)
= \sum_{n=0}^{\infty} \log\left(1 - e^{2\pi i\theta} e^{-2\pi(n+1)w}\right)
+ \sum_{n=0}^{\infty} \log\left(1 - e^{-2\pi i\theta} e^{-2\pi n w}\right)
- \frac{\pi}{6}\left(w - \frac{1}{w}\right) + \frac{\pi\theta^2}{w} - \frac{\pi\theta}{w}
- \frac{\pi i}{2} + \pi i\theta.$$ -/
theorem isekiGenLambda_boundary_eq_20 {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {w : ℂ} (hw : 0 < w.re) :
    ∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * θ / w) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) / w)) +
      ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * θ / w) *
        Complex.exp (-2 * Real.pi * (n : ℂ) / w)) =
      ∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * θ) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w)) +
      ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * θ) *
        Complex.exp (-2 * Real.pi * (n : ℂ) * w)) -
      (Real.pi : ℂ) / 6 * (w - 1 / w) +
      (Real.pi : ℂ) * (θ : ℂ) ^ 2 / w -
      (Real.pi : ℂ) * (θ : ℂ) / w -
      (Real.pi : ℂ) * Complex.I / 2 +
      (Real.pi : ℂ) * Complex.I * (θ : ℂ) := by
  let α : ℕ → ℝ := fun k => 1 - 1 / ((k + 2 : ℕ) : ℝ)
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0' : Tendsto (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      convert h0 using 2 with k; push_cast; ring
    simpa [α] using tendsto_const_nhds.sub h0'
  have hα0 : ∀ k : ℕ, 0 < α k := fun k => by
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have : 1 / ((k + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    dsimp [α]; linarith
  have hα1 : ∀ k : ℕ, α k < 1 := fun k => by
    have : 0 < 1 / ((k + 2 : ℕ) : ℝ) := div_pos zero_lt_one (by positivity)
    dsimp [α]; linarith
  have hα_half : ∀ k : ℕ, 1 / 2 ≤ α k := fun k => by
    have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    dsimp [α]; linarith
  have hG0_lim : Tendsto (fun k : ℕ => isekiGenG0 (α k) 0 w (θ : ℂ)) atTop
      (𝓝 (-(Real.pi : ℂ) / 6 * (w - w⁻¹) + (Real.pi : ℂ) * (θ : ℂ) ^ 2 * w⁻¹ -
        (Real.pi : ℂ) * (θ : ℂ) * w⁻¹ - (Real.pi : ℂ) * Complex.I / 2 +
        (Real.pi : ℂ) * Complex.I * (θ : ℂ))) := by
    have hcont : Continuous (fun a : ℝ => isekiGenG0 a 0 w (θ : ℂ)) := by
      have hrew : (fun a : ℝ => isekiGenG0 a 0 w (θ : ℂ)) = fun a : ℝ =>
          (Real.pi : ℂ) / w * (((θ : ℂ)) ^ 2 - (θ : ℂ) + 1 / 6) -
          (Real.pi : ℂ) * w * ((a : ℂ) ^ 2 - (a : ℂ) + 1 / 6) +
          2 * Real.pi * Complex.I * ((a : ℂ) - 1 / 2) * ((θ : ℂ) - 1 / 2) := by
        ext a
        simp only [isekiGenG0_def, aeval_bernoulli_two, aeval_bernoulli_one, Complex.ofReal_zero,
          zero_add]
      rw [hrew]
      exact (continuous_const.sub (continuous_const.mul
        (((Complex.continuous_ofReal.pow 2).sub Complex.continuous_ofReal).add
          continuous_const))).add
        ((continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)).mul
          continuous_const)
    have heval : isekiGenG0 1 0 w (θ : ℂ) =
        -(Real.pi : ℂ) / 6 * (w - w⁻¹) + (Real.pi : ℂ) * (θ : ℂ) ^ 2 * w⁻¹ -
          (Real.pi : ℂ) * (θ : ℂ) * w⁻¹ - (Real.pi : ℂ) * Complex.I / 2 +
          (Real.pi : ℂ) * Complex.I * (θ : ℂ) := by
      simp only [isekiGenG0_def, aeval_bernoulli_two, aeval_bernoulli_one, div_eq_mul_inv]
      push_cast; ring
    rw [← heval]; exact (hcont.tendsto 1).comp hα_lim
  have hLHS_lim : Tendsto (fun k : ℕ => isekiGenLambda (α k) 0 w (θ : ℂ)) atTop
      (𝓝 (-(∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * θ) *
            Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w)) +
          ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * θ) *
            Complex.exp (-2 * Real.pi * (n : ℂ) * w))))) := by
    have hrew_k : ∀ k : ℕ, isekiGenLambda (α k) 0 w (θ : ℂ) =
        -(logTerm (-θ) (1 - α k) w 0 +
          (∑' n : ℕ, logTerm θ (α k) w n + ∑' n : ℕ, logTerm (-θ) (2 - α k) w n)) := fun k => by
      have heq : isekiGenLambda (α k) 0 w (θ : ℂ) = iseki3 (α k) θ w := by
        simpa using isekiGenLambda_eq_iseki3 (α k) 0 θ w
      have hs1 := summable_log_exp_shift (γ := θ) (hα0 k) hw
      have hs2 := summable_log_exp_shift (γ := -θ) (sub_pos.mpr (hα1 k)) hw
      rw [heq, iseki3_eq_tsum]; dsimp only [logTerm]
      rw [hs1.tsum_add hs2, hs2.tsum_eq_zero_add]
      have htail : ∑' b : ℕ, Complex.log (1 - e2pi ((-θ : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * (((b + 1 : ℕ) : ℂ) + (1 - α k : ℝ)) * w)) =
          ∑' n : ℕ, Complex.log (1 - e2pi ((-θ : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * ((n : ℂ) + (2 - α k : ℝ)) * w)) :=
        tsum_congr fun n => by congr 3; exact cexp_eq_of_eq (by push_cast; ring)
      rw [htail]; ring
    simp_rw [hrew_k]
    have hslit0 : 1 - e2pi ((-θ : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((0 : ℕ) + (1 - 1 : ℝ)) * w) ∈
        Complex.slitPlane := by simpa using one_sub_e2pi_neg_mem_slitPlane hθ0 hθ1
    have h0_lim : Tendsto (fun k : ℕ => logTerm (-θ) (1 - α k) w 0) atTop
        (𝓝 (Complex.log (1 - e2pi (-(θ : ℂ))))) := by
      have hg : Continuous (fun a : ℝ =>
          1 - e2pi ((-θ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((0 : ℕ) + (1 - a : ℝ)) * w)) := by
        have hrew : (fun a : ℝ =>
            1 - e2pi ((-θ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((0 : ℕ) + (1 - a : ℝ)) * w)) =
            fun a : ℝ => 1 - (e2pi ((-θ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * w)) *
              Complex.exp ((2 * Real.pi * w) * (a : ℂ)) := by
          ext a; rw [mul_assoc (e2pi _), ← Complex.exp_add]; congr 2
          exact cexp_eq_of_eq (by push_cast; ring)
        rw [hrew]; exact continuous_const.sub (continuous_const.mul (continuous_cexp_const_mul _))
      have hval : logTerm (-θ) (1 - 1) w 0 = Complex.log (1 - e2pi (-(θ : ℂ))) := by
        simp [logTerm]
      rw [← hval]
      exact ((continuousAt_log_of_slitPlane hg.continuousAt hslit0).tendsto).comp hα_lim
    have hA_lim := tendsto_tsum_logTerm_shift (a₀ := 1) (γ := θ) (c := 1 / 2)
      (by norm_num) hw (fun n => by simpa using slitPlane_one_sub_e2pi_exp_shift zero_lt_one θ hw n)
      hα_lim hα_half
    have h2a_lim : Tendsto (fun k : ℕ => 2 - α k) atTop (𝓝 1) := by
      convert (tendsto_const_nhds (x := (2 : ℝ))).sub hα_lim using 2; norm_num
    have hB_lim := tendsto_tsum_logTerm_shift (a₀ := 1) (γ := -θ) (c := 1)
      zero_lt_one hw (fun n => by
        simpa using slitPlane_one_sub_e2pi_exp_shift zero_lt_one (-θ) hw n)
      h2a_lim (fun k => by linarith [hα1 k])
    have htot := (h0_lim.add (hA_lim.add hB_lim)).neg
    have hlim_eq : -(∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
              Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w)) +
            ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
              Complex.exp (-2 * Real.pi * (n : ℂ) * w))) =
        -(Complex.log (1 - e2pi (-(θ : ℂ))) +
            (∑' n : ℕ, logTerm θ 1 w n + ∑' n : ℕ, logTerm (-θ) 1 w n)) := by
      have h2 := summable_log_exp_shift (γ := -θ) zero_lt_one hw
      have h2'' : Summable (fun n : ℕ =>
          Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
            Complex.exp (-2 * Real.pi * (n : ℂ) * w))) := by
        rw [← summable_nat_add_iff 1]; refine h2.congr fun n => ?_
        simp only [e2pi_def, Complex.ofReal_neg, Nat.cast_add, Nat.cast_one]; congr 3
        exact cexp_eq_of_eq (by ring)
      rw [h2''.tsum_eq_zero_add]
      have hsum1 : ∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
            Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w)) = ∑' n : ℕ, logTerm θ 1 w n :=
        tsum_congr fun n => by simp only [logTerm, e2pi_def, Complex.ofReal_one]
      have hsum2 : ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
            Complex.exp (-2 * Real.pi * ((n + 1 : ℕ) : ℂ) * w)) = ∑' n : ℕ, logTerm (-θ) 1 w n :=
        tsum_congr fun n => by
          simp only [logTerm, e2pi_def, Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_add,
            Nat.cast_one]; congr 3; exact cexp_eq_of_eq (by ring)
      rw [hsum1, hsum2, show Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
        Complex.exp (-2 * Real.pi * ((0 : ℕ) : ℂ) * w)) = Complex.log (1 - e2pi (-(θ : ℂ))) by
          simp only [e2pi_def, Nat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
          congr 2
          exact cexp_eq_of_eq (by ring)]; ring
    rwa [hlim_eq]
  have hw' := inv_re_pos hw
  have hRHS_lim : Tendsto (fun k : ℕ =>
      isekiGenLambda (1 - 0) (α k) w⁻¹ (-Complex.I * (θ : ℂ) / w)) atTop
      (𝓝 (-(∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * θ / w) *
            Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) / w)) +
          ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * θ / w) *
            Complex.exp (-2 * Real.pi * (n : ℂ) / w))))) := by
    have hrew_k : ∀ k : ℕ, isekiGenLambda (1 - 0) (α k) w⁻¹ (-Complex.I * (θ : ℂ) / w) =
        -(∑' n : ℕ, logTerm (α k) (1 - θ) w⁻¹ n + ∑' n : ℕ, logTerm (-α k) θ w⁻¹ n) := fun k => by
      have heq := isekiGenLambda_dual_eq_iseki3 (α k) 0 θ w
      simp only [zero_add] at heq
      have hs1 := summable_log_exp_shift (γ := α k) (sub_pos.mpr hθ1) hw'
      have hs2 := summable_log_exp_shift (γ := -α k) hθ0 hw'
      rw [heq, iseki3_eq_tsum, sub_sub_cancel]; dsimp only [logTerm]
      exact congr_arg Neg.neg (hs1.tsum_add hs2)
    simp_rw [hrew_k]
    have hA_lim := tendsto_tsum_logTerm_phase (a := 1 - θ) (γ₀ := 1)
      (sub_pos.mpr hθ1) hw' (fun n => slitPlane_one_sub_e2pi_exp_shift (sub_pos.mpr hθ1) 1 hw' n)
      hα_lim
    have hB_lim := tendsto_tsum_logTerm_phase (a := θ) (γ₀ := -1)
      hθ0 hw' (fun n => slitPlane_one_sub_e2pi_exp_shift hθ0 (-1) hw' n) hα_lim.neg
    have htot' := (hA_lim.add hB_lim).neg
    have he1 : e2pi (1 : ℂ) = 1 := by simpa using e2pi_int 1
    have hem1 : e2pi (-1 : ℂ) = 1 := by simpa using e2pi_int (-1)
    have hlim_eq' : -(∑' n : ℕ, Complex.log (1 - Complex.exp (2 * Real.pi * (θ : ℂ) / w) *
              Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) / w)) +
            ∑' n : ℕ, Complex.log (1 - Complex.exp (-2 * Real.pi * (θ : ℂ) / w) *
              Complex.exp (-2 * Real.pi * (n : ℂ) / w))) =
        -(∑' n : ℕ, logTerm 1 (1 - θ) w⁻¹ n + ∑' n : ℕ, logTerm (-1) θ w⁻¹ n) := by
      congr 1; refine congr_arg₂ (· + ·) ?_ ?_
      · congr 1; ext n; simp only [logTerm, Complex.ofReal_one, he1, one_mul]
        rw [← Complex.exp_add]
        congr 2; exact cexp_eq_of_eq (by push_cast; ring)
      · congr 1; ext n
        simp only [logTerm, Complex.ofReal_neg, Complex.ofReal_one, hem1, one_mul]
        rw [← Complex.exp_add]; congr 2; exact cexp_eq_of_eq (by ring)
    rwa [hlim_eq']
  have h_eq := tendsto_nhds_unique hLHS_lim
    ((hRHS_lim.add hG0_lim).congr fun k =>
      (theorem_1 (hα0 k) (hα1 k) (by simpa using hθ0) (by simpa using hθ1) hw).symm)
  rw [one_div]; simp only [div_eq_mul_inv] at h_eq ⊢; linear_combination h_eq

/-- Intended-domain non-vacuity witness for `theorem_1` at $\alpha = 1/2$, $\beta = 1/4$,
$\theta = 1/4$, and $w = 1$. -/
theorem theorem_1_nonvacuous :
    isekiGenLambda (1 / 2) (1 / 4) 1 ((1 / 4 : ℝ) : ℂ) =
      isekiGenLambda (1 - 1 / 4) (1 / 2) (1 : ℂ)⁻¹ (-Complex.I * ((1 / 4 : ℝ) : ℂ) / 1) +
        isekiGenG0 (1 / 2) (1 / 4) 1 ((1 / 4 : ℝ) : ℂ) :=
  theorem_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2209_01131
