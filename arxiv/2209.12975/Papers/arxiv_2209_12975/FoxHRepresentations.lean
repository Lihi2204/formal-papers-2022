module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Guanghua Yang, Kam
   Weng Tam, Ming-Hua Xia, "A General Analytical Approach for Outage Analysis of HARQ-IR over
   Correlated Fading Channels", arXiv:2209.12975 (v1), https://arxiv.org/abs/2209.12975.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12975.ExactOutage
public import PaperLib.Analysis.SpecialFunctions.FoxH.Generalized

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Generalized Fox's $H$ Representations for HARQ-IR Outage Analysis

This module establishes the exact contour-integral representations in terms of the generalized
Fox's $H$ function (`Y_{p, q}^{m, n}`) from Section III of the source paper:

* Eq. (17): `harqShiftedGammaProdCDF_eq_generalizedFoxHY` and
  `harqProductGainCDF_eq_tsum_generalizedFoxHY`.
* Eq. (11): `harqShiftedGammaProdPDF_eq_generalizedFoxHY`
  and `harqProductGainPDF_eq_tsum_generalizedFoxHY` ($Y_{0, K}^{K, 0}$).

## Source correspondence

* `\label{eqn:pdf_produc_gamma_ind_sec}`: `harqShiftedGammaProdPDF_eq_generalizedFoxHY`,
  `harqProductGainPDF_eq_tsum_generalizedFoxHY`.
* `\label{eqn:CDF_F_A_def_sec}`: `harqShiftedGammaProdCDF_eq_generalizedFoxHY`,
  `harqProductGainCDF_eq_tsum_generalizedFoxHY`.

## Formalization notes

* The generalized Fox's `H` PDF formula in Eq. (11)
  (`harqShiftedGammaProdPDF_eq_generalizedFoxHY`) requires `2 ≤ K + ∑ k, l_k` (satisfied
  uniformly across all `l` for `2 ≤ K` in `harqProductGainPDF_eq_tsum_generalizedFoxHY`) for
  continuity and vertical contour Bochner integrability of the Mellin-Barnes integrand.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

/-! ### Generalized Incomplete Gamma Moments and Eq. (17) (`generalizedFoxHY`) -/

private lemma ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le, mul_comm]

private lemma inv_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x⁻¹ : ℝ) : ℂ) ^ w = (x : ℂ) ^ (-w) := by
  rw [ofReal_cpow_of_pos (inv_pos.mpr hx), ofReal_cpow_of_pos hx, Real.log_inv]
  congr 1; push_cast; ring

private lemma ofReal_inv_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ)⁻¹ ^ w = (x : ℂ) ^ (-w) := by
  rw [← Complex.ofReal_inv, inv_ofReal_cpow_of_pos hx w]

private lemma prod_ofReal_cpow_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) (w : ℂ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) ^ w = ∏ i ∈ s, (f i : ℂ) ^ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfs : ∀ j ∈ s, 0 < f j := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hf i (Finset.mem_insert_self i s)).le
        (Finset.prod_pos hfs).le, ih hfs]

/-- Shifted-Gamma complex moment identity: for `0 < lam`, `l : ℕ`, and `s : ℂ`,
`∫ u : ℝ, ((1 + u : ℝ) : ℂ) ^ (-s) ∂(gammaMeasure (1 + (l : ℝ)) lam) =`
`(lam : ℂ) ^ s * Complex.genIncompleteGamma (1 - s) lam (1 + (l : ℂ))`. -/
theorem integral_one_add_cpow_neg_gammaMeasure {lam : ℝ} (hlam : 0 < lam) (l : ℕ) (s : ℂ) :
    (∫ u : ℝ, ((1 + u : ℝ) : ℂ) ^ (-s) ∂(gammaMeasure (1 + (l : ℝ)) lam)) =
      (lam : ℂ) ^ s * Complex.genIncompleteGamma (1 - s) lam (1 + (l : ℂ)) := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by positivity) hlam]
  have hΓ : ((Real.Gamma (1 + (l : ℝ)) : ℝ) : ℂ) = Complex.Gamma (1 + (l : ℂ)) := by
    rw [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast, add_comm (1 : ℂ),
      Complex.Gamma_nat_eq_factorial]
  let F : ℝ → ℂ := fun v ↦ ((lam : ℂ) ^ (1 + l) / Complex.Gamma (1 + (l : ℂ))) *
    ((v - 1 : ℝ) : ℂ) ^ l * (v : ℂ) ^ (-s) * Complex.exp (-(lam * (v - 1)))
  have hshift : ∫ u in Ioi (0 : ℝ), (lam ^ (1 + (l : ℝ)) / Real.Gamma (1 + (l : ℝ)) *
      u ^ ((1 + (l : ℝ)) - 1) * Real.exp (-(lam * u))) • ((1 + u : ℝ) : ℂ) ^ (-s) =
      ∫ v in Ioi (1 : ℝ), F v := by
    have hcongr : ∫ u in Ioi (0 : ℝ), (lam ^ (1 + (l : ℝ)) / Real.Gamma (1 + (l : ℝ)) *
        u ^ ((1 + (l : ℝ)) - 1) * Real.exp (-(lam * u))) • ((1 + u : ℝ) : ℂ) ^ (-s) =
        ∫ u in Ioi (0 : ℝ), F (u + 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp [F]
      have hlam_pow : lam ^ ((1 : ℝ) + (l : ℝ)) = lam ^ (1 + l) := by
        rw [show (1 : ℝ) + (l : ℝ) = ((1 + l : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hlam_pow, add_sub_cancel_left, Real.rpow_natCast, add_sub_cancel_right, add_comm u 1]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_exp,
        Complex.ofReal_neg, hΓ]
      have hexp : -((lam : ℂ) * (((1 + u : ℝ) : ℂ) - 1)) = -((lam : ℂ) * (u : ℂ)) := by
        push_cast; ring
      rw [hexp]; ring
    rw [hcongr, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      show (Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ F (u + 1)) =
          fun u : ℝ ↦ (Ioi (1 : ℝ)).indicator F (u + 1) from by
        ext u; by_cases hu : (0 : ℝ) < u
        · rw [indicator_of_mem (mem_Ioi.2 hu), indicator_of_mem (mem_Ioi.2 (by linarith))]
        · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
            indicator_of_notMem (show u + 1 ∉ Ioi (1 : ℝ) from by simp [hu])],
      integral_add_right_eq_self ((Ioi (1 : ℝ)).indicator F) 1]
  have hF : ∫ v in Ioi (1 : ℝ), F v = ∫ v in Ioi (1 : ℝ), ((lam : ℂ) * (lam : ℂ) ^ s *
      (Complex.exp lam / Complex.Gamma (1 + (l : ℂ)))) * (((lam * v : ℝ) : ℂ) ^ (-s) *
        ((lam * v - lam : ℝ) : ℂ) ^ (l : ℂ) * Complex.exp (-((lam * v : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 1 < v) ↦ ?_
    have hcp : (lam : ℂ) ^ s * ((lam * v : ℝ) : ℂ) ^ (-s) = (v : ℂ) ^ (-s) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hlam.le (zero_lt_one.trans hv).le,
        ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hlam.ne'),
        add_neg_cancel, Complex.cpow_zero, one_mul]
    have hdiff : ((lam * v - lam : ℝ) : ℂ) ^ (l : ℂ) = (lam : ℂ) ^ l * ((v - 1 : ℝ) : ℂ) ^ l := by
      rw [Complex.cpow_natCast, show lam * v - lam = lam * (v - 1) by ring, Complex.ofReal_mul,
        mul_pow]
    have hexp : Complex.exp lam * Complex.exp (-((lam * v : ℝ) : ℂ)) =
        Complex.exp (-(lam * (v - 1))) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    dsimp [F]; rw [← hcp, hdiff, ← hexp, pow_add, pow_one]; ring
  rw [hshift, hF, integral_const_mul, integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (t : ℂ) ^ (-s) * ((t - lam : ℝ) : ℂ) ^ (l : ℂ) * Complex.exp (-t)) 1 hlam,
    mul_one, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    show (lam : ℂ) * (lam : ℂ) ^ s * (Complex.exp lam / Complex.Gamma (1 + (l : ℂ))) *
        (lam : ℂ)⁻¹ = (lam : ℂ) ^ s * (Complex.exp lam / Complex.Gamma (1 + (l : ℂ))) by
      field_simp [Complex.ofReal_ne_zero.mpr hlam.ne'],
    mul_assoc, Complex.genIncompleteGamma_def, ite_eq_right hlam.ne', max_eq_left hlam.le]
  congr 2; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [sub_sub_cancel_left, add_sub_cancel_left]

private lemma re_add_mul_I_ne_zero {a : ℝ} (ha : a ≠ 0) (t : ℝ) : (a + t * Complex.I : ℂ) ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg Complex.re h)

private lemma add_mul_I_ne_zero_of_im_ne_zero (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (a + t * Complex.I : ℂ) ≠ 0 := fun h ↦ ht (by simpa using congrArg Complex.im h)

private lemma sqrt_one_add_sq_le_of_ge_one (a t : ℝ) (ht : 1 ≤ |t|) :
    Real.sqrt (1 + t ^ 2) ≤ Real.sqrt 2 * ‖(a + t * Complex.I : ℂ)‖ := by
  have hnsq : ‖(a + t * Complex.I : ℂ)‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hpos : 0 < ‖(a + t * Complex.I : ℂ)‖ := norm_pos_iff.mpr
    (add_mul_I_ne_zero_of_im_ne_zero a fun h ↦ by rw [h, abs_zero] at ht; linarith)
  calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (2 * ‖(a + t * Complex.I : ℂ)‖ ^ 2) :=
        Real.sqrt_le_sqrt (by rw [hnsq]; nlinarith [sq_nonneg a, sq_abs t])
    _ = Real.sqrt 2 * ‖(a + t * Complex.I : ℂ)‖ := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hpos.le]

private lemma norm_add_mul_I_inv_le_of_ge_one (a t : ℝ) (ht : 1 ≤ |t|) :
    ‖(a + t * Complex.I : ℂ)‖⁻¹ ≤ Real.sqrt 2 / Real.sqrt (1 + t ^ 2) := by
  have hpos : 0 < ‖(a + t * Complex.I : ℂ)‖ := norm_pos_iff.mpr
    (add_mul_I_ne_zero_of_im_ne_zero a fun h ↦ by rw [h, abs_zero] at ht; linarith)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), inv_mul_le_iff₀ hpos]
  simpa [mul_comm] using sqrt_one_add_sq_le_of_ge_one a t ht

private lemma norm_add_mul_I_inv_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(a + t * Complex.I : ℂ)‖⁻¹ ≤ max (1 / a) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcs_pos : 0 < ‖(a + t * Complex.I : ℂ)‖ := norm_pos_iff.mpr (re_add_mul_I_ne_zero ha.ne' t)
  rcases lt_or_ge |t| 1 with ht | ht
  · rw [le_div_iff₀ hsqrt_pos]
    have h1 : ‖(a + t * Complex.I : ℂ)‖⁻¹ ≤ 1 / a := by
      rw [one_div, inv_le_inv₀ hcs_pos ha]; simpa using Complex.re_le_norm (a + t * Complex.I)
    exact (mul_le_mul h1 (Real.sqrt_le_sqrt (by nlinarith [sq_abs t, abs_nonneg t, ht]))
      hsqrt_pos.le (by positivity)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.sqrt_nonneg _))
  · exact (norm_add_mul_I_inv_le_of_ge_one a t ht).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_right _ _)) hsqrt_pos.le)

private def gammaRemainderIntegral (w : ℂ) (lam : ℝ) (n : ℕ) : ℂ :=
  ∫ u in Ioi lam, (u : ℂ) ^ (w - 1) * ((u - lam : ℝ) : ℂ) ^ n * Complex.exp (-u)

private lemma norm_gammaRemainderIntegrand (w : ℂ) {lam u : ℝ} (hlam : 0 < lam) (hu : lam < u)
    (n : ℕ) : ‖(u : ℂ) ^ (w - 1) * ((u - lam : ℝ) : ℂ) ^ n * Complex.exp (-u)‖ =
      u ^ (w.re - 1) * (u - lam) ^ n * Real.exp (-u) := by
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hlam.trans hu), Complex.sub_re,
    Complex.one_re, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integrableOn_gammaRemainderIntegrand (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * (u - lam) ^ n * Real.exp (-u)) (Ioi lam) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (a + (n : ℝ) - 1) * Real.exp (-u)) (Ioi lam) := by
    simpa [add_sub_assoc] using Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a + (n : ℝ)) hlam
  refine hint.mono' (ContinuousOn.aestronglyMeasurable (fun u (hu : lam < u) ↦
    (((continuousAt_id.rpow_const (Or.inl (hlam.trans hu).ne')).mul (by fun_prop)).mul
      (by fun_prop)).continuousWithinAt) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : lam < u)
  have hu0 : 0 < u := hlam.trans hu
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hu0.le _)
    (pow_nonneg (by linarith) n)) (Real.exp_pos _).le)]
  calc u ^ (a - 1) * (u - lam) ^ n * Real.exp (-u)
      ≤ u ^ (a - 1) * u ^ n * Real.exp (-u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) n)
          (rpow_nonneg hu0.le _)) (Real.exp_pos _).le
    _ = u ^ (a + (n : ℝ) - 1) * Real.exp (-u) := by
        rw [← Real.rpow_natCast u n, ← Real.rpow_add hu0,
          show a - 1 + (n : ℝ) = a + (n : ℝ) - 1 by ring]

private lemma integrableOn_gammaRemainderIntegrandℂ (w : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (w - 1) * ((u - lam : ℝ) : ℂ) ^ n * Complex.exp (-u))
      (Ioi lam) := by
  refine (integrableOn_gammaRemainderIntegrand w.re hlam n).mono'
    (ContinuousOn.aestronglyMeasurable (fun u (hu : lam < u) ↦
      ((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 (hlam.trans hu))).comp
        Complex.continuous_ofReal.continuousAt).mul (by fun_prop)).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : lam < u)
  exact (norm_gammaRemainderIntegrand w hlam hu n).le

private lemma norm_gammaRemainderIntegral_le (w : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ‖gammaRemainderIntegral w lam n‖ ≤
      ∫ u in Ioi lam, u ^ (w.re - 1) * (u - lam) ^ n * Real.exp (-u) :=
  (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ norm_gammaRemainderIntegrand w hlam hu n)

private lemma mul_gammaRemainderIntegral_eq (w : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    w * gammaRemainderIntegral w lam n = gammaRemainderIntegral (w + 1) lam n -
      (if n = 0 then (lam : ℂ) ^ w * Complex.exp (-lam)
      else (n : ℂ) * gammaRemainderIntegral (w + 1) lam (n - 1)) := by
  let F : ℝ → ℂ := fun u ↦ -((u : ℂ) ^ w * ((u - lam : ℝ) : ℂ) ^ n * Complex.exp (-u))
  let A : ℝ → ℂ := fun u ↦ -w * ((u : ℂ) ^ (w - 1) * ((u - lam : ℝ) : ℂ) ^ n * Complex.exp (-u))
  let B : ℝ → ℂ := fun u ↦ if n = 0 then 0 else
    (n : ℂ) * ((u : ℂ) ^ w * ((u - lam : ℝ) : ℂ) ^ (n - 1) * Complex.exp (-u))
  let C : ℝ → ℂ := fun u ↦ (u : ℂ) ^ w * ((u - lam : ℝ) : ℂ) ^ n * Complex.exp (-u)
  have hderiv : ∀ u ∈ Ici lam, HasDerivAt F ((A u - B u) + C u) u := by
    intro u (hu : lam ≤ u)
    have h1 : HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ w) (w * (u : ℂ) ^ (w - 1)) u := by
      simpa [mul_one] using (@HasDerivAt.cpow_const _ _ _ w (hasDerivAt_id' (u : ℂ))
        (Complex.ofReal_mem_slitPlane.2 (hlam.trans_le hu))).comp_ofReal
    have h2 : HasDerivAt (fun v : ℝ ↦ ((v - lam : ℝ) : ℂ) ^ n)
        (if n = 0 then 0 else (n : ℂ) * ((u - lam : ℝ) : ℂ) ^ (n - 1)) u := by
      have hsub : HasDerivAt (fun v : ℝ ↦ ((v - lam : ℝ) : ℂ)) 1 u := by
        simpa using ((hasDerivAt_id' (u : ℂ)).sub_const (lam : ℂ)).comp_ofReal
      cases n with
      | zero => simp [hasDerivAt_const]
      | succ m => convert (hsub.pow (m + 1)) using 1; simp
    have h3 : HasDerivAt (fun v : ℝ ↦ Complex.exp (-v)) (-Complex.exp (-u)) u := by
      simpa using ((Complex.hasDerivAt_exp (-(u : ℂ))).comp (u : ℂ)
        (hasDerivAt_id' (u : ℂ)).neg).comp_ofReal
    refine ((h1.mul h2).mul h3).neg.congr_deriv ?_; dsimp [A, B, C]; split_ifs <;> ring
  have hint_a : IntegrableOn A (Ioi lam) :=
    (integrableOn_gammaRemainderIntegrandℂ w hlam n).const_mul _
  have hint_b : IntegrableOn B (Ioi lam) := by
    dsimp [B]; split_ifs with hn
    · exact integrableOn_zero
    · exact IntegrableOn.congr_fun
        ((integrableOn_gammaRemainderIntegrandℂ (w + 1) hlam (n - 1)).const_mul (n : ℂ))
        (fun _ _ ↦ by rw [add_sub_cancel_right]) measurableSet_Ioi
  have hint_c : IntegrableOn C (Ioi lam) :=
    IntegrableOn.congr_fun (integrableOn_gammaRemainderIntegrandℂ (w + 1) hlam n)
      (fun _ _ ↦ by dsimp [C]; rw [add_sub_cancel_right]) measurableSet_Ioi
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_congr' (by
      filter_upwards [eventually_gt_atTop lam] with u (hu : lam < u)
      simpa [F, norm_neg] using norm_gammaRemainderIntegrand (w + 1) hlam hu n)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (w.re + n) 1 zero_lt_one)
      (eventually_of_mem (Ioi_mem_atTop lam) fun u hu ↦ mul_nonneg (mul_nonneg
        (rpow_nonneg (hlam.trans hu).le _) (pow_nonneg (by linarith [hu.out]) n))
        (Real.exp_pos _).le) ?_
    filter_upwards [eventually_gt_atTop lam] with u (hu : lam < u)
    have hu0 : 0 < u := hlam.trans hu
    rw [neg_one_mul]
    calc u ^ w.re * (u - lam) ^ n * Real.exp (-u) ≤ u ^ w.re * u ^ n * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) n) (rpow_nonneg hu0.le _))
            (Real.exp_pos _).le
      _ = u ^ (w.re + n) * Real.exp (-u) := by
          rw [← Real.rpow_natCast u n, ← Real.rpow_add hu0]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((hint_a.sub hint_b).add hint_c) htend
  have hsplit : ∫ u in Ioi lam, (A u - B u) + C u = -w * gammaRemainderIntegral w lam n -
      (if n = 0 then 0 else (n : ℂ) * gammaRemainderIntegral (w + 1) lam (n - 1)) +
      gammaRemainderIntegral (w + 1) lam n := by
    have hint_ab : IntegrableOn (fun u ↦ A u - B u) (Ioi lam) := hint_a.sub hint_b
    have hA : ∫ u in Ioi lam, A u = -w * gammaRemainderIntegral w lam n :=
      integral_const_mul (-w) _
    have hB : ∫ u in Ioi lam, B u =
        if n = 0 then 0 else (n : ℂ) * gammaRemainderIntegral (w + 1) lam (n - 1) := by
      dsimp [B]; split_ifs with hn
      · simp
      · rw [integral_const_mul, gammaRemainderIntegral]; congr 1
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [add_sub_cancel_right]
    have hC : ∫ u in Ioi lam, C u = gammaRemainderIntegral (w + 1) lam n := by
      rw [gammaRemainderIntegral]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        dsimp [C]; rw [add_sub_cancel_right]
    rw [integral_add hint_ab hint_c, integral_sub hint_a hint_b, hA, hB, hC]
  have hFlam : -F lam = if n = 0 then (lam : ℂ) ^ w * Complex.exp (-lam) else 0 := by
    dsimp [F]; rw [neg_neg, sub_self, Complex.ofReal_zero]; split_ifs with hn <;> simp [hn]
  rw [hsplit, zero_sub, hFlam] at hftc
  split_ifs at hftc ⊢ <;> linear_combination -hftc

private lemma norm_gammaRemainderIntegral_le_inv_sqrt (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤ C / Real.sqrt (1 + t ^ 2) := by
  let M₀ : ℝ := ∫ u in Ioi lam, u ^ (a - 1) * (u - lam) ^ n * Real.exp (-u)
  let M₁ : ℝ := ∫ u in Ioi lam, u ^ ((a + 1) - 1) * (u - lam) ^ n * Real.exp (-u)
  let M₂ : ℝ := ∫ u in Ioi lam, u ^ ((a + 1) - 1) * (u - lam) ^ (n - 1) * Real.exp (-u)
  let B : ℝ := M₁ + (if n = 0 then lam ^ a * Real.exp (-lam) else (n : ℝ) * M₂)
  have hM₀ : 0 ≤ M₀ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (mul_nonneg
    (rpow_nonneg (hlam.trans hu).le _) (pow_nonneg (by linarith [hu.out]) n)) (Real.exp_pos _).le
  have hM₁ : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (mul_nonneg
    (rpow_nonneg (hlam.trans hu).le _) (pow_nonneg (by linarith [hu.out]) n)) (Real.exp_pos _).le
  have hM₂ : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (mul_nonneg
    (rpow_nonneg (hlam.trans hu).le _) (pow_nonneg (by linarith [hu.out]) (n - 1)))
    (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; split_ifs <;> positivity
  refine ⟨Real.sqrt 2 * max M₀ B, by positivity, fun t ↦ ?_⟩
  have hsqrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases lt_or_ge |t| 1 with ht | ht
  · rw [le_div_iff₀ hsqrt]
    have hle0 : ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤ M₀ := by
      simpa [M₀] using norm_gammaRemainderIntegral_le (a + t * Complex.I) hlam n
    exact (mul_le_mul hle0 (Real.sqrt_le_sqrt (by nlinarith [sq_abs t, abs_nonneg t, ht]))
      hsqrt.le hM₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) |>.trans_eq (mul_comm _ _)
  · have hnorm_id : ‖(a + t * Complex.I : ℂ)‖ *
        ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤ B := by
      rw [← norm_mul, mul_gammaRemainderIntegral_eq (a + t * Complex.I) hlam n]
      have hle1 : ‖gammaRemainderIntegral ((a + t * Complex.I) + 1) lam n‖ ≤ M₁ := by
        simpa [M₁, add_assoc] using norm_gammaRemainderIntegral_le ((a + t * Complex.I) + 1) hlam n
      refine (norm_sub_le _ _).trans (add_le_add hle1 ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hlam, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; simp
      · rw [norm_mul, Complex.norm_natCast]
        have hle2 : ‖gammaRemainderIntegral ((a + t * Complex.I) + 1) lam (n - 1)‖ ≤ M₂ := by
          simpa [M₂] using norm_gammaRemainderIntegral_le ((a + t * Complex.I) + 1) hlam (n - 1)
        exact mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg _)
    have hpos : (a + t * Complex.I : ℂ) ≠ 0 :=
      add_mul_I_ne_zero_of_im_ne_zero a fun h ↦ by rw [h, abs_zero] at ht; linarith
    calc ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖
        = ‖(a + t * Complex.I : ℂ)‖⁻¹ *
            (‖(a + t * Complex.I : ℂ)‖ * ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖) := by
          field_simp [norm_ne_zero_iff.mpr hpos]
      _ ≤ (Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) * B := mul_le_mul
          (norm_add_mul_I_inv_le_of_ge_one a t ht) hnorm_id
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ ≤ (Real.sqrt 2 * max M₀ B) / Real.sqrt (1 + t ^ 2) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
            (Real.sqrt_nonneg _)) hsqrt.le

private lemma genIncompleteGamma_eq_mul_remainder (w : ℂ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Complex.genIncompleteGamma w lam (1 + (n : ℂ)) =
      (Complex.exp lam / (n.factorial : ℂ)) * gammaRemainderIntegral w lam n := by
  rw [Complex.genIncompleteGamma_def, ite_eq_right hlam.ne', max_eq_left hlam.le,
    add_sub_cancel_left, add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial, gammaRemainderIntegral]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [Complex.cpow_natCast]

private lemma norm_genIncompleteGamma_vertical_le_inv_sqrt (a : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Complex.genIncompleteGamma (a + t * Complex.I) lam (1 + (n : ℂ))‖ ≤
        C / Real.sqrt (1 + t ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := norm_gammaRemainderIntegral_le_inv_sqrt a hlam n
  refine ⟨(Real.exp lam / (n.factorial : ℝ)) * C, by positivity, fun t ↦ ?_⟩
  rw [genIncompleteGamma_eq_mul_remainder _ hlam n, norm_mul, norm_div, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_natCast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC t) (by positivity)

private lemma norm_genIncompleteGamma_vertical_le_inv_one_add_sq (a : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Complex.genIncompleteGamma (a + t * Complex.I) lam (1 + (n : ℂ))‖ ≤
        C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨C₁, _, hC₁⟩ := norm_gammaRemainderIntegral_le_inv_sqrt (a + 1) hlam n
  obtain ⟨C₂, _, hC₂⟩ := norm_gammaRemainderIntegral_le_inv_sqrt (a + 1) hlam (n - 1)
  obtain ⟨C₀, hC₀0, hC₀⟩ := norm_gammaRemainderIntegral_le_inv_sqrt a hlam n
  let P : ℝ := Real.exp lam / (n.factorial : ℝ)
  have hP0 : 0 ≤ P := div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  let B : ℝ := Real.sqrt 2 * P * (C₁ + (n : ℝ) * C₂)
  refine ⟨max (2 * P * C₀) B, by positivity, fun t ↦ ?_⟩
  rw [genIncompleteGamma_eq_mul_remainder _ hlam n, norm_mul, norm_div, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_natCast]
  change P * ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤ _
  rcases lt_or_ge |t| 1 with ht | ht
  · have hinv : (1 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; nlinarith [sq_abs t, abs_nonneg t, ht]
    have hle : P * ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤ P * C₀ :=
      mul_le_mul_of_nonneg_left
        ((hC₀ t).trans (div_le_self hC₀0 (Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])))) hP0
    exact (hle.trans (le_mul_of_one_le_right (by positivity) hinv)).trans_eq (by ring) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hid := mul_gammaRemainderIntegral_eq (a + t * Complex.I) hlam n
    rw [ite_eq_right (by omega)] at hid
    have hnorm : ‖(a + t * Complex.I : ℂ)‖ *
        ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤
        (C₁ + (n : ℝ) * C₂) / Real.sqrt (1 + t ^ 2) := by
      rw [← norm_mul, hid]; refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_natCast]
      have hrw : (a + t * Complex.I : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) + t * Complex.I := by
        push_cast; ring
      have h1 : ‖gammaRemainderIntegral ((a + t * Complex.I) + 1) lam n‖ ≤
          C₁ / Real.sqrt (1 + t ^ 2) := by rw [hrw]; exact hC₁ t
      have h2 : ‖gammaRemainderIntegral ((a + t * Complex.I) + 1) lam (n - 1)‖ ≤
          C₂ / Real.sqrt (1 + t ^ 2) := by rw [hrw]; exact hC₂ t
      exact (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))).trans_eq (by ring)
    have hpos : (a + t * Complex.I : ℂ) ≠ 0 :=
      add_mul_I_ne_zero_of_im_ne_zero a fun h ↦ by rw [h, abs_zero] at ht; linarith
    have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hrem : ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖ ≤
        (Real.sqrt 2 * (C₁ + (n : ℝ) * C₂)) * (1 + t ^ 2)⁻¹ := by
      calc ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖
          = ‖(a + t * Complex.I : ℂ)‖⁻¹ *
              (‖(a + t * Complex.I : ℂ)‖ * ‖gammaRemainderIntegral (a + t * Complex.I) lam n‖) := by
            field_simp [norm_ne_zero_iff.mpr hpos]
        _ ≤ (Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) *
              ((C₁ + (n : ℝ) * C₂) / Real.sqrt (1 + t ^ 2)) :=
            mul_le_mul (norm_add_mul_I_inv_le_of_ge_one a t ht) hnorm
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = (Real.sqrt 2 * (C₁ + (n : ℝ) * C₂)) * (1 + t ^ 2)⁻¹ := by
            rw [div_mul_div_comm, hsq, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hrem hP0).trans_eq (by dsimp [B]; ring) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma continuous_genIncompleteGamma_vertical (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Continuous (fun t : ℝ ↦ Complex.genIncompleteGamma (a + t * Complex.I) lam (1 + (n : ℂ))) := by
  simp_rw [genIncompleteGamma_eq_mul_remainder _ hlam n]
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]; intro t₀; simp only [gammaRemainderIntegral]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ ↦ u ^ (a - 1) * (u - lam) ^ n * Real.exp (-u))
    (Eventually.of_forall fun t ↦ (integrableOn_gammaRemainderIntegrandℂ _ hlam n).1)
    (Eventually.of_forall fun t ↦ ?_) (integrableOn_gammaRemainderIntegrand a hlam n) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : lam < u)
    simpa using (norm_gammaRemainderIntegrand ((a : ℂ) + t * Complex.I) hlam hu n).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : lam < u)
    simp_rw [ofReal_cpow_of_pos (hlam.trans hu)]; exact Continuous.continuousAt (by fun_prop)

private lemma integrable_and_integral_pi_prod {K : ℕ} (μ : Fin K → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μ k)] (f : Fin K → ℝ → ℂ) (hf : ∀ k, Integrable (f k) (μ k)) :
    Integrable (fun u : Fin K → ℝ ↦ ∏ k : Fin K, f k (u k)) (Measure.pi μ) ∧
      (∫ u : Fin K → ℝ, (∏ k : Fin K, f k (u k)) ∂(Measure.pi μ)) =
        ∏ k : Fin K, ∫ x : ℝ, f k x ∂(μ k) := by
  induction K with
  | zero => simp only [Fin.prod_univ_zero]; exact ⟨integrable_const (1 : ℂ), by simp⟩
  | succ K ih =>
    have _ (j : Fin K) : IsProbabilityMeasure (Fin.tail μ j) :=
      inferInstanceAs (IsProbabilityMeasure (μ j.succ))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi (Fin.tail μ))) :=
      measurePreserving_piFinSuccAbove μ 0
    have ih' := ih (Fin.tail μ) (Fin.tail f) (fun j ↦ hf j.succ)
    rw [show (fun u : Fin (K + 1) → ℝ ↦ ∏ k : Fin (K + 1), f k (u k)) =
        (fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)) ∘ e from by
      ext u; simp [e, Fin.prod_univ_succ, Fin.tail]]
    refine ⟨he.integrable_comp_emb e.measurableEmbedding |>.mpr ((hf 0).mul_prod ih'.1), ?_⟩
    change (∫ u : Fin (K + 1) → ℝ,
        (fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)) (e u)
        ∂Measure.pi μ) = _
    have htail : (∫ v : Fin K → ℝ, ∏ j : Fin K, f j.succ (v j) ∂Measure.pi (Fin.tail μ)) =
        ∏ j : Fin K, ∫ x : ℝ, f j.succ x ∂Fin.tail μ j := ih'.2
    rw [he.integral_comp' (g := fun p : ℝ × (Fin K → ℝ) ↦ f 0 p.1 * ∏ j : Fin K, f j.succ (p.2 j)),
      integral_prod_mul (f 0) (fun v : Fin K → ℝ ↦ ∏ j : Fin K, f j.succ (v j)), htail,
      Fin.prod_univ_succ]; rfl

private lemma integrable_one_add_cpow_gammaMeasure {lam : ℝ} (hlam : 0 < lam) (l : ℕ) (w : ℂ) :
    Integrable (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ) ^ w) (gammaMeasure (1 + (l : ℝ)) lam) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi (by positivity) hlam]
  refine ((Real.integrableOn_one_add_rpow_mul_pow_exp_neg l w.re hlam).const_mul
    (lam ^ (1 + (l : ℝ)) / Real.Gamma (1 + (l : ℝ)))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    have hpow : ContinuousAt (fun v : ℝ ↦ ((1 + v : ℝ) : ℂ) ^ w) u :=
      ContinuousAt.comp (g := fun z : ℂ ↦ z ^ w)
        (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 (by linarith)))
        ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).continuousAt)
    have hcoeff : ContinuousOn (fun v : ℝ ↦
        (lam ^ (1 + (l : ℝ)) / Real.Gamma (1 + (l : ℝ)) * v ^ ((1 + (l : ℝ)) - 1) *
          Real.exp (-(lam * v)))) (Ioi 0) :=
      (continuousOn_const.mul (continuousOn_id.rpow_const
        fun _ (hv : _ ∈ Ioi (0 : ℝ)) ↦ Or.inl hv.ne')).mul (by fun_prop)
    exact ((hcoeff u hu).smul hpow.continuousWithinAt)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), add_sub_cancel_left, Real.rpow_natCast]
    exact le_of_eq (by ring)

private lemma integrable_and_integral_harqProductGain_cpow {K : ℕ} {Ω : Fin K → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (l : Fin K → ℕ) (w : ℂ) :
    Integrable (fun r : Fin K → ℝ ↦ (harqProductGain r : ℂ) ^ w) (harqGammaProdMeasure Ω l) ∧
      ∫ r : Fin K → ℝ, (harqProductGain r : ℂ) ^ w ∂(harqGammaProdMeasure Ω l) =
        ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (-w) *
          Complex.genIncompleteGamma (1 + w) (Ω k)⁻¹ (1 + (l k : ℂ)) := by
  have _ (k : Fin K) : IsProbabilityMeasure (gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (inv_pos.mpr (hΩ k))
  have hpi := integrable_and_integral_pi_prod
    (fun k : Fin K ↦ gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹)
    (fun (_ : Fin K) (u : ℝ) ↦ ((1 + u : ℝ) : ℂ) ^ w)
    (fun k ↦ integrable_one_add_cpow_gammaMeasure (inv_pos.mpr (hΩ k)) (l k) w)
  have hae : (fun r : Fin K → ℝ ↦ (harqProductGain r : ℂ) ^ w) =ᵐ[harqGammaProdMeasure Ω l]
      fun r ↦ ∏ k : Fin K, ((1 + r k : ℝ) : ℂ) ^ w := by
    filter_upwards [ae_pos_harqGammaProdMeasure Ω l] with r hr
    rw [harqProductGain_def, prod_ofReal_cpow_of_pos Finset.univ (fun k _ ↦ by linarith [hr k])]
  rw [harqGammaProdMeasure_def] at hae ⊢
  refine ⟨hpi.1.congr hae.symm, (integral_congr_ae hae).trans (hpi.2.trans ?_)⟩
  exact Finset.prod_congr rfl fun k _ ↦ by
    simpa only [Complex.ofReal_inv, neg_neg, sub_neg_eq_add] using
      integral_one_add_cpow_neg_gammaMeasure (inv_pos.mpr (hΩ k)) (l k) (-w)

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf0 j (Finset.mem_insert_of_mem hj))
      ((hf0 i (Finset.mem_insert_self i s)).trans (hfg i (Finset.mem_insert_self i s)))

private lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u : ℝ ↦ ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    rw [show (fun u : ℝ ↦ ∏ j ∈ insert i s, f j u) = fun u ↦ f i u * ∏ j ∈ s, f j u from
      funext fun u ↦ Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma prod_norm_le_of_one_decay {K : ℕ} (k₀ : Fin K) (f : Fin K → ℝ → ℂ)
    (C : Fin K → ℝ) (hC0 : ∀ k, 0 ≤ C k) (hbd : ∀ k t, ‖f k t‖ ≤ C k)
    (hdec : ∀ t, ‖f k₀ t‖ ≤ C k₀ / Real.sqrt (1 + t ^ 2)) (t : ℝ) :
    ‖∏ k : Fin K, f k t‖ ≤ (C k₀ * ∏ k ∈ Finset.univ.erase k₀, C k) / Real.sqrt (1 + t ^ 2) := by
  rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖f k t‖) (Finset.mem_univ k₀)]
  exact (mul_le_mul (hdec t) (finset_prod_le_prod_of_nonneg (Finset.univ.erase k₀)
    (fun k ↦ ‖f k t‖) C (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hbd k t))
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (div_nonneg (hC0 k₀) (Real.sqrt_nonneg _))).trans_eq (by ring)

private lemma prod_norm_le_of_two_decay {K : ℕ} {k₀ k₁ : Fin K} (hne : k₀ ≠ k₁)
    (f : Fin K → ℝ → ℂ) (C : Fin K → ℝ) (hC0 : ∀ k, 0 ≤ C k) (hbd : ∀ k t, ‖f k t‖ ≤ C k)
    (hd0 : ∀ t, ‖f k₀ t‖ ≤ C k₀ / Real.sqrt (1 + t ^ 2))
    (hd1 : ∀ t, ‖f k₁ t‖ ≤ C k₁ / Real.sqrt (1 + t ^ 2)) (t : ℝ) :
    ‖∏ k : Fin K, f k t‖ ≤
      (C k₀ * C k₁ * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, C k) * (1 + t ^ 2)⁻¹ := by
  rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖f k t‖) (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase (Finset.univ.erase k₀) (fun k ↦ ‖f k t‖)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩)]
  have hle := mul_le_mul (hd0 t) (mul_le_mul (hd1 t)
    (finset_prod_le_prod_of_nonneg ((Finset.univ.erase k₀).erase k₁) (fun k ↦ ‖f k t‖) C
      (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hbd k t))
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (div_nonneg (hC0 k₁) (Real.sqrt_nonneg _)))
    (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    (div_nonneg (hC0 k₀) (Real.sqrt_nonneg _))
  refine hle.trans_eq ?_
  have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  calc (C k₀ / Real.sqrt (1 + t ^ 2)) *
        ((C k₁ / Real.sqrt (1 + t ^ 2)) * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, C k)
      = (C k₀ * C k₁ * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, C k) /
          (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by ring
    _ = (C k₀ * C k₁ * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, C k) * (1 + t ^ 2)⁻¹ := by
        rw [hsq, div_eq_mul_inv]

/-- Eq. (17): Generalized Fox's `H` representation of the shifted-Gamma product CDF `F_{A_l}(x)`
for `1 ≤ K`, `∀ k, 0 < Ω k`, `0 < x`, and `0 < c`. -/
theorem harqShiftedGammaProdCDF_eq_generalizedFoxHY {K : ℕ} (hK : 1 ≤ K) {Ω : Fin K → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (l : Fin K → ℕ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    (harqShiftedGammaProdCDF Ω l x : ℂ) =
      Complex.generalizedFoxHY 1 K
        (Fin.snoc (fun k ↦ ((0 : ℂ), (1 : ℝ), (Ω k)⁻¹, (1 + (l k : ℕ) : ℂ)))
          ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
        c (((∏ k : Fin K, Ω k) / x : ℝ) : ℂ) := by
  let ν := harqGammaProdMeasure Ω l
  have : IsProbabilityMeasure ν := isProbabilityMeasure_harqGammaProdMeasure hΩ l
  have hno : NullSingletonClass ((harqGammaProdMeasure Ω l).map harqProductGain) := by
    rw [harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l]; infer_instance
  have hcdf_lt : ∀ y : ℝ, harqShiftedGammaProdCDF Ω l y = ν.real {r | harqProductGain r < y} := by
    intro y; rw [harqShiftedGammaProdCDF_def]
    change (harqGammaProdMeasure Ω l).real (harqProductGain ⁻¹' Iic y) =
      (harqGammaProdMeasure Ω l).real (harqProductGain ⁻¹' Iio y)
    rw [← map_measureReal_apply measurable_harqProductGain measurableSet_Iic,
      ← map_measureReal_apply measurable_harqProductGain measurableSet_Iio,
      measureReal_def, measureReal_def, ← Iio_union_right,
      measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton y),
      measure_singleton y, add_zero]
  let g : ℝ → ℂ := fun y ↦ if 0 < y then (harqShiftedGammaProdCDF Ω l y⁻¹ : ℂ) else 0
  have hae_pos : ∀ᵐ r ∂ν, ∀ k : Fin K, 0 < r k := ae_pos_harqGammaProdMeasure Ω l
  have hae_G_ge : ∀ᵐ r ∂ν, 1 ≤ harqProductGain r := ae_one_le_harqProductGain Ω l
  have hg_zero : ∀ {y : ℝ}, 1 ≤ y → g y = 0 := by
    intro y hy; have hy0 : 0 < y := zero_lt_one.trans_le hy
    have hnull : ν {r | harqProductGain r < y⁻¹} = 0 :=
      measure_mono_null (fun r (hr : harqProductGain r < y⁻¹) ↦ not_le.mpr
        (hr.trans_le ((one_div y ▸ div_le_iff₀ hy0).mpr (by simpa using hy)))) (ae_iff.1 hae_G_ge)
    simp only [g, ite_eq_left hy0, hcdf_lt, measureReal_def, hnull, ENNReal.toReal_zero,
      Complex.ofReal_zero]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    (ContinuousOn.congr (f := fun y : ℝ ↦ (harqShiftedGammaProdCDF Ω l y⁻¹ : ℂ))
      ((Complex.continuous_ofReal.comp
        (continuous_harqShiftedGammaProdCDF hK hΩ l)).continuousOn.comp
        (continuousOn_inv₀.mono fun _ (hy : _ ∈ Ioi (0 : ℝ)) ↦ hy.ne') fun _ _ ↦ mem_univ _)
      fun y (hy : 0 < y) ↦ by simp [g, hy]).aestronglyMeasurable measurableSet_Ioi
  have hconv : MellinConvergent g c := by
    rw [MellinConvergent, mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hg_meas]
    have hIoc : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1) * ‖g y‖) (Ioc 0 1) := by
      have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (c - 1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < c - 1)).1
      refine hrpow.mono' ((hrpow.aestronglyMeasurable.norm.mul
        (hg_meas.mono_set Ioc_subset_Ioi_self).norm).congr (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          rw [Pi.mul_apply, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)])) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _), norm_norm]
      refine mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) ?_
      simp only [g, ite_eq_left hy.1, Complex.norm_real,
        Real.norm_of_nonneg (harqShiftedGammaProdCDF_nonneg Ω l _)]
      exact harqShiftedGammaProdCDF_le_one hΩ l _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc.union ((integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun
      (fun y hy ↦ by rw [hg_zero (mem_Ioi.mp hy).le, norm_zero, mul_zero]) measurableSet_Ioi)
  have hmellin : ∀ t : ℝ, mellin g (c + t * Complex.I) =
      (∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (c + t * Complex.I) *
        Complex.genIncompleteGamma (1 - (c + t * Complex.I)) (Ω k)⁻¹ (1 + (l k : ℂ))) /
        (c + t * Complex.I) := by
    intro t; set s : ℂ := c + t * Complex.I
    have hs_re : s.re = c := by simp [s]
    have hs0 : s ≠ 0 := re_add_mul_I_ne_zero hc.ne' t
    let F : ℝ × (Fin K → ℝ) → ℂ := fun p ↦
      (p.1 : ℂ) ^ (s - 1) * (if harqProductGain p.2 < p.1⁻¹ then (1 : ℂ) else 0)
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
      have hmeas : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
          Complex.exp ((s - 1) * (Real.log p.1 : ℂ)) *
            (if harqProductGain p.2 < p.1⁻¹ then (1 : ℂ) else 0)) := by
        refine (Complex.measurable_exp.comp (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (Real.measurable_log.comp measurable_fst)))).mul ?_
        exact Measurable.ite
          (measurableSet_lt (measurable_harqProductGain.comp measurable_snd)
            (measurable_inv.comp measurable_fst))
          measurable_const measurable_const
      refine hmeas.aestronglyMeasurable.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
        with p (hp : 0 < p.1)
      dsimp [F]; rw [ofReal_cpow_of_pos hp]
    have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
      let b : ℝ → ℝ := fun y ↦ if y ≤ 1 then y ^ (c - 1) else 0
      have hb_int : Integrable b (volume.restrict (Ioi (0 : ℝ))) := by
        change IntegrableOn b (Ioi 0); rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
        exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < c -
          1)).1.congr_fun (fun y hy ↦ by simp [b, hy.2]) measurableSet_Ioc).union
          ((integrableOn_zero (μ := volume) (s := Ioi (1 : ℝ))).congr_fun
            (fun y hy ↦ by simp [b, not_le.mpr (mem_Ioi.mp hy)]) measurableSet_Ioi)
      refine (Integrable.mul_prod hb_int (integrable_const (1 : ℝ))).mono' hF_meas ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
        Measure.quasiMeasurePreserving_snd.ae hae_G_ge] with p hy hP1
      rw [mul_one]; dsimp [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.one_re, hs_re]
      split_ifs with hlt
      · simp [b, (one_lt_inv_iff₀.mp (lt_of_le_of_lt hP1 hlt)).2.le]
      · simp only [norm_zero, mul_zero, b]; split_ifs
        · exact Real.rpow_nonneg hy.le _
        · exact le_rfl
    have h_order1 : mellin g s = ∫ y in Ioi (0 : ℝ), ∫ r : Fin K → ℝ, F (y, r) ∂ν := by
      rw [mellin]; refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      dsimp [F]; rw [integral_const_mul]; simp only [g, ite_eq_left hy, hcdf_lt]
      have hrew : (∫ r : Fin K → ℝ, (if harqProductGain r < y⁻¹ then (1 : ℂ) else 0) ∂ν) =
          ((∫ r : Fin K → ℝ, {r | harqProductGain r < y⁻¹}.indicator (1 : (Fin K → ℝ) → ℝ) r ∂ν :
            ℝ) : ℂ) := by
        rw [show (fun r : Fin K → ℝ ↦ if harqProductGain r < y⁻¹ then (1 : ℂ) else 0) = fun r ↦
            (({r | harqProductGain r < y⁻¹}.indicator (1 : (Fin K → ℝ) → ℝ) r : ℝ) : ℂ) from
          funext fun r ↦ by by_cases hr : harqProductGain r < y⁻¹ <;> simp [hr]]
        exact _root_.integral_ofReal
      rw [hrew,
        integral_indicator_one (measurableSet_lt measurable_harqProductGain measurable_const)]
    have h_order2 : (∫ r : Fin K → ℝ, (∫ y in Ioi (0 : ℝ), F (y, r)) ∂ν) =
        (∫ r : Fin K → ℝ, (harqProductGain r : ℂ) ^ (-s) ∂ν) / s := by
      rw [← integral_div]; refine integral_congr_ae ?_
      filter_upwards [hae_pos] with r hr
      have hPr : 0 < harqProductGain r := harqProductGain_pos fun k ↦ (hr k).le
      have h_eq_ind : ∫ y in Ioi (0 : ℝ), F (y, r) =
          ∫ y in Ioc (0 : ℝ) (harqProductGain r)⁻¹, (y : ℂ) ^ (s - 1) := by
        have h_ioo : ∫ y in Ioi (0 : ℝ), F (y, r) = ∫ y in Ioi (0 : ℝ),
            (Ioo (0 : ℝ) (harqProductGain r)⁻¹).indicator (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) y := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
          dsimp [F]
          have hlt_iff : harqProductGain r < y⁻¹ ↔ y < (harqProductGain r)⁻¹ := by
            rw [← one_div, lt_div_iff₀ hy, mul_comm, ← lt_div_iff₀ hPr, one_div]
          by_cases hlt : y < (harqProductGain r)⁻¹
          · rw [ite_eq_left (hlt_iff.mpr hlt), indicator_of_mem (mem_Ioo.mpr ⟨hy, hlt⟩), mul_one]
          · rw [ite_eq_right (mt hlt_iff.mp hlt),
              indicator_of_notMem (fun (h : y ∈ Ioo (0 : ℝ) (harqProductGain r)⁻¹) ↦ hlt h.2),
              mul_zero]
        rw [h_ioo, setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right Ioo_subset_Ioi_self]
        exact setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [h_eq_ind, ← intervalIntegral.integral_of_le (inv_pos.mpr hPr).le,
        integral_cpow (Or.inl (by rw [Complex.sub_re, Complex.one_re, hs_re]; linarith)),
        sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hs0, sub_zero,
        inv_ofReal_cpow_of_pos hPr s]
    rw [h_order1, integral_integral_swap hF_int, h_order2,
      (integrable_and_integral_harqProductGain_cpow hΩ l (-s)).2]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [neg_neg, show 1 + (-s) = 1 - s by ring]
  have hcont : ContinuousAt g x⁻¹ := by
    have hy0 : 0 < x⁻¹ := inv_pos.mpr hx
    exact ((Complex.continuous_ofReal.continuousAt.comp
      ((continuous_harqShiftedGammaProdCDF hK hΩ l).continuousAt.comp
        (continuousAt_inv₀ hy0.ne')))).congr (by
      filter_upwards [Ioi_mem_nhds hy0] with y (hy : 0 < y); simp [g, hy])
  have hvert : Complex.VerticalIntegrable (mellin g) c := by
    let ffac : Fin K → ℝ → ℂ := fun k t ↦ (Ω k : ℂ)⁻¹ ^ (c + t * Complex.I) *
      Complex.genIncompleteGamma (1 - (c + t * Complex.I)) (Ω k)⁻¹ (1 + (l k : ℂ))
    have hfun : (fun t : ℝ ↦ mellin g (c + t * Complex.I)) =
        fun t ↦ (∏ k : Fin K, ffac k t) / (c + t * Complex.I) := funext hmellin
    rw [Complex.VerticalIntegrable, hfun]
    have hC : ∀ k : Fin K, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ t : ℝ,
        ‖Complex.genIncompleteGamma (1 - (c + t * Complex.I)) (Ω k)⁻¹ (1 + (l k : ℂ))‖ ≤
          Ck / Real.sqrt (1 + t ^ 2) := fun k ↦ by
      obtain ⟨Ck, hCk0, hCk⟩ :=
        norm_genIncompleteGamma_vertical_le_inv_sqrt (1 - c) (inv_pos.mpr (hΩ k)) (l k)
      exact ⟨Ck, hCk0, fun t ↦ by
        rw [show 1 - ((c : ℂ) + t * Complex.I) = ((1 - c : ℝ) : ℂ) + (-t : ℝ) * Complex.I by
          push_cast; ring]
        simpa using hCk (-t)⟩
    choose Ck hCk0 hCk_le using hC
    let D : Fin K → ℝ := fun k ↦ (Ω k)⁻¹ ^ c * Ck k
    have hD0 : ∀ k, 0 ≤ D k := fun k ↦ mul_nonneg (Real.rpow_nonneg (inv_pos.mpr (hΩ k)).le _)
      (hCk0 k)
    have hdec : ∀ k t, ‖ffac k t‖ ≤ D k / Real.sqrt (1 + t ^ 2) := fun k t ↦ by
      dsimp [ffac, D]
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr (hΩ k)),
        show ((c : ℂ) + t * Complex.I).re = c by simp, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hCk_le k t) (Real.rpow_nonneg (inv_pos.mpr (hΩ k)).le _)
    let k₀ : Fin K := ⟨0, hK⟩
    let B : ℝ := max (1 / c) 1 * Real.sqrt 2 * (D k₀ * ∏ k ∈ Finset.univ.erase k₀, D k)
    refine (integrable_inv_one_add_sq.const_mul B).mono' ?_ ?_
    · have hfactor : ∀ k : Fin K, Continuous (ffac k) := fun k ↦ by
        have hcp : Continuous (fun u : ℝ ↦ (Ω k : ℂ)⁻¹ ^ (c + u * Complex.I)) := by
          simp_rw [← Complex.ofReal_inv, ofReal_cpow_of_pos (inv_pos.mpr (hΩ k))]; fun_prop
        have huig : Continuous (fun u : ℝ ↦
            Complex.genIncompleteGamma (1 - (c + u * Complex.I)) (Ω k)⁻¹ (1 + (l k : ℂ))) := by
          simp_rw [show ∀ u : ℝ, 1 - ((c : ℂ) + u * Complex.I) =
            ((1 - c : ℝ) : ℂ) + (-u : ℝ) * Complex.I from fun u ↦ by push_cast; ring]
          exact (continuous_genIncompleteGamma_vertical (1 - c) (inv_pos.mpr (hΩ k)) (l k)).comp
            continuous_neg
        exact hcp.mul huig
      exact ((continuous_finset_prod' Finset.univ ffac fun k _ ↦ hfactor k).div (by fun_prop)
        (re_add_mul_I_ne_zero hc.ne')).aestronglyMeasurable
    · refine Eventually.of_forall fun t ↦ ?_
      rw [norm_div, div_eq_inv_mul]
      refine (mul_le_mul (norm_add_mul_I_inv_le hc t) (prod_norm_le_of_one_decay k₀ ffac D hD0
        (fun k t ↦ (hdec k t).trans (div_le_self (hD0 k) (Real.one_le_sqrt.mpr
          (by linarith [sq_nonneg t])))) (hdec k₀) t) (norm_nonneg _) (by positivity)).trans_eq ?_
      have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      calc (max (1 / c) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) *
            ((D k₀ * ∏ k ∈ Finset.univ.erase k₀, D k) / Real.sqrt (1 + t ^ 2))
          = B / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by dsimp [B]; ring
        _ = B * (1 + t ^ 2)⁻¹ := by rw [hsq, div_eq_mul_inv]
  have hy0 : 0 < x⁻¹ := inv_pos.mpr hx
  have hg_at : g x⁻¹ = (harqShiftedGammaProdCDF Ω l x : ℂ) := by
    simp only [g, ite_eq_left hy0, inv_inv]
  rw [← hg_at, ← mellinInv_mellin_eq c g hy0 hconv hvert hcont, mellinInv,
    Complex.generalizedFoxHY_def]
  simp only [Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; set s : ℂ := c + t * Complex.I; rw [smul_eq_mul, hmellin t]
  have hq_lt : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 1) = {0} := by decide
  have hq_ge : Finset.univ.filter (fun j : Fin 1 ↦ 1 ≤ (j : ℕ)) = ∅ := by decide
  have hp_lt : Finset.univ.filter (fun j : Fin (K + 1) ↦ (j : ℕ) < K) =
      Finset.univ.image Fin.castSucc := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩
  have hp_ge : Finset.univ.filter (fun j : Fin (K + 1) ↦ K ≤ (j : ℕ)) = {Fin.last K} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) hj),
      by rintro rfl; simp⟩
  rw [Complex.generalizedFoxHYKernel_def, hq_lt, hq_ge, hp_lt, hp_ge, Finset.prod_singleton,
    Finset.prod_empty, Finset.prod_singleton, one_mul,
    Finset.prod_image (fun i _ j _ h ↦ Fin.castSucc_injective K h)]
  simp only [zero_add, Complex.ofReal_one, one_mul, Fin.snoc_castSucc, Fin.snoc_last, sub_zero,
    Complex.genIncompleteGamma_zero_one]
  have hs0 : s ≠ 0 := re_add_mul_I_ne_zero hc.ne' t
  have hΓ_ratio : Complex.Gamma s / Complex.Gamma (1 + s) = 1 / s := by
    have hΓs0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa [s] using hc)
    rw [add_comm 1 s, Complex.Gamma_add_one s hs0]; field_simp [hΓs0, hs0]
  have h_arg : ((((∏ k : Fin K, Ω k) / x : ℝ) : ℂ) ^ (-s)) =
      (x : ℂ)⁻¹ ^ (-s) * ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ s := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Finset.prod_pos fun k _ ↦ hΩ k).le (inv_pos.mpr hx).le, Complex.ofReal_inv,
      prod_ofReal_cpow_of_pos Finset.univ (fun k _ ↦ hΩ k) (-s), mul_comm]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [ofReal_inv_cpow_of_pos (hΩ k)]
  have hkern : (Complex.Gamma s * ∏ k : Fin K,
        Complex.genIncompleteGamma (1 - s) (Ω k)⁻¹ (1 + (l k : ℂ))) / Complex.Gamma (1 + s) =
      (∏ k : Fin K, Complex.genIncompleteGamma (1 - s) (Ω k)⁻¹ (1 + (l k : ℂ))) / s := by
    rw [mul_div_right_comm, hΓ_ratio, one_div, inv_mul_eq_div]
  rw [h_arg, hkern, Finset.prod_mul_distrib]
  change (x : ℂ)⁻¹ ^ (-s) * (((∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ s) *
      ∏ k : Fin K, Complex.genIncompleteGamma (1 - s) (Ω k)⁻¹ (1 + (l k : ℂ))) / s) =
    ((∏ k : Fin K, Complex.genIncompleteGamma (1 - s) (Ω k)⁻¹ (1 + (l k : ℂ))) / s) *
      ((x : ℂ)⁻¹ ^ (-s) * ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ s)
  ring

/-! ### Eq. (11): Generalized Fox's `H` Representation of `f_{A_l}(x)` -/

private lemma continuous_gammaPDFReal_succ {n : ℕ} (hn : 1 ≤ n) {r : ℝ} :
    Continuous (fun z : ℝ ↦ gammaPDFReal (1 + (n : ℝ)) r z) := by
  rw [show (fun z : ℝ ↦ gammaPDFReal (1 + (n : ℝ)) r z) = fun z : ℝ ↦
      if 0 ≤ z then r ^ (n + 1) / (n.factorial : ℝ) * z ^ n * Real.exp (-(r * z)) else 0 from by
    ext z; rcases le_or_gt 0 z with hz | hz
    · rw [ite_eq_left hz, show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        TauCeti.Probability.gammaPDFReal_nat_eq (k := n + 1) (by omega) hz, Nat.add_sub_cancel]
    · rw [ite_eq_right (not_le.mpr hz), gammaPDFReal, ite_eq_right (not_le.mpr hz)]]
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
  intro z hz; rw [← hz, zero_pow (by omega), mul_zero, zero_mul]

private lemma gammaPDFReal_le_rate {n : ℕ} {r : ℝ} (hr : 0 < r) (y : ℝ) :
    gammaPDFReal (1 + (n : ℝ)) r y ≤ r := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr hy)]; exact hr.le
  · rw [show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      TauCeti.Probability.gammaPDFReal_nat_eq (k := n + 1) (by omega) hy, Nat.add_sub_cancel,
      show r ^ (n + 1) / (n.factorial : ℝ) * y ^ n * Real.exp (-(r * y)) =
        r * ((r * y) ^ n / (n.factorial : ℝ) * Real.exp (-(r * y))) by
        rw [pow_succ, mul_pow]; ring]
    refine mul_le_of_le_one_right hr.le ?_
    calc (r * y) ^ n / (n.factorial : ℝ) * Real.exp (-(r * y))
        ≤ Real.exp (r * y) * Real.exp (-(r * y)) := mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp (x := r * y) (mul_nonneg hr.le hy) n) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma harqShiftedPDFKernel_spec {m : ℕ} {Ω : Fin (m + 1) → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin (m + 1) → ℕ) (x : ℝ) :
    let μ' := harqGammaProdMeasure (fun j : Fin m ↦ Ω j.succ) (fun j ↦ l j.succ)
    let f : (Fin m → ℝ) → ℝ := fun r' ↦
      (harqProductGain r')⁻¹ * gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1)
    Measurable f ∧ ∀ᵐ r' ∂μ', 0 ≤ f r' ∧ ‖f r'‖ ≤ (Ω 0)⁻¹ := by
  refine ⟨(measurable_inv.comp measurable_harqProductGain).mul ((measurable_gammaPDFReal _ _).comp
    ((measurable_const.div measurable_harqProductGain).sub_const 1)), ?_⟩
  filter_upwards [ae_one_le_harqProductGain _ _] with r' hG
  have hnn : 0 ≤ (harqProductGain r')⁻¹ *
      gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1) :=
    mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans_le hG).le)
      (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ 0)) _)
  refine ⟨hnn, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (mul_le_mul (inv_le_one_of_one_le₀ hG) (gammaPDFReal_le_rate (inv_pos.mpr (hΩ 0)) _)
    (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ 0)) _) zero_le_one).trans_eq (one_mul _)

private lemma continuousAt_harqShiftedGammaProdPDF {K : ℕ} {Ω : Fin K → ℝ} {l : Fin K → ℕ}
    (hl : 2 ≤ K + ∑ k : Fin K, l k) (hΩ : ∀ k, 0 < Ω k) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (harqShiftedGammaProdPDF Ω l) x := by
  have hK : 1 ≤ K := by
    by_contra h; obtain rfl : K = 0 := by omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hl; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rcases eq_or_ne m 0 with rfl | hm
  · have hl0 : 1 ≤ l 0 := by rw [Fin.sum_univ_one] at hl; omega
    exact ((continuous_gammaPDFReal_succ hl0).continuousAt.comp
      (continuousAt_id.sub continuousAt_const)).congr (by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      exact (harqShiftedGammaProdPDF_fin_one Ω l hy.le).symm)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    let Ω' : Fin m → ℝ := fun j ↦ Ω j.succ
    let l' : Fin m → ℕ := fun j ↦ l j.succ
    let μ' := harqGammaProdMeasure Ω' l'
    have hΩ' : ∀ j, 0 < Ω' j := fun j ↦ hΩ j.succ
    have : IsProbabilityMeasure μ' := isProbabilityMeasure_harqGammaProdMeasure hΩ' l'
    have hno' : NullSingletonClass (μ'.map harqProductGain) := by
      rw [harqGammaProdMeasure_map_productGain_eq_withDensity hm1 hΩ' l']; infer_instance
    have hcont_int : ContinuousAt (fun y : ℝ ↦ ∫ r' : Fin m → ℝ, (harqProductGain r')⁻¹ *
        gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (y / harqProductGain r' - 1) ∂μ') x := by
      refine continuousAt_of_dominated (bound := fun _ ↦ (Ω 0)⁻¹)
        (Eventually.of_forall fun y ↦ (harqShiftedPDFKernel_spec hΩ l y).1.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ (harqShiftedPDFKernel_spec hΩ l y).2.mono fun _ h ↦ h.2)
        (integrable_const _) ?_
      have hne : ∀ᵐ r' ∂μ', harqProductGain r' ≠ x := by
        rw [ae_iff, show {r' : Fin m → ℝ | ¬harqProductGain r' ≠ x} =
            harqProductGain ⁻¹' ({x} : Set ℝ) from by ext r'; simp,
          ← Measure.map_apply measurable_harqProductGain (measurableSet_singleton x)]
        exact measure_singleton x
      filter_upwards [ae_pos_harqGammaProdMeasure _ _, hne] with r' hr' hneq
      have hGpos : 0 < harqProductGain r' := harqProductGain_pos fun j ↦ (hr' j).le
      have hdiff0 : x / harqProductGain r' - 1 ≠ 0 := fun h ↦
        hneq ((div_eq_one_iff_eq hGpos.ne').mp (sub_eq_zero.mp h)).symm
      refine ContinuousAt.mul continuousAt_const ?_
      have harg_cont : ContinuousAt (fun y : ℝ ↦ y / harqProductGain r' - 1) x :=
        (continuousAt_id.div_const _).sub continuousAt_const
      rcases lt_or_gt_of_ne hdiff0 with hlt | hgt
      · exact ContinuousAt.comp (g := fun z ↦ gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ z)
          (continuousAt_const.congr (by
            filter_upwards [Iio_mem_nhds hlt] with z (hz : z < 0)
            rw [gammaPDFReal, ite_eq_right (not_le.mpr hz)])) harg_cont
      · exact ContinuousAt.comp (g := fun z ↦ gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ z)
          ((TauCeti.Probability.continuousOn_gammaPDFReal _ _).continuousAt
            (Ioi_mem_nhds hgt)) harg_cont
    exact hcont_int.congr (Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦
      (harqShiftedGammaProdPDF_def Ω l hy.le).symm)

/-- Eq. (11): Generalized Fox's `H` representation (`Y_{0, K}^{K, 0}`) of the shifted-Gamma product
PDF `f_{A_l}(x)` for `2 ≤ K + ∑ k, l k`, `∀ k, 0 < Ω k`, `0 < x`, and any `c : ℝ`. -/
theorem harqShiftedGammaProdPDF_eq_generalizedFoxHY {K : ℕ} {Ω : Fin K → ℝ} {l : Fin K → ℕ}
    (hl : 2 ≤ K + ∑ k : Fin K, l k) (hΩ : ∀ k, 0 < Ω k) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (harqShiftedGammaProdPDF Ω l x : ℂ) =
      ((∏ k : Fin K, Ω k : ℝ) : ℂ)⁻¹ *
        Complex.generalizedFoxHY K 0 ![]
          (fun k ↦ ((0 : ℂ), (1 : ℝ), (Ω k)⁻¹, (1 + (l k : ℕ) : ℂ)))
          c ((x / ∏ k : Fin K, Ω k : ℝ) : ℂ) := by
  have hK : 1 ≤ K := by
    by_contra h; obtain rfl : K = 0 := by omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hl; omega
  let ν := harqGammaProdMeasure Ω l
  have : IsProbabilityMeasure ν := isProbabilityMeasure_harqGammaProdMeasure hΩ l
  let f : ℝ → ℂ := fun y ↦ (harqShiftedGammaProdPDF Ω l y : ℂ)
  let g_ind : ℂ → ℝ → ℂ := fun w ↦
    (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ Complex.exp (w * Real.log y))
  have hg_ind_meas : ∀ w : ℂ, Measurable (g_ind w) := fun w ↦
    (Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp Real.measurable_log))).indicator measurableSet_Ioi
  have h_map_int : ∀ w : ℂ, Integrable (g_ind w) (ν.map harqProductGain) ∧
      ∫ y, g_ind w y ∂(ν.map harqProductGain) =
        ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (-w) *
          Complex.genIncompleteGamma (1 + w) (Ω k)⁻¹ (1 + (l k : ℂ)) := by
    intro w
    have hprod := integrable_and_integral_harqProductGain_cpow hΩ l w
    have hae_comp : (fun r ↦ g_ind w (harqProductGain r)) =ᵐ[ν]
        fun r ↦ (harqProductGain r : ℂ) ^ w := by
      filter_upwards [ae_pos_harqGammaProdMeasure Ω l] with r hr
      have hPr : 0 < harqProductGain r := harqProductGain_pos fun k ↦ (hr k).le
      dsimp [g_ind]; rw [indicator_of_mem hPr, ← ofReal_cpow_of_pos hPr]
    refine ⟨(integrable_map_measure (hg_ind_meas w).aestronglyMeasurable
      measurable_harqProductGain.aemeasurable).mpr (hprod.1.congr hae_comp.symm), ?_⟩
    rw [integral_map measurable_harqProductGain.aemeasurable
      (hg_ind_meas w).aestronglyMeasurable, integral_congr_ae hae_comp, hprod.2]
  have hconv : MellinConvergent f c := by
    rw [MellinConvergent]
    have hint_dens : Integrable (fun y : ℝ ↦ harqShiftedGammaProdPDF Ω l y • g_ind ((c : ℂ) - 1) y)
        volume := by
      rw [← TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_harqShiftedGammaProdPDF Ω l).aemeasurable
        (ae_of_all _ (harqShiftedGammaProdPDF_nonneg hΩ l)),
        ← harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l]
      exact (h_map_int ((c : ℂ) - 1)).1
    refine hint_dens.integrableOn (s := Ioi 0) |>.congr_fun (fun (y : ℝ) (hy : 0 < y) ↦ ?_)
      measurableSet_Ioi
    dsimp [g_ind, f]; rw [indicator_of_mem hy, ← ofReal_cpow_of_pos hy]; ring
  have hmellin : ∀ t : ℝ, mellin f (c + t * Complex.I) =
      ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (1 - (c + t * Complex.I)) *
        Complex.genIncompleteGamma (c + t * Complex.I) (Ω k)⁻¹ (1 + (l k : ℂ)) := by
    intro t; set s : ℂ := c + t * Complex.I; rw [mellin]
    have hR : (∫ y : ℝ, harqShiftedGammaProdPDF Ω l y • g_ind (s - 1) y) =
        ∫ y in Ioi (0 : ℝ), harqShiftedGammaProdPDF Ω l y • g_ind (s - 1) y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ by dsimp [g_ind]; rw [indicator_of_notMem hy, mul_zero])).symm
    have hcongr : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) • f y =
        ∫ y : ℝ, harqShiftedGammaProdPDF Ω l y • g_ind (s - 1) y := by
      rw [hR]; refine setIntegral_congr_fun measurableSet_Ioi fun (y : ℝ) (hy : 0 < y) ↦ ?_
      dsimp [g_ind, f]; rw [indicator_of_mem hy, ← ofReal_cpow_of_pos hy]; ring
    rw [hcongr, ← TauCeti.Probability.integral_withDensity_ofReal
      (measurable_harqShiftedGammaProdPDF Ω l).aemeasurable
      (ae_of_all _ (harqShiftedGammaProdPDF_nonneg hΩ l)),
      ← harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l, (h_map_int (s - 1)).2]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [show -(s - 1) = 1 - s by ring, show 1 + (s - 1) = s by ring]
  have hcont : ContinuousAt f x :=
    Complex.continuous_ofReal.continuousAt.comp (continuousAt_harqShiftedGammaProdPDF hl hΩ hx)
  have hvert : Complex.VerticalIntegrable (mellin f) c := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hK; subst hm
    let ffac : Fin (m + 1) → ℝ → ℂ := fun k t ↦ (Ω k : ℂ)⁻¹ ^ (1 - (c + t * Complex.I)) *
      Complex.genIncompleteGamma (c + t * Complex.I) (Ω k)⁻¹ (1 + (l k : ℂ))
    have hfun : (fun t : ℝ ↦ mellin f (c + t * Complex.I)) = fun t ↦ ∏ k : Fin (m + 1), ffac k t :=
      funext hmellin
    rw [Complex.VerticalIntegrable, hfun]
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ∏ k : Fin (m + 1), ffac k t) volume := by
      refine (continuous_finset_prod' Finset.univ ffac fun k _ ↦ ?_).aestronglyMeasurable
      have hcp : Continuous (fun u : ℝ ↦ (Ω k : ℂ)⁻¹ ^ (1 - (c + u * Complex.I))) := by
        simp_rw [← Complex.ofReal_inv, ofReal_cpow_of_pos (inv_pos.mpr (hΩ k))]; fun_prop
      exact hcp.mul (continuous_genIncompleteGamma_vertical c (inv_pos.mpr (hΩ k)) (l k))
    rcases eq_or_ne m 0 with rfl | hm
    · have hl0 : 1 ≤ l 0 := by rw [Fin.sum_univ_one] at hl; omega
      obtain ⟨C₀, _, hC₀⟩ :=
        norm_genIncompleteGamma_vertical_le_inv_one_add_sq c (inv_pos.mpr (hΩ 0)) hl0
      refine (integrable_inv_one_add_sq.const_mul ((Ω 0)⁻¹ ^ (1 - c) * C₀)).mono' hmeas
        (Eventually.of_forall fun t ↦ ?_)
      rw [Fin.prod_univ_one]; dsimp [ffac]
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr (hΩ 0)),
        show (1 - ((c : ℂ) + t * Complex.I)).re = 1 - c by simp]
      exact (mul_le_mul_of_nonneg_left (hC₀ t)
        (Real.rpow_nonneg (inv_pos.mpr (hΩ 0)).le _)).trans_eq (by ring)
    · have hC : ∀ k : Fin (m + 1), ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ t : ℝ,
          ‖Complex.genIncompleteGamma (c + t * Complex.I) (Ω k)⁻¹ (1 + (l k : ℂ))‖ ≤
            Ck / Real.sqrt (1 + t ^ 2) :=
        fun k ↦ norm_genIncompleteGamma_vertical_le_inv_sqrt c (inv_pos.mpr (hΩ k)) (l k)
      choose Ck hCk0 hCk_le using hC
      let D : Fin (m + 1) → ℝ := fun k ↦ (Ω k)⁻¹ ^ (1 - c) * Ck k
      have hD0 : ∀ k, 0 ≤ D k := fun k ↦
        mul_nonneg (Real.rpow_nonneg (inv_pos.mpr (hΩ k)).le _) (hCk0 k)
      have hdec : ∀ k t, ‖ffac k t‖ ≤ D k / Real.sqrt (1 + t ^ 2) := fun k t ↦ by
        dsimp [ffac, D]
        rw [norm_mul, ← Complex.ofReal_inv,
          Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr (hΩ k)),
          show (1 - ((c : ℂ) + t * Complex.I)).re = 1 - c by simp, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hCk_le k t) (Real.rpow_nonneg (inv_pos.mpr (hΩ k)).le _)
      let k₀ : Fin (m + 1) := 0
      let k₁ : Fin (m + 1) := ⟨1, by omega⟩
      have hk₀₁ : k₀ ≠ k₁ := by intro h; have := congrArg Fin.val h; simp [k₀, k₁] at this
      exact (integrable_inv_one_add_sq.const_mul
        (D k₀ * D k₁ * ∏ k ∈ (Finset.univ.erase k₀).erase k₁, D k)).mono' hmeas
        (Eventually.of_forall fun t ↦ prod_norm_le_of_two_decay hk₀₁ ffac D hD0
          (fun k t ↦ (hdec k t).trans (div_le_self (hD0 k) (Real.one_le_sqrt.mpr
            (by linarith [sq_nonneg t])))) (hdec k₀) (hdec k₁) t)
  have hf_at : f x = (harqShiftedGammaProdPDF Ω l x : ℂ) := rfl
  rw [← hf_at, ← mellinInv_mellin_eq c f hx hconv hvert hcont, mellinInv,
    Complex.generalizedFoxHY_def]
  simp only [Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [mul_left_comm ((∏ k : Fin K, Ω k : ℝ) : ℂ)⁻¹ ((2 * (π : ℂ))⁻¹)]
  congr 1; rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; set s : ℂ := c + t * Complex.I; rw [smul_eq_mul, hmellin t]
  have hq_lt : Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < K) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.isLt
  have hq_ge : Finset.univ.filter (fun j : Fin K ↦ K ≤ (j : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun j _ ↦ not_le.mpr j.isLt
  have h0a : Finset.univ.filter (fun j : Fin 0 ↦ (j : ℕ) < 0) = ∅ := rfl
  have h0b : Finset.univ.filter (fun j : Fin 0 ↦ 0 ≤ (j : ℕ)) = ∅ := rfl
  rw [Complex.generalizedFoxHYKernel_def, hq_lt, hq_ge, h0a, h0b, Finset.prod_empty,
    Finset.prod_empty, Finset.prod_empty, mul_one, mul_one, div_one]
  simp only [zero_add, Complex.ofReal_one, one_mul]
  have hΩprod : 0 < ∏ k : Fin K, Ω k := Finset.prod_pos fun k _ ↦ hΩ k
  have h_arg : ((∏ k : Fin K, Ω k : ℝ) : ℂ)⁻¹ * ((x / ∏ k : Fin K, Ω k : ℝ) : ℂ) ^ (-s) =
      (x : ℂ) ^ (-s) * ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (1 - s) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le
      (inv_pos.mpr hΩprod).le, Complex.ofReal_inv, ofReal_inv_cpow_of_pos hΩprod, neg_neg,
      prod_ofReal_cpow_of_pos Finset.univ (fun k _ ↦ hΩ k) s]
    have h1 : (∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (1 - s)) =
        (∏ k : Fin K, (Ω k : ℂ) ^ (-1 : ℂ)) * ∏ k : Fin K, (Ω k : ℂ) ^ s := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [ofReal_inv_cpow_of_pos (hΩ k), ← Complex.cpow_add _ _
          (Complex.ofReal_ne_zero.mpr (hΩ k).ne')]
        congr 1; ring
    have hinv1 : ((∏ k : Fin K, Ω k : ℝ) : ℂ)⁻¹ = ∏ k : Fin K, (Ω k : ℂ) ^ (-1 : ℂ) := by
      rw [← Complex.cpow_neg_one, prod_ofReal_cpow_of_pos Finset.univ (fun k _ ↦ hΩ k)]
    rw [h1, hinv1]; ring
  rw [Finset.prod_mul_distrib]
  calc (x : ℂ) ^ (-s) * ((∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (1 - s)) *
        ∏ k : Fin K, Complex.genIncompleteGamma s (Ω k)⁻¹ (1 + (l k : ℂ)))
      = ((x : ℂ) ^ (-s) * ∏ k : Fin K, (Ω k : ℂ)⁻¹ ^ (1 - s)) *
          ∏ k : Fin K, Complex.genIncompleteGamma s (Ω k)⁻¹ (1 + (l k : ℂ)) := by ring
    _ = ((∏ k : Fin K, Ω k : ℝ) : ℂ)⁻¹ * ((x / ∏ k : Fin K, Ω k : ℝ) : ℂ) ^ (-s) *
          ∏ k : Fin K, Complex.genIncompleteGamma s (Ω k)⁻¹ (1 + (l k : ℂ)) := by rw [← h_arg]
    _ = _ := by ring

/-- Corollary 1 & Eq. (17) combined: the correlated Rayleigh product-gain CDF `F_G(x)` equals
the negative-multinomial mixture of generalized Fox's `H` representations for `1 ≤ K`, `0 < x`,
and `0 < c`. -/
theorem harqProductGainCDF_eq_tsum_generalizedFoxHY {K : ℕ} (hK : 1 ≤ K) {P σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    (harqProductGainCDF P σ ρ δ x : ℂ) =
      ∑' l : Fin K → ℕ, (harqWeight ρ δ l : ℂ) *
        Complex.generalizedFoxHY 1 K
          (Fin.snoc (fun k ↦ ((0 : ℂ), (1 : ℝ), (harqScale P σ ρ δ k)⁻¹,
            (1 + (l k : ℕ) : ℂ))) ((1 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
          (fun _ : Fin 1 ↦ ((0 : ℂ), (1 : ℝ), (0 : ℝ), (1 : ℂ)))
          c (((∏ k : Fin K, harqScale P σ ρ δ k) / x : ℝ) : ℂ) := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hsum := summable_harqWeight_mul_harqShiftedGammaProdCDF hP hσ hρ hδ x
  rw [harqProductGainCDF_eq_tsum hK hP hσ hρ hδ x,
    show ((∑' l : Fin K → ℕ,
      harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x : ℝ) : ℂ) =
      ∑' l : Fin K → ℕ, ((harqWeight ρ δ l *
        harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x : ℝ) : ℂ) from
      Complex.ofRealCLM.map_tsum hsum]
  refine tsum_congr fun l ↦ ?_
  rw [Complex.ofReal_mul, harqShiftedGammaProdCDF_eq_generalizedFoxHY hK hΩ l hx hc]

/-- Theorem 1 & Eq. (11) combined: for `2 ≤ K`, the correlated Rayleigh product-gain PDF `f_G(x)`
equals the negative-multinomial mixture of generalized Fox's `H` representations (`Y_{0, K}^{K, 0}`)
for `0 < x` and any `c : ℝ`. -/
theorem harqProductGainPDF_eq_tsum_generalizedFoxHY {K : ℕ} (hK : 2 ≤ K) {P σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (harqProductGainPDF P σ ρ δ x : ℂ) =
      ∑' l : Fin K → ℕ, (harqWeight ρ δ l : ℂ) *
        (((∏ k : Fin K, harqScale P σ ρ δ k : ℝ) : ℂ)⁻¹ *
          Complex.generalizedFoxHY K 0 ![]
            (fun k ↦ ((0 : ℂ), (1 : ℝ), (harqScale P σ ρ δ k)⁻¹, (1 + (l k : ℕ) : ℂ)))
            c ((x / ∏ k : Fin K, harqScale P σ ρ δ k : ℝ) : ℂ)) := by
  have hK1 : 1 ≤ K := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hK1
  subst hm
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hsum : Summable fun l : Fin (m + 1) → ℕ ↦
      harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x :=
    Summable.of_nonneg_of_le
      (fun l ↦ mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdPDF_nonneg hΩ l x))
      (fun l ↦ mul_le_mul_of_nonneg_left (harqShiftedGammaProdPDF_le_inv_scale hΩ l x)
        (harqWeight_nonneg hρ hδ l))
      ((summable_harqWeight hρ hδ).mul_right _)
  rw [harqProductGainPDF_eq_tsum hK1 hP hσ hρ hδ x,
    show ((∑' l : Fin (m + 1) → ℕ,
      harqWeight ρ δ l * harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x : ℝ) : ℂ) =
      ∑' l : Fin (m + 1) → ℕ, ((harqWeight ρ δ l *
        harqShiftedGammaProdPDF (harqScale P σ ρ δ) l x : ℝ) : ℂ) from
      Complex.ofRealCLM.map_tsum hsum]
  refine tsum_congr fun l ↦ ?_
  have hl : 2 ≤ (m + 1) + ∑ k : Fin (m + 1), l k := by omega
  rw [Complex.ofReal_mul, harqShiftedGammaProdPDF_eq_generalizedFoxHY hl hΩ hx c]

end Papers.arxiv_2209_12975

end
