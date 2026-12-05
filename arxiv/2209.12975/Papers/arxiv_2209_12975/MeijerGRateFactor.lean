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

public import Papers.arxiv_2209_12975.SystemModel
public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic

import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Meijer's $G$ Representation of the HARQ-IR Asymptotic Rate Factor

This module proves Eq. (30) of the source paper, expressing the
closed-form asymptotic outage rate polynomial `harqRatePolynomial K x` (`𝒢_K(x)`) as the
Meijer's `G` function `G_{K+1, K+1}^{0, K+1}` via Mellin inversion of `1 / (s * (s - 1) ^ K)`.

## Main declarations

* `Papers.arxiv_2209_12975.harqRatePolynomial_eq_meijerG`: Eq. (30) Meijer's `G` representation
  of `𝒢_K(x)` for `1 ≤ K`, `1 < c`, and `1 ≤ x`.

## Source correspondence

* `\label{eqn:def_calG}`: `Papers.arxiv_2209_12975.harqRatePolynomial_eq_meijerG`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

private lemma ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp (w * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.ofReal_log hx.le, mul_comm]

private lemma inv_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (w : ℂ) :
    ((x⁻¹ : ℝ) : ℂ) ^ w = (x : ℂ) ^ (-w) := by
  rw [ofReal_cpow_of_pos (inv_pos.mpr hx), ofReal_cpow_of_pos hx, Real.log_inv]
  congr 1; push_cast; ring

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

/-! ### Eq. (30): Meijer's `G` Representation of `harqRatePolynomial` (`𝒢_K(x)`) -/

private lemma mellinBarnesKernel_ratePolynomial (K : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Complex.mellinBarnesKernel (K + 1) (K + 1) 0 (K + 1)
        (fun i ↦ (if i.1 = 0 then (1 : ℂ) else 2, 1))
        (fun j ↦ (if j.1 < K then (1 : ℂ) else 0, 1)) s = 1 / (s * (s - 1) ^ K) := by
  have h1 : Finset.univ.filter (fun j : Fin (K + 1) ↦ (j : ℕ) < 0) = ∅ :=
    Finset.filter_false_of_mem fun j _ ↦ Nat.not_lt_zero _
  have h2 : Finset.univ.filter (fun i : Fin (K + 1) ↦ (i : ℕ) < K + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  have h3 : Finset.univ.filter (fun j : Fin (K + 1) ↦ 0 ≤ (j : ℕ)) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ Nat.zero_le _
  have h4 : Finset.univ.filter (fun i : Fin (K + 1) ↦ K + 1 ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ ↦ not_le.mpr i.isLt
  rw [Complex.mellinBarnesKernel_def, h1, h2, h3, h4, Finset.prod_empty, Finset.prod_empty,
    one_mul, mul_one]
  simp only [Complex.ofReal_one, one_mul]
  have hnum : (∏ i : Fin (K + 1), Complex.Gamma (1 - (if i.1 = 0 then (1 : ℂ) else 2) + s)) =
      Complex.Gamma s * Complex.Gamma (s - 1) ^ K := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, sub_self, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false]
    congr 1
    rw [show (fun _ : Fin K ↦ Complex.Gamma (1 - 2 + s)) = fun _ ↦ Complex.Gamma (s - 1) from
      funext fun _ ↦ by congr 1; ring, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hden : (∏ j : Fin (K + 1), Complex.Gamma (1 - (if j.1 < K then (1 : ℂ) else 0) + s)) =
      Complex.Gamma s ^ K * Complex.Gamma (s + 1) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, sub_self, zero_add, Fin.val_last,
      lt_self_iff_false, sub_zero]
    congr 1; · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · congr 1; ring
  have hs0 : s ≠ 0 := fun h ↦ by linarith [show s.re = 0 by rw [h, Complex.zero_re]]
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have : s.re - 1 = 0 := by simpa using congrArg Complex.re h
    linarith
  have hΓs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hΓs1 : Complex.Gamma (s - 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hs)
  have hrec1 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hrec0 : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa [sub_add_cancel] using Complex.Gamma_add_one (s - 1) hs1
  rw [hnum, hden, hrec1, hrec0, mul_pow]; field_simp [hs0, hs1, hΓs, hΓs1]

private lemma neg_log_le_inv_mul_rpow_neg {y δ : ℝ} (hy0 : 0 < y) (hδ : 0 < δ) :
    -Real.log y ≤ δ⁻¹ * y ^ (-δ) := by
  have hpos : 0 < (y⁻¹) ^ δ := Real.rpow_pos_of_pos (inv_pos.mpr hy0) _
  rw [← Real.log_inv, show Real.log y⁻¹ = δ⁻¹ * Real.log ((y⁻¹) ^ δ) by
    rw [Real.log_rpow (inv_pos.mpr hy0), inv_mul_cancel_left₀ hδ.ne']]
  exact mul_le_mul_of_nonneg_left (((Real.log_le_sub_one_of_pos hpos).trans (by linarith)).trans_eq
    (by rw [Real.inv_rpow hy0.le, Real.rpow_neg hy0.le])) (inv_pos.mpr hδ).le

private lemma integrableOn_Ioc_cpow_neg_log_pow {w : ℂ} (hw : 0 < w.re) (j : ℕ) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (w - 1) * ((-Real.log y : ℝ) : ℂ) ^ j) (Ioc 0 1) := by
  let δ : ℝ := w.re / (2 * (j + 1 : ℕ))
  have hδ : 0 < δ := div_pos hw (by positivity)
  have hjδ : (j : ℝ) * δ ≤ w.re / 2 := by
    dsimp [δ]
    rw [show (j : ℝ) * (w.re / (2 * (j + 1 : ℕ))) = (w.re / 2) * ((j : ℝ) / (j + 1 : ℕ)) by ring]
    exact mul_le_of_le_one_right (by linarith) ((div_le_one (by positivity)).mpr
      (by push_cast; linarith))
  refine (((intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < w.re - 1 - (j : ℝ) * δ)).1).const_mul (δ⁻¹ ^ j)).mono'
    (ContinuousOn.aestronglyMeasurable (fun y (hy : y ∈ Ioc 0 1) ↦
      (((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hy.1)).comp
        Complex.continuous_ofReal.continuousAt).mul ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log hy.1.ne').neg)).pow j)).continuousWithinAt) measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y (hy : y ∈ Ioc 0 1)
  have hlog_nn : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, Complex.sub_re, Complex.one_re,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
  have hpow : (-Real.log y) ^ j ≤ δ⁻¹ ^ j * y ^ (-(j : ℝ) * δ) := by
    refine (pow_le_pow_left₀ hlog_nn (neg_log_le_inv_mul_rpow_neg hy.1 hδ) j).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (y ^ (-δ)) j, ← Real.rpow_mul hy.1.le]; ring_nf
  calc y ^ (w.re - 1) * (-Real.log y) ^ j
      ≤ δ⁻¹ ^ j * (y ^ (w.re - 1) * y ^ (-(j : ℝ) * δ)) := by
        nlinarith [rpow_nonneg hy.1.le (w.re - 1)]
    _ = δ⁻¹ ^ j * y ^ (w.re - 1 - (j : ℝ) * δ) := by rw [← Real.rpow_add hy.1]; ring_nf

private lemma integral_Ioc_cpow_neg_log_pow {w : ℂ} (hw : 0 < w.re) (j : ℕ) :
    (∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ (w - 1) * ((-Real.log y : ℝ) : ℂ) ^ j) =
      (j.factorial : ℂ) / w ^ (j + 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by linarith [show w.re = 0 by rw [h, Complex.zero_re]]
  induction j with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl (by simp [hw])),
      sub_add_cancel, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
      Complex.zero_cpow hw0, sub_zero]
  | succ j ih =>
    let F : ℝ → ℂ := fun y ↦ (y : ℂ) ^ w * ((-Real.log y : ℝ) : ℂ) ^ (j + 1)
    let g₁ : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (w - 1) * ((-Real.log y : ℝ) : ℂ) ^ (j + 1)
    let g₀ : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (w - 1) * ((-Real.log y : ℝ) : ℂ) ^ j
    have hint1 : IntegrableOn g₁ (Ioc 0 1) := integrableOn_Ioc_cpow_neg_log_pow hw (j + 1)
    have hint0 : IntegrableOn g₀ (Ioc 0 1) := integrableOn_Ioc_cpow_neg_log_pow hw j
    have hrel : ∀ a ∈ Ioo (0 : ℝ) 1,
        w * (∫ y in a..1, g₁ y) - ((j + 1 : ℕ) : ℂ) * (∫ y in a..1, g₀ y) = -F a := by
      intro a (ha : a ∈ Ioo 0 1)
      have hderiv : ∀ y ∈ Set.uIcc a 1, HasDerivAt F (w * g₁ y - ((j + 1 : ℕ) : ℂ) * g₀ y) y := by
        intro y hy; rw [Set.uIcc_of_le ha.2.le] at hy; have hy0 : 0 < y := ha.1.trans_le hy.1
        have h1 : HasDerivAt (fun v : ℝ ↦ (v : ℂ) ^ w) (w * (y : ℂ) ^ (w - 1)) y := by
          simpa [mul_one] using (@HasDerivAt.cpow_const _ _ _ w (hasDerivAt_id' (y : ℂ))
            (Complex.ofReal_mem_slitPlane.2 hy0)).comp_ofReal
        have hlog : HasDerivAt (fun v : ℝ ↦ ((-Real.log v : ℝ) : ℂ)) (-(y : ℂ)⁻¹) y := by
          simpa using (Real.hasDerivAt_log hy0.ne').neg.ofReal_comp
        refine (h1.mul (by simpa [Nat.add_sub_cancel] using hlog.fun_pow (j + 1))).congr_deriv ?_
        have hyw : (y : ℂ) ^ w * (y : ℂ)⁻¹ = (y : ℂ) ^ (w - 1) := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy0.ne'),
            ← sub_eq_add_neg]
        dsimp [g₁, g₀]
        rw [← hyw]; push_cast; ring
      have hcont : ContinuousOn (fun y : ℝ ↦ w * g₁ y - ((j + 1 : ℕ) : ℂ) * g₀ y)
          (Set.uIcc a 1) := by
        intro y hy; rw [Set.uIcc_of_le ha.2.le] at hy; have hy0 : 0 < y := ha.1.trans_le hy.1
        exact (((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hy0)).comp
          Complex.continuous_ofReal.continuousAt).mul ((Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log hy0.ne').neg).pow (j + 1))).const_mul w).sub
          ((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hy0)).comp
            Complex.continuous_ofReal.continuousAt).mul
              ((Complex.continuous_ofReal.continuousAt.comp
                (Real.continuousAt_log hy0.ne').neg).pow j)).const_mul _)).continuousWithinAt
      have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mpr
        (hint1.mono_set (Ioc_subset_Ioc_left ha.1.le))
      have hi0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).mpr
        (hint0.mono_set (Ioc_subset_Ioc_left ha.1.le))
      calc w * (∫ y in a..1, g₁ y) - ((j + 1 : ℕ) : ℂ) * (∫ y in a..1, g₀ y)
          = ∫ y in a..1, (w * g₁ y - ((j + 1 : ℕ) : ℂ) * g₀ y) := by
            rw [intervalIntegral.integral_sub (hi1.const_mul w) (hi0.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ = F 1 - F a :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
        _ = -F a := by simp [F]
    have htend_int : ∀ (g : ℝ → ℂ), IntegrableOn g (Ioc 0 1) →
        Tendsto (fun a : ℝ ↦ ∫ y in a..1, g y) (𝓝[>] 0) (𝓝 (∫ y in Ioc 0 1, g y)) := by
      intro g hg
      have hev : (fun a : ℝ ↦ ∫ y in a..1, g y) =ᶠ[𝓝[>] 0]
          fun a : ℝ ↦ ∫ y in Ioc 0 1, (Ioi a).indicator g y := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a (ha : a ∈ Ioo 0 1)
        rw [intervalIntegral.integral_of_le ha.2.le, setIntegral_indicator measurableSet_Ioi,
          Ioc_inter_Ioi, max_eq_right ha.1.le]
      rw [tendsto_congr' hev]
      refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
        (Eventually.of_forall fun a ↦ hg.1.indicator measurableSet_Ioi)
        (Eventually.of_forall fun a ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun y _ ↦
          by by_cases hy : y ∈ Ioi a <;> simp [hy])
        hg.norm (ae_restrict_of_forall_mem measurableSet_Ioc fun y (hy : y ∈ Ioc 0 1) ↦
          tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsGT hy.1] with a (ha : a ∈ Ioo 0 y)
            rw [indicator_of_mem (mem_Ioi.mpr ha.2)]))
    have htend_F : Tendsto (fun a : ℝ ↦ -F a) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let δ : ℝ := w.re / (2 * (j + 2 : ℕ))
      have hδ : 0 < δ := div_pos hw (by positivity)
      have hdom : ∀ᶠ a : ℝ in 𝓝[>] 0, ‖-F a‖ ≤ δ⁻¹ ^ (j + 1) * a ^ (w.re / 2) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a (ha : a ∈ Ioo 0 1)
        have hlog_nn : 0 ≤ -Real.log a := neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2.le)
        rw [norm_neg, show F a = (a : ℂ) ^ w * ((-Real.log a : ℝ) : ℂ) ^ (j + 1) from rfl,
          norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha.1, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hlog_nn]
        have hpow : (-Real.log a) ^ (j + 1) ≤ δ⁻¹ ^ (j + 1) * a ^ (-((j + 1 : ℕ) : ℝ) * δ) := by
          refine (pow_le_pow_left₀ hlog_nn (neg_log_le_inv_mul_rpow_neg ha.1 hδ) (j + 1)).trans_eq
            ?_
          rw [mul_pow, ← Real.rpow_natCast (a ^ (-δ)) (j + 1), ← Real.rpow_mul ha.1.le]; ring_nf
        have hexp : w.re / 2 ≤ w.re - ((j + 1 : ℕ) : ℝ) * δ := by
          have hj : ((j + 1 : ℕ) : ℝ) ≤ (j + 2 : ℕ) := by norm_cast; omega
          have hmul : ((j + 1 : ℕ) : ℝ) * δ ≤ w.re / 2 := by
            dsimp [δ]
            rw [show ((j + 1 : ℕ) : ℝ) * (w.re / (2 * (j + 2 : ℕ))) =
              (w.re / 2) * (((j + 1 : ℕ) : ℝ) / (j + 2 : ℕ)) by ring]
            exact mul_le_of_le_one_right (by linarith) ((div_le_one (by positivity)).mpr hj)
          linarith
        calc a ^ w.re * (-Real.log a) ^ (j + 1)
            ≤ δ⁻¹ ^ (j + 1) * (a ^ w.re * a ^ (-((j + 1 : ℕ) : ℝ) * δ)) := by
              nlinarith [rpow_nonneg ha.1.le w.re]
          _ = δ⁻¹ ^ (j + 1) * a ^ (w.re - ((j + 1 : ℕ) : ℝ) * δ) := by
              rw [← Real.rpow_add ha.1]; ring_nf
          _ ≤ δ⁻¹ ^ (j + 1) * a ^ (w.re / 2) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2.le hexp) (by positivity)
      have hc0 : ContinuousAt (fun a : ℝ ↦ δ⁻¹ ^ (j + 1) * a ^ (w.re / 2)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (w.re / 2) (Or.inr (by linarith)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [Real.zero_rpow (by linarith : w.re / 2 ≠ 0)] using
          hc0.tendsto.mono_left nhdsWithin_le_nhds)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
    have heq_zero : w * (∫ y in Ioc 0 1, g₁ y) - ((j + 1 : ℕ) : ℂ) * (∫ y in Ioc 0 1, g₀ y) = 0 :=
      tendsto_nhds_unique ((((htend_int g₁ hint1).const_mul w).sub ((htend_int g₀ hint0).const_mul
        ((j + 1 : ℕ) : ℂ))).congr' (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) hrel)) htend_F
    change (∫ y in Ioc 0 1, g₀ y) = (j.factorial : ℂ) / w ^ (j + 1) at ih
    change (∫ y in Ioc 0 1, g₁ y) = ((j + 1).factorial : ℂ) / w ^ (j + 2)
    rw [ih] at heq_zero
    have h1 : w * ∫ y in Ioc 0 1, g₁ y = ((j + 1).factorial : ℂ) / w ^ (j + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; linear_combination heq_zero
    rw [pow_succ, ← div_div, eq_div_iff hw0, mul_comm, h1]

private lemma harqRatePolynomial_at_one (m : ℕ) : harqRatePolynomial (m + 1) 1 = 0 := by
  rw [harqRatePolynomial_def, one_mul, Real.log_one, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk; rw [zero_pow (by omega), mul_zero, zero_div]),
    zero_add, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_one, pow_succ]; ring

private lemma harqRatePolynomial_succ_succ_eq (m : ℕ) (z : ℝ) :
    harqRatePolynomial (m + 2) z =
      z * (Real.log z) ^ (m + 1) / ((m + 1).factorial : ℝ) - harqRatePolynomial (m + 1) z := by
  rw [harqRatePolynomial_def, harqRatePolynomial_def, Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
  have hsum : (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (k + 1) * Real.log z ^ (m + 2 - 1 - (k + 1)) /
      ((m + 2 - 1 - (k + 1)).factorial : ℝ)) = -(∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * Real.log z ^ (m - k) / ((m - k).factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk; rw [show m + 2 - 1 - (k + 1) = m - k by omega, pow_succ]
    ring
  rw [hsum, show m + 2 - 1 = m + 1 by rfl, show (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) by
    rw [pow_succ]; ring]; ring

private lemma continuousAt_harqRatePolynomial_of_ne_zero (m : ℕ) {z : ℝ} (hz : z ≠ 0) :
    ContinuousAt (harqRatePolynomial (m + 1)) z := by
  induction m with
  | zero =>
    rw [show harqRatePolynomial 1 = fun u : ℝ ↦ u - 1 from
      funext fun u ↦ by simp [harqRatePolynomial_def]; ring]
    exact continuousAt_id.sub continuousAt_const
  | succ m ih =>
    rw [show harqRatePolynomial (m + 2) = fun u : ℝ ↦
        u * (Real.log u) ^ (m + 1) / ((m + 1).factorial : ℝ) - harqRatePolynomial (m + 1) u from
      funext (harqRatePolynomial_succ_succ_eq m)]
    exact (((continuousAt_id.mul ((Real.continuousAt_log hz).pow (m + 1))).div_const _).sub ih)

private lemma integrableOn_and_integral_Ioc_cpow_harqRatePolynomial (m : ℕ) {s : ℂ}
    (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) * (harqRatePolynomial (m + 1) y⁻¹ : ℂ))
      (Ioc 0 1) ∧
    (∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ (s - 1) * (harqRatePolynomial (m + 1) y⁻¹ : ℂ)) =
      1 / (s * (s - 1) ^ (m + 1)) := by
  have hs0 : s ≠ 0 := fun h ↦ by linarith [show s.re = 0 by rw [h, Complex.zero_re]]
  have hs1 : s - 1 ≠ 0 := fun h ↦ by
    have : s.re - 1 = 0 := by simpa using congrArg Complex.re h
    linarith
  have hwre : 0 < (s - 1).re := by simpa using hs
  induction m with
  | zero =>
    have hcongr : ∀ y ∈ Ioc (0 : ℝ) 1,
        (y : ℂ) ^ (s - 1) * (harqRatePolynomial 1 y⁻¹ : ℂ) =
          (y : ℂ) ^ ((s - 1) - 1) - (y : ℂ) ^ (s - 1) := fun y hy ↦ by
      rw [show harqRatePolynomial 1 y⁻¹ = y⁻¹ - 1 by simp [harqRatePolynomial_def]; ring,
        Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, mul_sub, mul_one,
        ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.1.ne'),
        ← sub_eq_add_neg]
    have hi1 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((s - 1) - 1)) (Ioc 0 1) := by
      simpa using integrableOn_Ioc_cpow_neg_log_pow hwre 0
    have hi0 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1)) (Ioc 0 1) := by
      simpa using integrableOn_Ioc_cpow_neg_log_pow (show 0 < s.re by linarith) 0
    refine ⟨(hi1.sub hi0).congr_fun (fun y hy ↦ (hcongr y hy).symm) measurableSet_Ioc, ?_⟩
    have h1 := integral_Ioc_cpow_neg_log_pow hwre 0
    have h0 := integral_Ioc_cpow_neg_log_pow (show 0 < s.re by linarith) 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h1 h0
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_sub hi1 hi0, h1, h0, pow_one]
    field_simp [hs0, hs1]; ring
  | succ m ih =>
    have hcongr : ∀ y ∈ Ioc (0 : ℝ) 1, (y : ℂ) ^ (s - 1) * (harqRatePolynomial (m + 2) y⁻¹ : ℂ) =
        (((m + 1).factorial : ℂ)⁻¹ * ((y : ℂ) ^ ((s - 1) - 1) *
          ((-Real.log y : ℝ) : ℂ) ^ (m + 1))) -
          (y : ℂ) ^ (s - 1) * (harqRatePolynomial (m + 1) y⁻¹ : ℂ) := fun y hy ↦ by
      have hyw : (y : ℂ) ^ (s - 1) * (y : ℂ)⁻¹ = (y : ℂ) ^ ((s - 1) - 1) := by
        rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.1.ne'),
          ← sub_eq_add_neg]
      rw [harqRatePolynomial_succ_succ_eq m y⁻¹, Real.log_inv, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast, mul_sub]
      congr 1; rw [show (y : ℂ) ^ (s - 1) * ((y : ℂ)⁻¹ * ((-Real.log y : ℝ) : ℂ) ^ (m + 1) /
          ((m + 1).factorial : ℂ)) = ((m + 1).factorial : ℂ)⁻¹ *
            (((y : ℂ) ^ (s - 1) * (y : ℂ)⁻¹) * ((-Real.log y : ℝ) : ℂ) ^ (m + 1)) by ring, hyw]
    have hint1 : IntegrableOn (fun y : ℝ ↦ (((m + 1).factorial : ℂ)⁻¹ *
        ((y : ℂ) ^ ((s - 1) - 1) * ((-Real.log y : ℝ) : ℂ) ^ (m + 1)))) (Ioc 0 1) :=
      (integrableOn_Ioc_cpow_neg_log_pow hwre (m + 1)).const_mul _
    refine ⟨(hint1.sub ih.1).congr_fun (fun y hy ↦ (hcongr y hy).symm) measurableSet_Ioc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_sub hint1 ih.1,
      integral_const_mul, integral_Ioc_cpow_neg_log_pow hwre (m + 1), ih.2]
    have hfac : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp [hs0, hs1, hfac]; ring

/-- Eq. (30): Meijer's `G` representation of the asymptotic rate factor `harqRatePolynomial K x`
(`𝒢_K(x)`) for `1 ≤ K`, `1 < c`, and `1 ≤ x`. -/
theorem harqRatePolynomial_eq_meijerG {K : ℕ} (hK : 1 ≤ K) {c x : ℝ} (hc : 1 < c) (hx : 1 ≤ x) :
    (harqRatePolynomial K x : ℂ) = Complex.meijerG (K + 1) (K + 1) 0 (K + 1)
      (fun i ↦ if i.1 = 0 then (1 : ℂ) else 2) (fun j ↦ if j.1 < K then (1 : ℂ) else 0)
      c (x : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  let g : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun y ↦ (harqRatePolynomial (m + 1) y⁻¹ : ℂ))
  have hIoc_int : ∀ {s : ℂ}, 1 < s.re →
      IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • g y) (Ioc 0 1) := fun hs ↦
    (integrableOn_and_integral_Ioc_cpow_harqRatePolynomial m hs).1.congr_fun
      (fun y hy ↦ by dsimp [g]; rw [indicator_of_mem hy]) measurableSet_Ioc
  have hIoi_int : ∀ {s : ℂ}, IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • g y) (Ioi 1) :=
    integrableOn_zero.congr_fun (fun y (hy : 1 < y) ↦ by
      dsimp [g]; rw [indicator_of_notMem (fun (h : y ∈ Ioc 0 1) ↦ not_le.mpr hy h.2), mul_zero])
      measurableSet_Ioi
  have hconv : MellinConvergent g c := by
    change IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((c : ℂ) - 1) • g y) (Ioi 0)
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact (hIoc_int (by simpa using hc)).union hIoi_int
  have hmellin : ∀ t : ℝ, mellin g (c + t * Complex.I) =
      1 / ((c + t * Complex.I) * ((c + t * Complex.I) - 1) ^ (m + 1)) := by
    intro t; set s : ℂ := c + t * Complex.I; have hsre : 1 < s.re := by simpa [s] using hc
    rw [mellin, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hIoc_int hsre) hIoi_int,
      setIntegral_eq_zero_of_forall_eq_zero (t := Ioi (1 : ℝ)) (fun y (hy : 1 < y) ↦ by
        dsimp [g]; rw [indicator_of_notMem (fun (h : y ∈ Ioc 0 1) ↦ not_le.mpr hy h.2), mul_zero]),
      add_zero, setIntegral_congr_fun measurableSet_Ioc
        (g := fun y : ℝ ↦ (y : ℂ) ^ (s - 1) * (harqRatePolynomial (m + 1) y⁻¹ : ℂ))
        (fun y hy ↦ by simp [g, indicator_of_mem hy]),
      (integrableOn_and_integral_Ioc_cpow_harqRatePolynomial m hsre).2]
  have hvert : Complex.VerticalIntegrable (mellin g) c := by
    rw [Complex.VerticalIntegrable, funext hmellin]
    have hc0 : 0 < c := by linarith
    have hc1 : 0 < c - 1 := by linarith
    let B : ℝ := (max (1 / c) 1 * Real.sqrt 2) * (max (1 / (c - 1)) 1 * Real.sqrt 2) *
      (c - 1)⁻¹ ^ m
    refine (integrable_inv_one_add_sq.const_mul B).mono' ?_ ?_
    · refine (continuous_const.div (by fun_prop : Continuous fun t : ℝ ↦
        (c + t * Complex.I : ℂ) * ((c + t * Complex.I : ℂ) - 1) ^ (m +
          1)) fun t ↦ ?_).aestronglyMeasurable
      refine mul_ne_zero (re_add_mul_I_ne_zero hc0.ne' t) (pow_ne_zero _ ?_)
      rw [show (c : ℂ) + t * Complex.I - 1 = ((c - 1 : ℝ) : ℂ) + t * Complex.I by push_cast; ring]
      exact re_add_mul_I_ne_zero hc1.ne' t
    · refine Eventually.of_forall fun t ↦ ?_
      have hsub : (c : ℂ) + t * Complex.I - 1 = ((c - 1 : ℝ) : ℂ) + t * Complex.I := by
        push_cast; ring
      have h2 : ‖((c : ℂ) + t * Complex.I - 1)‖⁻¹ ≤
          max (1 / (c - 1)) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2) := by
        rw [hsub]; exact norm_add_mul_I_inv_le hc1 t
      have h3 : ‖((c : ℂ) + t * Complex.I - 1)‖⁻¹ ^ m ≤ (c - 1)⁻¹ ^ m := by
        refine pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ?_ m
        rw [inv_le_inv₀ (by rw [hsub]; exact norm_pos_iff.mpr (re_add_mul_I_ne_zero hc1.ne' t)) hc1]
        simpa [Complex.sub_re] using Complex.re_le_norm ((c : ℂ) + t * Complex.I - 1)
      rw [norm_div, norm_one, one_div, norm_mul, norm_pow, mul_inv, pow_succ', mul_inv,
        ← inv_pow, ← mul_assoc]
      refine (mul_le_mul (mul_le_mul (norm_add_mul_I_inv_le hc0 t) h2
        (inv_nonneg.mpr (norm_nonneg _)) (by positivity)) h3 (by positivity)
        (by positivity)).trans_eq ?_
      have hsq : Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) = 1 + t ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      calc (max (1 / c) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) *
            (max (1 / (c - 1)) 1 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2)) * (c - 1)⁻¹ ^ m
          = B / (Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2)) := by dsimp [B]; ring
        _ = B * (1 + t ^ 2)⁻¹ := by rw [hsq, div_eq_mul_inv]
  have hcont_poly : ∀ {y : ℝ}, y ≠ 0 →
      ContinuousAt (fun u : ℝ ↦ (harqRatePolynomial (m + 1) u⁻¹ : ℂ)) y := fun {y} hy ↦
    Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_harqRatePolynomial_of_ne_zero m (inv_ne_zero hy)).comp (continuousAt_inv₀ hy))
  have hcont : ContinuousAt g x⁻¹ := by
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    have hy0 : 0 < x⁻¹ := inv_pos.mpr hxpos
    rcases lt_or_eq_of_le hx with hx1 | rfl
    · refine (hcont_poly hy0.ne').congr ?_
      filter_upwards [Ioo_mem_nhds hy0 (inv_lt_one_of_one_lt₀ hx1)] with y (hy : y ∈ Ioo 0 1)
      dsimp [g]; rw [indicator_of_mem (mem_Ioc.mpr ⟨hy.1, hy.2.le⟩)]
    · rw [inv_one, continuousAt_iff_continuous_left_right]
      constructor
      · refine (hcont_poly one_ne_zero).continuousWithinAt.congr_of_eventuallyEq ?_ (by
          dsimp [g]; rw [indicator_of_mem (mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩)])
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
          self_mem_nhdsWithin] with y (hy : y ∈ Ioi 0 ∩ Iic 1)
        dsimp [g]; rw [indicator_of_mem (mem_Ioc.mpr ⟨hy.1, hy.2⟩)]
      · refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_ (by
          dsimp [g]; rw [indicator_of_mem (mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩), inv_one,
            harqRatePolynomial_at_one, Complex.ofReal_zero])
        refine eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun y (hy : 1 ≤ y) ↦ ?_)
        rcases eq_or_lt_of_le hy with rfl | hy1
        · dsimp [g]; rw [indicator_of_mem (mem_Ioc.mpr ⟨zero_lt_one, le_rfl⟩), inv_one,
            harqRatePolynomial_at_one, Complex.ofReal_zero]
        · dsimp [g]; rw [indicator_of_notMem (fun (h : y ∈ Ioc 0 1) ↦ not_le.mpr hy1 h.2)]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hg_at : g x⁻¹ = (harqRatePolynomial (m + 1) x : ℂ) := by
    dsimp [g]; rw [indicator_of_mem (mem_Ioc.mpr ⟨hy0, inv_le_one_of_one_le₀ hx⟩), inv_inv]
  rw [← hg_at, ← mellinInv_mellin_eq c g hy0 hconv hvert hcont, mellinInv,
    Complex.meijerG_eq_integral]
  simp only [Complex.real_smul, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only; set s : ℂ := c + t * Complex.I
  rw [smul_eq_mul, hmellin t, mellinBarnesKernel_ratePolynomial (m + 1) (by simpa [s] using hc),
    ← Complex.ofReal_inv, inv_ofReal_cpow_of_pos hx0 (-s), neg_neg]; ring

end Papers.arxiv_2209_12975

end
