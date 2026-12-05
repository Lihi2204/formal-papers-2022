module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.NormalEquation.Basic
public import Papers.arxiv_2208_14987.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import PaperLib.Probability.GaussianConvolution.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sharp Stein Regularity Bounds and Smooth Kantorovich–Rubinstein Approximation

Sharp $L^\infty$ and Lipschitz regularity bounds for the univariate and two-dimensional normal
Stein equations (`arXiv:2208.14987v1`, Eq. `(2.7)` and proof of Theorem 1(3) / `\ref{Main}`),
together with $C^2$ Gaussian mollification on $\mathbb{R}^2$ and the smooth
Kantorovich–Rubinstein Wasserstein bound.
-/

@[expose] public section

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Sharp $L^\infty$ and Lipschitz Bounds for the Univariate Normal Stein Solution -/

section UnivariateSteinBounds

private noncomputable def stdNormCdf (z : ℝ) : ℝ := ∫ u in Iic z, gaussianPDFReal 0 1 u
private noncomputable def stdNormTail (z : ℝ) : ℝ := ∫ u in Ioi z, gaussianPDFReal 0 1 u

private lemma stdNormCdf_add_stdNormTail (z : ℝ) : stdNormCdf z + stdNormTail z = 1 := by
  have h := integral_add_compl (s := Iic z) measurableSet_Iic (integrable_gaussianPDFReal 0 1)
  rwa [compl_Iic, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h

private lemma stdNormCdf_nonneg (z : ℝ) : 0 ≤ stdNormCdf z :=
  setIntegral_nonneg measurableSet_Iic fun u _ ↦ gaussianPDFReal_nonneg 0 1 u

private lemma stdNormTail_nonneg (z : ℝ) : 0 ≤ stdNormTail z :=
  setIntegral_nonneg measurableSet_Ioi fun u _ ↦ gaussianPDFReal_nonneg 0 1 u

private lemma stdNormCdf_zero : stdNormCdf 0 = 1 / 2 := by
  have h := integral_comp_neg_Iic (0 : ℝ) (fun u ↦ gaussianPDFReal 0 1 u)
  simp only [neg_zero, TauCeti.Probability.gaussianPDFReal_zero_neg] at h
  have h1 := stdNormCdf_add_stdNormTail 0; dsimp only [stdNormCdf, stdNormTail] at h1 ⊢; linarith

private lemma stdNormCdf_neg (z : ℝ) : stdNormCdf (-z) = stdNormTail z := by
  dsimp only [stdNormCdf, stdNormTail]
  simpa only [neg_neg, TauCeti.Probability.gaussianPDFReal_zero_neg] using
    integral_comp_neg_Iic (-z) (fun u ↦ gaussianPDFReal 0 1 u)

private lemma hasDerivAt_stdNormCdf (z : ℝ) : HasDerivAt stdNormCdf (gaussianPDFReal 0 1 z) z := by
  have hd :=
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Ioi (z - 1))).hasDerivAt_integral_Ioi
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).continuousAt (sub_one_lt z)
  refine ((hd.const_sub 1).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv
    (neg_neg _)
  have h1 := stdNormCdf_add_stdNormTail s; dsimp only [stdNormCdf, stdNormTail] at h1 ⊢; linarith

private lemma tendsto_exp_neg_half_sq : Tendsto (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos))

private lemma stdNormTail_le_exp_of_one_le {z : ℝ} (hz : 1 ≤ z) :
    stdNormTail z ≤ Real.exp (-(z ^ 2 / 2)) := by
  have hrew : stdNormTail z = (√(2 * Real.pi))⁻¹ * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)) := by
    dsimp only [stdNormTail]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      TauCeti.Probability.gaussianPDFReal_zero_one u
  have h1 : Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    nlinarith [mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one z]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(z ^ 2 / 2))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at h2
  have hc : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    ((Real.sqrt_sq zero_le_one).symm.trans_le (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])))
  have hint_nn : 0 ≤ ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ (Real.exp_pos _).le
  rw [hrew]; nlinarith [Real.exp_pos (-(z ^ 2 / 2))]

private lemma four_mul_stdNormCdf_mul_stdNormTail_le_exp_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    4 * stdNormCdf z * stdNormTail z ≤ Real.exp (-(z ^ 2 / 2)) := by
  let c : ℝ := √(2 * Real.pi); have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let H : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2)) - 4 * stdNormCdf t * (1 - stdNormCdf t)
  let q : ℝ → ℝ := fun t ↦ 4 / c * (2 * stdNormCdf t - 1) - t
  let q' : ℝ → ℝ := fun t ↦ 4 / Real.pi * Real.exp (-(t ^ 2 / 2)) - 1
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [stdNormCdf_zero]; norm_num
  have hq0 : q 0 = 0 := by dsimp only [q]; rw [stdNormCdf_zero]; norm_num
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
    refine ((((hasDerivAt_stdNormCdf t).const_mul 2).sub_const 1 |>.const_mul (4 / c)).sub
      (hasDerivAt_id t)).congr_deriv ?_
    dsimp only [q', c]; rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsq : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    field_simp [hc_pos.ne', Real.pi_ne_zero]; rw [hsq]; ring
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (q t * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) (-t * Real.exp (-(t ^ 2 / 2))) t :=
      by convert ((((hasDerivAt_pow 2 t).div_const 2).fun_neg).exp) using 1; norm_num; ring
    have hd2 : HasDerivAt (fun s ↦ 4 * stdNormCdf s * (1 - stdNormCdf s))
        (4 * gaussianPDFReal 0 1 t * (1 - 2 * stdNormCdf t)) t := by
      convert (((hasDerivAt_stdNormCdf t).const_mul 4).mul
        ((hasDerivAt_stdNormCdf t).const_sub 1)) using 1; ring
    refine (hd1.sub hd2).congr_deriv ?_; dsimp only [q, c]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]; field_simp [hc_pos.ne']; ring
  have hq_diff : Differentiable ℝ q := fun t ↦ (hq_deriv t).differentiableAt
  have hH_diff : Differentiable ℝ H := fun t ↦ (hH_deriv t).differentiableAt
  have hq'_anti : AntitoneOn q' (Ici 0) := fun a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab ↦ by
    dsimp only [q']; linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith : -(b ^ 2 / 2) ≤ -(a ^ 2 / 2))) (by positivity : (0 : ℝ) ≤ 4 / Real.pi)]
  let S : Set ℝ := {t ∈ Ici (0 : ℝ) | 0 ≤ q t}
  have hS_bdd : BddAbove S := by
    refine ⟨4, fun t ht ↦ ?_⟩; by_contra hgt; push Not at hgt
    have hc2 : 2 ≤ c :=
      (Real.sqrt_sq zero_le_two).symm.trans_le (Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
    have h1 := mul_le_mul_of_nonneg_left (show 2 * stdNormCdf t - 1 ≤ 1 by
      linarith [stdNormCdf_add_stdNormTail t, stdNormTail_nonneg t])
      (by positivity : (0 : ℝ) ≤ 4 / c)
    have h2 : 4 / c ≤ 2 := (div_le_iff₀ hc_pos).mpr (by linarith)
    have htq : 0 ≤ q t := ht.2; dsimp only [q] at htq; linarith
  let z₀ : ℝ := sSup S
  have hz₀_mem : z₀ ∈ S := (isClosed_Ici.inter
    (isClosed_le continuous_const hq_diff.continuous)).csSup_mem ⟨0, le_rfl, by simp [hq0]⟩ hS_bdd
  have hq_nonneg_Icc : ∀ t ∈ Icc 0 z₀, 0 ≤ q t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos; · simp [hq0]
    rcases ht.2.eq_or_lt with rfl | ht_lt; · exact hz₀_mem.2
    by_contra hqt; push Not at hqt
    obtain ⟨ξ₁, hξ₁, hq₁⟩ := exists_hasDerivAt_eq_slope q q' ht_pos
      hq_diff.continuous.continuousOn fun u _ ↦ hq_deriv u
    obtain ⟨ξ₂, hξ₂, hq₂⟩ := exists_hasDerivAt_eq_slope q q' ht_lt
      hq_diff.continuous.continuousOn fun u _ ↦ hq_deriv u
    have h1 : q' ξ₁ < 0 := by
      rw [hq₁, sub_zero, hq0, sub_zero]; exact div_neg_of_neg_of_pos hqt ht_pos
    have h2 : 0 < q' ξ₂ := by rw [hq₂]; exact div_pos (by linarith [hz₀_mem.2]) (sub_pos.mpr ht_lt)
    linarith [hq'_anti hξ₁.1.le (hξ₁.1.le.trans (hξ₁.2.trans hξ₂.1).le) (hξ₁.2.trans hξ₂.1).le]
  have hq_nonpos_Ici : ∀ t ∈ Ici z₀, q t ≤ 0 := fun t (ht : z₀ ≤ t) ↦ by
    have hgt : ∀ s > z₀, q s < 0 := fun s hs ↦ by
      by_contra hpos; push Not at hpos
      linarith [le_csSup hS_bdd (⟨hz₀_mem.1.trans hs.le, hpos⟩ : s ∈ S)]
    rcases ht.eq_or_lt with rfl | ht_gt
    · exact le_of_tendsto hq_diff.continuous.continuousWithinAt.tendsto
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s (mem_Ioi.mp hs)).le)
    · exact (hgt t ht_gt).le
  have hH_mono : MonotoneOn H (Icc 0 z₀) := monotoneOn_of_deriv_nonneg (convex_Icc 0 z₀)
    hH_diff.continuous.continuousOn hH_diff.differentiableOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hH_deriv t).deriv]
      exact mul_nonneg (hq_nonneg_Icc t ⟨ht.1.le, ht.2.le⟩) (Real.exp_pos _).le
  have hH_anti : AntitoneOn H (Ici z₀) := antitoneOn_of_deriv_nonpos (convex_Ici z₀)
    hH_diff.continuous.continuousOn hH_diff.differentiableOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hH_deriv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hq_nonpos_Ici t ht.le) (Real.exp_pos _).le
  have hH_lim : Tendsto H atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_exp_neg_half_sq.const_mul (-3 : ℝ)) tendsto_exp_neg_half_sq
      ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        dsimp only [H]; have ht1 := stdNormTail_le_exp_of_one_le ht
        have hc1 : stdNormCdf t ≤ 1 := by
          linarith [stdNormCdf_add_stdNormTail t, stdNormTail_nonneg t]
        have htail : 1 - stdNormCdf t = stdNormTail t := by linarith [stdNormCdf_add_stdNormTail t]
        rw [htail]; nlinarith [stdNormCdf_nonneg t, stdNormTail_nonneg t,
          Real.exp_pos (-(t ^ 2 / 2))])
      ((eventually_ge_atTop (1 : ℝ)).mono fun t _ ↦ by
        dsimp only [H]; have htail : 1 - stdNormCdf t = stdNormTail t := by
          linarith [stdNormCdf_add_stdNormTail t]
        rw [htail]; nlinarith [stdNormCdf_nonneg t, stdNormTail_nonneg t])
  have hHz_nonneg : 0 ≤ H z := by
    by_cases hzz₀ : z ≤ z₀
    · exact hH0 ▸ hH_mono ⟨le_rfl, hz₀_mem.1⟩ ⟨hz, hzz₀⟩ hz
    · push Not at hzz₀; exact le_of_tendsto hH_lim
        (eventually_atTop.mpr ⟨z, fun _ hy ↦ hH_anti hzz₀.le (hzz₀.le.trans hy) hy⟩)
  dsimp only [H] at hHz_nonneg
  have htail : 1 - stdNormCdf z = stdNormTail z := by linarith [stdNormCdf_add_stdNormTail z]
  rw [htail] at hHz_nonneg; linarith

private lemma four_mul_stdNormCdf_mul_stdNormTail_le_exp (z : ℝ) :
    4 * stdNormCdf z * stdNormTail z ≤ Real.exp (-(z ^ 2 / 2)) := by
  rcases le_or_gt 0 z with hz | hz
  · exact four_mul_stdNormCdf_mul_stdNormTail_le_exp_of_nonneg hz
  · have h := four_mul_stdNormCdf_mul_stdNormTail_le_exp_of_nonneg (neg_nonneg.mpr hz.le)
    have htail_neg : stdNormTail (-z) = stdNormCdf z := by
      linarith [stdNormCdf_add_stdNormTail (-z), stdNormCdf_add_stdNormTail z, stdNormCdf_neg z]
    rw [stdNormCdf_neg, htail_neg, neg_sq] at h; linarith

/-- Sharp uniform $L^\infty$ bound for the canonical normal Stein solution (Pimentel [Pi1],
Lemma 8): `|normalSteinSol g z| ≤ √(π / 2) * M` whenever `|g u| ≤ M`. -/
theorem abs_normalSteinSol_le_sqrt_pi_div_two_of_abs_le
    {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u : ℝ, |g u| ≤ M) (z : ℝ) :
    |normalSteinSol g z| ≤ √(Real.pi / 2) * M := by
  have hg_int : Integrable g (gaussianReal 0 1) := Integrable.of_bound hg.aestronglyMeasurable M
    (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hM u)
  have hpdf_int : Integrable (fun u ↦ g u * gaussianPDFReal 0 1 u) volume :=
    ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero).mp hg_int).congr (ae_of_all _ fun _ ↦ by simp [mul_comm])
  have hmean : (∫ w, g w ∂gaussianReal 0 1) = ∫ u, g u * gaussianPDFReal 0 1 u := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [mul_comm])
  have hsplit_lhs :
      (∫ u in Iic z, (g u - ∫ w, g w ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u) =
        stdNormTail z * (∫ u in Iic z, g u * gaussianPDFReal 0 1 u) -
          stdNormCdf z * (∫ u in Ioi z, g u * gaussianPDFReal 0 1 u) := by
    have htot := integral_add_compl (s := Iic z) measurableSet_Iic hpdf_int; rw [compl_Iic] at htot
    rw [setIntegral_congr_fun measurableSet_Iic fun u _ ↦ sub_mul _ _ _, integral_sub
      hpdf_int.integrableOn ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn,
      integral_const_mul, hmean, ← htot]
    have h2 : stdNormTail z = 1 - stdNormCdf z := by linarith [stdNormCdf_add_stdNormTail z]
    dsimp only [stdNormCdf, stdNormTail] at h2 ⊢; rw [h2]; ring
  have habs_set : ∀ (s : Set ℝ) (hs : MeasurableSet s),
      |∫ u in s, g u * gaussianPDFReal 0 1 u| ≤ M * ∫ u in s, gaussianPDFReal 0 1 u := fun s hs ↦ by
    rw [← integral_const_mul]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hpdf_int.norm.integrableOn
        ((integrable_gaussianPDFReal 0 1).const_mul M).integrableOn hs fun u _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
    exact mul_le_mul_of_nonneg_right (hM u) (gaussianPDFReal_nonneg 0 1 u)
  have habs_num :
      |∫ u in Iic z, (g u - ∫ w, g w ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u| ≤
        2 * M * stdNormCdf z * stdNormTail z := by
    rw [hsplit_lhs]
    have h1 := habs_set (Iic z) measurableSet_Iic; have h2 := habs_set (Ioi z) measurableSet_Ioi
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (stdNormTail_nonneg z), abs_of_nonneg (stdNormCdf_nonneg z)]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 (stdNormTail_nonneg z))
      (mul_le_mul_of_nonneg_left h2 (stdNormCdf_nonneg z))).trans_eq
      (by dsimp only [stdNormCdf, stdNormTail]; ring)
  have hpdf_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have hsqrt_id : √(2 * Real.pi) / 2 = √(Real.pi / 2) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [h2]; exact Real.sq_sqrt zero_le_two
  rw [normalSteinSol_eq_inv_gaussianPDFReal_mul_integral, abs_mul,
    abs_of_pos (inv_pos.mpr hpdf_pos)]
  have hbound : (gaussianPDFReal 0 1 z)⁻¹ *
      |∫ u in Iic z, (g u - ∫ w, g w ∂gaussianReal 0 1) * gaussianPDFReal 0 1 u| ≤
      (gaussianPDFReal 0 1 z)⁻¹ * (M / 2 * Real.exp (-(z ^ 2 / 2))) := by
    have h4 := four_mul_stdNormCdf_mul_stdNormTail_le_exp z
    have hinv_nn : 0 ≤ (gaussianPDFReal 0 1 z)⁻¹ := (inv_pos.mpr hpdf_pos).le
    have hprod : 2 * M * stdNormCdf z * stdNormTail z ≤ M / 2 * Real.exp (-(z ^ 2 / 2)) := by
      nlinarith [mul_nonneg (stdNormCdf_nonneg z) (stdNormTail_nonneg z)]
    exact mul_le_mul_of_nonneg_left (habs_num.trans hprod) hinv_nn
  refine hbound.trans_eq ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv, inv_inv, Real.exp_neg, inv_inv,
    ← hsqrt_id]
  have hexp : Real.exp (z ^ 2 / 2) * (Real.exp (z ^ 2 / 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.exp_ne_zero _)
  linear_combination (√(2 * Real.pi) * (M / 2)) * hexp

private lemma integrable_exp_neg_half_sq :
    Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) volume :=
  (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)).congr
    (ae_of_all _ fun _ ↦ by ring_nf)

private lemma integrable_mul_exp_neg_half_sq :
    Integrable (fun u : ℝ ↦ u * Real.exp (-(u ^ 2 / 2))) volume :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_rfl))).const_mul (√(2 * Real.pi)) |>.congr
    (ae_of_all _ fun u ↦ by
      have hc : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [id_eq]; rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one]
      field_simp [hc])

private lemma setIntegral_Ioi_mul_exp_neg_half_sq (z : ℝ) :
    (∫ u in Ioi z, u * Real.exp (-(u ^ 2 / 2))) = Real.exp (-(z ^ 2 / 2)) := by
  have hc : (√(2 * Real.pi))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have h := setIntegral_Ioi_mul_gaussianPDFReal z
  have hrew : (∫ u in Ioi z, u * gaussianPDFReal 0 1 u) =
      (√(2 * Real.pi))⁻¹ * ∫ u in Ioi z, u * Real.exp (-(u ^ 2 / 2)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  rw [hrew, TauCeti.Probability.gaussianPDFReal_zero_one] at h; exact mul_left_cancel₀ hc h

private lemma normalSteinSol_comp_neg {g : ℝ → ℝ} (hg : Integrable g (gaussianReal 0 1)) (z : ℝ) :
    normalSteinSol (fun u ↦ g (-u)) (-z) = -normalSteinSol g z := by
  have hmap := ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1); rw [neg_zero] at hmap
  have hmean : (∫ w, g (-w) ∂gaussianReal 0 1) = ∫ w, g w ∂gaussianReal 0 1 := by
    have hmeas : AEStronglyMeasurable g ((gaussianReal 0 1).map Neg.neg) := by
      rw [hmap]; exact hg.aestronglyMeasurable
    conv_rhs => rw [← hmap, integral_map measurable_neg.aemeasurable hmeas]
  rw [normalSteinSol_apply, normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hg, hmean, neg_sq]
  have hrefl := integral_comp_neg_Ioi z
    (fun u ↦ (g (-u) - ∫ w, g w ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2)))
  simp only [neg_neg, neg_sq] at hrefl; rw [← hrefl]; ring

private lemma abs_sub_integral_le_of_lipschitzWith {g : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L g) (u : ℝ) :
    |g u - ∫ w, g w ∂gaussianReal 0 1| ≤ (L : ℝ) * (|u| + 1) := by
  have hg_int := integrable_gaussianReal_of_lipschitzWith hL 0 1
  have habs_int := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hsqrt_le : √(2 / Real.pi) ≤ 1 :=
    (Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr Real.two_le_pi)).trans_eq Real.sqrt_one
  rw [show g u - ∫ w, g w ∂gaussianReal 0 1 = ∫ w, (g u - g w) ∂gaussianReal 0 1 by
    rw [integral_sub (integrable_const _) hg_int, integral_const]; simp]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    ((integral_mono ((integrable_const (g u)).sub hg_int).norm
      (((integrable_const |u|).add habs_int).const_mul (L : ℝ)) fun w ↦ ?_).trans ?_)
  · rw [Real.norm_eq_abs]; have hlip := hL.dist_le_mul u w; rw [Real.dist_eq, Real.dist_eq] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (abs_sub u w) L.coe_nonneg)
  · have habs := TauCeti.Probability.integral_abs_gaussianReal 1
    simp only [NNReal.coe_one, Pi.add_apply] at habs ⊢
    rw [integral_const_mul, integral_add (integrable_const _) habs_int, habs]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg

private lemma integrable_sub_mul_exp_neg_half_sq {g : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L g) :
    Integrable (fun u ↦ (g u - ∫ w, g w ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))) volume := by
  have hdom0 : Integrable (fun u ↦ (L : ℝ) * (|u| + 1) * Real.exp (-(u ^ 2 / 2))) :=
    ((integrable_mul_exp_neg_half_sq.norm.add integrable_exp_neg_half_sq).const_mul (L : ℝ)).congr
      (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]; ring)
  refine hdom0.mono' (((hL.continuous.sub continuous_const).mul (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_sub_integral_le_of_lipschitzWith hL u) (Real.exp_pos _).le

private lemma abs_normalSteinSol_le_of_lipschitzWith_of_nonneg {g : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L g) {z : ℝ} (hz : 0 ≤ z) : |normalSteinSol g z| ≤ 3 * (L : ℝ) := by
  have hsqrt_le : √(Real.pi / 2) ≤ 2 :=
    (Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])).trans_eq
      ((Real.sqrt_sq zero_le_two).trans (by norm_num))
  have hdom : Integrable (fun u ↦ (L : ℝ) * (u * Real.exp (-(u ^ 2 / 2)) +
      Real.exp (-(u ^ 2 / 2)))) :=
    (integrable_mul_exp_neg_half_sq.add integrable_exp_neg_half_sq).const_mul (L : ℝ)
  have hset : |∫ u in Ioi z, (g u - ∫ w, g w ∂gaussianReal 0 1) * Real.exp (-(u ^ 2 / 2))| ≤
      (L : ℝ) * (Real.exp (-(z ^ 2 / 2)) + ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (integrable_sub_mul_exp_neg_half_sq hL).norm.integrableOn
        hdom.integrableOn measurableSet_Ioi fun u (hu : z < u) ↦ ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := abs_sub_integral_le_of_lipschitzWith hL u
      rw [abs_of_pos (hz.trans_lt hu)] at h1; nlinarith [Real.exp_pos (-(u ^ 2 / 2))]
    · rw [integral_const_mul, integral_add integrable_mul_exp_neg_half_sq.integrableOn
        integrable_exp_neg_half_sq.integrableOn, setIntegral_Ioi_mul_exp_neg_half_sq]
  rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi
    (integrable_gaussianReal_of_lipschitzWith hL 0 1), abs_mul, abs_neg,
    abs_of_pos (Real.exp_pos _)]
  have hexp1 : Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have htail := exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two hz
  have hmul := mul_le_mul_of_nonneg_left hset (Real.exp_pos (z ^ 2 / 2)).le
  nlinarith [L.coe_nonneg]

/-- Uniform $L^\infty$ bound `|normalSteinSol g z| ≤ 3 * L` for every `L`-Lipschitz `g : ℝ → ℝ`. -/
theorem abs_normalSteinSol_le_of_lipschitzWith {g : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L g) (z : ℝ) : |normalSteinSol g z| ≤ 3 * (L : ℝ) := by
  rcases le_or_gt 0 z with hz | hz
  · exact abs_normalSteinSol_le_of_lipschitzWith_of_nonneg hL hz
  · have hL_neg : LipschitzWith L (fun u ↦ g (-u)) := by
      simpa [Function.comp_def] using hL.comp LipschitzWith.id.neg
    have h1 := abs_normalSteinSol_le_of_lipschitzWith_of_nonneg hL_neg (neg_nonneg.mpr hz.le)
    rwa [normalSteinSol_comp_neg (integrable_gaussianReal_of_lipschitzWith hL 0 1) z, abs_neg] at h1

private lemma one_sub_mul_exp_setIntegral_Ioi_le {z : ℝ} (hz : 0 < z) :
    1 - z * Real.exp (z ^ 2 / 2) * (∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) ≤ 1 / (z ^ 2 + 1) := by
  let F : ℝ → ℝ := fun u ↦ -u⁻¹ * Real.exp (-(u ^ 2 / 2))
  let F' : ℝ → ℝ := fun u ↦ (1 + u⁻¹ ^ 2) * Real.exp (-(u ^ 2 / 2))
  have hF_deriv : ∀ u ∈ Ici z, HasDerivAt F (F' u) u := fun u (hu : z ≤ u) ↦ by
    have hu_ne : u ≠ 0 := (hz.trans_le hu).ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ -s⁻¹) (u⁻¹ ^ 2) u := by
      refine (hasDerivAt_inv hu_ne).neg.congr_deriv ?_; field_simp [hu_ne]
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / 2))) (-u * Real.exp (-(u ^ 2 / 2))) u :=
      by convert ((((hasDerivAt_pow 2 u).div_const 2).fun_neg).exp) using 1; norm_num; ring
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [F']
    linear_combination Real.exp (-(u ^ 2 / 2)) * (inv_mul_cancel₀ hu_ne)
  have hF_lim : Tendsto F atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_exp_neg_half_sq.const_mul (-z⁻¹)) tendsto_const_nhds
      ((eventually_ge_atTop z).mono fun u hu ↦ by
        dsimp only [F]
        linarith [mul_le_mul_of_nonneg_right (inv_anti₀ hz hu) (Real.exp_pos (-(u ^ 2 / 2))).le])
      ((eventually_ge_atTop z).mono fun u hu ↦ by
        dsimp only [F]
        linarith [mul_nonneg (inv_nonneg.mpr (hz.trans_le hu).le) (Real.exp_pos (-(u ^ 2 / 2))).le])
  have hF'_le : ∀ u ∈ Ioi z, F' u ≤ (1 + z⁻¹ ^ 2) * Real.exp (-(u ^ 2 / 2)) :=
    fun u (hu : z < u) ↦ by
      dsimp only [F']; have hinv := inv_anti₀ hz hu.le
      exact mul_le_mul_of_nonneg_right (by nlinarith [inv_nonneg.mpr (hz.trans hu).le])
        (Real.exp_pos _).le
  have hF'_int : IntegrableOn F' (Ioi z) :=
    (integrable_exp_neg_half_sq.const_mul (1 + z⁻¹ ^ 2)).integrableOn.mono'
      (((measurable_const.add (measurable_id.inv.pow_const 2)).mul
        (by fun_prop)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
        exact hF'_le u hu)
  have hmono : z⁻¹ * Real.exp (-(z ^ 2 / 2)) ≤
      (1 + z⁻¹ ^ 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)) := by
    have h := setIntegral_mono_on hF'_int
      (integrable_exp_neg_half_sq.const_mul (1 + z⁻¹ ^ 2)).integrableOn measurableSet_Ioi hF'_le
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
      (fun u _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) hF_lim, integral_const_mul] at h
    dsimp only [F] at h; linarith
  have hz2_pos : 0 < z ^ 2 + 1 := by positivity
  have hexp1 : Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv2 : z ^ 2 * z⁻¹ ^ 2 = 1 := by field_simp [hz.ne']
  have h2 := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ z ^ 2 * Real.exp (z ^ 2 / 2))
  have h3 : z ≤ (z ^ 2 + 1) * (Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) := by
    have hl : z ^ 2 * Real.exp (z ^ 2 / 2) * (z⁻¹ * Real.exp (-(z ^ 2 / 2))) = z := by
      calc z ^ 2 * Real.exp (z ^ 2 / 2) * (z⁻¹ * Real.exp (-(z ^ 2 / 2)))
          = (z * z⁻¹) * z * (Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2 / 2))) := by ring
        _ = z := by rw [mul_inv_cancel₀ hz.ne', hexp1]; ring
    have hr : z ^ 2 * Real.exp (z ^ 2 / 2) *
        ((1 + z⁻¹ ^ 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) =
        (z ^ 2 + 1) * (Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) := by
      linear_combination (Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) * hinv2
    linarith
  have h5 : z / (z ^ 2 + 1) ≤ Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)) :=
    (div_le_iff₀ hz2_pos).mpr (h3.trans_eq (mul_comm _ _))
  have h6 : z ^ 2 / (z ^ 2 + 1) ≤
      z * Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)) := by
    linarith [mul_le_mul_of_nonneg_left h5 hz.le,
      show z ^ 2 / (z ^ 2 + 1) = z * (z / (z ^ 2 + 1)) by ring]
  have h7 : 1 - z ^ 2 / (z ^ 2 + 1) = 1 / (z ^ 2 + 1) := by field_simp [hz2_pos.ne']; ring
  linarith

private lemma abs_deriv_normalSteinSol_le_of_lipschitzWith_of_one_lt {g : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L g) {z : ℝ} (hz : 1 < z) : |deriv (normalSteinSol g) z| ≤ 5 * (L : ℝ) := by
  have hz_pos : 0 < z := zero_lt_one.trans hz
  have hg_int := integrable_gaussianReal_of_lipschitzWith hL 0 1
  rw [deriv_normalSteinSol hL.continuous hg_int]
  set c : ℝ := ∫ w, g w ∂gaussianReal 0 1
  set T : ℝ := Real.exp (z ^ 2 / 2) * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))
  have h1_sub_zT_nn : 0 ≤ 1 - z * T := by
    dsimp only [T]; linarith [mul_exp_setIntegral_Ioi_exp_neg_half_sq_le_one z]
  have h1_sub_zT_le : 1 - z * T ≤ 1 / (z ^ 2 + 1) := by
    dsimp only [T]; linarith [one_sub_mul_exp_setIntegral_Ioi_le hz_pos]
  have hi1 : Integrable (fun u ↦ (g u - g z) * Real.exp (-(u ^ 2 / 2))) := by
    have hdom0 : Integrable (fun u ↦ (L : ℝ) * (|u| + |z|) * Real.exp (-(u ^ 2 / 2))) :=
      ((integrable_mul_exp_neg_half_sq.norm.add
        (integrable_exp_neg_half_sq.const_mul |z|)).const_mul (L : ℝ)).congr
        (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs]; ring)
    refine hdom0.mono' (((hL.continuous.sub continuous_const).mul
      (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hlip := hL.dist_le_mul u z; rw [Real.dist_eq, Real.dist_eq] at hlip
    exact mul_le_mul_of_nonneg_right
      (hlip.trans (mul_le_mul_of_nonneg_left (abs_sub u z) L.coe_nonneg)) (Real.exp_pos _).le
  have hint_split : (∫ u in Ioi z, (g u - c) * Real.exp (-(u ^ 2 / 2))) =
      (∫ u in Ioi z, (g u - g z) * Real.exp (-(u ^ 2 / 2))) +
        (g z - c) * (∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) := by
    rw [← integral_const_mul,
      ← integral_add hi1.integrableOn (integrable_exp_neg_half_sq.const_mul _).integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  have hrem : |∫ u in Ioi z, (g u - g z) * Real.exp (-(u ^ 2 / 2))| ≤
      (L : ℝ) * (Real.exp (-(z ^ 2 / 2)) - z * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2))) := by
    have hdom : Integrable (fun u ↦
        (L : ℝ) * (u * Real.exp (-(u ^ 2 / 2)) - z * Real.exp (-(u ^ 2 / 2)))) :=
      (integrable_mul_exp_neg_half_sq.sub
        (integrable_exp_neg_half_sq.const_mul z)).const_mul (L : ℝ)
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hi1.norm.integrableOn hdom.integrableOn measurableSet_Ioi
        fun u (hu : z < u) ↦ ?_).trans_eq ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlip := hL.dist_le_mul u z
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hu)] at hlip
      nlinarith [Real.exp_pos (-(u ^ 2 / 2))]
    · rw [integral_const_mul, integral_sub integrable_mul_exp_neg_half_sq.integrableOn
        (integrable_exp_neg_half_sq.const_mul z).integrableOn,
        setIntegral_Ioi_mul_exp_neg_half_sq, integral_const_mul]
  have hexp1 : Real.exp (z ^ 2 / 2) * Real.exp (-(z ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrew : z * normalSteinSol g z + (g z - c) =
      -z * Real.exp (z ^ 2 / 2) * (∫ u in Ioi z, (g u - g z) * Real.exp (-(u ^ 2 / 2))) +
        (g z - c) * (1 - z * T) := by
    rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hg_int, hint_split]; dsimp only [T, c]; ring
  have hgzc : |g z - c| ≤ (L : ℝ) * (z + 1) := by
    have := abs_sub_integral_le_of_lipschitzWith hL z; rwa [abs_of_pos hz_pos] at this
  have hrat : (2 * z + 1) * (1 / (z ^ 2 + 1)) ≤ 5 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * z - 1)]
  rw [hrew]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hz_pos, abs_of_pos (Real.exp_pos _),
    abs_mul, abs_of_nonneg h1_sub_zT_nn]
  have hstep1 : z * Real.exp (z ^ 2 / 2) *
      |∫ u in Ioi z, (g u - g z) * Real.exp (-(u ^ 2 / 2))| + |g z - c| * (1 - z * T) ≤
      (L : ℝ) * (2 * z + 1) * (1 - z * T) := by
    have h1 := mul_le_mul_of_nonneg_left hrem (mul_nonneg hz_pos.le (Real.exp_pos (z ^ 2 / 2)).le)
    have h2 := mul_le_mul_of_nonneg_right hgzc h1_sub_zT_nn
    have h1_eq : z * Real.exp (z ^ 2 / 2) *
        ((L : ℝ) * (Real.exp (-(z ^ 2 / 2)) - z * ∫ u in Ioi z, Real.exp (-(u ^ 2 / 2)))) =
        (L : ℝ) * z * (1 - z * T) := by dsimp only [T]; linear_combination (L : ℝ) * z * hexp1
    linarith [h1, h2, h1_eq]
  have hstep2 : (L : ℝ) * (2 * z + 1) * (1 - z * T) ≤ (L : ℝ) * (2 * z + 1) * (1 / (z ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left h1_sub_zT_le (by positivity)
  nlinarith [L.coe_nonneg]

/-- Uniform derivative bound `|deriv (normalSteinSol g) z| ≤ 5 * L` for `L`-Lipschitz `g`. -/
theorem abs_deriv_normalSteinSol_le_of_lipschitzWith {g : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L g) (z : ℝ) : |deriv (normalSteinSol g) z| ≤ 5 * (L : ℝ) := by
  rcases le_or_gt |z| 1 with hz1 | hz1
  · have hg_int := integrable_gaussianReal_of_lipschitzWith hL 0 1
    rw [deriv_normalSteinSol hL.continuous hg_int]
    have h2 : |g z - ∫ w, g w ∂gaussianReal 0 1| ≤ (L : ℝ) * (1 + 1) :=
      (abs_sub_integral_le_of_lipschitzWith hL z).trans
        (mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg)
    have h1 : |z * normalSteinSol g z| ≤ 1 * (3 * (L : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul hz1 (abs_normalSteinSol_le_of_lipschitzWith hL z) (abs_nonneg _) zero_le_one
    linarith [abs_add_le (z * normalSteinSol g z) (g z - ∫ w, g w ∂gaussianReal 0 1)]
  · rcases le_or_gt z 0 with hz | hz
    · have hz_gt : 1 < -z := by linarith [abs_of_nonpos hz]
      have hL_neg : LipschitzWith L (fun u ↦ g (-u)) := by
        simpa [Function.comp_def] using hL.comp LipschitzWith.id.neg
      have hg_int := integrable_gaussianReal_of_lipschitzWith hL 0 1
      have hd1 : HasDerivAt (fun x ↦ normalSteinSol (fun u ↦ g (-u)) (-x))
          (-deriv (normalSteinSol (fun u ↦ g (-u))) (-z)) z := by
        simpa [Function.comp_def] using (hasDerivAt_deriv_iff.mpr
          (differentiable_normalSteinSol hL_neg.continuous
            (integrable_gaussianReal_of_lipschitzWith hL_neg 0 1) (-z))).comp z
          (hasDerivAt_neg z)
      have hd2 : HasDerivAt (fun x ↦ -normalSteinSol g x) (-deriv (normalSteinSol g) z) z :=
        (hasDerivAt_deriv_iff.mpr (differentiable_normalSteinSol hL.continuous hg_int z)).neg
      rw [show (fun x ↦ normalSteinSol (fun u ↦ g (-u)) (-x)) =
        fun x ↦ -normalSteinSol g x from funext (normalSteinSol_comp_neg hg_int)] at hd1
      have hderiv_eq : deriv (normalSteinSol (fun u ↦ g (-u))) (-z) =
          deriv (normalSteinSol g) z := by linarith [hd1.unique hd2]
      rw [← hderiv_eq]; exact abs_deriv_normalSteinSol_le_of_lipschitzWith_of_one_lt hL_neg hz_gt
    · rw [abs_of_pos hz] at hz1
      exact abs_deriv_normalSteinSol_le_of_lipschitzWith_of_one_lt hL hz1

end UnivariateSteinBounds

/-! ### 2. Two-Dimensional Stein Solution and Derivative Bounds -/

section TwoDimSteinSolution

/-- Canonical solution
$f_\ell(x_1, x_2) = \sigma_1^{-1} f_{\ell(\sigma_1 \cdot, x_2)}(x_1 / \sigma_1)$
to the two-dimensional Stein equation $\mathcal{N} f(x_1, x_2) = \ell(x_1, x_2) -
\mathbb{E}[\ell(X_1, x_2)]$ for $X_1 \sim \mathcal{N}(0, \sigma_1^2)$. -/
noncomputable def steinTwoDimSol (σ₁ : ℝ) (ℓ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  σ₁⁻¹ * ProbabilityTheory.normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂) (x₁ / σ₁)

/-- Definitional expansion of `steinTwoDimSol`. -/
lemma steinTwoDimSol_def (σ₁ : ℝ) (ℓ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    steinTwoDimSol σ₁ ℓ x₁ x₂ =
      σ₁⁻¹ * ProbabilityTheory.normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂) (x₁ / σ₁) := rfl

/-- Pointwise evaluation of `steinTwoDimSol`. -/
@[simp] theorem steinTwoDimSol_apply (σ₁ : ℝ) (ℓ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    steinTwoDimSol σ₁ ℓ x₁ x₂ =
      σ₁⁻¹ * ProbabilityTheory.normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂) (x₁ / σ₁) := rfl

private lemma lipschitzWith_one_fst_of_contDiff {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1) (x₂ : ℝ) :
    LipschitzWith 1 (fun u ↦ ℓ u x₂) :=
  lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hℓ.differentiable (by norm_num)).differentiableAt.comp u
      (differentiableAt_id.prodMk (differentiableAt_const x₂)))
    (fun u ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]; exact hd1 u x₂)

private lemma lipschitzWith_scaled_fst {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1) (x₂ : ℝ) :
    LipschitzWith σ₁.toNNReal (fun z ↦ ℓ (σ₁ * z) x₂) := by
  have hmul : LipschitzWith σ₁.toNNReal (fun z : ℝ ↦ σ₁ * z) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal σ₁ hσ.le, ← mul_sub, abs_mul, abs_of_pos hσ]
  simpa [Function.comp_def] using (lipschitzWith_one_fst_of_contDiff hℓ hd1 x₂).comp hmul

private lemma hasDerivAt_fst_steinTwoDimSol {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1) (x₁ x₂ : ℝ) :
    HasDerivAt (fun u ↦ steinTwoDimSol σ₁ ℓ u x₂)
      (σ₁⁻¹ ^ 2 * deriv (normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂)) (x₁ / σ₁)) x₁ := by
  have hd_ns := (contDiff_one_normalSteinSol_of_lipschitzWith
    (lipschitzWith_scaled_fst hσ hℓ hd1 x₂)).differentiable one_ne_zero (x₁ / σ₁)
  have hd_div : HasDerivAt (fun u : ℝ ↦ u / σ₁) σ₁⁻¹ x₁ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x₁).mul_const σ₁⁻¹
  refine (((hasDerivAt_deriv_iff.mpr hd_ns).comp x₁ hd_div).const_mul σ₁⁻¹).congr_deriv ?_; ring

/-- The canonical two-dimensional Stein solution `steinTwoDimSol σ₁ ℓ` satisfies the Stein PDE
`steinTwoDimOp σ₁ (steinTwoDimSol σ₁ ℓ) x₁ x₂ = ℓ x₁ x₂ - ∫ z, ℓ z x₂ ∂(gaussianReal 0 v)`. -/
theorem steinTwoDimOp_steinTwoDimSol {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1) (x₁ x₂ : ℝ) :
    steinTwoDimOp σ₁ (steinTwoDimSol σ₁ ℓ) x₁ x₂ =
      ℓ x₁ x₂ - ∫ z, ℓ z x₂ ∂(gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) := by
  have hode := normalSteinOp_normalSteinSol_of_lipschitzWith
    (lipschitzWith_scaled_fst hσ hℓ hd1 x₂) (x₁ / σ₁)
  rw [normalSteinOp_apply] at hode
  rw [steinTwoDimOp_apply, (hasDerivAt_fst_steinTwoDimSol hσ hℓ hd1 x₁ x₂).deriv,
    steinTwoDimSol_apply]
  have hcancel : σ₁ ^ 2 * (σ₁⁻¹ ^ 2 * deriv (normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂)) (x₁ / σ₁)) -
      x₁ * (σ₁⁻¹ * normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂) (x₁ / σ₁)) =
      deriv (normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂)) (x₁ / σ₁) -
        (x₁ / σ₁) * normalSteinSol (fun z ↦ ℓ (σ₁ * z) x₂) (x₁ / σ₁) := by field_simp [hσ.ne']
  rw [hcancel, hode, mul_div_cancel₀ _ hσ.ne']; congr 1
  have hmap : (gaussianReal 0 1).map (σ₁ * ·) = gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul]; congr 1
    · exact mul_zero σ₁
    · exact Subtype.ext (mul_one _)
  rw [← hmap, integral_map (measurable_const_mul σ₁).aemeasurable
    (lipschitzWith_one_fst_of_contDiff hℓ hd1 x₂).continuous.aestronglyMeasurable]

/-- Uniform $L^\infty$ bound `|steinTwoDimSol σ₁ ℓ x₁ x₂| ≤ 3` for Malliavin integration. -/
theorem abs_steinTwoDimSol_le {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1) (x₁ x₂ : ℝ) :
    |steinTwoDimSol σ₁ ℓ x₁ x₂| ≤ 3 := by
  rw [steinTwoDimSol_apply, abs_mul, abs_of_pos (inv_pos.mpr hσ)]
  have h1 := mul_le_mul_of_nonneg_left
    (abs_normalSteinSol_le_of_lipschitzWith (lipschitzWith_scaled_fst hσ hℓ hd1 x₂) (x₁ / σ₁))
    (inv_pos.mpr hσ).le
  rw [Real.coe_toNNReal σ₁ hσ.le] at h1; exact h1.trans_eq (by field_simp [hσ.ne'])

/-- Uniform first partial derivative bound
`|∂_{x₁} steinTwoDimSol σ₁ ℓ x₁ x₂| ≤ 5 * σ₁⁻¹`. -/
theorem abs_deriv_fst_steinTwoDimSol_le {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1) (x₁ x₂ : ℝ) :
    |deriv (fun u ↦ steinTwoDimSol σ₁ ℓ u x₂) x₁| ≤ 5 * σ₁⁻¹ := by
  rw [(hasDerivAt_fst_steinTwoDimSol hσ hℓ hd1 x₁ x₂).deriv, abs_mul,
    abs_of_nonneg (sq_nonneg σ₁⁻¹)]
  have h1 := mul_le_mul_of_nonneg_left
    (abs_deriv_normalSteinSol_le_of_lipschitzWith (lipschitzWith_scaled_fst hσ hℓ hd1 x₂) (x₁ / σ₁))
    (sq_nonneg σ₁⁻¹)
  rw [Real.coe_toNNReal σ₁ hσ.le] at h1; exact h1.trans_eq (by field_simp [hσ.ne'])

private lemma contDiff_one_snd_deriv {ℓ : ℝ → ℝ → ℝ} (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ)) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ℓ p.1 y) p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ℓ p.1 y) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry ℓ) p ((0 : ℝ), (1 : ℝ)) := by
    ext p; have hp : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (((hℓ.differentiable (by norm_num)).differentiableAt (x := p)).hasFDerivAt.comp_hasDerivAt
      p.2 hp).deriv
  rw [heq]; exact (contDiff_succ_iff_fderiv.mp hℓ).2.2.clm_apply contDiff_const

/-- Exact derivative of `y ↦ steinTwoDimSol σ₁ ℓ x₁ y` with respect to the second coordinate. -/
theorem hasDerivAt_snd_steinTwoDimSol {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1)
    (hd2 : ∀ x₁ x₂ : ℝ, |deriv (fun y ↦ ℓ x₁ y) x₂| ≤ 1) (x₁ x₂ : ℝ) :
    HasDerivAt (fun y ↦ steinTwoDimSol σ₁ ℓ x₁ y)
      (σ₁⁻¹ * normalSteinSol (fun z ↦ deriv (fun y ↦ ℓ (σ₁ * z) y) x₂) (x₁ / σ₁)) x₂ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let d2l : ℝ → ℝ → ℝ := fun u y ↦ deriv (fun s ↦ ℓ u s) y
  have hd2_cont : Continuous (Function.uncurry d2l) := (contDiff_one_snd_deriv hℓ).continuous
  have hdiff_ℓ : ∀ w y : ℝ, HasDerivAt (fun s ↦ ℓ (σ₁ * w) s) (d2l (σ₁ * w) y) y := fun w y ↦
    hasDerivAt_deriv_iff.mpr ((hℓ.differentiable (by norm_num)).differentiableAt.comp y
      ((differentiableAt_const (σ₁ * w)).prodMk differentiableAt_id))
  have hmean_deriv : ∀ y : ℝ, HasDerivAt (fun s ↦ ∫ w, ℓ (σ₁ * w) s ∂γ)
      (∫ w, d2l (σ₁ * w) y ∂γ) y := fun y ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (sub_one_lt y) (lt_add_one y))
      (Eventually.of_forall fun s ↦
        (lipschitzWith_scaled_fst hσ hℓ hd1 s).continuous.aestronglyMeasurable)
      (integrable_gaussianReal_of_lipschitzWith (lipschitzWith_scaled_fst hσ hℓ hd1 y) 0 1)
      ((hd2_cont.comp ((continuous_const.mul continuous_id).prodMk
        continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun w s _ ↦ by rw [Real.norm_eq_abs]; exact hd2 (σ₁ * w) s)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun w s _ ↦ hdiff_ℓ w s)).2
  let F : ℝ → ℝ → ℝ := fun s u ↦ (Iic (x₁ / σ₁)).indicator
    (fun u ↦ (ℓ (σ₁ * u) s - ∫ w, ℓ (σ₁ * w) s ∂γ) * Real.exp (-(u ^ 2 / 2))) u
  let F' : ℝ → ℝ → ℝ := fun s u ↦ (Iic (x₁ / σ₁)).indicator
    (fun u ↦ (d2l (σ₁ * u) s - ∫ w, d2l (σ₁ * w) s ∂γ) * Real.exp (-(u ^ 2 / 2))) u
  have hF_int : ∀ s : ℝ, Integrable (F s) volume := fun s ↦
    (integrable_indicator_iff measurableSet_Iic).mpr
      (integrable_sub_mul_exp_neg_half_sq (lipschitzWith_scaled_fst hσ hℓ hd1 s)).integrableOn
  have hF'_meas : AEStronglyMeasurable (F' x₂) volume :=
    ((((hd2_cont.comp ((continuous_const.mul continuous_id).prodMk continuous_const)).sub
      continuous_const).mul (by fun_prop)).aestronglyMeasurable).indicator measurableSet_Iic
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (sub_one_lt x₂) (lt_add_one x₂))
    (Eventually.of_forall fun s ↦ (hF_int s).aestronglyMeasurable) (hF_int x₂) hF'_meas
    (ae_of_all _ fun u s _ ↦ by
      rw [Real.norm_eq_abs]; by_cases hu : u ∈ Iic (x₁ / σ₁)
      · simp only [F', indicator_of_mem hu, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hmean_b : |∫ w, d2l (σ₁ * w) s ∂γ| ≤ 1 := by
          simpa [Real.norm_eq_abs, γ] using norm_integral_le_of_norm_le_const (ae_of_all γ fun w ↦
            show ‖d2l (σ₁ * w) s‖ ≤ 1 by rw [Real.norm_eq_abs]; exact hd2 (σ₁ * w) s)
        exact mul_le_mul_of_nonneg_right
          (by linarith [abs_sub (d2l (σ₁ * u) s) (∫ w, d2l (σ₁ * w) s ∂γ), hd2 (σ₁ * u) s])
          (Real.exp_pos _).le
      · simp only [F', indicator_of_notMem hu, abs_zero]; positivity)
    (integrable_exp_neg_half_sq.const_mul 2)
    (ae_of_all _ fun u s _ ↦ by
      by_cases hu : u ∈ Iic (x₁ / σ₁)
      · simpa [F, F', hu] using ((hdiff_ℓ u s).sub (hmean_deriv s)).mul_const _
      · simpa [F, F', hu] using hasDerivAt_const s (0 : ℝ))).2
  simp_rw [F, F', integral_indicator measurableSet_Iic] at hmain
  refine ((hmain.const_mul (Real.exp ((x₁ / σ₁) ^ 2 / 2))).const_mul σ₁⁻¹).congr_deriv ?_
  rw [normalSteinSol_apply]

/-- Sharp bound on the second partial derivative
`|∂_{x₂} steinTwoDimSol σ₁ ℓ x₁ x₂| ≤ σ₁⁻¹ * √(π / 2)` (Pimentel [Pi1], Lemma 8). -/
theorem abs_deriv_snd_steinTwoDimSol_le {σ₁ : ℝ} (hσ : 0 < σ₁) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 (Function.uncurry ℓ))
    (hd1 : ∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ u x₂) x₁| ≤ 1)
    (hd2 : ∀ x₁ x₂ : ℝ, |deriv (fun y ↦ ℓ x₁ y) x₂| ≤ 1) (x₁ x₂ : ℝ) :
    |deriv (fun y ↦ steinTwoDimSol σ₁ ℓ x₁ y) x₂| ≤ σ₁⁻¹ * √(Real.pi / 2) := by
  rw [(hasDerivAt_snd_steinTwoDimSol hσ hℓ hd1 hd2 x₁ x₂).deriv, abs_mul,
    abs_of_pos (inv_pos.mpr hσ)]
  have hcont : Continuous (fun z ↦ deriv (fun y ↦ ℓ (σ₁ * z) y) x₂) :=
    (contDiff_one_snd_deriv hℓ).continuous.comp
      ((continuous_const.mul continuous_id).prodMk continuous_const)
  simpa using mul_le_mul_of_nonneg_left
    (abs_normalSteinSol_le_sqrt_pi_div_two_of_abs_le hcont zero_le_one
      (fun z ↦ hd2 (σ₁ * z) x₂) (x₁ / σ₁))
    (inv_pos.mpr hσ).le

end TwoDimSteinSolution

/-! ### 3. Smooth Gaussian Mollification and Kantorovich–Rubinstein Bound -/

section SmoothWasserstein

/-- Two-dimensional Gaussian mollification
$\ell_\varepsilon(x) = \int_{\mathbb{R}^2} \ell(x + \varepsilon z)\,\mathrm{d}\gamma_2(z)$
with respect to `(gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
noncomputable def gaussianMollifyTwoDim (ε : ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ z : ℝ × ℝ, ℓ (x + ε • !₂[z.1, z.2]) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- Definitional expansion of `gaussianMollifyTwoDim`. -/
lemma gaussianMollifyTwoDim_def (ε : ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gaussianMollifyTwoDim ε ℓ x =
      ∫ z : ℝ × ℝ, ℓ (x + ε • !₂[z.1, z.2]) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := rfl

private lemma norm_vec2_le (z₁ z₂ : ℝ) : ‖!₂[z₁, z₂]‖ ≤ |z₁| + |z₂| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_le_sqrt
    (by nlinarith [abs_nonneg z₁, abs_nonneg z₂, sq_abs z₁, sq_abs z₂])).trans_eq
    (Real.sqrt_sq (by positivity))

private lemma continuous_vec2_prod : Continuous (fun z : ℝ × ℝ ↦ !₂[z.1, z.2]) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun z w ↦ by
    rw [dist_eq_norm, NNReal.coe_ofNat,
      show !₂[z.1, z.2] - !₂[w.1, w.2] = !₂[z.1 - w.1, z.2 - w.2] by ext i; fin_cases i <;> simp]
    have h1 : |z.1 - w.1| ≤ dist z w := Real.dist_eq z.1 w.1 ▸ le_max_left _ _
    have h2 : |z.2 - w.2| ≤ dist z w := Real.dist_eq z.2 w.2 ▸ le_max_right _ _
    linarith [norm_vec2_le (z.1 - w.1) (z.2 - w.2)]).continuous

private lemma integrable_norm_vec2_prod_gaussian :
    Integrable (fun z : ℝ × ℝ ↦ ‖!₂[z.1, z.2]‖) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (TauCeti.Probability.integrable_abs_add_abs_gaussianReal 0 0 1 1).mono'
    continuous_vec2_prod.norm.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_vec2_le z.1 z.2)

private lemma integrable_mollify_integrand {ℓ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hℓ : LipschitzWith 1 ℓ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z : ℝ × ℝ ↦ ℓ (x + ε • !₂[z.1, z.2]))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ((integrable_const |ℓ x|).add (integrable_norm_vec2_prod_gaussian.const_mul |ε|)).mono'
    (hℓ.continuous.comp (continuous_const.add
      ((continuous_const (y := ε)).smul continuous_vec2_prod))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; have hlip := hℓ.dist_le_mul (x + ε • !₂[z.1, z.2]) x
      simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        NNReal.coe_one, one_mul, Pi.add_apply] at hlip ⊢
      linarith [abs_sub_abs_le_abs_sub (ℓ (x + ε • !₂[z.1, z.2])) (ℓ x)])

/-- Gaussian mollification preserves the `1`-Lipschitz property. -/
theorem lipschitzWith_gaussianMollifyTwoDim {ℓ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hℓ : LipschitzWith 1 ℓ) (ε : ℝ) : LipschitzWith 1 (gaussianMollifyTwoDim ε ℓ) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, gaussianMollifyTwoDim_def, gaussianMollifyTwoDim_def, Real.dist_eq,
      ← integral_sub (integrable_mollify_integrand hℓ ε x) (integrable_mollify_integrand hℓ ε y)]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((integral_mono ((integrable_mollify_integrand hℓ ε x).sub
        (integrable_mollify_integrand hℓ ε y)).norm (integrable_const (dist x y))
        fun z ↦ ?_).trans_eq (by simp))
    rw [Real.norm_eq_abs, Pi.sub_apply, ← Real.dist_eq]
    simpa [dist_eq_norm] using hℓ.dist_le_mul (x + ε • !₂[z.1, z.2]) (y + ε • !₂[z.1, z.2])

/-- Uniform error bound `|gaussianMollifyTwoDim ε ℓ x - ℓ x| ≤ ε * M₁` for `0 ≤ ε`. -/
theorem abs_gaussianMollifyTwoDim_sub_le {ℓ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hℓ : LipschitzWith 1 ℓ) {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin 2)) :
    |gaussianMollifyTwoDim ε ℓ x - ℓ x| ≤
      ε * ∫ z : ℝ × ℝ, ‖!₂[z.1, z.2]‖ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hconst : ℓ x = ∫ _ : ℝ × ℝ, ℓ x ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by simp
  rw [gaussianMollifyTwoDim_def, hconst,
    ← integral_sub (integrable_mollify_integrand hℓ ε x) (integrable_const (ℓ x)),
    ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono ((integrable_mollify_integrand hℓ ε x).sub (integrable_const _)).norm
      (integrable_norm_vec2_prod_gaussian.const_mul ε) fun z ↦ ?_)
  rw [Real.norm_eq_abs, ← Real.dist_eq]
  simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε] using
    hℓ.dist_le_mul (x + ε • !₂[z.1, z.2]) x

private def hermiteWeight : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun z ↦ z | 2 => fun z ↦ z ^ 2 - 1

private lemma abs_hermiteWeight_le (k : Fin 3) (z : ℝ) : |hermiteWeight k z| ≤ 1 + |z| ^ 2 := by
  fin_cases k <;> dsimp [hermiteWeight]
  · rw [abs_one]; linarith [sq_nonneg |z|]
  · nlinarith [sq_nonneg (|z| - 1), abs_nonneg z]
  · rw [← sq_abs]
    exact (abs_sub (|z| ^ 2) 1).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_one]; ring)

private lemma integrable_hermite_linear (C A B : ℝ) :
    Integrable (fun z : ℝ ↦ C * ((1 + |z| ^ 2) * (A + B * |z|))) (gaussianReal 0 1) := by
  have h0 := ProbabilityTheory.integrable_abs_rpow_gaussianReal 0 1 le_rfl
  have h1 := ProbabilityTheory.integrable_abs_rpow_gaussianReal 0 1 zero_le_one
  have h2 := ProbabilityTheory.integrable_abs_rpow_gaussianReal 0 1 zero_le_two
  have h3 : Integrable (fun z : ℝ ↦ |z| ^ 3) (gaussianReal 0 1) := by
    simpa [Real.rpow_natCast] using
      ProbabilityTheory.integrable_abs_rpow_gaussianReal 0 1 (by norm_num : (0 : ℝ) ≤ 3)
  refine ((((h0.const_mul (C * A)).add (h1.const_mul (C * B))).add
    (h2.const_mul (C * A))).add (h3.const_mul (C * B))).congr (ae_of_all _ fun _ ↦ ?_)
  simp only [Pi.add_apply, Real.rpow_zero, Real.rpow_one, Real.rpow_two]; ring

private noncomputable def convHermite (P : ℝ) (k : Fin 3) (φ : ℝ → ℝ) (m : ℝ) : ℝ :=
  ∫ z : ℝ, hermiteWeight k z * φ (m + √P * z) ∂gaussianReal 0 1

private lemma integrable_convHermite_of_linear (P : ℝ) (k : Fin 3)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : ℝ, |φ x| ≤ A + B * |x|) (m : ℝ) :
    Integrable (fun z : ℝ ↦ hermiteWeight k z * φ (m + √P * z)) (gaussianReal 0 1) := by
  have hc : Continuous (hermiteWeight k) := by fin_cases k <;> dsimp [hermiteWeight] <;> fun_prop
  refine (integrable_hermite_linear 1 (A + B * |m|) (B * √P)).mono'
    ((hc.mul (hφ.comp (by fun_prop))).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, one_mul]
  have habs : |m + √P * z| ≤ |m| + √P * |z| :=
    (abs_add_le m (√P * z)).trans (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg P)])
  exact mul_le_mul (abs_hermiteWeight_le k z)
    (by nlinarith [h (m + √P * z), hB, Real.sqrt_nonneg P]) (abs_nonneg _) (by positivity)

private lemma abs_convHermite_le_of_linear (P : ℝ) (k : Fin 3)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ x : ℝ, |φ x| ≤ A + B * |x|) (m : ℝ) :
    |convHermite P k φ m| ≤ (A + B * |m| + 1) *
      ∫ z : ℝ, (1 + |z| ^ 2) * (1 + B * √P * |z|) ∂gaussianReal 0 1 := by
  dsimp only [convHermite]; rw [← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono (integrable_convHermite_of_linear P k hφ hB h m).norm
      (integrable_hermite_linear (A + B * |m| + 1) 1 (B * √P)) fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have habs : |m + √P * z| ≤ |m| + √P * |z| :=
    (abs_add_le m (√P * z)).trans (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg P)])
  have h0 : |φ (m + √P * z)| ≤ A + B * |m| + B * √P * |z| := by have := h (m + √P * z); nlinarith
  have h1 : |φ (m + √P * z)| ≤ (A + B * |m| + 1) * (1 + B * √P * |z|) := by
    nlinarith [show 0 ≤ (A + B * |m|) * (B * √P * |z|) by positivity]
  have h2 := mul_le_mul (abs_hermiteWeight_le k z) h1 (abs_nonneg _) (by positivity)
  linarith [show (1 + |z| ^ 2) * ((A + B * |m| + 1) * (1 + B * √P * |z|)) =
    (A + B * |m| + 1) * ((1 + |z| ^ 2) * (1 + B * √P * |z|)) by ring]

private lemma continuous_convHermite_param (P : ℝ) (k : Fin 3)
    {Φ : ℝ → ℝ → ℝ} (hΦ : Continuous (Function.uncurry Φ)) {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y x : ℝ, |Φ y x| ≤ A + B * |y| + B * |x|) :
    Continuous (fun p : ℝ × ℝ ↦ convHermite P k (Φ p.1) p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  refine continuousAt_of_dominated
    (Eventually.of_forall fun p : ℝ × ℝ ↦
      (integrable_convHermite_of_linear P k (hΦ.comp (continuous_const.prodMk continuous_id)) hB
        (fun x ↦ h p.1 x) p.2).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦ ae_of_all _ fun z ↦ ?_)
    (integrable_hermite_linear 1 (A + B * (|p₀.1| + 1) + B * (|p₀.2| + 1)) (B * √P))
    (ae_of_all _ fun z ↦ (continuous_const.mul (hΦ.comp (continuous_fst.prodMk
      (continuous_snd.add continuous_const)))).continuousAt)
  rw [Real.norm_eq_abs, abs_mul, one_mul]
  have hp1 : |p.1| ≤ |p₀.1| + 1 := by
    have : |p.1 - p₀.1| ≤ 1 := (le_max_left _ _).trans hp.le
    linarith [abs_sub_abs_le_abs_sub p.1 p₀.1]
  have hp2 : |p.2| ≤ |p₀.2| + 1 := by
    have : |p.2 - p₀.2| ≤ 1 := (le_max_right _ _).trans hp.le
    linarith [abs_sub_abs_le_abs_sub p.2 p₀.2]
  have habs : |p.2 + √P * z| ≤ |p.2| + √P * |z| :=
    (abs_add_le p.2 (√P * z)).trans (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg P)])
  exact mul_le_mul (abs_hermiteWeight_le k z)
    (by nlinarith [h p.1 (p.2 + √P * z), hB, Real.sqrt_nonneg P]) (abs_nonneg _) (by positivity)

private lemma hasDerivAt_convHermite {P : ℝ} (hP : 0 < P) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlin : ∀ x : ℝ, |φ x| ≤ A + B * |x|) (j : Fin 2) (m : ℝ) :
    HasDerivAt (convHermite P j.castSucc φ) ((√P)⁻¹ * convHermite P j.succ φ m) m := by
  have hg : HasPolyGrowth φ := ⟨A + B + 1, by positivity, 1, zero_le_one,
    fun x ↦ by rw [Real.rpow_one]; nlinarith [hlin x, abs_nonneg x]⟩
  have h0 : convHermite P 0 φ = fun u ↦ gaussianConv φ u P := by
    ext u; simp [convHermite, hermiteWeight, gaussianConv_def]
  fin_cases j
  · change HasDerivAt (convHermite P 0 φ) ((√P)⁻¹ * convHermite P 1 φ m) m
    rw [h0]; exact hasDerivAt_gaussianConv_mean hφ hg hP m
  · change HasDerivAt (convHermite P 1 φ) ((√P)⁻¹ * convHermite P 2 φ m) m
    have hd1 : (fun u ↦ deriv (gaussianConv φ · P) u) = fun u ↦ (√P)⁻¹ * convHermite P 1 φ u := by
      ext u; rw [deriv_gaussianConv_mean hφ hg hP u]; rfl
    have hd2 := hasDerivAt_deriv_gaussianConv_mean hφ hg hP m
    rw [hd1] at hd2; have hsp : √P ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
    refine ((hd2.const_mul (√P)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; field_simp [hsp])).congr_deriv ?_
    have hsq : √P * P⁻¹ = (√P)⁻¹ := by
      calc √P * P⁻¹ = √P * (√P * √P)⁻¹ := by rw [Real.mul_self_sqrt hP.le]
        _ = (√P)⁻¹ := by field_simp [hsp]
    change √P * (P⁻¹ * convHermite P 2 φ m) = (√P)⁻¹ * convHermite P 2 φ m
    linear_combination (convHermite P 2 φ m) * hsq

private lemma hasFDerivAt_of_continuous_partials {g g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hd₁ : ∀ a b : ℝ, HasDerivAt (fun x ↦ g (x, b)) (g₁ (a, b)) a)
    (hd₂ : ∀ a b : ℝ, HasDerivAt (fun y ↦ g (a, y)) (g₂ (a, b)) b) (p : ℝ × ℝ) :
    HasFDerivAt g
      (g₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hmvt : ∀ (f f' : ℝ → ℝ) (c x₀ d r : ℝ), (∀ u, HasDerivAt f (f' u) u) →
      (∀ u, |u - x₀| ≤ |d| → |f' u - c| ≤ r) → |f (x₀ + d) - f x₀ - c * d| ≤ r * |d| := by
    intro f f' c x₀ d r hd hb
    have h := (convex_closedBall x₀ |d|).norm_image_sub_le_of_norm_deriv_le (x := x₀) (y := x₀ + d)
      (fun u _ ↦ ((hd u).sub (hasDerivAt_mul_const c)).differentiableAt)
      (fun u hu ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq] at hu
        rw [((hd u).sub (hasDerivAt_mul_const c)).deriv, Real.norm_eq_abs]; exact hb u hu)
      (Metric.mem_closedBall_self (abs_nonneg d)) (by simp [Metric.mem_closedBall])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at h
    convert h using 2; simp only [Pi.sub_apply]; ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousAt_iff.mp (hg₁.continuousAt (x := p)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.continuousAt_iff.mp (hg₂.continuousAt (x := p)) (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (lt_min hδ₁ hδ₂)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hb₁ := hmvt _ _ (g₁ p) p.1 h.1 (ε / 2) (fun u ↦ hd₁ u (p.2 + h.2)) fun u hu ↦ by
    rw [← Real.dist_eq]; refine (h₁ ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
    exact ⟨hu.trans_lt ((norm_fst_le h).trans_lt (hh.trans_le (min_le_left _ _))),
      (norm_snd_le h).trans_lt (hh.trans_le (min_le_left _ _))⟩
  have hb₂ := hmvt _ _ (g₂ p) p.2 h.2 (ε / 2) (fun v ↦ hd₂ p.1 v) fun v hu ↦ by
    rw [← Real.dist_eq]; refine (h₂ ?_).le
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact ⟨hδ₂, hu.trans_lt ((norm_snd_le h).trans_lt (hh.trans_le (min_le_right _ _)))⟩
  rw [Real.norm_eq_abs, add_apply, smul_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul]
  have hh₁ : |h.1| ≤ ‖h‖ := Real.norm_eq_abs h.1 ▸ norm_fst_le h
  have hh₂ : |h.2| ≤ ‖h‖ := Real.norm_eq_abs h.2 ▸ norm_snd_le h
  have htri := abs_add_le (g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1)
    (g (p.1, p.2 + h.2) - g (p.1, p.2) - g₂ p * h.2)
  have hp_add : p + h = (p.1 + h.1, p.2 + h.2) := Prod.ext rfl rfl
  have hsub : g (p.1 + h.1, p.2 + h.2) - g p - (g₁ p * h.1 + g₂ p * h.2) =
      (g (p.1 + h.1, p.2 + h.2) - g (p.1, p.2 + h.2) - g₁ p * h.1) +
        (g (p.1, p.2 + h.2) - g (p.1, p.2) - g₂ p * h.2) := by ring
  rw [hp_add, hsub]; nlinarith [half_pos hε]

/-- For `0 < ε`, the Gaussian mollification `gaussianMollifyTwoDim ε ℓ` is `C²` smooth. -/
theorem contDiff_two_gaussianMollifyTwoDim {ε : ℝ} (hε : 0 < ε)
    {ℓ : EuclideanSpace ℝ (Fin 2) → ℝ} (hℓ : LipschitzWith 1 ℓ) :
    ContDiff ℝ 2 (gaussianMollifyTwoDim ε ℓ) := by
  let P : ℝ := ε ^ 2; have hP : 0 < P := sq_pos_of_pos hε
  have hsqrtP : √P = ε := Real.sqrt_sq hε.le
  have hℓ_bound : ∀ w₁ w₂ : ℝ, |ℓ !₂[w₁, w₂]| ≤ |ℓ 0| + |w₁| + |w₂| := fun w₁ w₂ ↦ by
    have hlip := hℓ.dist_le_mul !₂[w₁, w₂] 0
    rw [dist_zero_right, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
    linarith [abs_sub_abs_le_abs_sub (ℓ !₂[w₁, w₂]) (ℓ 0), norm_vec2_le w₁ w₂]
  have hℓ_cont : Continuous (fun q : ℝ × ℝ ↦ ℓ !₂[q.1, q.2]) :=
    hℓ.continuous.comp continuous_vec2_prod
  let F : Fin 3 → ℝ → ℝ → ℝ := fun k w₁ x₂ ↦ convHermite P k (fun w₂ ↦ ℓ !₂[w₁, w₂]) x₂
  let I : Fin 3 → Fin 3 → ℝ × ℝ → ℝ := fun j k p ↦ convHermite P j (fun w₁ ↦ F k w₁ p.2) p.1
  let M₀ : ℝ := ∫ z : ℝ, (1 + |z| ^ 2) * (1 + 1 * √P * |z|) ∂gaussianReal 0 1
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ ↦ by positivity
  have hF_bound : ∀ (k : Fin 3) (w₁ x₂ : ℝ), |F k w₁ x₂| ≤ (|ℓ 0| + |w₁| + |x₂| + 1) * M₀ :=
    fun k w₁ x₂ ↦ (abs_convHermite_le_of_linear P k
      (hℓ_cont.comp (continuous_const.prodMk continuous_id)) (A := |ℓ 0| + |w₁|) (B := 1)
      (by positivity) zero_le_one (fun w₂ ↦ (hℓ_bound w₁ w₂).trans_eq (by ring)) x₂).trans_eq
      (by simp [M₀])
  have hF_cont : ∀ k : Fin 3, Continuous (Function.uncurry (F k)) := fun k ↦
    continuous_convHermite_param P k (Φ := fun w₁ w₂ ↦ ℓ !₂[w₁, w₂]) (A := |ℓ 0|) (B := 1)
      hℓ_cont zero_le_one (fun w₁ w₂ ↦ by linarith [hℓ_bound w₁ w₂])
  have hI_int : ∀ (j k : Fin 3) (p : ℝ × ℝ),
      Integrable (fun z₁ ↦ hermiteWeight j z₁ * F k (p.1 + √P * z₁) p.2) (gaussianReal 0 1) :=
    fun j k p ↦ integrable_convHermite_of_linear P j
      ((hF_cont k).comp (continuous_id.prodMk continuous_const))
      (A := (|ℓ 0| + |p.2| + 1) * M₀) (B := M₀) hM₀_nn
      (fun w₁ ↦ (hF_bound k w₁ p.2).trans_eq (by ring)) p.1
  have hI_cont : ∀ j k : Fin 3, Continuous (I j k) := fun j k ↦
    (continuous_convHermite_param P j (Φ := fun b a ↦ F k a b)
      ((hF_cont k).comp continuous_swap) (A := (|ℓ 0| + 1) * M₀) (B := M₀)
      hM₀_nn (fun b a ↦ (hF_bound k a b).trans_eq (by ring))).comp continuous_swap
  have hI_fst : ∀ (j : Fin 2) (k : Fin 3) (a b : ℝ),
      HasDerivAt (fun x ↦ I j.castSucc k (x, b)) ((√P)⁻¹ * I j.succ k (a, b)) a := fun j k a b ↦
    hasDerivAt_convHermite hP ((hF_cont k).comp (continuous_id.prodMk continuous_const))
      (A := (|ℓ 0| + |b| + 1) * M₀) (B := M₀) (by positivity) hM₀_nn
      (fun w₁ ↦ (hF_bound k w₁ b).trans_eq (by ring)) j a
  have hI_snd : ∀ (j : Fin 3) (k : Fin 2) (a b : ℝ),
      HasDerivAt (fun y ↦ I j k.castSucc (a, y)) ((√P)⁻¹ * I j k.succ (a, b)) b := fun j k a b ↦ by
    have hm := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Ioo_mem_nhds (sub_one_lt b) (lt_add_one b))
      (Eventually.of_forall fun y ↦ (hI_int j k.castSucc (a, y)).aestronglyMeasurable)
      (hI_int j k.castSucc (a, b))
      (((hI_int j k.succ (a, b)).const_mul (√P)⁻¹).congr
        (ae_of_all _ fun _ ↦ by ring)).aestronglyMeasurable
      (ae_of_all _ fun z₁ y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg P))]
        have hy_le : |y| ≤ |b| + 1 := by
          have : |y - b| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          linarith [abs_sub_abs_le_abs_sub y b]
        have habs : |a + √P * z₁| ≤ |a| + √P * |z₁| :=
          (abs_add_le a (√P * z₁)).trans (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg P)])
        have hb := mul_le_mul (abs_hermiteWeight_le j z₁)
          (mul_le_mul_of_nonneg_left ((hF_bound k.succ (a + √P * z₁) y).trans (by gcongr))
            (inv_nonneg.mpr (Real.sqrt_nonneg P))) (by positivity) (by positivity)
        have hsq : 0 ≤ (1 + |z₁| ^ 2) * ((√P)⁻¹ * M₀) := by positivity
        have hstep : (1 + |z₁| ^ 2) *
            ((√P)⁻¹ * ((|ℓ 0| + |a + √P * z₁| + |y| + 1) * M₀)) ≤
            (√P)⁻¹ * M₀ * ((1 + |z₁| ^ 2) * (|ℓ 0| + |a| + (|b| + 1) + 1 + √P * |z₁|)) := by
          nlinarith
        exact hb.trans hstep)
      (integrable_hermite_linear ((√P)⁻¹ * M₀) (|ℓ 0| + |a| + (|b| + 1) + 1) (√P))
      (ae_of_all _ fun z₁ y _ ↦ (hasDerivAt_convHermite hP (φ := fun w₂ ↦ ℓ !₂[a + √P * z₁, w₂])
        (hℓ_cont.comp (continuous_const.prodMk continuous_id))
        (A := |ℓ 0| + |a + √P * z₁|) (B := 1) (by positivity) zero_le_one
        (fun w₂ ↦ (hℓ_bound (a + √P * z₁) w₂).trans_eq (by ring)) k y).const_mul _)).2
    refine hm.congr_deriv ?_; dsimp only [I, convHermite]; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [F, convHermite]; ring)
  have hfd : ∀ (j : Fin 2) (k : Fin 2) (p : ℝ × ℝ),
      HasFDerivAt (I j.castSucc k.castSucc)
        (((√P)⁻¹ * I j.succ k.castSucc p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((√P)⁻¹ * I j.castSucc k.succ p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun j k ↦
    hasFDerivAt_of_continuous_partials (continuous_const.mul (hI_cont _ _))
      (continuous_const.mul (hI_cont _ _)) (hI_fst j k.castSucc) (hI_snd j.castSucc k)
  have hcd1 : ∀ (j : Fin 2) (k : Fin 2), ContDiff ℝ 1 (I j.castSucc k.castSucc) := fun j k ↦ by
    rw [contDiff_one_iff_fderiv]; refine ⟨fun p ↦ (hfd j k p).differentiableAt, ?_⟩
    rw [show fderiv ℝ (I j.castSucc k.castSucc) = _ from funext fun p ↦ (hfd j k p).fderiv]
    exact ((continuous_const.mul (hI_cont _ _)).smul continuous_const).add
      ((continuous_const.mul (hI_cont _ _)).smul continuous_const)
  have hcd2_I00 : ContDiff ℝ 2 (I 0 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hfd 0 0 p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (I 0 0) = _ from funext fun p ↦ (hfd 0 0 p).fderiv]
    exact ((contDiff_const.mul (hcd1 1 0)).smul contDiff_const).add
      ((contDiff_const.mul (hcd1 0 1)).smul contDiff_const)
  let coord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
  have heq : gaussianMollifyTwoDim ε ℓ = (I 0 0) ∘ coord := by
    ext x; rw [Function.comp_apply, gaussianMollifyTwoDim_def,
      integral_prod _ (integrable_mollify_integrand hℓ ε x)]
    have hvec : ∀ z₁ z₂ : ℝ, x + ε • !₂[z₁, z₂] = !₂[x 0 + √P * z₁, x 1 + √P * z₂] := fun z₁ z₂ ↦ by
      ext i; fin_cases i <;> simp [hsqrtP]
    simp_rw [hvec]; simp [I, F, convHermite, hermiteWeight, coord]
  rw [heq]; exact hcd2_I00.comp coord.contDiff

/-- Smooth Kantorovich–Rubinstein bound on Euclidean $\mathbb{R}^2$: if `theta` and `eta` are
probability measures with finite first moments and `|∫ p, ℓ p ∂theta - ∫ p, ℓ p ∂eta| ≤ C` (`0 ≤ C`)
for every `C²` `1`-Lipschitz function `ℓ : EuclideanSpace ℝ (Fin 2) → ℝ`, then
`TauCeti.wassersteinEDist 1 theta eta ≤ ENNReal.ofReal C`. -/
theorem wassersteinEDist_one_le_of_smooth_bound
    {theta eta : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure theta] [IsProbabilityMeasure eta]
    (htheta : TauCeti.HasFiniteMoment 1 theta) (heta : TauCeti.HasFiniteMoment 1 eta)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hsmooth : ∀ ℓ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 ℓ → LipschitzWith 1 ℓ → |∫ p, ℓ p ∂theta - ∫ p, ℓ p ∂eta| ≤ C) :
    TauCeti.wassersteinEDist 1 theta eta ≤ ENNReal.ofReal C := by
  have _ := hC0; rw [TauCeti.wassersteinEDist_one_eq_iSup htheta heta]
  refine iSup₂_le fun ℓ hℓ ↦ ENNReal.ofReal_le_ofReal ?_
  let M₁ : ℝ := ∫ z : ℝ × ℝ, ‖!₂[z.1, z.2]‖ ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
  have hM₁_nn : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * (M₁ + 1)); have hε_pos : 0 < ε := div_pos hδ (by positivity)
  have hdiff_meas : ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment 1 μ →
        |∫ p, gaussianMollifyTwoDim ε ℓ p ∂μ - ∫ p, ℓ p ∂μ| ≤ ε * M₁ := fun μ _ hμ ↦ by
    have h1 := hμ.integrable_of_lipschitzWith hℓ
    have h2 := hμ.integrable_of_lipschitzWith (lipschitzWith_gaussianMollifyTwoDim hℓ ε)
    rw [← integral_sub h2 h1]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((integral_mono (h2.sub h1).norm (integrable_const (ε * M₁)) fun p ↦ ?_).trans_eq (by simp))
    rw [Real.norm_eq_abs]; exact abs_gaussianMollifyTwoDim_sub_le hℓ hε_pos.le p
  have hsm := hsmooth (gaussianMollifyTwoDim ε ℓ)
    (contDiff_two_gaussianMollifyTwoDim hε_pos hℓ) (lipschitzWith_gaussianMollifyTwoDim hℓ ε)
  have h2εM : 2 * (ε * M₁) ≤ δ := by
    have hrew : 2 * (ε * M₁) = δ * (M₁ / (M₁ + 1)) := by dsimp only [ε]; field_simp
    rw [hrew]; exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).mpr (by linarith))
  linarith [(abs_le.mp (hdiff_meas theta htheta)).1, (abs_le.mp (hdiff_meas eta heta)).2,
    (abs_le.mp hsm).2]

/-- Coordinatewise `C²` and partial-derivative bounds for a `C²` `1`-Lipschitz function on
Euclidean $\mathbb{R}^2$. -/
theorem contDiff_and_partials_le_one_of_lipschitzWith {ℓ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hℓ_cd : ContDiff ℝ 2 ℓ) (hℓ_lip : LipschitzWith 1 ℓ) :
    ContDiff ℝ 2 (Function.uncurry (fun x₁ x₂ : ℝ ↦ ℓ !₂[x₁, x₂])) ∧
      (∀ x₁ x₂ : ℝ, |deriv (fun u ↦ ℓ !₂[u, x₂]) x₁| ≤ 1) ∧
      (∀ x₁ x₂ : ℝ, |deriv (fun y ↦ ℓ !₂[x₁, y]) x₂| ≤ 1) := by
  let embed : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  have hembed : ∀ p : ℝ × ℝ, embed p = !₂[p.1, p.2] := fun p ↦ by
    ext i; fin_cases i <;> simp [embed]
  have huncurry : Function.uncurry (fun x₁ x₂ : ℝ ↦ ℓ !₂[x₁, x₂]) = ℓ ∘ embed := by
    ext ⟨x₁, x₂⟩; simp [hembed]
  refine ⟨huncurry ▸ hℓ_cd.comp embed.contDiff, fun x₁ x₂ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hlip1 : LipschitzWith 1 (fun u : ℝ ↦ ℓ !₂[u, x₂]) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by
        have h1 := hℓ_lip.dist_le_mul !₂[u, x₂] !₂[v, x₂]
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          show !₂[u, x₂] - !₂[v, x₂] = !₂[u - v, 0] by ext i; fin_cases i <;> simp] at h1
        exact h1.trans (by simpa [Real.dist_eq] using norm_vec2_le (u - v) 0)
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hlip1 (x₀ := x₁)
  · have hlip2 : LipschitzWith 1 (fun y : ℝ ↦ ℓ !₂[x₁, y]) :=
      LipschitzWith.of_dist_le_mul fun y z ↦ by
        have h1 := hℓ_lip.dist_le_mul !₂[x₁, y] !₂[x₁, z]
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          show !₂[x₁, y] - !₂[x₁, z] = !₂[0, y - z] by ext i; fin_cases i <;> simp] at h1
        exact h1.trans (by simpa [Real.dist_eq] using norm_vec2_le 0 (y - z))
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hlip2 (x₀ := x₂)

end SmoothWasserstein

end Papers.arxiv_2208_14987
