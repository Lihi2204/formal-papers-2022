module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Stable.Exponent

/-!
# Special Functions for Semidiscrete Fractional Cauchy Problems

Formalizes the special-function theory from the Appendix of Jorge González-Camus,
*Well-posedness for Cauchy fractional problems involving discrete convolution operators*
(`arXiv:2207.14110`), together with the Mittag-Leffler subordination integrals used in the
resolvent and integral-resolvent representations.

## Main declarations

- `Papers.«arxiv-2207.14110».mainardiWright`, `Papers.«arxiv-2207.14110».mainardiWrightReal`:
  one-parameter Mainardi–Wright function $\Phi_\alpha(z)$ on $\mathbb{C}$ and its restriction to
  $\mathbb{R}$.
- `Papers.«arxiv-2207.14110».hasSum_mainardiWright`,
  `Papers.«arxiv-2207.14110».hasSum_mainardiWrightReal`,
  `Papers.«arxiv-2207.14110».mainardiWright_eq_hankelLogPolarIntegral`,
  `Papers.«arxiv-2207.14110».continuous_mainardiWright`,
  `Papers.«arxiv-2207.14110».continuous_mainardiWrightReal`: entire power-series convergence,
  continuity, and log-polar Hankel contour integral representation for $0 < \alpha < 1$.
- `Papers.«arxiv-2207.14110».mainardiWrightReal_eq_stableSubDensity`: exact bridge
  $\Phi_\alpha(t) = (\alpha t)^{-1} \eta_{2\alpha}(t, 1)$ to the one-sided $\alpha$-stable
  subordinator density for $0 < \alpha < 1$ and $t > 0$.

## Source correspondence

* `main.tex` (Appendix A.1, lines 725–755, `\label{Wright}`):
  `mainardiWright`, `mainardiWrightReal`, `mainardiWright_zero`, `mainardiWrightReal_zero`,
  `hasSum_mainardiWright`, `hasSum_mainardiWrightReal`, `continuous_mainardiWright`,
  `continuous_mainardiWrightReal`, `mainardiWright_eq_hankelLogPolarIntegral`, and
  `mainardiWrightReal_eq_stableSubDensity`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Papers.arxiv_2207_14110

/-! ### Private Analytic and Fourier Inversion Helpers for One-Sided Stable Densities -/

private lemma cos_pi_mul_div_two_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < Real.cos (π * α / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma re_cpow_of_re_nonneg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    Real.cos (π * α / 2) * ‖z‖ ^ α ≤ (z ^ (α : ℂ)).re := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), Real.zero_rpow hα₀.ne']
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have harg_le : |z.arg| ≤ π / 2 := by
      by_contra hgt
      push Not at hgt
      have hcos_neg : Real.cos |z.arg| < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Complex.abs_arg_le_pi z])
      rw [Real.cos_abs] at hcos_neg
      have hre : z.re < 0 := by
        rw [← Complex.norm_mul_cos_arg z]
        exact mul_neg_of_pos_of_neg hnorm hcos_neg
      linarith
    have hcos_ge : Real.cos (π * α / 2) ≤ Real.cos (α * z.arg) := by
      rw [← Real.cos_abs (α * z.arg), abs_mul, abs_of_pos hα₀]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos]) (by nlinarith)
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
    have hre_log : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
      rw [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have him_log : (Complex.log z * (α : ℂ)).im = α * z.arg := by
      rw [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        mul_comm]
    rw [hre_log, him_log, ← Real.rpow_def_of_pos hnorm, mul_comm (‖z‖ ^ α)]
    exact mul_le_mul_of_nonneg_right hcos_ge (Real.rpow_nonneg hnorm.le α)

private lemma re_cpow_ge_im {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    Real.cos (π * α / 2) * |z.im| ^ α ≤ (z ^ (α : ℂ)).re := by
  have hcos : 0 < Real.cos (π * α / 2) := cos_pi_mul_div_two_pos hα₀ hα₁
  have him : |z.im| ^ α ≤ ‖z‖ ^ α :=
    Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm z) hα₀.le
  exact (mul_le_mul_of_nonneg_left him hcos.le).trans (re_cpow_of_re_nonneg hα₀ hα₁ hz)

private lemma continuousAt_cpow_of_re_nonneg {α : ℝ} (hα₀ : 0 < α) {z₀ : ℂ} (hz₀ : 0 ≤ z₀.re) :
    ContinuousAt (fun z : ℂ ↦ z ^ (α : ℂ)) z₀ := by
  by_cases hz : z₀ = 0
  · subst hz
    rw [ContinuousAt, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]
    have hlim : Tendsto (fun z : ℂ ↦ ‖z‖ ^ α) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun z : ℂ ↦ ‖z‖ ^ α) 0 :=
        (continuous_norm.continuousAt (x := (0 : ℂ))).rpow_const (Or.inr hα₀.le)
      simpa [Real.zero_rpow hα₀.ne'] using hc.tendsto
    refine squeeze_zero_norm (fun z ↦ ?_) hlim
    by_cases h0 : z = 0
    · subst h0
      simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne'), Real.zero_rpow hα₀.ne']
    · rw [Complex.cpow_def_of_ne_zero h0, Complex.norm_exp]
      have hre : (Complex.log z * (α : ℂ)).re = Real.log ‖z‖ * α := by
        rw [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
      rw [hre, ← Real.rpow_def_of_pos (norm_pos_iff.mpr h0)]
  · have hslit : z₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hz₀.eq_or_lt with hre0 | hpos
      · right
        intro him0
        exact hz (Complex.ext hre0.symm him0)
      · exact Or.inl hpos
    exact (differentiableAt_id.cpow_const hslit).continuousAt

private lemma ofReal_pos_mul_cpow {c : ℝ} (hc : 0 < c) (z w : ℂ) :
    ((c : ℂ) * z) ^ w = (c : ℂ) ^ w * z ^ w := by
  by_cases hz : z = 0
  · subst hz
    by_cases hw : w = 0 <;> simp [hw]
  · have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hcz_ne : (c : ℂ) * z ≠ 0 := mul_ne_zero hc_ne hz
    rw [Complex.cpow_def_of_ne_zero hcz_ne, Complex.cpow_def_of_ne_zero hc_ne,
      Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
    congr 2
    apply Complex.ext
    · simp only [Complex.log_re, Complex.add_re, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc.le, Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hz)]
    · simp only [Complex.log_im, Complex.add_im, Complex.arg_ofReal_of_nonneg hc.le, zero_add]
      rw [mul_comm, Complex.arg_mul_real hc z]

private lemma cpow_ofReal_pos_mul_I {r α : ℝ} (hr : 0 < r) :
    ((r : ℂ) * Complex.I) ^ (α : ℂ) =
      ((r ^ α * Real.cos (π * α / 2) : ℝ) : ℂ) +
        ((r ^ α * Real.sin (π * α / 2) : ℝ) : ℂ) * Complex.I := by
  let w : ℂ := (Real.log r : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I
  have hexp_w : Complex.exp w = (r : ℂ) * Complex.I := by
    dsimp only [w]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hlog_w : Complex.log ((r : ℂ) * Complex.I) = w := by
    rw [← hexp_w, Complex.log_exp]
    · simp [w]; linarith [Real.pi_pos]
    · simp [w]; linarith [Real.pi_pos]
  have hne : (r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, hlog_w]
  have hwα : w * (α : ℂ) =
      ((Real.log r * α : ℝ) : ℂ) + ((π * α / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]; push_cast; ring
  rw [hwα, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma cpow_neg_ofReal_pos_mul_I {r α : ℝ} (hr : 0 < r) :
    (-(r : ℂ) * Complex.I) ^ (α : ℂ) =
      ((r ^ α * Real.cos (π * α / 2) : ℝ) : ℂ) -
        ((r ^ α * Real.sin (π * α / 2) : ℝ) : ℂ) * Complex.I := by
  let w : ℂ := (Real.log r : ℂ) - ((π / 2 : ℝ) : ℂ) * Complex.I
  have hexp_w : Complex.exp w = -(r : ℂ) * Complex.I := by
    dsimp only [w]
    rw [sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, Complex.exp_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  have hlog_w : Complex.log (-(r : ℂ) * Complex.I) = w := by
    rw [← hexp_w, Complex.log_exp]
    · simp [w]; linarith [Real.pi_pos]
    · simp [w]; linarith [Real.pi_pos]
  have hne : -(r : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')) Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, hlog_w]
  have hwα : w * (α : ℂ) =
      ((Real.log r * α : ℝ) : ℂ) + ((-(π * α / 2) : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]; push_cast; ring
  rw [hwα, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma charFun_stableSubMeasure_two_mul_eq {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 ≤ t) (u : ℝ) :
    charFun (ProbabilityTheory.stableSubMeasure (2 * α) t) u =
      Complex.exp (-((t : ℂ) * (-(u : ℂ) * Complex.I) ^ (α : ℂ))) := by
  have h2α₀ : 0 < 2 * α := by positivity
  have h2α₂ : 2 * α < 2 := by linarith
  have hhalf : 2 * α / 2 = α := by ring
  rw [ProbabilityTheory.stableSubMeasure_def,
    TauCeti.Probability.charFun_stableMeasure ⟨by linarith, by linarith⟩ (by simp) _ _ u,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
      (by linarith) (by linarith),
    ProbabilityTheory.stableS1Location_stableSub h2α₂, hhalf]
  have hrpow := ProbabilityTheory.stableSubScale_rpow h2α₀ h2α₂ ht
  rw [hhalf] at hrpow
  have habs : |(ProbabilityTheory.stableSubScale (2 * α) t : ℝ) * u| ^ α =
      t * Real.cos (π * α / 2) * |u| ^ α := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _),
      Real.mul_rpow (NNReal.coe_nonneg _) (abs_nonneg u), hrpow]
  rw [habs]
  have hcos_ne : Real.cos (π * α / 2) ≠ 0 := (cos_pi_mul_div_two_pos hα₀ hα₁).ne'
  have htan : Real.cos (π * α / 2) * Real.tan (π * α / 2) = Real.sin (π * α / 2) := by
    rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_ne]
  congr 1
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hv : 0 < -u := neg_pos.mpr hu
    have heq : -(u : ℂ) * Complex.I = ((-u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Real.sign_of_neg hu, abs_of_neg hu, heq, cpow_ofReal_pos_mul_I hv]
    simp only [zero_mul, zero_add, one_mul]
    have htrig : (-1 : ℝ) * (t * Real.cos (π * α / 2) * (-u) ^ α) * Real.tan (π * α / 2) =
        -(t * (-u) ^ α * Real.sin (π * α / 2)) := by
      calc (-1 : ℝ) * (t * Real.cos (π * α / 2) * (-u) ^ α) * Real.tan (π * α / 2)
          = -(t * (-u) ^ α * (Real.cos (π * α / 2) * Real.tan (π * α / 2))) := by ring
        _ = -(t * (-u) ^ α * Real.sin (π * α / 2)) := by rw [htan]
    rw [htrig]
    push_cast
    ring
  · simp [Real.zero_rpow hα₀.ne', Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hα₀.ne')]
  · rw [Real.sign_of_pos hu, abs_of_pos hu, cpow_neg_ofReal_pos_mul_I hu]
    simp only [zero_mul, zero_add, one_mul]
    have htrig : t * Real.cos (π * α / 2) * u ^ α * Real.tan (π * α / 2) =
        t * u ^ α * Real.sin (π * α / 2) := by
      calc t * Real.cos (π * α / 2) * u ^ α * Real.tan (π * α / 2)
          = t * u ^ α * (Real.cos (π * α / 2) * Real.tan (π * α / 2)) := by ring
        _ = t * u ^ α * Real.sin (π * α / 2) := by rw [htan]
    rw [htrig]
    push_cast
    ring

private lemma integrable_bromwich_line {α t x lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hx : 0 ≤ x) :
    Integrable fun y : ℝ ↦
      Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
        (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)) := by
  let c : ℝ := t * Real.cos (π * α / 2)
  have hc : 0 < c := mul_pos ht (cos_pi_mul_div_two_pos hα₀ hα₁)
  have hdom : Integrable fun y : ℝ ↦ Real.exp (x * lam) * Real.exp (-c * |y| ^ α) := by
    have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hα₀ (q := 0)).mpr
      (by norm_num)
    simp only [Real.rpow_zero, one_mul] at h0
    let a : ℝ := c ^ (1 / α)
    have ha : 0 < a := Real.rpow_pos_of_pos hc _
    have h1 := (h0.comp_mul_left' ha.ne').const_mul (Real.exp (x * lam))
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg y), ← Real.rpow_mul hc.le,
      one_div_mul_cancel hα₀.ne', Real.rpow_one, neg_mul]
  refine hdom.mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable ?_
    refine Complex.continuous_exp.comp (Continuous.sub (by fun_prop) (continuous_const.mul ?_))
    rw [continuous_iff_continuousAt]
    intro y
    exact (continuousAt_cpow_of_re_nonneg hα₀ (by simpa using hx)).comp
      (Continuous.continuousAt (by fun_prop))
  · rw [Complex.norm_exp]
    have hre : (((x : ℂ) + (y : ℂ) * Complex.I) * (lam : ℂ) -
        (t : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)).re =
        x * lam - t * (((x : ℂ) + (y : ℂ) * Complex.I) ^ (α : ℂ)).re := by
      simp [Complex.mul_re]
    have him : (((x : ℂ) + (y : ℂ) * Complex.I)).im = y := by simp
    have hge := re_cpow_ge_im hα₀ hα₁ (z := (x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hx)
    rw [him] at hge
    rw [hre, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [c]; nlinarith)

private lemma integral_comp_neg_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := by
  simpa using Measure.integral_comp_mul_left f (-1)

private lemma ofReal_stableSubDensity_eq_fourier {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (lam : ℝ) :
    (ProbabilityTheory.stableSubDensity (2 * α) t lam : ℂ) =
      (2 * (π : ℂ))⁻¹ * ∫ y : ℝ,
        Complex.exp (((y : ℂ) * Complex.I) * (lam : ℂ) -
          (t : ℂ) * ((y : ℂ) * Complex.I) ^ (α : ℂ)) := by
  let μ : Measure ℝ := ProbabilityTheory.stableSubMeasure (2 * α) t
  have h2α₀ : 0 < 2 * α := by positivity
  have h2α₂ : 2 * α < 2 := by linarith
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_stableSubMeasure h2α₀ h2α₂ t
  let g : ℝ → ℂ := fun u ↦ Complex.exp (-((u : ℂ) * (lam : ℂ) * Complex.I)) * charFun μ u
  have hpdf : ProbabilityTheory.stableSubDensity (2 * α) t lam =
      (2 * π)⁻¹ * (∫ u : ℝ, g u).re := by
    rw [ProbabilityTheory.stableSubDensity_def, ite_eq_left ht,
      TauCeti.Probability.stablePDFReal_def, Measure.charFunDensity_def,
      ← ProbabilityTheory.stableSubMeasure_def]
  have hint_char : Integrable (charFun μ) :=
    TauCeti.Probability.integrable_charFun_stableMeasure _ _
      (ProbabilityTheory.stableSubScale_pos h2α₀ h2α₂ ht) _
  have hint_g : Integrable g :=
    (Measure.integrable_cexp_mul_charFun_iff (μ := μ) lam).mpr hint_char
  have hg_conj : ∀ u : ℝ, g (-u) = starRingEnd ℂ (g u) := by
    intro u
    dsimp only [g]
    rw [map_mul, charFun_neg, ← Complex.exp_conj]
    congr 2
    simp
  have him_zero : (∫ u : ℝ, g u).im = 0 := by
    have him_int : (∫ u : ℝ, g u).im = ∫ u : ℝ, (g u).im := (integral_im hint_g).symm
    have hneg : (∫ u : ℝ, (g u).im) = -(∫ u : ℝ, (g u).im) := by
      calc (∫ u : ℝ, (g u).im)
          = ∫ u : ℝ, (g (-u)).im := (integral_comp_neg_real fun u ↦ (g u).im).symm
        _ = ∫ u : ℝ, -(g u).im := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [hg_conj u, Complex.conj_im]
        _ = -(∫ u : ℝ, (g u).im) := integral_neg _
    linarith
  have hcomplex : (ProbabilityTheory.stableSubDensity (2 * α) t lam : ℂ) =
      (2 * (π : ℂ))⁻¹ * ∫ u : ℝ, g u := by
    rw [hpdf, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    exact Complex.ext rfl him_zero.symm
  rw [hcomplex, ← integral_comp_neg_real g]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [g, μ]
  rw [charFun_stableSubMeasure_two_mul_eq hα₀ hα₁ ht.le (-y), ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

private lemma stableSubDensity_two_mul_one_eq {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    ProbabilityTheory.stableSubDensity (2 * α) t 1 =
      t ^ (-(1 / α)) * ProbabilityTheory.stableSubDensity (2 * α) 1 (t ^ (-(1 / α))) := by
  let c : ℝ := t ^ (-(1 / α))
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have htc : t * c ^ α = 1 := by
    dsimp only [c]
    rw [← Real.rpow_mul ht.le, show -(1 / α) * α = -1 by field_simp [hα₀.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
  apply Complex.ofReal_injective
  rw [ofReal_stableSubDensity_eq_fourier hα₀ hα₁ ht 1, Complex.ofReal_mul,
    ofReal_stableSubDensity_eq_fourier hα₀ hα₁ one_pos c]
  let f : ℝ → ℂ := fun y ↦
    Complex.exp (((y : ℂ) * Complex.I) * (1 : ℂ) -
      (t : ℂ) * ((y : ℂ) * Complex.I) ^ (α : ℂ))
  have hmul_c : (∫ y : ℝ, f y) = (c : ℂ) * ∫ v : ℝ, f (c * v) := by
    have h2 := Measure.integral_comp_mul_left f c
    rw [abs_inv, abs_of_pos hc, Complex.real_smul, Complex.ofReal_inv] at h2
    calc (∫ y : ℝ, f y) = (c : ℂ) * ((c : ℂ)⁻¹ * ∫ y : ℝ, f y) := by
            rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_mul]
      _ = (c : ℂ) * ∫ v : ℝ, f (c * v) := by rw [← h2]
  have hf_eq : (∫ y : ℝ, f y) = (c : ℂ) * ∫ v : ℝ,
      Complex.exp (((v : ℂ) * Complex.I) * (c : ℂ) -
        ((1 : ℝ) : ℂ) * ((v : ℂ) * Complex.I) ^ (α : ℂ)) := by
    rw [hmul_c]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [f]
    have hcv : ((c * v : ℝ) : ℂ) * Complex.I = (c : ℂ) * ((v : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hcv, ofReal_pos_mul_cpow hc, ← Complex.ofReal_cpow hc.le]
    congr 1
    calc (c : ℂ) * ((v : ℂ) * Complex.I) * 1 -
          (t : ℂ) * (((c ^ α : ℝ) : ℂ) * ((v : ℂ) * Complex.I) ^ (α : ℂ))
        = (v : ℂ) * Complex.I * (c : ℂ) -
            ((t * c ^ α : ℝ) : ℂ) * ((v : ℂ) * Complex.I) ^ (α : ℂ) := by
          push_cast; ring
      _ = (v : ℂ) * Complex.I * (c : ℂ) -
            ((1 : ℝ) : ℂ) * ((v : ℂ) * Complex.I) ^ (α : ℂ) := by rw [htc]
  change (2 * (π : ℂ))⁻¹ * ∫ y : ℝ, f y = _
  rw [hf_eq]
  push_cast
  ring

/-! ### Mainardi–Wright Function $\Phi_\alpha$ -/

/-- One-parameter complex Mainardi–Wright function
$$\Phi_\alpha(z) = \sum_{n=0}^{\infty} \frac{(-z)^n}{n!\,\Gamma(-\alpha n + 1 - \alpha)}.$$ -/
noncomputable def mainardiWright (α : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α))

/-- Definitional unfolding of `mainardiWright`. -/
lemma mainardiWright_def (α : ℝ) (z : ℂ) :
    mainardiWright α z =
      ∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α)) := rfl

/-- Real Mainardi–Wright function $\Phi_\alpha(x) = \mathrm{Re}\,\Phi_\alpha(x)$. -/
noncomputable def mainardiWrightReal (α x : ℝ) : ℝ :=
  (mainardiWright α x).re

/-- Definitional unfolding of `mainardiWrightReal`. -/
lemma mainardiWrightReal_def (α x : ℝ) :
    mainardiWrightReal α x = (mainardiWright α x).re := rfl

/-- Origin value $\Phi_\alpha(0) = \Gamma(1 - \alpha)^{-1}$. -/
@[simp, grind =]
theorem mainardiWright_zero (α : ℝ) :
    mainardiWright α 0 = (Complex.Gamma (1 - α))⁻¹ := by
  rw [mainardiWright_def, tsum_eq_single 0]
  · simp [one_div]
  · exact fun n hn ↦ by simp [zero_pow hn]

/-- Real origin value $\Phi_\alpha(0) = \Gamma(1 - \alpha)^{-1}$. -/
@[simp, grind =]
theorem mainardiWrightReal_zero (α : ℝ) :
    mainardiWrightReal α 0 = (Real.Gamma (1 - α))⁻¹ := by
  rw [mainardiWrightReal_def, Complex.ofReal_zero, mainardiWright_zero]
  have h : (1 : ℂ) - (α : ℂ) = ((1 - α : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma ofReal_mainardiWright_term (α x : ℝ) (n : ℕ) :
    (((-x) ^ n / ((n.factorial : ℝ) * Real.Gamma (-α * n + 1 - α)) : ℝ) : ℂ) =
      (-(x : ℂ)) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-(α : ℂ) * n + 1 - α)) := by
  have hG : (Real.Gamma (-α * n + 1 - α) : ℂ) = Complex.Gamma (-(α : ℂ) * n + 1 - α) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_natCast, hG]

/-- Real coercion identity `(mainardiWrightReal α x : ℂ) = mainardiWright α x`. -/
@[simp, norm_cast]
theorem ofReal_mainardiWrightReal (α x : ℝ) :
    (mainardiWrightReal α x : ℂ) = mainardiWright α x := by
  have hval : mainardiWright α (x : ℂ) =
      ((∑' n : ℕ, (-x) ^ n / ((n.factorial : ℝ) * Real.Gamma (-α * n + 1 - α)) : ℝ) : ℂ) := by
    rw [mainardiWright_def, ← funext (ofReal_mainardiWright_term α x), Complex.ofReal_tsum]
  rw [mainardiWrightReal_def, hval, Complex.ofReal_re]

private lemma tendsto_wright_superexp_atBot {α κ : ℝ} (hα₁ : α < 1) (hκ : κ < 0)
    (R M : ℝ) :
    Tendsto (fun u : ℝ ↦ κ * Real.exp u + R * Real.exp (α * u) + M * u) atTop atBot := by
  have hsub : Tendsto (fun u : ℝ ↦ R * Real.exp ((α - 1) * u)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun u : ℝ ↦ (α - 1) * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (tendsto_const_nhds (x := R)).mul (Real.tendsto_exp_atBot.comp hbot)
  have hlin : Tendsto (fun u : ℝ ↦ M * (u / Real.exp u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by
        simp [Real.exp_neg, div_eq_mul_inv])
  have hfac : Tendsto (fun u : ℝ ↦ κ + R * Real.exp ((α - 1) * u) + M * (u / Real.exp u))
      atTop (𝓝 κ) := by
    simpa using (tendsto_const_nhds.add hsub).add hlin
  refine (Tendsto.atTop_mul_neg hκ Real.tendsto_exp_atTop hfac).congr fun u ↦ ?_
  have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  have hsplit : Real.exp u * Real.exp ((α - 1) * u) = Real.exp (α * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp u * (κ + R * Real.exp ((α - 1) * u) + M * (u / Real.exp u))
      = κ * Real.exp u + R * (Real.exp u * Real.exp ((α - 1) * u)) +
          M * (Real.exp u * (u / Real.exp u)) := by ring
    _ = κ * Real.exp u + R * Real.exp (α * u) + M * u := by
        rw [hsplit, mul_div_cancel₀ _ hexp]

private lemma integrableOn_wright_superexp_Ioi {α κ : ℝ} (hα₁ : α < 1) (hκ : κ < 0)
    (R M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + R * Real.exp (α * u) + M * u))
      (Set.Ioi a) := by
  have hdom : ∀ᶠ u : ℝ in atTop,
      Real.exp (κ * Real.exp u + R * Real.exp (α * u) + M * u) ≤ Real.exp (-u) := by
    filter_upwards [(tendsto_wright_superexp_atBot hα₁ hκ R (M + 1)).eventually_le_atBot 0]
      with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a B
  have h1 : IntegrableOn
      (fun u : ℝ ↦ Real.exp (κ * Real.exp u + R * Real.exp (α * u) + M * u)) (Set.Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn
      (fun u : ℝ ↦ Real.exp (κ * Real.exp u + R * Real.exp (α * u) + M * u)) (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hB u (le_trans (le_max_right a B) hu.le)
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a B)).symm]
  exact h1.union h2

private lemma hasSum_wright_hankel_series {α : ℝ} (hα₁ : α < 1)
    (a : ℝ) {psi : ℝ} (hpsi₁ : π / 2 < psi) (hpsi₂ : psi < π) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α)))
      ((2 * (π : ℂ) * Complex.I)⁻¹ * Complex.hankelLogPolarIntegral a psi
        (fun w ↦ Complex.exp (Complex.exp w - z * Complex.exp ((α : ℂ) * w) + (α : ℂ) * w))) := by
  let G : ℕ → ℂ → ℂ := fun n w ↦
    ((-z * Complex.exp ((α : ℂ) * w)) ^ n / (n.factorial : ℂ)) *
      Complex.exp (Complex.exp w + (α : ℂ) * w)
  let S : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp w - z * Complex.exp ((α : ℂ) * w) + (α : ℂ) * w)
  have hG_sum : ∀ w : ℂ, HasSum (fun n : ℕ ↦ G n w) (S w) := by
    intro w
    have hexp : HasSum
        (fun n : ℕ ↦ (-z * Complex.exp ((α : ℂ) * w)) ^ n / (n.factorial : ℂ))
        (Complex.exp (-z * Complex.exp ((α : ℂ) * w))) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (-z * Complex.exp ((α : ℂ) * w))
    have hsum_eq : Complex.exp (-z * Complex.exp ((α : ℂ) * w)) *
        Complex.exp (Complex.exp w + (α : ℂ) * w) = S w := by
      dsimp only [S]; rw [← Complex.exp_add]; congr 1; ring
    rw [← hsum_eq]
    exact hexp.mul_right (Complex.exp (Complex.exp w + (α : ℂ) * w))
  have hG_norm : ∀ (n : ℕ) (u θ : ℝ),
      ‖G n ((u : ℂ) + (θ : ℂ) * Complex.I)‖ =
        ((‖z‖ * Real.exp (α * u)) ^ n / (n.factorial : ℝ)) *
          Real.exp (Real.cos θ * Real.exp u + α * u) := by
    intro n u θ
    dsimp only [G]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_natCast,
      Complex.norm_exp, Complex.norm_exp]
    have hre1 : ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)).re = α * u := by
      simp [Complex.mul_re]
    have hre2 : (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
        (α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)).re =
        Real.cos θ * Real.exp u + α * u := by
      rw [Complex.add_re, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, hre1, mul_comm (Real.exp u)]
    rw [hre1, hre2]
  have hκ : Real.cos psi < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hpsi₁ (by linarith)
  have hray : ∀ σ : ℝ, (σ = psi ∨ σ = -psi) →
      HasSum (fun n : ℕ ↦ ∫ u in Set.Ioi a, G n ((u : ℂ) + (σ : ℂ) * Complex.I))
        (∫ u in Set.Ioi a, S ((u : ℂ) + (σ : ℂ) * Complex.I)) := by
    intro σ hσ
    have hcos : Real.cos σ = Real.cos psi := by rcases hσ with rfl | rfl <;> simp
    let bd : ℕ → ℝ → ℝ := fun n u ↦
      ((‖z‖ * Real.exp (α * u)) ^ n / (n.factorial : ℝ)) *
        Real.exp (Real.cos psi * Real.exp u + α * u)
    have hbd_sum : ∀ u : ℝ, HasSum (fun n : ℕ ↦ bd n u)
        (Real.exp (Real.cos psi * Real.exp u + ‖z‖ * Real.exp (α * u) + α * u)) := by
      intro u
      have hexp : HasSum (fun n : ℕ ↦ (‖z‖ * Real.exp (α * u)) ^ n / (n.factorial : ℝ))
          (Real.exp (‖z‖ * Real.exp (α * u))) := by
        simpa [Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (‖z‖ * Real.exp (α * u))
      convert hexp.mul_right (Real.exp (Real.cos psi * Real.exp u + α * u)) using 1
      rw [← Real.exp_add]; congr 1; ring
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bd
      (fun n ↦ Continuous.aestronglyMeasurable (by dsimp only [G]; fun_prop))
      (fun n ↦ ae_of_all _ fun u ↦ by rw [hG_norm, hcos])
      (ae_of_all _ fun u ↦ (hbd_sum u).summable)
      ((integrableOn_wright_superexp_Ioi hα₁ hκ ‖z‖ α a).congr_fun
        (fun u _ ↦ ((hbd_sum u).tsum_eq).symm) measurableSet_Ioi)
      (ae_of_all _ fun u ↦ hG_sum _)
  have harc : HasSum (fun n : ℕ ↦ ∫ θ in -psi..psi, G n ((a : ℂ) + (θ : ℂ) * Complex.I))
      (∫ θ in -psi..psi, S ((a : ℂ) + (θ : ℂ) * Complex.I)) := by
    let bd : ℕ → ℝ → ℝ := fun n _ ↦
      ((‖z‖ * Real.exp (α * a)) ^ n / (n.factorial : ℝ)) *
        Real.exp (Real.exp a + α * a)
    have hbd_sum : Summable fun n : ℕ ↦
        ((‖z‖ * Real.exp (α * a)) ^ n / (n.factorial : ℝ)) *
          Real.exp (Real.exp a + α * a) :=
      (Real.summable_pow_div_factorial (‖z‖ * Real.exp (α * a))).mul_right _
    refine intervalIntegral.hasSum_integral_of_dominated_convergence bd
      (fun n ↦ by dsimp only [G]; fun_prop)
      (fun n ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ hbd_sum)
      (intervalIntegrable_const (c := ∑' n : ℕ,
        ((‖z‖ * Real.exp (α * a)) ^ n / (n.factorial : ℝ)) * Real.exp (Real.exp a + α * a)))
      (ae_of_all _ fun θ _ ↦ hG_sum _)
    rw [hG_norm]
    dsimp only [bd]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hle := mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)
    linarith
  have hray_pos := hray psi (Or.inl rfl)
  have hray_neg : HasSum (fun n : ℕ ↦ ∫ u in Set.Ioi a, G n ((u : ℂ) - (psi : ℂ) * Complex.I))
      (∫ u in Set.Ioi a, S ((u : ℂ) - (psi : ℂ) * Complex.I)) := by
    simpa [sub_eq_add_neg, neg_mul] using hray (-psi) (Or.inr rfl)
  have hcomb := ((hray_pos.sub hray_neg).add (harc.mul_left Complex.I)).mul_left
    (2 * (π : ℂ) * Complex.I)⁻¹
  refine hcomb.congr_fun fun n ↦ ?_
  have hinv := Complex.inv_Gamma_eq_hankelLogPolarIntegral a hpsi₁ hpsi₂ (-(α : ℂ) * n + 1 - α)
  have h1s : 1 - (-(α : ℂ) * n + 1 - α) = (α : ℂ) * n + α := by ring
  rw [h1s, Complex.hankelLogPolarIntegral_def] at hinv
  let c : ℂ := (-z) ^ n / (n.factorial : ℂ)
  have hG_eq : ∀ w : ℂ, G n w =
      c * Complex.exp (Complex.exp w + ((α : ℂ) * n + α) * w) := by
    intro w
    dsimp only [G, c]
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc (-z) ^ n * Complex.exp ((n : ℂ) * ((α : ℂ) * w)) / (n.factorial : ℂ) *
            Complex.exp (Complex.exp w + (α : ℂ) * w)
        = (-z) ^ n / (n.factorial : ℂ) *
            (Complex.exp ((n : ℂ) * ((α : ℂ) * w)) *
              Complex.exp (Complex.exp w + (α : ℂ) * w)) := by ring
      _ = (-z) ^ n / (n.factorial : ℂ) *
            Complex.exp (Complex.exp w + ((α : ℂ) * n + α) * w) := by
            rw [← Complex.exp_add]; congr 2; ring
  simp_rw [hG_eq, integral_const_mul, intervalIntegral.integral_const_mul]
  symm
  calc (2 * (π : ℂ) * Complex.I)⁻¹ *
        ((c * ∫ u in Set.Ioi a,
            Complex.exp (Complex.exp ((u : ℂ) + (psi : ℂ) * Complex.I) +
              ((α : ℂ) * n + α) * ((u : ℂ) + (psi : ℂ) * Complex.I))) -
          (c * ∫ u in Set.Ioi a,
            Complex.exp (Complex.exp ((u : ℂ) - (psi : ℂ) * Complex.I) +
              ((α : ℂ) * n + α) * ((u : ℂ) - (psi : ℂ) * Complex.I))) +
          Complex.I * (c * ∫ θ in -psi..psi,
            Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) +
              ((α : ℂ) * n + α) * ((a : ℂ) + (θ : ℂ) * Complex.I))))
      = c * ((2 * (π : ℂ) * Complex.I)⁻¹ *
          ((∫ u in Set.Ioi a,
              Complex.exp (Complex.exp ((u : ℂ) + (psi : ℂ) * Complex.I) +
                ((α : ℂ) * n + α) * ((u : ℂ) + (psi : ℂ) * Complex.I))) -
            (∫ u in Set.Ioi a,
              Complex.exp (Complex.exp ((u : ℂ) - (psi : ℂ) * Complex.I) +
                ((α : ℂ) * n + α) * ((u : ℂ) - (psi : ℂ) * Complex.I))) +
            Complex.I * ∫ θ in -psi..psi,
              Complex.exp (Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) +
                ((α : ℂ) * n + α) * ((a : ℂ) + (θ : ℂ) * Complex.I)))) := by ring
    _ = c * (Complex.Gamma (-(α : ℂ) * n + 1 - α))⁻¹ := by rw [← hinv]
    _ = (-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-(α : ℂ) * n + 1 - α)) := by
        dsimp only [c]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

/-- **Hankel contour representation of the Mainardi–Wright function**: for $0 < \alpha < 1$,
$a \in \mathbb{R}$, $\psi \in (\pi / 2, \pi)$, and $z \in \mathbb{C}$,
$$\Phi_\alpha(z) = \frac{1}{2\pi\mathrm{i}} \int_{H(a, \psi)}
  \exp\!\bigl(\mathrm{e}^w - z \mathrm{e}^{\alpha w} + \alpha w\bigr)\,\mathrm{d}w.$$ -/
theorem mainardiWright_eq_hankelLogPolarIntegral {α : ℝ} (_hα₀ : 0 < α) (hα₁ : α < 1)
    (a : ℝ) {psi : ℝ} (hpsi₁ : π / 2 < psi) (hpsi₂ : psi < π) (z : ℂ) :
    mainardiWright α z = (2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral a psi
        (fun w ↦ Complex.exp (Complex.exp w - z * Complex.exp ((α : ℂ) * w) + (α : ℂ) * w)) := by
  rw [mainardiWright_def]
  exact (hasSum_wright_hankel_series hα₁ a hpsi₁ hpsi₂ z).tsum_eq

/-- Power-series convergence of `mainardiWright α z` on all of $\mathbb{C}$ for
$0 < \alpha < 1$. -/
theorem hasSum_mainardiWright {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α)))
      (mainardiWright α z) := by
  have hpsi₁ : π / 2 < 3 * π / 4 := by linarith [Real.pi_pos]
  have hpsi₂ : 3 * π / 4 < π := by linarith [Real.pi_pos]
  rw [mainardiWright_eq_hankelLogPolarIntegral hα₀ hα₁ 0 hpsi₁ hpsi₂ z]
  exact hasSum_wright_hankel_series hα₁ 0 hpsi₁ hpsi₂ z

/-- Norm-summability of the Mainardi–Wright series on all of $\mathbb{C}$ for $0 < \alpha < 1$. -/
theorem summable_norm_mainardiWright_term {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ ‖(-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α))‖ := by
  let w : ℂ := -(((‖z‖ + 1 : ℝ) : ℂ))
  have h := (hasSum_mainardiWright hα₀ hα₁ w).summable
  have hpos : 0 < ‖z‖ + 1 := by positivity
  let q : ℝ := ‖z‖ / (‖z‖ + 1)
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := by dsimp only [q]; rw [div_lt_one hpos]; linarith
  obtain ⟨C, hC⟩ := (tendsto_zero_iff_norm_tendsto_zero.mp h.tendsto_atTop_zero).bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (max C 0))
  have hn_bd : ‖(-w) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α))‖ ≤ max C 0 :=
    (hC ⟨n, rfl⟩).trans (le_max_left C 0)
  have hnorm_w : ‖-w‖ = ‖z‖ + 1 := by
    dsimp only [w]; rw [neg_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hpow : (‖z‖ + 1) ^ n * q ^ n = ‖z‖ ^ n := by
    rw [← mul_pow]; dsimp only [q]; rw [mul_div_cancel₀ _ hpos.ne']
  calc ‖(-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α))‖
      = (‖(-w) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α))‖) * q ^ n := by
        rw [norm_div, norm_pow, norm_neg, norm_div, norm_pow, hnorm_w,
          div_mul_eq_mul_div, hpow]
    _ ≤ max C 0 * q ^ n := mul_le_mul_of_nonneg_right hn_bd (pow_nonneg hq₀ n)

/-- Power-series convergence of `mainardiWrightReal α x` on all of $\mathbb{R}$ for
$0 < \alpha < 1$. -/
theorem hasSum_mainardiWrightReal {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (-x) ^ n / ((n.factorial : ℝ) * Real.Gamma (-α * n + 1 - α)))
      (mainardiWrightReal α x) := by
  refine Complex.hasSum_ofReal.mp ?_
  rw [ofReal_mainardiWrightReal]
  exact (hasSum_mainardiWright hα₀ hα₁ (x : ℂ)).congr_fun (ofReal_mainardiWright_term α x)

/-- Continuity of `mainardiWright α` on $\mathbb{C}$ for $0 < \alpha < 1$. -/
theorem continuous_mainardiWright {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Continuous (mainardiWright α) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  let bd : ℕ → ℝ := fun n ↦
    ‖(-((R : ℂ))) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α))‖
  have hbd_sum : Summable bd := summable_norm_mainardiWright_term hα₀ hα₁ (R : ℂ)
  have hcont : ContinuousOn (fun z : ℂ ↦
      ∑' n : ℕ, (-z) ^ n / ((n.factorial : ℂ) * Complex.Gamma (-α * n + 1 - α)))
      (Metric.ball z₀ 1) := by
    refine continuousOn_tsum (fun n ↦ Continuous.continuousOn (by fun_prop)) hbd_sum
      (fun n z hz ↦ ?_)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ R := by
      dsimp only [R]
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by congr 1; ring
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + 1 := add_comm _ _
    dsimp only [bd]
    rw [norm_div, norm_pow, norm_neg, norm_div, norm_pow, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by dsimp only [R]; positivity)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzn n) (norm_nonneg _)
  exact (hcont.congr fun z _ ↦ rfl).continuousAt (Metric.ball_mem_nhds z₀ zero_lt_one)

/-- Continuity of `mainardiWrightReal α` on $\mathbb{R}$ for $0 < \alpha < 1$. -/
theorem continuous_mainardiWrightReal {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Continuous (mainardiWrightReal α) :=
  Complex.continuous_re.comp ((continuous_mainardiWright hα₀ hα₁).comp Complex.continuous_ofReal)

/-! ### Exact Bridge to `ProbabilityTheory.stableSubDensity` via Contour Deformation -/

private lemma integrableOn_exp_neg_mul_exp_mul_Ioi {δ α : ℝ} (hδ : 0 < δ) (hα₀ : 0 < α) (a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-δ * Real.exp (α * u) + α * u)) (Ioi a) := by
  have hlim : Tendsto (fun u : ℝ ↦ -δ * Real.exp (α * u) + (α + 1) * u) atTop atBot := by
    have h0 : Tendsto (fun v : ℝ ↦ v / Real.exp v) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun v ↦ by
        simp [Real.exp_neg, div_eq_mul_inv]
    have hmul_top : Tendsto (fun u : ℝ ↦ α * u) atTop atTop :=
      Tendsto.const_mul_atTop hα₀ tendsto_id
    have hcomp : Tendsto (fun u : ℝ ↦ (α * u) / Real.exp (α * u)) atTop (𝓝 0) :=
      h0.comp hmul_top
    have hsub : Tendsto (fun u : ℝ ↦ ((α + 1) / α) * ((α * u) / Real.exp (α * u)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (α + 1) / α)).mul hcomp
    have hfac : Tendsto (fun u : ℝ ↦ -δ + ((α + 1) / α) * ((α * u) / Real.exp (α * u)))
        atTop (𝓝 (-δ)) := by simpa using tendsto_const_nhds.add hsub
    have hexp_top : Tendsto (fun u : ℝ ↦ Real.exp (α * u)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hmul_top
    refine (Tendsto.atTop_mul_neg (neg_lt_zero.mpr hδ) hexp_top hfac).congr fun u ↦ ?_
    have hexp : Real.exp (α * u) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp, hα₀.ne']
  have hdom : ∀ᶠ u : ℝ in atTop,
      Real.exp (-δ * Real.exp (α * u) + α * u) ≤ Real.exp (-u) := by
    filter_upwards [hlim.eventually_le_atBot 0] with u hu
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a B
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-δ * Real.exp (α * u) + α * u)) (Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-δ * Real.exp (α * u) + α * u)) (Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hB u (le_trans (le_max_right a B) hu.le)
  rw [(Set.Ioc_union_Ioi_eq_Ioi (le_max_left a B)).symm]
  exact h1.union h2

private lemma fourier_stableSub_one_eq_hankel {α t psi : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) (hpsi₁ : π / 2 < psi) (hpsi₂ : psi < π) (hαpsi : α * psi < π / 2) :
    (ProbabilityTheory.stableSubDensity (2 * α) t 1 : ℂ) =
      ((α * t : ℝ) : ℂ) * ((2 * (π : ℂ) * Complex.I)⁻¹ *
        Complex.hankelLogPolarIntegral 0 psi
          (fun w ↦ Complex.exp (Complex.exp w - (t : ℂ) * Complex.exp ((α : ℂ) * w) +
            (α : ℂ) * w))) := by
  let S : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp w - (t : ℂ) * Complex.exp ((α : ℂ) * w) + (α : ℂ) * w)
  have hS_diff : Differentiable ℂ S := fun _ ↦ by dsimp only [S]; fun_prop
  have hS_cont : Continuous S := hS_diff.continuous
  have hS_norm : ∀ u θ : ℝ,
      ‖S ((u : ℂ) + (θ : ℂ) * Complex.I)‖ =
        Real.exp (Real.cos θ * Real.exp u - t * Real.cos (α * θ) * Real.exp (α * u) + α * u) := by
    intro u θ
    dsimp only [S]
    rw [Complex.norm_exp]
    have hre1 : (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).re = Real.cos θ * Real.exp u := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, mul_comm]
    have hre2 : (Complex.exp ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I))).re =
        Real.cos (α * θ) * Real.exp (α * u) := by
      have hw : (α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I) =
          ((α * u : ℝ) : ℂ) + ((α * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hw, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, mul_comm]
    have hre3 : ((α : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)).re = α * u := by
      simp [Complex.mul_re]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, hre1, hre3, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hre2]
    ring
  have hcos_αpsi_pos : 0 < Real.cos (α * psi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hα₀ (by linarith [Real.pi_pos] : 0 < psi)],
      hαpsi⟩
  let δ : ℝ := t * Real.cos (α * psi)
  have hδ : 0 < δ := mul_pos ht hcos_αpsi_pos
  have hS_upper : ∀ u θ : ℝ, π / 2 ≤ |θ| → |θ| ≤ psi →
      ‖S ((u : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ Real.exp (-δ * Real.exp (α * u) + α * u) := by
    intro u θ hθ_lo hθ_hi
    rw [hS_norm]
    have hcos_θ : Real.cos θ ≤ 0 := by
      rw [← Real.cos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ_lo (by linarith)
    have hcos_αθ : Real.cos (α * psi) ≤ Real.cos (α * θ) := by
      rw [← Real.cos_abs (α * θ), abs_mul, abs_of_pos hα₀]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hθ_hi hα₀.le)
    refine Real.exp_le_exp.mpr ?_
    have h1 : Real.cos θ * Real.exp u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcos_θ (Real.exp_pos u).le
    have h2 : δ * Real.exp (α * u) ≤ t * Real.cos (α * θ) * Real.exp (α * u) := by
      dsimp only [δ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_αθ ht.le)
        (Real.exp_pos _).le
    linarith
  have hint_line : ∀ σ : ℝ, π / 2 ≤ |σ| → |σ| ≤ psi →
      Integrable (fun u : ℝ ↦ S ((u : ℂ) + (σ : ℂ) * Complex.I)) := by
    intro σ hσ_lo hσ_hi
    have hiic : IntegrableOn (fun u : ℝ ↦ S ((u : ℂ) + (σ : ℂ) * Complex.I)) (Iic 0) := by
      refine (integrableOn_exp_mul_Iic hα₀ 0).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u _
      refine (hS_upper u σ hσ_lo hσ_hi).trans (Real.exp_le_exp.mpr ?_)
      linarith [mul_pos hδ (Real.exp_pos (α * u))]
    have hioi : IntegrableOn (fun u : ℝ ↦ S ((u : ℂ) + (σ : ℂ) * Complex.I)) (Ioi 0) := by
      refine (integrableOn_exp_neg_mul_exp_mul_Ioi hδ hα₀ 0).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact hS_upper u σ hσ_lo hσ_hi
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hiic.union hioi
  have hshift_line : ∀ c d : ℝ, c ≤ d →
      (∀ θ ∈ Icc c d, π / 2 ≤ |θ| ∧ |θ| ≤ psi) →
      (∫ u : ℝ, S ((u : ℂ) + (c : ℂ) * Complex.I)) =
        ∫ u : ℝ, S ((u : ℂ) + (d : ℂ) * Complex.I) := by
    intro c d hcd hθ_mem
    have hc_bd := hθ_mem c ⟨le_rfl, hcd⟩
    have hd_bd := hθ_mem d ⟨hcd, le_rfl⟩
    have hedge_top : Tendsto (fun R : ℝ ↦ ∫ θ in c..d, S ((R : ℂ) + (θ : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun R : ℝ ↦ (d - c) * Real.exp (-δ * Real.exp (α * R) + α * R))
          atTop (𝓝 0) := by
        have hbot : Tendsto (fun R : ℝ ↦ -δ * Real.exp (α * R) + α * R) atTop atBot := by
          have h0 : Tendsto (fun v : ℝ ↦ v / Real.exp v) atTop (𝓝 0) :=
            Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun v ↦ by
              simp [Real.exp_neg, div_eq_mul_inv]
          have hmul_top : Tendsto (fun R : ℝ ↦ α * R) atTop atTop :=
            Tendsto.const_mul_atTop hα₀ tendsto_id
          have hsub : Tendsto (fun R : ℝ ↦ (α * R) / Real.exp (α * R)) atTop (𝓝 0) :=
            h0.comp hmul_top
          have hfac : Tendsto (fun R : ℝ ↦ -δ + (α * R) / Real.exp (α * R)) atTop (𝓝 (-δ)) := by
            simpa using tendsto_const_nhds.add hsub
          have hexp_top : Tendsto (fun R : ℝ ↦ Real.exp (α * R)) atTop atTop :=
            Real.tendsto_exp_atTop.comp hmul_top
          refine (Tendsto.atTop_mul_neg (neg_lt_zero.mpr hδ) hexp_top hfac).congr fun R ↦ ?_
          have hexp : Real.exp (α * R) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp]
        simpa using (tendsto_const_nhds (x := d - c)).mul (Real.tendsto_exp_atBot.comp hbot)
      refine squeeze_zero_norm (fun R ↦ ?_) hlim
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := Real.exp (-δ * Real.exp (α * R) + α * R))
        (f := fun θ : ℝ ↦ S ((R : ℂ) + (θ : ℂ) * Complex.I)) (fun θ hθ ↦ ?_)
      · rwa [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm] at hbd
      · rw [Set.uIoc_of_le hcd] at hθ
        exact hS_upper R θ (hθ_mem θ ⟨hθ.1.le, hθ.2⟩).1 (hθ_mem θ ⟨hθ.1.le, hθ.2⟩).2
    have hedge_bot : Tendsto (fun R : ℝ ↦ ∫ θ in c..d, S ((-R : ℂ) + (θ : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      have hlim : Tendsto (fun R : ℝ ↦ (d - c) * Real.exp (α * (-R))) atTop (𝓝 0) := by
        have hbot0 : Tendsto (fun R : ℝ ↦ (-α) * R) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα₀) tendsto_id
        have hbot : Tendsto (fun R : ℝ ↦ α * (-R)) atTop atBot :=
          hbot0.congr fun R ↦ by ring
        simpa using (tendsto_const_nhds (x := d - c)).mul (Real.tendsto_exp_atBot.comp hbot)
      refine squeeze_zero_norm (fun R ↦ ?_) hlim
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := Real.exp (α * (-R)))
        (f := fun θ : ℝ ↦ S ((-R : ℂ) + (θ : ℂ) * Complex.I)) (fun θ hθ ↦ ?_)
      · rwa [abs_of_nonneg (sub_nonneg.mpr hcd), mul_comm] at hbd
      · rw [Set.uIoc_of_le hcd] at hθ
        have hup := hS_upper (-R) θ (hθ_mem θ ⟨hθ.1.le, hθ.2⟩).1 (hθ_mem θ ⟨hθ.1.le, hθ.2⟩).2
        rw [Complex.ofReal_neg] at hup
        exact hup.trans (Real.exp_le_exp.mpr (by linarith [mul_pos hδ (Real.exp_pos (α * -R))]))
    have hrect : ∀ R : ℝ,
        (∫ u in -R..R, S ((u : ℂ) + (c : ℂ) * Complex.I)) -
          (∫ u in -R..R, S ((u : ℂ) + (d : ℂ) * Complex.I)) =
        Complex.I * (∫ θ in c..d, S ((-R : ℂ) + (θ : ℂ) * Complex.I)) -
          Complex.I * (∫ θ in c..d, S ((R : ℂ) + (θ : ℂ) * Complex.I)) := by
      intro R
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        S ⟨-R, c⟩ ⟨R, d⟩ hS_diff.differentiableOn
      simp only [smul_eq_mul, Complex.ofReal_neg] at h0
      linear_combination h0
    have hL : Tendsto (fun R : ℝ ↦
        (∫ u in -R..R, S ((u : ℂ) + (c : ℂ) * Complex.I)) -
          (∫ u in -R..R, S ((u : ℂ) + (d : ℂ) * Complex.I)))
        atTop (𝓝 ((∫ u : ℝ, S ((u : ℂ) + (c : ℂ) * Complex.I)) -
          ∫ u : ℝ, S ((u : ℂ) + (d : ℂ) * Complex.I))) :=
      (intervalIntegral_tendsto_integral (hint_line c hc_bd.1 hc_bd.2)
        tendsto_neg_atTop_atBot tendsto_id).sub
        (intervalIntegral_tendsto_integral (hint_line d hd_bd.1 hd_bd.2)
          tendsto_neg_atTop_atBot tendsto_id)
    have hR : Tendsto (fun R : ℝ ↦
        Complex.I * (∫ θ in c..d, S ((-R : ℂ) + (θ : ℂ) * Complex.I)) -
          Complex.I * (∫ θ in c..d, S ((R : ℂ) + (θ : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      simpa using (hedge_bot.const_mul Complex.I).sub (hedge_top.const_mul Complex.I)
    exact sub_eq_zero.mp (tendsto_nhds_unique hL (hR.congr fun R ↦ (hrect R).symm))
  have hshift_up : (∫ u : ℝ, S ((u : ℂ) + ((π / 2 : ℝ) : ℂ) * Complex.I)) =
      ∫ u : ℝ, S ((u : ℂ) + (psi : ℂ) * Complex.I) :=
    hshift_line (π / 2) psi hpsi₁.le fun θ hθ ↦
      ⟨by rw [abs_of_nonneg (by linarith [Real.pi_pos, hθ.1])]; exact hθ.1,
        by rw [abs_of_nonneg (by linarith [Real.pi_pos, hθ.1])]; exact hθ.2⟩
  have hshift_dn : (∫ u : ℝ, S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I)) =
      ∫ u : ℝ, S ((u : ℂ) + ((-(π / 2) : ℝ) : ℂ) * Complex.I) :=
    hshift_line (-psi) (-(π / 2)) (by linarith) fun θ hθ ↦
      ⟨by rw [abs_of_neg (by linarith [Real.pi_pos, hθ.2])]; linarith [hθ.2],
        by rw [abs_of_neg (by linarith [Real.pi_pos, hθ.2])]; linarith [hθ.1]⟩
  have hhankel_eq_lines : Complex.hankelLogPolarIntegral 0 psi S =
      (∫ u : ℝ, S ((u : ℂ) + (psi : ℂ) * Complex.I)) -
        ∫ u : ℝ, S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I) := by
    have hsplit_line : ∀ σ : ℝ, π / 2 ≤ |σ| → |σ| ≤ psi →
        (∫ u : ℝ, S ((u : ℂ) + (σ : ℂ) * Complex.I)) =
          (∫ u in Iic (0 : ℝ), S ((u : ℂ) + (σ : ℂ) * Complex.I)) +
            ∫ u in Ioi (0 : ℝ), S ((u : ℂ) + (σ : ℂ) * Complex.I) := by
      intro σ hlo hhi
      have hi := hint_line σ hlo hhi
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn
          hi.integrableOn]
    have hiic_cancel :
        (∫ u in Iic (0 : ℝ), S ((u : ℂ) + (psi : ℂ) * Complex.I)) -
          (∫ u in Iic (0 : ℝ), S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I)) =
          Complex.I * ∫ θ in -psi..psi, S ((0 : ℂ) + (θ : ℂ) * Complex.I) := by
      have hrect_iic : ∀ R : ℝ,
          (∫ u in -R..(0 : ℝ), S ((u : ℂ) + (psi : ℂ) * Complex.I)) -
            (∫ u in -R..(0 : ℝ), S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I)) =
          Complex.I * (∫ θ in -psi..psi, S ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
            Complex.I * (∫ θ in -psi..psi, S ((-R : ℂ) + (θ : ℂ) * Complex.I)) := by
        intro R
        have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
          S ⟨-R, -psi⟩ ⟨0, psi⟩ hS_diff.differentiableOn
        simp only [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_zero] at h0 ⊢
        linear_combination -h0
      have hedge_bot : Tendsto (fun R : ℝ ↦
          ∫ θ in -psi..psi, S ((-R : ℂ) + (θ : ℂ) * Complex.I)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun R : ℝ ↦
            (2 * psi) * (Real.exp (Real.exp (-R)) * Real.exp (α * (-R)))) atTop (𝓝 0) := by
          have hexp_in : Tendsto (fun R : ℝ ↦ Real.exp (-R)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
          have hexp1 : Tendsto (fun R : ℝ ↦ Real.exp (Real.exp (-R))) atTop (𝓝 1) := by
            simpa only [Real.exp_zero, Function.comp_def] using
              (Real.continuous_exp.continuousAt (x := 0).tendsto.comp hexp_in)
          have hbot0 : Tendsto (fun R : ℝ ↦ (-α) * R) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα₀) tendsto_id
          have hbot_lin : Tendsto (fun R : ℝ ↦ α * (-R)) atTop atBot :=
            hbot0.congr fun R ↦ by ring
          have hexp2 : Tendsto (fun R : ℝ ↦ Real.exp (α * (-R))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp hbot_lin
          simpa using (tendsto_const_nhds (x := 2 * psi)).mul (hexp1.mul hexp2)
        have hlim' : Tendsto (fun R : ℝ ↦ (2 * psi) * Real.exp (Real.exp (-R) + α * (-R)))
            atTop (𝓝 0) :=
          hlim.congr fun R ↦ by rw [Real.exp_add]
        refine squeeze_zero_norm (fun R ↦ ?_) hlim'
        have hle_psi : -psi ≤ psi := by linarith [Real.pi_pos]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -psi) (b := psi)
          (C := Real.exp (Real.exp (-R) + α * (-R)))
          (f := fun θ : ℝ ↦ S ((-R : ℂ) + (θ : ℂ) * Complex.I)) (fun θ hθ ↦ ?_)
        · have habs : |psi - -psi| = 2 * psi := by
            rw [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos])]; ring
          rwa [habs, mul_comm] at hbd
        · rw [Set.uIoc_of_le hle_psi] at hθ
          have hθ_abs : |θ| ≤ psi := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
          have hcos_αθ_nn : 0 ≤ Real.cos (α * θ) := by
            rw [← Real.cos_abs (α * θ), abs_mul, abs_of_pos hα₀]
            have hlo : -(π / 2) ≤ α * |θ| := by
              have hnn : 0 ≤ α * |θ| := mul_nonneg hα₀.le (abs_nonneg θ)
              linarith [Real.pi_pos]
            have hhi : α * |θ| ≤ π / 2 :=
              (mul_le_mul_of_nonneg_left hθ_abs hα₀.le).trans hαpsi.le
            exact Real.cos_nonneg_of_mem_Icc ⟨hlo, hhi⟩
          have hn := hS_norm (-R) θ
          rw [Complex.ofReal_neg] at hn
          rw [hn]
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_of_le_one_left (Real.exp_pos (-R)).le (Real.cos_le_one θ)
          have h2 : 0 ≤ t * Real.cos (α * θ) * Real.exp (α * -R) := by positivity
          linarith
      have hL : Tendsto (fun R : ℝ ↦
          (∫ u in -R..(0 : ℝ), S ((u : ℂ) + (psi : ℂ) * Complex.I)) -
            (∫ u in -R..(0 : ℝ), S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I)))
          atTop (𝓝 ((∫ u in Iic (0 : ℝ), S ((u : ℂ) + (psi : ℂ) * Complex.I)) -
            ∫ u in Iic (0 : ℝ), S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I))) :=
        (intervalIntegral_tendsto_integral_Iic 0
          (hint_line psi (by rw [abs_of_pos (by linarith [Real.pi_pos])]; exact hpsi₁.le)
            (by rw [abs_of_pos (by linarith [Real.pi_pos])])).integrableOn
          tendsto_neg_atTop_atBot).sub
          (intervalIntegral_tendsto_integral_Iic 0
            (hint_line (-psi)
              (by rw [abs_of_neg (by linarith [Real.pi_pos]), neg_neg]; exact hpsi₁.le)
              (by rw [abs_of_neg (by linarith [Real.pi_pos]), neg_neg])).integrableOn
            tendsto_neg_atTop_atBot)
      have hR : Tendsto (fun R : ℝ ↦
          Complex.I * (∫ θ in -psi..psi, S ((0 : ℂ) + (θ : ℂ) * Complex.I)) -
            Complex.I * (∫ θ in -psi..psi, S ((-R : ℂ) + (θ : ℂ) * Complex.I)))
          atTop (𝓝 (Complex.I * ∫ θ in -psi..psi, S ((0 : ℂ) + (θ : ℂ) * Complex.I))) := by
        simpa using tendsto_const_nhds.sub (hedge_bot.const_mul Complex.I)
      exact tendsto_nhds_unique hL (hR.congr fun R ↦ (hrect_iic R).symm)
    rw [hsplit_line psi (by rw [abs_of_pos (by linarith [Real.pi_pos])]; exact hpsi₁.le)
        (by rw [abs_of_pos (by linarith [Real.pi_pos])]),
      hsplit_line (-psi) (by rw [abs_of_neg (by linarith [Real.pi_pos]), neg_neg]; exact hpsi₁.le)
        (by rw [abs_of_neg (by linarith [Real.pi_pos]), neg_neg]),
      Complex.hankelLogPolarIntegral_def]
    have hneg_ray : (∫ u in Ioi (0 : ℝ), S ((u : ℂ) - (psi : ℂ) * Complex.I)) =
        ∫ u in Ioi (0 : ℝ), S ((u : ℂ) + ((-psi : ℝ) : ℂ) * Complex.I) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hneg_ray, Complex.ofReal_zero]
    linear_combination -hiic_cancel
  have hpi_half_ray : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      (∫ u : ℝ, S ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) =
        ((sgn : ℂ) * Complex.I) *
          (∫ r in Ioi (0 : ℝ),
            (((α * t : ℝ) : ℂ))⁻¹ *
              Complex.exp ((sgn : ℂ) * (r : ℂ) * Complex.I -
                (t : ℂ) * ((sgn : ℂ) * (r : ℂ) * Complex.I) ^ (α : ℂ))) +
          (((α * t : ℝ) : ℂ))⁻¹ := by
    intro sgn hsgn
    let ω : ℂ := Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I)
    let P : ℝ → ℂ := fun u ↦
      Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) - 1
    let Q : ℝ → ℂ := fun u ↦
      (((α * t : ℝ) : ℂ))⁻¹ *
        Complex.exp (-(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ))
    let P' : ℝ → ℂ := fun u ↦
      ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) *
        Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ))
    let Q' : ℝ → ℂ := fun u ↦
      -ω * ((Real.exp (α * u) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ))
    have hαt_ne : ((α * t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hα₀ ht).ne'
    have hP_deriv : ∀ u : ℝ, HasDerivAt P (P' u) u := by
      intro u
      dsimp only [P, P']
      have h1 : HasDerivAt (fun x : ℝ ↦ (sgn : ℂ) * Complex.I * (Real.exp x : ℂ))
          ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) u :=
        ((Real.hasDerivAt_exp u).ofReal_comp).const_mul ((sgn : ℂ) * Complex.I)
      simpa [mul_comm] using h1.cexp.sub_const (1 : ℂ)
    have hQ_deriv : ∀ u : ℝ, HasDerivAt Q (Q' u) u := by
      intro u
      dsimp only [Q, Q']
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (α * x)) (Real.exp (α * u) * α) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul α).exp
      have h1 : HasDerivAt (fun x : ℝ ↦ -(t : ℂ) * ω * ((Real.exp (α * x) : ℝ) : ℂ))
          (-(t : ℂ) * ω * (((Real.exp (α * u) * α) : ℝ) : ℂ)) u :=
        (hexp.ofReal_comp).const_mul (-(t : ℂ) * ω)
      have h2 := h1.cexp.const_mul ((((α * t : ℝ) : ℂ))⁻¹)
      refine h2.congr_deriv ?_
      have hcast : (((Real.exp (α * u) * α : ℝ) : ℂ)) =
          ((Real.exp (α * u) : ℝ) : ℂ) * (α : ℂ) := by push_cast; ring
      rw [hcast]
      have hmul : (((α * t : ℝ) : ℂ))⁻¹ * ((α : ℂ) * (t : ℂ)) = 1 := by
        have : (α : ℂ) * (t : ℂ) = ((α * t : ℝ) : ℂ) := by push_cast; rfl
        rw [this, inv_mul_cancel₀ hαt_ne]
      linear_combination
        -ω * ((Real.exp (α * u) : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ)) * hmul
    have hPQ_deriv : ∀ u : ℝ, HasDerivAt (fun x ↦ P x * Q x) (P' u * Q u + P u * Q' u) u :=
      fun u ↦ (hP_deriv u).mul (hQ_deriv u)
    have hP_le_two : ∀ u : ℝ, ‖P u‖ ≤ 2 := by
      intro u
      dsimp only [P]
      calc ‖Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) - 1‖
          ≤ ‖Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by
            rw [Complex.norm_exp, norm_one]
            have hre : ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)).re = 0 := by simp
            rw [hre, Real.exp_zero]
        _ = 2 := by norm_num
    have hω_re : ω.re = Real.cos (π * α / 2) := by
      dsimp only [ω]
      rw [Complex.exp_ofReal_mul_I_re]
      rcases hsgn with rfl | rfl <;> simp
    have hre_arg : ∀ u : ℝ,
        (-(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ)).re =
          -(t * Real.cos (π * α / 2)) * Real.exp (α * u) := by
      intro u
      have hassoc : -(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ) =
          ((-t * Real.exp (α * u) : ℝ) : ℂ) * ω := by push_cast; ring
      rw [hassoc, Complex.re_ofReal_mul, hω_re]
      ring
    have hQ_norm : ∀ u : ℝ,
        ‖Q u‖ = (α * t)⁻¹ * Real.exp (-(t * Real.cos (π * α / 2)) * Real.exp (α * u)) := by
      intro u
      dsimp only [Q]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hα₀ ht).le,
        Complex.norm_exp, hre_arg u]
    have hPQ_bot : Tendsto (fun u : ℝ ↦ P u * Q u) atBot (𝓝 0) := by
      have hP_bot : Tendsto P atBot (𝓝 0) := by
        dsimp only [P]
        have hexp_bot : Tendsto (fun u : ℝ ↦ (Real.exp u : ℂ)) atBot (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_exp_atBot
        have harg_bot : Tendsto (fun u : ℝ ↦ (sgn : ℂ) * Complex.I * (Real.exp u : ℂ))
            atBot (𝓝 0) := by
          simpa using hexp_bot.const_mul ((sgn : ℂ) * Complex.I)
        have hcexp : Tendsto (fun u : ℝ ↦
            Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ))) atBot (𝓝 1) := by
          simpa only [Complex.exp_zero, Function.comp_def] using
            (Complex.continuous_exp.continuousAt (x := 0).tendsto.comp harg_bot)
        simpa using hcexp.sub_const (1 : ℂ)
      have hQ_le : ∀ u : ℝ, ‖Q u‖ ≤ (α * t)⁻¹ := by
        intro u
        rw [hQ_norm]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (mul_pos ht (cos_pi_mul_div_two_pos hα₀ hα₁)).le)
              (Real.exp_pos _).le))
      have hnorm_zero : Tendsto (fun u : ℝ ↦ ‖P u‖ * (α * t)⁻¹) atBot (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hP_bot).mul_const (α * t)⁻¹
      refine squeeze_zero_norm (fun u ↦ ?_) hnorm_zero
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hQ_le u) (norm_nonneg _)
    have hQ_norm_top : Tendsto (fun u : ℝ ↦ ‖Q u‖) atTop (𝓝 0) := by
      simp_rw [hQ_norm]
      have hbot : Tendsto (fun u : ℝ ↦
          -(t * Real.cos (π * α / 2)) * Real.exp (α * u)) atTop atBot :=
        (Tendsto.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (mul_pos ht (cos_pi_mul_div_two_pos hα₀ hα₁)))
          (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hα₀ tendsto_id))).congr
          fun _ ↦ rfl
      simpa using (tendsto_const_nhds (x := (α * t)⁻¹)).mul (Real.tendsto_exp_atBot.comp hbot)
    have hPQ_top : Tendsto (fun u : ℝ ↦ P u * Q u) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun u ↦ ?_) (by simpa using hQ_norm_top.const_mul 2)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hP_le_two u) (norm_nonneg _)
    let g_fourier : ℝ → ℂ := fun r ↦
      (((α * t : ℝ) : ℂ))⁻¹ *
        Complex.exp ((sgn : ℂ) * (r : ℂ) * Complex.I -
          (t : ℂ) * ((sgn : ℂ) * (r : ℂ) * Complex.I) ^ (α : ℂ))
    have hcpow_sgn : ∀ r : ℝ, 0 < r →
        ((sgn : ℂ) * (r : ℂ) * Complex.I) ^ (α : ℂ) = ((r ^ α : ℝ) : ℂ) * ω := by
      intro r hr
      dsimp only [ω]
      rcases hsgn with rfl | rfl
      · simp only [Complex.ofReal_one, one_mul, cpow_ofReal_pos_mul_I hr, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      · simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
          cpow_neg_ofReal_pos_mul_I hr, Complex.ofReal_mul, Complex.exp_mul_I, Complex.cos_neg,
          Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
    have hP'Q_eq : ∀ u : ℝ,
        P' u * Q u = ((sgn : ℂ) * Complex.I) * ((Real.exp u : ℂ) * g_fourier (Real.exp u)) := by
      intro u
      dsimp only [P', Q, g_fourier]
      rw [hcpow_sgn (Real.exp u) (Real.exp_pos u),
        Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, mul_comm u α,
        sub_eq_add_neg, Complex.exp_add]
      have harg : (sgn : ℂ) * (Real.exp u : ℂ) * Complex.I =
          (sgn : ℂ) * Complex.I * (Real.exp u : ℂ) := by ring
      have harg2 : -((t : ℂ) * (((Real.exp (α * u) : ℝ) : ℂ) * ω)) =
          -(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ) := by ring
      rw [harg, harg2]
      ring
    have hPQ'_eq : ∀ u : ℝ,
        P u * Q' u = -S ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I) + (-Q' u) := by
      intro u
      dsimp only [P, Q', S, ω]
      have hexp1 : Complex.exp ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I) =
          (sgn : ℂ) * Complex.I * (Real.exp u : ℂ) := by
        rw [Complex.exp_add]
        rcases hsgn with rfl | rfl
        · rw [one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
            ← Complex.ofReal_exp, Complex.ofReal_one]
          ring
        · rw [neg_one_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
            Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I,
            ← Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one]
          ring
      have hexp2 : Complex.exp ((α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) =
          ((Real.exp (α * u) : ℝ) : ℂ) *
            Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) := by
        have hw : (α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I) =
            ((α * u : ℝ) : ℂ) + ((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hw, Complex.exp_add, ← Complex.ofReal_exp]
      have hexp3 : Complex.exp ((α : ℂ) * (u : ℂ) +
          ((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) =
          ((Real.exp (α * u) : ℝ) : ℂ) *
            Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      have hS_split : Complex.exp (Complex.exp ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I) -
          (t : ℂ) * Complex.exp ((α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) +
          (α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) *
            Complex.exp (-(t : ℂ) *
              Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (α * u) : ℝ) : ℂ)) *
            (((Real.exp (α * u) : ℝ) : ℂ) *
              Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I)) := by
        have hlin : (α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I) =
            (α : ℂ) * (u : ℂ) + ((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        calc Complex.exp
                (Complex.exp ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I) -
                  (t : ℂ) *
                    Complex.exp ((α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) +
                  (α : ℂ) * ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I))
            = Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ) +
                (-(t : ℂ) * Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) *
                  ((Real.exp (α * u) : ℝ) : ℂ)) +
                ((α : ℂ) * (u : ℂ) + ((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I)) := by
              rw [hexp1, hexp2, hlin]; congr 1; ring
          _ = Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) *
                Complex.exp (-(t : ℂ) * Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) *
                  ((Real.exp (α * u) : ℝ) : ℂ)) *
                Complex.exp ((α : ℂ) * (u : ℂ) +
                  ((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) := by
              rw [Complex.exp_add, Complex.exp_add]
          _ = Complex.exp ((sgn : ℂ) * Complex.I * (Real.exp u : ℂ)) *
                Complex.exp (-(t : ℂ) * Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I) *
                  ((Real.exp (α * u) : ℝ) : ℂ)) *
                (((Real.exp (α * u) : ℝ) : ℂ) *
                  Complex.exp (((sgn * (π * α / 2) : ℝ) : ℂ) * Complex.I)) := by rw [hexp3]
      rw [hS_split]
      ring
    have hint_g : IntegrableOn g_fourier (Ioi 0) := by
      have hline :=
        (integrable_bromwich_line (lam := 1) hα₀ hα₁ ht le_rfl).integrableOn (s := Ioi 0)
      rcases hsgn with rfl | rfl
      · refine IntegrableOn.congr_fun (hline.const_mul ((((α * t : ℝ) : ℂ))⁻¹))
          (fun r _ ↦ ?_) measurableSet_Ioi
        dsimp only [g_fourier]; simp
      · have hneg := (integrable_bromwich_line (lam := 1) hα₀ hα₁ ht le_rfl).comp_neg.integrableOn
          (s := Ioi 0)
        refine IntegrableOn.congr_fun (hneg.const_mul ((((α * t : ℝ) : ℂ))⁻¹))
          (fun r _ ↦ ?_) measurableSet_Ioi
        dsimp only [g_fourier]; simp [neg_mul]
    have hint_P'Q : Integrable (fun u : ℝ ↦ P' u * Q u) := by
      have hcomp : Integrable (fun u : ℝ ↦ Real.exp u • g_fourier (Real.exp u)) :=
        (integrable_comp_exp g_fourier).mpr hint_g
      refine (hcomp.const_mul ((sgn : ℂ) * Complex.I)).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [hP'Q_eq u, Complex.real_smul]
    have hint_Q' : Integrable Q' := by
      let c₀ : ℝ := t * Real.cos (π * α / 2)
      have hc₀ : 0 < c₀ := mul_pos ht (cos_pi_mul_div_two_pos hα₀ hα₁)
      have hiic : IntegrableOn Q' (Iic 0) := by
        refine (integrableOn_exp_mul_Iic hα₀ 0).mono'
          (Continuous.aestronglyMeasurable (by dsimp only [Q']; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic] with u _
        dsimp only [Q']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
          hre_arg u]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (Real.exp_pos _).le))
      have hioi : IntegrableOn Q' (Ioi 0) := by
        refine (integrableOn_exp_neg_mul_exp_mul_Ioi hc₀ hα₀ 0).mono'
          (Continuous.aestronglyMeasurable (by dsimp only [Q']; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        dsimp only [Q']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
          hre_arg u, ← Real.exp_add]
        exact le_of_eq (congrArg Real.exp (by dsimp only [c₀]; ring))
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact hiic.union hioi
    have hint_S_sgn : Integrable
        (fun u : ℝ ↦ S ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) := by
      have habs : |sgn * (π / 2)| = π / 2 := by
        rcases hsgn with rfl | rfl
        · rw [one_mul, abs_of_pos (half_pos Real.pi_pos)]
        · rw [neg_one_mul, abs_neg, abs_of_pos (half_pos Real.pi_pos)]
      exact hint_line (sgn * (π / 2)) (by rw [habs]) (by rw [habs]; exact hpsi₁.le)
    have hint_PQ' : Integrable (fun u : ℝ ↦ P u * Q' u) := by
      refine (hint_S_sgn.neg.add hint_Q'.neg).congr (ae_of_all _ fun u ↦ (hPQ'_eq u).symm)
    have hftc_PQ : ∫ u : ℝ, (P' u * Q u + P u * Q' u) = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hPQ_deriv (hint_P'Q.add hint_PQ')
        hPQ_bot hPQ_top
    have hQ_bot_val : Tendsto Q atBot (𝓝 ((((α * t : ℝ) : ℂ))⁻¹)) := by
      dsimp only [Q]
      have hexp_bot : Tendsto (fun u : ℝ ↦ ((Real.exp (α * u) : ℝ) : ℂ)) atBot (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp
          (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hα₀ tendsto_id))
      have harg_bot : Tendsto (fun u : ℝ ↦ -(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ))
          atBot (𝓝 0) := by
        simpa using hexp_bot.const_mul (-(t : ℂ) * ω)
      have hcexp : Tendsto (fun u : ℝ ↦
          Complex.exp (-(t : ℂ) * ω * ((Real.exp (α * u) : ℝ) : ℂ))) atBot (𝓝 1) := by
        simpa only [Complex.exp_zero, Function.comp_def] using
          (Complex.continuous_exp.continuousAt (x := 0).tendsto.comp harg_bot)
      simpa using hcexp.const_mul ((((α * t : ℝ) : ℂ))⁻¹)
    have hQ_top_val : Tendsto Q atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hQ_norm_top
    have hftc_Q : ∫ u : ℝ, Q' u = -((((α * t : ℝ) : ℂ))⁻¹) := by
      simpa using integral_of_hasDerivAt_of_tendsto hQ_deriv hint_Q' hQ_bot_val hQ_top_val
    have hsplit_PQ : (∫ u : ℝ, P' u * Q u) + (∫ u : ℝ, P u * Q' u) = 0 := by
      rw [← integral_add hint_P'Q hint_PQ', hftc_PQ]
    have hPQ'_int : (∫ u : ℝ, P u * Q' u) =
        -(∫ u : ℝ, S ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)) +
          (((α * t : ℝ) : ℂ))⁻¹ := by
      let S_sgn : ℝ → ℂ := fun u ↦ S ((u : ℂ) + ((sgn * (π / 2) : ℝ) : ℂ) * Complex.I)
      have hcongr : (∫ u : ℝ, P u * Q' u) = ∫ u : ℝ, (-S_sgn) u + (-Q') u :=
        integral_congr_ae (ae_of_all _ fun u ↦ hPQ'_eq u)
      have hneg1 : (∫ u : ℝ, (-S_sgn) u) = -(∫ u : ℝ, S_sgn u) := integral_neg S_sgn
      have hneg2 : (∫ u : ℝ, (-Q') u) = -(∫ u : ℝ, Q' u) := integral_neg Q'
      rw [hcongr, integral_add hint_S_sgn.neg hint_Q'.neg, hneg1, hneg2, hftc_Q, neg_neg]
    have hP'Q_int : (∫ u : ℝ, P' u * Q u) =
        ((sgn : ℂ) * Complex.I) * ∫ r in Ioi (0 : ℝ), g_fourier r := by
      have hcongr : (∫ u : ℝ, P' u * Q u) =
          ∫ u : ℝ, ((sgn : ℂ) * Complex.I) * (Real.exp u • g_fourier (Real.exp u)) := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [hP'Q_eq u, Complex.real_smul]
      rw [hcongr, integral_const_mul, integral_comp_exp g_fourier]
    linear_combination -hsplit_PQ + hPQ'_int + hP'Q_int
  have hup := hpi_half_ray 1 (Or.inl rfl)
  have hdn := hpi_half_ray (-1) (Or.inr rfl)
  simp only [one_mul, Complex.ofReal_one] at hup
  rw [hshift_up] at hup
  simp only [neg_one_mul] at hdn
  rw [← hshift_dn] at hdn
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at hdn
  have hhankel_val : Complex.hankelLogPolarIntegral 0 psi S =
      Complex.I * (((α * t : ℝ) : ℂ))⁻¹ *
        ∫ y : ℝ, Complex.exp (((y : ℂ) * Complex.I) * (1 : ℂ) -
          (t : ℂ) * ((y : ℂ) * Complex.I) ^ (α : ℂ)) := by
    let h_int : ℝ → ℂ := fun y ↦
      Complex.exp (((y : ℂ) * Complex.I) * (1 : ℂ) -
        (t : ℂ) * ((y : ℂ) * Complex.I) ^ (α : ℂ))
    have hint_h : Integrable h_int :=
      (integrable_bromwich_line (lam := 1) hα₀ hα₁ ht le_rfl).congr
        (ae_of_all _ fun y ↦ by dsimp only [h_int]; simp)
    have hsplit_R : (∫ y : ℝ, h_int y) =
        (∫ r in Ioi (0 : ℝ), h_int (-r)) + ∫ r in Ioi (0 : ℝ), h_int r := by
      have hu : (∫ y : ℝ, h_int y) =
          (∫ y in Iic (0 : ℝ), h_int y) + ∫ y in Ioi (0 : ℝ), h_int y := by
        rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hint_h.integrableOn hint_h.integrableOn]
      have hiic_neg : (∫ y in Iic (0 : ℝ), h_int y) = ∫ r in Ioi (0 : ℝ), h_int (-r) := by simp
      rw [hu, hiic_neg]
    have hpos_int : (∫ r in Ioi (0 : ℝ),
          (((α * t : ℝ) : ℂ))⁻¹ *
            Complex.exp ((r : ℂ) * Complex.I - (t : ℂ) * ((r : ℂ) * Complex.I) ^ (α : ℂ))) =
        (((α * t : ℝ) : ℂ))⁻¹ * ∫ r in Ioi (0 : ℝ), h_int r := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [h_int]; simp
    have hneg_int : (∫ r in Ioi (0 : ℝ),
          (((α * t : ℝ) : ℂ))⁻¹ *
            Complex.exp (-(r : ℂ) * Complex.I - (t : ℂ) * (-(r : ℂ) * Complex.I) ^ (α : ℂ))) =
        (((α * t : ℝ) : ℂ))⁻¹ * ∫ r in Ioi (0 : ℝ), h_int (-r) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [h_int]; simp [neg_mul]
    rw [hpos_int] at hup
    rw [hneg_int] at hdn
    rw [Complex.ofReal_neg] at hhankel_eq_lines
    rw [hhankel_eq_lines, hup, hdn, hsplit_R]
    ring
  rw [ofReal_stableSubDensity_eq_fourier hα₀ hα₁ ht 1]
  change (2 * (π : ℂ))⁻¹ * _ = ((α * t : ℝ) : ℂ) * ((2 * (π : ℂ) * Complex.I)⁻¹ *
    Complex.hankelLogPolarIntegral 0 psi S)
  rw [hhankel_val]
  have hαt_ne : ((α * t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hα₀ ht).ne'
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hαt_ne, hI_ne, hpi_ne]
  congr 1
  ext y
  simp [mul_comm]

/-- **Exact bridge between `mainardiWrightReal` and `ProbabilityTheory.stableSubDensity`**:
for $0 < \alpha < 1$ and $t > 0$,
$$\Phi_\alpha(t) = (\alpha t)^{-1}\,\eta_{2\alpha}(t, 1).$$ -/
theorem mainardiWrightReal_eq_stableSubDensity {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ht : 0 < t) :
    mainardiWrightReal α t = (α * t)⁻¹ * ProbabilityTheory.stableSubDensity (2 * α) t 1 := by
  let psi : ℝ := (π / 2 + min π (π / (2 * α))) / 2
  have hmin_gt : π / 2 < min π (π / (2 * α)) := by
    refine lt_min (by linarith [Real.pi_pos]) ?_
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hpsi₁ : π / 2 < psi := by dsimp only [psi]; linarith
  have hpsi₂ : psi < π := by
    have hle : min π (π / (2 * α)) ≤ π := min_le_left _ _
    dsimp only [psi]; linarith
  have hαpsi : α * psi < π / 2 := by
    have hlt : psi < π / (2 * α) := by
      have hle : min π (π / (2 * α)) ≤ π / (2 * α) := min_le_right _ _
      dsimp only [psi]; linarith
    have hmul := mul_lt_mul_of_pos_left hlt hα₀
    calc α * psi < α * (π / (2 * α)) := hmul
      _ = π / 2 := by field_simp [hα₀.ne']
  apply Complex.ofReal_injective
  rw [ofReal_mainardiWrightReal, mainardiWright_eq_hankelLogPolarIntegral hα₀ hα₁ 0 hpsi₁ hpsi₂,
    Complex.ofReal_mul, Complex.ofReal_inv,
    fourier_stableSub_one_eq_hankel hα₀ hα₁ ht hpsi₁ hpsi₂ hαpsi,
    ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos hα₀ ht).ne'), one_mul]

end Papers.arxiv_2207_14110
