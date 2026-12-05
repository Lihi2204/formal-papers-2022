module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2210_09816.NonlocalOperators
public import Papers.arxiv_2210_09816.VarianceGammaProcess

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sharp Origin Regularity, Global Non-Local Equations (`1 < 2 a t`), and Breakdown Thresholds

Establishes the sharp origin regularity thresholds for the symmetric and drifted Variance Gamma
densities in Fausto Colantoni, *Variance Gamma (non-local) equations* (`arXiv:2210.09816v1`),
proved under standard Lean axioms:

1. **Global Fourier-analytic non-local & Phillips equations (`1 < 2 a t`, all `x : ℝ`)**:
   continuity, $L^1$ characteristic-function decay, Fourier inversion, time differentiability,
   Hölder-exponent integrability on $(0, \infty)$ for the generalized Weyl and Phillips jump
   integrands at all $x \in \mathbb{R}$ (including $x = 0$), and all five global evolution and
   operator identities.
2. **Sharp analytical breakdown thresholds at `x = 0`**: density divergence & blow-up for
   $2 a t \le 1$, non-differentiability for $1 < 2 a t$ and $a t \le 1$, non-twice-differentiability
   for $1 < a t$ and $2 a t \le 3$, and the joint witness `witness_originRegularityEquations`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Continuity, Characteristic-Function Integrability, and Fourier Inversion -/

private lemma sqrt_four_pi_mul (s : ℝ) :
    Real.sqrt (4 * Real.pi * s) = 2 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
    Real.sqrt_eq_rpow s]

private lemma integrableOn_rpow_mul_exp_neg_Ioi {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ s ^ q * Real.exp (-b * s)) (Ioi 0) := by
  have hα : 0 < q + 1 := by linarith
  refine IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_gammaSubordinatorDensity (a := q + 1)
    (b := b) (t := 1) (lam := 0) hα hb zero_lt_one le_rfl).const_mul
      (b ^ (q + 1) / Real.Gamma (q + 1))⁻¹) (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [gammaSubordinatorDensity_of_pos hα hb zero_lt_one hs, mul_one, add_sub_cancel_right,
    mul_assoc, inv_mul_cancel_left₀ (by positivity)]

private lemma integrableOn_rpow_mul_gammaSubordinatorDensity {q a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hq : 0 < a * t + q) :
    IntegrableOn (fun s : ℝ ↦ s ^ q * gammaSubordinatorDensity a b t s) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_rpow_mul_exp_neg_Ioi (q := a * t + q - 1)
    (by linarith) hb).const_mul (b ^ (a * t) / Real.Gamma (a * t)))
      (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  rw [gammaSubordinatorDensity_of_pos ha hb ht hs,
    show s ^ (a * t + q - 1) = s ^ q * s ^ (a * t - 1) by
      rw [← Real.rpow_add hs]; congr 1; ring]; ring

private lemma heatKernelPDE_le_rpow {s : ℝ} (hs : 0 < s) (x : ℝ) :
    heatKernelPDE s x ≤ (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
  refine (heatKernelPDE_le_inv_sqrt hs x).trans_eq ?_
  rw [one_div, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (4 * Real.pi),
    Real.sqrt_eq_rpow s, mul_inv, Real.rpow_neg (by positivity), Real.rpow_neg hs.le]

private lemma integrableOn_driftedHeatKernelPDE_mul_gamma_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦ driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s) (Ioi 0) := by
  refine ((integrableOn_rpow_mul_gammaSubordinatorDensity (q := -(1 / 2 : ℝ)) ha hb ht
    (by linarith)).const_mul ((4 * Real.pi) ^ (-(1 / 2 : ℝ)))).mono'
    (((measurable_uncurry_heatKernelPDE.comp
      (measurable_id.prodMk (measurable_const.sub (measurable_const.mul measurable_id)))).mul
      (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_of_nonneg (mul_nonneg (driftedHeatKernelPDE_nonneg θ s x)
    (gammaSubordinatorDensity_nonneg a b t s)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_rpow hs (x - θ * s))
    (gammaSubordinatorDensity_nonneg a b t s)

/-- Spatial continuity of `driftedVgDensity a b θ t` on all of `ℝ` whenever `1 < 2 * a * t`. -/
theorem continuous_driftedVgDensity_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ : ℝ) :
    Continuous (driftedVgDensity a b θ t) := by
  rw [show driftedVgDensity a b θ t = fun x : ℝ ↦
      ∫ s in Ioi (0 : ℝ), driftedHeatKernelPDE θ s x * gammaSubordinatorDensity a b t s from
    funext (driftedVgDensity_of_pos ha hb ht θ)]
  refine continuous_of_dominated
    (bound := fun s : ℝ ↦
      (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (s ^ (-(1 / 2 : ℝ)) * gammaSubordinatorDensity a b t s))
    (fun x ↦ (integrableOn_driftedHeatKernelPDE_mul_gamma_of_two_mul_gt_one ha hb ht hat θ x).1)
    (fun x ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (driftedHeatKernelPDE_nonneg θ s x)
        (gammaSubordinatorDensity_nonneg a b t s)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_rpow hs (x - θ * s))
        (gammaSubordinatorDensity_nonneg a b t s))
    ((integrableOn_rpow_mul_gammaSubordinatorDensity (q := -(1 / 2 : ℝ))
      ha hb ht (by linarith)).const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      exact ((contDiff_heatKernelPDE s).continuous.comp
        (continuous_id.sub continuous_const)).mul_const _)

/-- Spatial continuity of `vgDensity a b t` on all of `ℝ` whenever `1 < 2 * a * t`. -/
theorem continuous_vgDensity_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) :
    Continuous (vgDensity a b t) := by
  simpa only [show vgDensity a b t = driftedVgDensity a b 0 t from
    (funext (driftedVgDensity_zero_drift a b t)).symm] using
    continuous_driftedVgDensity_of_two_mul_gt_one ha hb ht hat 0

private lemma exists_bound_vgDensity_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) :
    ∃ M₀ : ℝ, ∀ x : ℝ, |vgDensity a b t x| ≤ M₀ := by
  have hdom := (integrableOn_rpow_mul_gammaSubordinatorDensity (q := -(1 / 2 : ℝ))
    ha hb ht (by linarith)).const_mul ((4 * Real.pi) ^ (-(1 / 2 : ℝ)))
  refine ⟨∫ s in Ioi (0 : ℝ),
      (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (s ^ (-(1 / 2 : ℝ)) * gammaSubordinatorDensity a b t s),
    fun x ↦ ?_⟩
  rw [abs_of_nonneg (vgDensity_nonneg a b t x), vgDensity_of_pos ha hb ht x]
  refine setIntegral_mono_on (by simpa [driftedHeatKernelPDE_zero_left] using
    integrableOn_driftedHeatKernelPDE_mul_gamma_of_two_mul_gt_one ha hb ht hat 0 x)
    hdom measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_rpow hs x)
    (gammaSubordinatorDensity_nonneg a b t s)

private lemma norm_cexp_neg_I_mul (x ξ : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) * (ξ : ℂ) = ((-(x * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_cexp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma driftedCharBase_re {b : ℝ} (θ ξ : ℝ) :
    (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b).re = 1 + ξ ^ 2 / b := by
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, zero_mul, sub_zero, mul_zero, zero_div, sub_self, ← Complex.ofReal_pow]

private lemma driftedCharBase_ne_zero {b : ℝ} (hb : 0 < b) (θ ξ : ℝ) :
    (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  rw [driftedCharBase_re, Complex.zero_re] at hre
  linarith [show (0 : ℝ) < 1 + ξ ^ 2 / b by positivity]

private lemma driftedCharBase_mem_slitPlane {b : ℝ} (hb : 0 < b) (θ ξ : ℝ) :
    (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [driftedCharBase_re]; positivity))

private lemma norm_driftedCharFun_le {b a t : ℝ} (hb : 0 < b) (hat : 0 ≤ a * t) (θ ξ : ℝ) :
    ‖(1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))‖ ≤
      (1 + ξ ^ 2 / b) ^ (-(a * t)) := by
  set z : ℂ := 1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b
  have hz : z ≠ 0 := driftedCharBase_ne_zero hb θ ξ
  have hle : 1 + ξ ^ 2 / b ≤ ‖z‖ :=
    driftedCharBase_re (b := b) θ ξ ▸ (le_abs_self _).trans (Complex.abs_re_le_norm z)
  rw [show -(a * t : ℂ) = ((-(a * t) : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero hz, Complex.norm_exp, Complex.mul_re, Complex.log_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)

private lemma integrable_one_add_sq_div_rpow {b q : ℝ} (hb : 0 < b) (hq : 1 < 2 * q) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2 / b) ^ (-q)) volume := by
  have hbase : Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-q)) volume :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 2 * q)
      (by simpa using hq)).congr (ae_of_all _ fun u ↦ by
        dsimp only; simp only [Real.norm_eq_abs, sq_abs]; congr 1; ring)
  refine (hbase.comp_mul_left' (inv_ne_zero (Real.sqrt_pos.mpr hb).ne')).congr
    (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Function.comp_def]; congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt hb.le, inv_mul_eq_div]

private lemma integrable_abs_rpow_mul_one_add_sq_div_rpow {b α q : ℝ}
    (hb : 0 < b) (hα : 0 ≤ α) (hq : α + 1 < 2 * q) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ α * (1 + ξ ^ 2 / b) ^ (-q)) volume := by
  refine ((integrable_one_add_sq_div_rpow hb (q := q - α / 2) (by linarith)).const_mul
    (b ^ (α / 2))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < 1 + ξ ^ 2 / b := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg hpos.le _))]
  have habs : |ξ| ^ α ≤ b ^ (α / 2) * (1 + ξ ^ 2 / b) ^ (α / 2) := by
    rw [show |ξ| ^ α = (b * (ξ ^ 2 / b)) ^ (α / 2) by
      rw [mul_div_cancel₀ _ hb.ne', ← sq_abs ξ, ← Real.rpow_natCast |ξ| 2,
        ← Real.rpow_mul (abs_nonneg ξ)]; congr 1; push_cast; ring,
      Real.mul_rpow hb.le (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
      (Real.rpow_nonneg hb.le _)
  calc |ξ| ^ α * (1 + ξ ^ 2 / b) ^ (-q)
      ≤ (b ^ (α / 2) * (1 + ξ ^ 2 / b) ^ (α / 2)) * (1 + ξ ^ 2 / b) ^ (-q) :=
        mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hpos.le _)
    _ = b ^ (α / 2) * (1 + ξ ^ 2 / b) ^ (-(q - α / 2)) := by
        rw [mul_assoc, ← Real.rpow_add hpos]; congr 2; ring

private lemma integrable_norm_clog_mul_one_add_sq_div_rpow {b q : ℝ} (hb : 0 < b)
    (hq : 1 < 2 * q) {f : ℝ → ℂ} (hf_meas : Measurable f) (hf_re : ∀ ξ : ℝ, 1 ≤ (f ξ).re)
    {C : ℝ} (hC : 0 < C) (hf_norm : ∀ ξ : ℝ, ‖f ξ‖ ≤ C * (1 + ξ ^ 2 / b)) :
    Integrable (fun ξ : ℝ ↦ ‖Complex.log (f ξ)‖ * (1 + ξ ^ 2 / b) ^ (-q)) volume := by
  let δ : ℝ := (2 * q - 1) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine (((integrable_one_add_sq_div_rpow hb (q := q - δ) (by dsimp [δ]; linarith)).const_mul
    (C ^ δ / δ)).add ((integrable_one_add_sq_div_rpow hb hq).const_mul Real.pi)).mono'
    ((Complex.measurable_log.comp hf_meas).norm.mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have hpos : 0 < 1 + ξ ^ 2 / b := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _))]
  have h1 : 1 ≤ ‖f ξ‖ := (hf_re ξ).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hlog : ‖Complex.log (f ξ)‖ ≤ C ^ δ / δ * (1 + ξ ^ 2 / b) ^ δ + Real.pi := by
    have hrl : Real.log ‖f ξ‖ ≤ ‖f ξ‖ ^ δ / δ := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < ‖f ξ‖) δ)
      rw [Real.log_rpow (by linarith)] at hle; exact (le_div_iff₀ hδ).mpr (by linarith)
    calc ‖Complex.log (f ξ)‖
        ≤ |(Complex.log (f ξ)).re| + |(Complex.log (f ξ)).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = Real.log ‖f ξ‖ + |(f ξ).arg| := by
          rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg h1)]
      _ ≤ ‖f ξ‖ ^ δ / δ + Real.pi := add_le_add hrl (Complex.abs_arg_le_pi _)
      _ ≤ (C * (1 + ξ ^ 2 / b)) ^ δ / δ + Real.pi := by gcongr; exact hf_norm ξ
      _ = C ^ δ / δ * (1 + ξ ^ 2 / b) ^ δ + Real.pi := by
          rw [Real.mul_rpow hC.le hpos.le]; ring
  calc ‖Complex.log (f ξ)‖ * (1 + ξ ^ 2 / b) ^ (-q)
      ≤ (C ^ δ / δ * (1 + ξ ^ 2 / b) ^ δ + Real.pi) * (1 + ξ ^ 2 / b) ^ (-q) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hpos.le _)
    _ = C ^ δ / δ * (1 + ξ ^ 2 / b) ^ (-(q - δ)) + Real.pi * (1 + ξ ^ 2 / b) ^ (-q) := by
        rw [add_mul, mul_assoc, ← Real.rpow_add hpos]; congr 3; ring

private lemma abs_div_sqrt_le_one_add_sq_div {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    |ξ| / Real.sqrt b ≤ 1 + ξ ^ 2 / b := by
  have hsq := sq_nonneg (|ξ| / Real.sqrt b - 1)
  have hdiv : (|ξ| / Real.sqrt b) ^ 2 = ξ ^ 2 / b := by
    rw [div_pow, sq_abs, Real.sq_sqrt hb.le]
  nlinarith

private lemma integrable_norm_clog_linear_mul_rpow {b q r : ℝ} (hb : 0 < b) (hq : 1 < 2 * q)
    (hr : 0 < r) (s : ℝ) :
    Integrable (fun ξ : ℝ ↦ ‖Complex.log (1 - (s : ℂ) * Complex.I * (ξ : ℂ) / r)‖ *
      (1 + ξ ^ 2 / b) ^ (-q)) volume := by
  refine integrable_norm_clog_mul_one_add_sq_div_rpow hb hq (by fun_prop)
    (fun ξ ↦ by simp [Complex.div_ofReal_re])
    (by positivity : 0 < 1 + |s| * Real.sqrt b / r) (fun ξ ↦ ?_)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hxi := abs_div_sqrt_le_one_add_sq_div hb ξ
  calc ‖1 - (s : ℂ) * Complex.I * (ξ : ℂ) / r‖
      ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * Complex.I * (ξ : ℂ) / r‖ := norm_sub_le _ _
    _ = 1 + |s| * |ξ| / r := by
        rw [norm_one, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg hr.le]
    _ = 1 + (|s| * Real.sqrt b / r) * (|ξ| / Real.sqrt b) := by field_simp [hsb.ne', hr.ne']
    _ ≤ (1 + ξ ^ 2 / b) + (|s| * Real.sqrt b / r) * (1 + ξ ^ 2 / b) := by
        gcongr; linarith [div_nonneg (sq_nonneg ξ) hb.le]
    _ = (1 + |s| * Real.sqrt b / r) * (1 + ξ ^ 2 / b) := by ring

/-- Integrability of the characteristic function (forward-phase angular Fourier transform) of
`driftedVgDensity a b θ t` on `ℝ` whenever `1 < 2 * a * t`. -/
theorem integrable_angularFourierPos_driftedVgDensity_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ : ℝ) :
    Integrable
      (fun ξ : ℝ ↦
        MeasureTheory.angularFourierPos (fun x : ℝ ↦ (driftedVgDensity a b θ t x : ℂ)) ξ)
      volume := by
  refine (integrable_one_add_sq_div_rpow hb (q := a * t) (by linarith)).mono'
    (MeasureTheory.continuous_angularFourierPos
      (Complex.ofRealCLM.integrable_comp
        (integrable_driftedVgDensity ha hb ht θ))).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  rw [angularFourierPos_driftedVgDensity ha hb ht θ ξ]
  exact norm_driftedCharFun_le hb (by positivity) θ ξ

private lemma fourierInv_eq_inv_two_pi_mul_integral_angularFourierPos {f : ℝ → ℂ}
    (hfc : Continuous f) (hfi : Integrable f volume)
    (hFi : Integrable (MeasureTheory.angularFourierPos f) volume) (x : ℝ) :
    f x = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ,
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * MeasureTheory.angularFourierPos f ξ := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hFf_int : Integrable (𝓕 f) volume :=
    (hFi.comp_mul_left' (neg_ne_zero.mpr h2pi)).congr (ae_of_all _ fun η ↦ by
      dsimp only [Function.comp_def]; rw [MeasureTheory.angularFourierPos_eq_fourier]
      field_simp [h2pi])
  rw [← congrFun (hfc.fourierInv_fourier_eq hfi hFf_int) x, Real.fourierInv_eq]
  have hsub := Measure.integral_comp_mul_left
    (g := fun η : ℝ ↦ Real.fourierChar (inner ℝ η x) • 𝓕 f η) (-(2 * Real.pi)⁻¹)
  rw [abs_inv, abs_neg, abs_inv, inv_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hsub
  have hval : (∫ η : ℝ, Real.fourierChar (inner ℝ η x) • 𝓕 f η) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ ξ : ℝ, Real.fourierChar (inner ℝ (-(2 * Real.pi)⁻¹ * ξ) x) •
        𝓕 f (-(2 * Real.pi)⁻¹ * ξ) := by
    have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * z) hsub
    simp only [Complex.real_smul] at hmul
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h2pi), one_mul] at hmul
    exact hmul.symm
  rw [hval]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
    show -(2 * Real.pi)⁻¹ * ξ = -ξ / (2 * Real.pi) by ring,
    ← MeasureTheory.angularFourierPos_eq_fourier]
  congr 2; have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi
  push_cast; field_simp [h2piC]

/-- Fourier inversion formula for `driftedVgDensity a b θ t` whenever `1 < 2 * a * t`. -/
theorem driftedVgDensity_eq_fourierInv_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    (driftedVgDensity a b θ t x : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          MeasureTheory.angularFourierPos
            (fun y : ℝ ↦ (driftedVgDensity a b θ t y : ℂ)) ξ :=
  fourierInv_eq_inv_two_pi_mul_integral_angularFourierPos
    (Complex.continuous_ofReal.comp (continuous_driftedVgDensity_of_two_mul_gt_one ha hb ht hat θ))
    (Complex.ofRealCLM.integrable_comp (integrable_driftedVgDensity ha hb ht θ))
    (integrable_angularFourierPos_driftedVgDensity_of_two_mul_gt_one ha hb ht hat θ) x

private lemma integrable_vgDensity_charFun {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) :
    Integrable (fun ξ : ℝ ↦ (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) volume :=
  (integrable_angularFourierPos_driftedVgDensity_of_two_mul_gt_one ha hb ht hat 0).congr
    (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [angularFourierPos_driftedVgDensity ha hb ht 0 ξ]; simp)

private lemma vgDensity_eq_fourierInv_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    (vgDensity a b t x : ℂ) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ,
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  have h := driftedVgDensity_eq_fourierInv_of_two_mul_gt_one ha hb ht hat 0 x
  rw [driftedVgDensity_zero_drift] at h; rw [h]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  rw [angularFourierPos_driftedVgDensity ha hb ht 0 ξ]; simp

private lemma heatSemigroupPDE_vgDensity_eq_fourierInv_of_two_mul_gt_one {a b t s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (hs : 0 < s) (x : ℝ) :
    (heatSemigroupPDE s (vgDensity a b t) x : ℂ) = ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ,
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Complex.exp (-(s : ℂ) * (ξ : ℂ) ^ 2) * (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) := by
  obtain ⟨M₀, hM₀⟩ := exists_bound_vgDensity_of_two_mul_gt_one ha hb ht hat
  have hcont := continuous_heatSemigroupPDE (continuous_vgDensity_of_two_mul_gt_one ha hb ht hat)
    hM₀ hs
  have hint := integrable_heatSemigroupPDE hs (integrable_vgDensity ha hb ht)
  have hFi : Integrable (MeasureTheory.angularFourierPos
      (fun y : ℝ ↦ (heatSemigroupPDE s (vgDensity a b t) y : ℂ))) volume :=
    (integrable_vgDensity_charFun ha hb ht hat).norm.mono'
      (MeasureTheory.continuous_angularFourierPos
        (Complex.ofRealCLM.integrable_comp hint)).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [angularFourierPos_heatSemigroupPDE hs (integrable_vgDensity ha hb ht) ξ,
          angularFourierPos_vgDensity ha hb ht ξ, cexp_neg_mul_log_one_add_sq_div_eq_cpow hb,
          norm_mul, show -(s : ℂ) * (ξ : ℂ) ^ 2 = ((-(s * ξ ^ 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])))
  rw [fourierInv_eq_inv_two_pi_mul_integral_angularFourierPos
    (f := fun y : ℝ ↦ (heatSemigroupPDE s (vgDensity a b t) y : ℂ))
    (Complex.continuous_ofReal.comp hcont) (Complex.ofRealCLM.integrable_comp hint) hFi x]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  rw [angularFourierPos_heatSemigroupPDE hs (integrable_vgDensity ha hb ht) ξ,
    angularFourierPos_vgDensity ha hb ht ξ, cexp_neg_mul_log_one_add_sq_div_eq_cpow hb]

/-! ### 2. Time Differentiability and Hölder-Exponent Integrability (`1 < 2 a t`) -/

private lemma hasDerivAt_ofReal_driftedVgDensity_time_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (driftedVgDensity a b θ τ x : ℂ))
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (-(a : ℂ) *
          Complex.log (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) *
          (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)))) t := by
  let t₁ : ℝ := (t + 1 / (2 * a)) / 2; let t₂ : ℝ := t + 1
  have ht₁ : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₁_lt : t₁ < t := by
    have : 1 / (2 * a) < t := (div_lt_iff₀ (by positivity : 0 < 2 * a)).mpr (by linarith)
    dsimp [t₁]; linarith
  have ht_lt₂ : t < t₂ := by dsimp [t₂]; linarith
  have hat₁ : 1 < 2 * a * t₁ := by
    have : 2 * a * t₁ = (2 * a * t + 1) / 2 := by dsimp [t₁]; field_simp [ha.ne']
    linarith
  let z : ℝ → ℂ := fun ξ ↦ 1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b
  let F : ℝ → ℝ → ℂ := fun τ ξ ↦
    Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (z ξ) ^ (-(a * τ : ℂ))
  let F' : ℝ → ℝ → ℂ := fun τ ξ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
    (-(a : ℂ) * Complex.log (z ξ) * (z ξ) ^ (-(a * τ : ℂ)))
  have hz_cont : Continuous z := by dsimp [z]; fun_prop
  have hz_norm : ∀ ξ : ℝ, ‖z ξ‖ ≤ (1 + |θ| / Real.sqrt b) * (1 + ξ ^ 2 / b) := fun ξ ↦ by
    have hsplit : z ξ = ((1 + ξ ^ 2 / b : ℝ) : ℂ) - Complex.I * ((ξ * θ / b : ℝ) : ℂ) := by
      dsimp [z]; push_cast; ring
    have hxi := abs_div_sqrt_le_one_add_sq_div hb ξ
    calc ‖z ξ‖
        ≤ ‖((1 + ξ ^ 2 / b : ℝ) : ℂ)‖ + ‖Complex.I * ((ξ * θ / b : ℝ) : ℂ)‖ := by
          rw [hsplit]; exact norm_sub_le _ _
      _ = (1 + ξ ^ 2 / b) + |ξ * θ / b| := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = (1 + ξ ^ 2 / b) + (|θ| / Real.sqrt b) * (|ξ| / Real.sqrt b) := by
          rw [abs_div, abs_mul, abs_of_pos hb]; congr 1
          rw [div_mul_div_comm, Real.mul_self_sqrt hb.le, mul_comm]
      _ ≤ (1 + ξ ^ 2 / b) + (|θ| / Real.sqrt b) * (1 + ξ ^ 2 / b) := by gcongr
      _ = (1 + |θ| / Real.sqrt b) * (1 + ξ ^ 2 / b) := by ring
  have hdom := (integrable_norm_clog_mul_one_add_sq_div_rpow hb (q := a * t₁) (by linarith)
    hz_cont.measurable (fun ξ ↦ by
      change 1 ≤ (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b).re
      rw [driftedCharBase_re]; linarith [div_nonneg (sq_nonneg ξ) hb.le])
    (by positivity : 0 < 1 + |θ| / Real.sqrt b) hz_norm).const_mul a
  have hcpow_cont : ∀ τ : ℝ, Continuous (fun ξ : ℝ ↦ (z ξ) ^ (-(a * τ : ℂ))) := fun τ ↦
    hz_cont.cpow continuous_const fun ξ ↦ driftedCharBase_mem_slitPlane hb θ ξ
  have hF_meas : ∀ τ : ℝ, AEStronglyMeasurable (F τ) volume := fun τ ↦
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ))).mul (hcpow_cont τ)).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo t₁ t₂) (x₀ := t)
    (F := F) (F' := F')
    (bound := fun ξ : ℝ ↦ a * (‖Complex.log (z ξ)‖ * (1 + ξ ^ 2 / b) ^ (-(a * t₁))))
    (isOpen_Ioo.mem_nhds ⟨ht₁_lt, ht_lt₂⟩) (Eventually.of_forall hF_meas)
    ((integrable_one_add_sq_div_rpow hb (q := a * t) (by linarith)).mono' (hF_meas t)
      (ae_of_all _ fun ξ ↦ by
        dsimp [F, z]; rw [norm_mul, norm_cexp_neg_I_mul, one_mul]
        exact norm_driftedCharFun_le hb (by positivity) θ ξ))
    (((Continuous.measurable (by fun_prop : Continuous fun ξ : ℝ ↦
      Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)))).mul
      ((measurable_const.mul (Complex.measurable_log.comp hz_cont.measurable)).mul
        (hcpow_cont t).measurable)).aestronglyMeasurable)
    (ae_of_all _ fun ξ τ hτ ↦ by
      dsimp [F', z]
      rw [norm_mul, norm_cexp_neg_I_mul, one_mul, norm_mul, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg ha.le]
      have hpow : (1 + ξ ^ 2 / b) ^ (-(a * τ)) ≤ (1 + ξ ^ 2 / b) ^ (-(a * t₁)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg (sq_nonneg ξ) hb.le])
          (by nlinarith [hτ.1])
      calc a * ‖Complex.log (z ξ)‖ * ‖(z ξ) ^ (-(a * τ : ℂ))‖
          ≤ a * ‖Complex.log (z ξ)‖ * (1 + ξ ^ 2 / b) ^ (-(a * τ)) := by
            gcongr; exact norm_driftedCharFun_le hb (mul_nonneg ha.le (ht₁.trans hτ.1).le) θ ξ
        _ ≤ a * ‖Complex.log (z ξ)‖ * (1 + ξ ^ 2 / b) ^ (-(a * t₁)) := by gcongr
        _ = a * (‖Complex.log (z ξ)‖ * (1 + ξ ^ 2 / b) ^ (-(a * t₁))) := by ring)
    hdom
    (ae_of_all _ fun ξ τ _ ↦ by
      have hz0 := driftedCharBase_ne_zero hb θ ξ
      rw [show (fun u : ℝ ↦ F u ξ) = fun u : ℝ ↦
          Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            Complex.exp (Complex.log (z ξ) * (-(a : ℂ) * (u : ℂ))) from funext fun u ↦ by
        dsimp [F, z]; rw [Complex.cpow_def_of_ne_zero hz0]; congr 2; ring]
      have hlin : HasDerivAt (fun u : ℝ ↦ Complex.log (z ξ) * (-(a : ℂ) * (u : ℂ)))
          (Complex.log (z ξ) * (-(a : ℂ))) τ := by
        simpa using (((hasDerivAt_id τ).ofReal_comp.const_mul (-(a : ℂ))).const_mul
          (Complex.log (z ξ)))
      refine (hlin.cexp.const_mul _).congr_deriv ?_
      dsimp [F', z]; rw [← Complex.cpow_def_of_ne_zero hz0]; simp only [neg_mul]; ring)
  refine (hd.2.const_mul ((2 * Real.pi : ℝ)⁻¹ : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht₁_lt ht_lt₂] with τ hτ
  have hτ_pos : 0 < τ := ht₁.trans hτ.1
  rw [driftedVgDensity_eq_fourierInv_of_two_mul_gt_one ha hb hτ_pos (by nlinarith [hτ.1]) θ x]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp [F, z]; rw [angularFourierPos_driftedVgDensity ha hb hτ_pos θ ξ]

/-- Time derivative of `τ ↦ driftedVgDensity a b θ τ x` at `t` for every `x : ℝ` (including
`x = 0`) whenever `1 < 2 * a * t`. -/
theorem hasDerivAt_driftedVgDensity_time_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ driftedVgDensity a b θ τ x)
      ((((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (-(a : ℂ) *
            Complex.log (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) *
            (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^
              (-(a * t : ℂ)))).re) t := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_ofReal_driftedVgDensity_time_of_two_mul_gt_one ha hb ht hat θ x)

/-- Time differentiability of `τ ↦ driftedVgDensity a b θ τ x` at `t` for every `x : ℝ`
whenever `1 < 2 * a * t`. -/
theorem differentiableAt_driftedVgDensity_time_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    DifferentiableAt ℝ (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t :=
  (hasDerivAt_driftedVgDensity_time_of_two_mul_gt_one ha hb ht hat θ x).differentiableAt

private lemma ofReal_deriv_driftedVgDensity_time_of_two_mul_gt_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    ((deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (-(a : ℂ) *
          Complex.log (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) *
          (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) :=
  (differentiableAt_driftedVgDensity_time_of_two_mul_gt_one ha hb ht hat θ x
    ).hasDerivAt.ofReal_comp.unique
    (hasDerivAt_ofReal_driftedVgDensity_time_of_two_mul_gt_one ha hb ht hat θ x)

private lemma norm_one_sub_cexp_I_le_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 2 * |θ| ^ α := by
  have h2 : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one, norm_cexp_I_mul]; norm_num)
  have h1 : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ≤ |θ| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)))
      (f' := fun u : ℝ ↦ Complex.I * Complex.exp (Complex.I * (u : ℂ))) (C := 1)
      (fun u _ ↦ ((by simpa using (hasDerivAt_id u).ofReal_comp.const_mul Complex.I :
        HasDerivAt (fun v : ℝ ↦ Complex.I * (v : ℂ)) Complex.I u).cexp.congr_deriv
          (by ring)).hasDerivWithinAt)
      (fun u _ ↦ by rw [norm_mul, Complex.norm_I, norm_cexp_I_mul, one_mul])
      convex_univ (mem_univ (0 : ℝ)) (mem_univ θ)
    simpa [norm_sub_rev, Real.norm_eq_abs] using hmvt
  rcases le_or_gt |θ| 1 with hle | hgt
  · rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
    · have hθ : θ = 0 := abs_eq_zero.mp h0.symm
      subst hθ
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero, abs_zero]
      positivity
    · linarith [show |θ| ≤ |θ| ^ α by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hle hα1]
  · linarith [Real.one_le_rpow hgt.le hα0]

private lemma one_sub_exp_neg_mul_sq_le {s ξ α : ℝ} (hs : 0 ≤ s) (hα0 : 0 ≤ α) (hα1 : α ≤ 2) :
    1 - Real.exp (-(s * ξ ^ 2)) ≤ s ^ (α / 2) * |ξ| ^ α := by
  have hu : 0 ≤ s * ξ ^ 2 := by positivity
  have hstep : 1 - Real.exp (-(s * ξ ^ 2)) ≤ (s * ξ ^ 2) ^ (α / 2) := by
    rcases le_or_gt (s * ξ ^ 2) 1 with hle | hgt
    · rcases eq_or_lt_of_le hu with h0 | hpos
      · rw [← h0]; simp [Real.rpow_nonneg le_rfl]
      · exact (show 1 - Real.exp (-(s * ξ ^ 2)) ≤ s * ξ ^ 2 by
            linarith [Real.add_one_le_exp (-(s * ξ ^ 2))]).trans
          (by simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hpos hle (by linarith : α / 2 ≤ 1))
    · exact (show 1 - Real.exp (-(s * ξ ^ 2)) ≤ 1 by
          linarith [Real.exp_pos (-(s * ξ ^ 2))]).trans
        (Real.one_le_rpow hgt.le (by positivity))
  rw [Real.mul_rpow hs (sq_nonneg ξ), ← sq_abs ξ, ← Real.rpow_natCast |ξ| 2,
    ← Real.rpow_mul (abs_nonneg ξ)] at hstep
  simpa [show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring,
    show (2 : ℝ) * (α / 2) = α by ring] using hstep

private lemma abs_driftedVgDensity_sub_shift_le_rpow {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (θ x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      |driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - y)| ≤
        C * |y| ^ (min (1 / 2) ((2 * a * t - 1) / 2)) := by
  let α : ℝ := min (1 / 2) ((2 * a * t - 1) / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (by linarith)
  have hα1 : α ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hdom_ξ := integrable_abs_rpow_mul_one_add_sq_div_rpow hb (q := a * t) hα0.le
    (by linarith [min_le_right (1 / 2 : ℝ) ((2 * a * t - 1) / 2)])
  refine ⟨(2 * Real.pi)⁻¹ * (2 * ∫ ξ : ℝ, |ξ| ^ α * (1 + ξ ^ 2 / b) ^ (-(a * t))),
    by positivity, fun y ↦ ?_⟩
  have hFi := integrable_angularFourierPos_driftedVgDensity_of_two_mul_gt_one ha hb ht hat θ
  have hint_shift : ∀ z : ℝ, Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
      MeasureTheory.angularFourierPos (fun w : ℝ ↦ (driftedVgDensity a b θ t w : ℂ)) ξ) volume :=
    fun _ ↦ hFi.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      hFi.aestronglyMeasurable) (ae_of_all _ fun ξ ↦ by rw [norm_mul, norm_cexp_neg_I_mul, one_mul])
  have hdiff : ((driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - y) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (1 - Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ))) *
        MeasureTheory.angularFourierPos (fun w : ℝ ↦ (driftedVgDensity a b θ t w : ℂ)) ξ := by
    rw [Complex.ofReal_sub, driftedVgDensity_eq_fourierInv_of_two_mul_gt_one ha hb ht hat θ x,
      driftedVgDensity_eq_fourierInv_of_two_mul_gt_one ha hb ht hat θ (x - y),
      ← mul_sub, ← integral_sub (hint_shift x) (hint_shift (x - y))]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    rw [show Complex.exp (-Complex.I * ((x - y : ℝ) : ℂ) * (ξ : ℂ)) =
        Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  rw [show |driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - y)| =
      ‖((driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - y) : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hdiff, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hle_int : ‖∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (1 - Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ))) *
        MeasureTheory.angularFourierPos (fun w : ℝ ↦ (driftedVgDensity a b θ t w : ℂ)) ξ‖ ≤
      (2 * |y| ^ α) * ∫ ξ : ℝ, |ξ| ^ α * (1 + ξ ^ 2 / b) ^ (-(a * t)) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hdom_ξ.const_mul (2 * |y| ^ α)) (ae_of_all _ fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, norm_cexp_neg_I_mul, one_mul,
      angularFourierPos_driftedVgDensity ha hb ht θ ξ]
    have h1 := norm_one_sub_cexp_I_le_rpow hα0.le hα1 (y * ξ)
    rw [abs_mul, Real.mul_rpow (abs_nonneg y) (abs_nonneg ξ)] at h1
    exact (mul_le_mul h1 (norm_driftedCharFun_le hb (by positivity) θ ξ) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hle_int (by positivity)).trans_eq (by ring)

private lemma integrableOn_generalizedWeylDeriv_shift {a b t r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (hr : 0 < r) (s θ x : ℝ) :
    IntegrableOn (fun y : ℝ ↦
        (driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - s * y)) *
          (a * Real.exp (-r * y) / y)) (Ioi 0) := by
  let α : ℝ := min (1 / 2) ((2 * a * t - 1) / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (by linarith)
  obtain ⟨C, hC, hholder⟩ := abs_driftedVgDensity_sub_shift_le_rpow ha hb ht hat θ x
  have hcont := continuous_driftedVgDensity_of_two_mul_gt_one ha hb ht hat θ
  refine ((integrableOn_rpow_mul_exp_neg_Ioi (q := α - 1) (by linarith) hr).const_mul
    (C * |s| ^ α * a)).mono' ((measurable_const.sub (hcont.measurable.comp
      (measurable_const.sub (measurable_const.mul measurable_id)))).mul (by fun_prop)
      ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < a * Real.exp (-r * y) / y)]
  have hy_pow : y ^ α / y = y ^ (α - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hy, sub_eq_add_neg]
  have hhy := hholder (s * y)
  rw [abs_mul, abs_of_pos hy, Real.mul_rpow (abs_nonneg s) hy.le] at hhy
  calc |driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - s * y)| *
        (a * Real.exp (-r * y) / y)
      ≤ (C * (|s| ^ α * y ^ α)) * (a * Real.exp (-r * y) / y) := by gcongr
    _ = C * |s| ^ α * a * (y ^ (α - 1) * Real.exp (-r * y)) := by rw [← hy_pow]; ring

/-- Integrability on `(0, ∞)` of the positive generalized Weyl jump integrand for
`driftedVgDensity a b θ t` at every `x : ℝ` (including `x = 0`) whenever `1 < 2 * a * t`. -/
theorem integrableOn_generalizedWeylDerivPos_driftedVgDensity_of_two_mul_gt_one
    {a b t r : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t)
    (hr : 0 < r) (θ x : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦
        (driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x - y)) *
          (a * Real.exp (-r * y) / y)) (Ioi 0) := by
  simpa using integrableOn_generalizedWeylDeriv_shift ha hb ht hat hr 1 θ x

/-- Integrability on `(0, ∞)` of the negative generalized Weyl jump integrand for
`driftedVgDensity a b θ t` at every `x : ℝ` (including `x = 0`) whenever `1 < 2 * a * t`. -/
theorem integrableOn_generalizedWeylDerivNeg_driftedVgDensity_of_two_mul_gt_one
    {a b t r : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t)
    (hr : 0 < r) (θ x : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦
        (driftedVgDensity a b θ t x - driftedVgDensity a b θ t (x + y)) *
          (a * Real.exp (-r * y) / y)) (Ioi 0) := by
  simpa [sub_neg_eq_add] using integrableOn_generalizedWeylDeriv_shift ha hb ht hat hr (-1) θ x

private lemma ofReal_heatSemigroupPDE_sub_vgDensity {a b t s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (hs : 0 < s) (x : ℝ) :
    ((heatSemigroupPDE s (vgDensity a b t) x - vgDensity a b t x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((Real.exp (-(s * ξ ^ 2)) - 1 : ℝ) : ℂ) * (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) := by
  have hFi := integrable_vgDensity_charFun ha hb ht hat
  have hint1 : Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (Complex.exp (-(s : ℂ) * (ξ : ℂ) ^ 2) * (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)))) volume :=
    hFi.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hFi.aestronglyMeasurable))
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_cexp_neg_I_mul, one_mul, norm_mul,
          show -(s : ℂ) * (ξ : ℂ) ^ 2 = ((-(s * ξ ^ 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])))
  have hint2 : Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) volume :=
    hFi.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hFi.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by rw [norm_mul, norm_cexp_neg_I_mul, one_mul])
  rw [Complex.ofReal_sub,
    heatSemigroupPDE_vgDensity_eq_fourierInv_of_two_mul_gt_one ha hb ht hat hs x,
    vgDensity_eq_fourierInv_of_two_mul_gt_one ha hb ht hat x,
    ← mul_sub, ← integral_sub hint1 hint2]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  rw [show -(s : ℂ) * (ξ : ℂ) ^ 2 = ((-(s * ξ ^ 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]; push_cast; ring

/-- Integrability on `(0, ∞)` of the Phillips heat-semigroup jump integrand for `vgDensity a b t`
at every `x : ℝ` (including `x = 0`) whenever `1 < 2 * a * t`. -/
theorem integrableOn_phillipsGammaOp_vgDensity_of_two_mul_gt_one
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    IntegrableOn
      (fun s : ℝ ↦
        (heatSemigroupPDE s (vgDensity a b t) x - vgDensity a b t x) *
          (a * Real.exp (-b * s) / s)) (Ioi 0) := by
  let α : ℝ := min (1 / 2) ((2 * a * t - 1) / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (by linarith)
  have hα2 : α ≤ 2 := (min_le_left _ _).trans (by norm_num)
  have hdom_ξ := integrable_abs_rpow_mul_one_add_sq_div_rpow hb (q := a * t) hα0.le
    (by linarith [min_le_right (1 / 2 : ℝ) ((2 * a * t - 1) / 2)])
  let C : ℝ := (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, |ξ| ^ α * (1 + ξ ^ 2 / b) ^ (-(a * t))
  have hmeas_hs : Measurable (fun s : ℝ ↦ heatSemigroupPDE s (vgDensity a b t) x) := by
    rw [show (fun s : ℝ ↦ heatSemigroupPDE s (vgDensity a b t) x) = fun s : ℝ ↦
        if 0 < s then ∫ y : ℝ, heatKernelPDE s (x - y) * vgDensity a b t y
        else vgDensity a b t x from funext fun s ↦ heatSemigroupPDE_def s _ x]
    have hprod_m : Measurable (fun p : ℝ × ℝ ↦ heatKernelPDE p.1 (x - p.2) * vgDensity a b t p.2) :=
      (measurable_uncurry_heatKernelPDE.comp
        (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
        ((measurable_vgDensity a b t).comp measurable_snd)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      hprod_m.stronglyMeasurable.integral_prod_right.measurable measurable_const
  refine ((integrableOn_rpow_mul_exp_neg_Ioi (q := α / 2 - 1) (by linarith) hb).const_mul
    (C * a)).mono' ((hmeas_hs.sub measurable_const).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < a * Real.exp (-b * s) / s)]
  have habs_le : |heatSemigroupPDE s (vgDensity a b t) x - vgDensity a b t x| ≤
    C * s ^ (α / 2) := by
    rw [show |heatSemigroupPDE s (vgDensity a b t) x - vgDensity a b t x| =
        ‖((heatSemigroupPDE s (vgDensity a b t) x - vgDensity a b t x : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs],
      ofReal_heatSemigroupPDE_sub_vgDensity ha hb ht hat hs x, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle_int : ‖∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
          ((Real.exp (-(s * ξ ^ 2)) - 1 : ℝ) : ℂ) * (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))‖ ≤
        s ^ (α / 2) * ∫ ξ : ℝ, |ξ| ^ α * (1 + ξ ^ 2 / b) ^ (-(a * t)) := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hdom_ξ.const_mul (s ^ (α / 2))) (ae_of_all _ fun ξ ↦ ?_)
      rw [norm_mul, norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])))]
      exact (mul_le_mul (one_sub_exp_neg_mul_sq_le hs.le hα0.le hα2)
        (by simpa using norm_driftedCharFun_le hb (by positivity : 0 ≤ a * t) 0 ξ)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hle_int (by positivity)).trans_eq (by dsimp [C]; ring)
  have hs_pow : s ^ (α / 2) / s = s ^ (α / 2 - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs, sub_eq_add_neg]
  calc |heatSemigroupPDE s (vgDensity a b t) x - vgDensity a b t x| * (a * Real.exp (-b * s) / s)
      ≤ (C * s ^ (α / 2)) * (a * Real.exp (-b * s) / s) := by gcongr
    _ = C * a * (s ^ (α / 2 - 1) * Real.exp (-b * s)) := by rw [← hs_pow]; ring

/-! ### 3. Fubini Evaluation and Five Sharp Global Equations (`1 < 2 a t`) -/

private lemma ofReal_deriv_tail_conv_driftedVgDensity {a b t r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (hr : 0 < r)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) (θ x : ℝ) :
    ((deriv (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), driftedVgDensity a b θ t (z - sgn * y) *
          levyMeasureTail (gammaRateLevyMeasure a r) y) x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((sgn : ℂ) * ((a : ℂ) * Complex.log (1 - (sgn : ℂ) * Complex.I * (ξ : ℂ) / r)) *
          (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) := by
  let tail := levyMeasureTail (gammaRateLevyMeasure a r)
  let φ : ℝ → ℂ := fun ξ ↦
    (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))
  let T : ℝ → ℂ := fun ξ ↦
    ∫ y in Ioi (0 : ℝ), Complex.exp ((sgn : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) * (tail y : ℂ)
  have htail_int : IntegrableOn tail (Ioi 0) :=
    integrableOn_levyMeasureTail_gammaRateLevyMeasure ha hr
  have hφ_int : Integrable φ volume :=
    (integrable_angularFourierPos_driftedVgDensity_of_two_mul_gt_one ha hb ht hat θ).congr
      (ae_of_all _ fun ξ ↦ angularFourierPos_driftedVgDensity ha hb ht θ ξ)
  have hnorm_phase : ∀ ξ y : ℝ, ‖Complex.exp ((sgn : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ))‖ = 1 :=
    fun ξ y ↦ by
      rw [show (sgn : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ) =
        Complex.I * ((sgn * ξ * y : ℝ) : ℂ) by push_cast; ring]
      exact norm_cexp_I_mul _
  have hconv_eq : ∀ z : ℝ,
      ((∫ y in Ioi (0 : ℝ), driftedVgDensity a b θ t (z - sgn * y) * tail y : ℝ) : ℂ) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ ξ : ℝ, Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) * (T ξ * φ ξ) := fun z ↦ by
    rw [← integral_complex_ofReal]
    let μ := volume.restrict (Ioi (0 : ℝ))
    let K : ℝ → ℝ → ℂ := fun y ξ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
      (Complex.exp ((sgn : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) * (tail y : ℂ)) * φ ξ
    have hK_int : Integrable (Function.uncurry K) (μ.prod volume) := by
      have hm_tail : Measurable (fun p : ℝ × ℝ ↦ (tail p.1 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_levyMeasureTail (gammaRateLevyMeasure a r)).comp measurable_fst)
      refine (htail_int.mul_prod hφ_int.norm).mono'
        ((((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp (-Complex.I * (z : ℂ) * (p.2 : ℂ)) *
              Complex.exp ((sgn : ℂ) * Complex.I * (p.2 : ℂ) * (p.1 : ℂ)))).mul
          hm_tail).aestronglyMeasurable.mul hφ_int.aestronglyMeasurable.comp_snd).congr
            (ae_of_all _ fun p ↦ by dsimp [Function.uncurry, K, tail]; ring))
        (ae_of_all _ fun p ↦ by
          dsimp [Function.uncurry, K]
          rw [norm_mul, norm_mul, norm_cexp_neg_I_mul, one_mul, norm_mul, hnorm_phase, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (levyMeasureTail_nonneg _ p.1)])
    have hlhs : (∫ y in Ioi (0 : ℝ),
          ((driftedVgDensity a b θ t (z - sgn * y) * tail y : ℝ) : ℂ)) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ y : ℝ, ∫ ξ : ℝ, K y ξ ∂volume ∂μ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [Complex.ofReal_mul,
        driftedVgDensity_eq_fourierInv_of_two_mul_gt_one ha hb ht hat θ (z - sgn * y),
        mul_assoc, ← integral_mul_const]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp [K, φ]
      rw [angularFourierPos_driftedVgDensity ha hb ht θ ξ,
        show Complex.exp (-Complex.I * ((z - sgn * y : ℝ) : ℂ) * (ξ : ℂ)) =
            Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
              Complex.exp ((sgn : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    rw [hlhs, integral_integral_swap hK_int]; congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    rw [show (fun y : ℝ ↦ K y ξ) = fun y : ℝ ↦
        (Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) * φ ξ) *
          (Complex.exp ((sgn : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) * (tail y : ℂ)) from
      funext fun y ↦ by dsimp [K]; ring, integral_const_mul]; dsimp [T]; ring
  have hT_meas : Measurable T :=
    ((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp ((sgn : ℂ) * Complex.I * (p.1 : ℂ) * (p.2 : ℂ)))).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_levyMeasureTail _).comp measurable_snd))).stronglyMeasurable
      |>.integral_prod_right.measurable
  have hsgn_norm : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hsym : ∀ ξ : ℝ, (-Complex.I * (ξ : ℂ)) * T ξ =
      (sgn : ℂ) * ((a : ℂ) * Complex.log (1 - (sgn : ℂ) * Complex.I * (ξ : ℂ) / r)) := fun ξ ↦ by
    dsimp only [T]
    rcases hsgn with rfl | rfl
    · simpa [tail] using neg_I_mul_integral_cexp_mul_levyMeasureTail_gammaRateLevyMeasure ha hr ξ
    · have h := I_mul_integral_cexp_neg_mul_levyMeasureTail_gammaRateLevyMeasure ha hr ξ
      have heq : (∫ y in Ioi (0 : ℝ),
            Complex.exp ((-1 : ℂ) * Complex.I * (ξ : ℂ) * (y : ℂ)) * (tail y : ℂ)) =
          ∫ y in Ioi (0 : ℝ), Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * (tail y : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [neg_one_mul]
      rw [Complex.ofReal_neg, Complex.ofReal_one, heq, neg_one_mul,
        show 1 - (-1 : ℂ) * Complex.I * (ξ : ℂ) / r = 1 + Complex.I * (ξ : ℂ) / r by ring]
      have h' : -(Complex.I * (ξ : ℂ) * ∫ y in Ioi (0 : ℝ),
            Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * (tail y : ℂ)) =
          -((a : ℂ) * Complex.log (1 + Complex.I * (ξ : ℂ) / r)) := congrArg Neg.neg h
      rw [← h']; ring
  let G : ℝ → ℝ → ℂ := fun z ξ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) * (T ξ * φ ξ)
  let G' : ℝ → ℝ → ℂ := fun z ξ ↦ Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
    ((sgn : ℂ) * ((a : ℂ) * Complex.log (1 - (sgn : ℂ) * Complex.I * (ξ : ℂ) / r)) * φ ξ)
  have hG_meas : ∀ z : ℝ, AEStronglyMeasurable (G z) volume := fun _ ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hT_meas.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
  have hG_int : Integrable (G x) volume :=
    (hφ_int.norm.const_mul (∫ y in Ioi (0 : ℝ), tail y)).mono' (hG_meas x) (ae_of_all _ fun ξ ↦ by
      dsimp [G]; rw [norm_mul, norm_cexp_neg_I_mul, one_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_integral_le_of_norm_le htail_int (ae_of_all _ fun y ↦ by
          rw [norm_mul, hnorm_phase, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (levyMeasureTail_nonneg _ y)])) (norm_nonneg _))
  have hG'_meas : AEStronglyMeasurable (G' x) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (((measurable_const.mul (measurable_const.mul
        (Complex.measurable_log.comp (by fun_prop)))).aestronglyMeasurable).mul
        hφ_int.aestronglyMeasurable)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (F := G) (F' := G')
    (bound := fun ξ : ℝ ↦ a * (‖Complex.log (1 - (sgn : ℂ) * Complex.I * (ξ : ℂ) / r)‖ *
      (1 + ξ ^ 2 / b) ^ (-(a * t))))
    univ_mem (Eventually.of_forall hG_meas) hG_int hG'_meas
    (ae_of_all _ fun ξ _ _ ↦ by
      dsimp [G', φ]
      rw [norm_mul, norm_cexp_neg_I_mul, one_mul, norm_mul, norm_mul, norm_mul, hsgn_norm,
        one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_driftedCharFun_le hb (by positivity) θ ξ) (norm_nonneg _))
        ha.le)
    ((integrable_norm_clog_linear_mul_rpow hb (q := a * t) (by linarith) hr sgn).const_mul a)
    (ae_of_all _ fun ξ z _ ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ -Complex.I * (w : ℂ) * (ξ : ℂ))
          (-Complex.I * (ξ : ℂ)) z := by
        simpa using (((hasDerivAt_id z).ofReal_comp.const_mul (-Complex.I)).mul_const (ξ : ℂ))
      refine (hlin.cexp.mul_const (T ξ * φ ξ)).congr_deriv ?_; dsimp [G']
      rw [show Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) * (-Complex.I * (ξ : ℂ)) *
            (T ξ * φ ξ) = Complex.exp (-Complex.I * (z : ℂ) * (ξ : ℂ)) *
            (((-Complex.I * (ξ : ℂ)) * T ξ) * φ ξ) by ring, hsym ξ])
  have hd_conv : HasDerivAt
      (fun z : ℝ ↦ ((∫ y in Ioi (0 : ℝ), driftedVgDensity a b θ t (z - sgn * y) * tail y : ℝ) : ℂ))
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, G' x ξ) x := by
    rw [show (fun z : ℝ ↦
        ((∫ y in Ioi (0 : ℝ), driftedVgDensity a b θ t (z - sgn * y) * tail y : ℝ) : ℂ)) =
        fun z : ℝ ↦ ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, G z ξ from funext hconv_eq]
    exact hd.2.const_mul _
  have hd_real : HasDerivAt
      (fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ), driftedVgDensity a b θ t (z - sgn * y) * tail y)
      ((((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, G' x ξ).re) x := by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_conv
  exact hd_real.differentiableAt.hasDerivAt.ofReal_comp.unique hd_conv

private lemma ofReal_generalizedWeylDerivPos_driftedVgDensity {a b t r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (hr : 0 < r) (θ x : ℝ) :
    ((generalizedWeylDerivPos a r (driftedVgDensity a b θ t) x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((a : ℂ) * Complex.log (1 - Complex.I * (ξ : ℂ) / r) *
          (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) := by
  rw [generalizedWeylDerivPos_apply,
    show (fun z : ℝ ↦ ∫ s in Iic z,
        driftedVgDensity a b θ t s * levyMeasureTail (gammaRateLevyMeasure a r) (z - s)) =
      fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ),
        driftedVgDensity a b θ t (z - 1 * y) * levyMeasureTail (gammaRateLevyMeasure a r) y from
      funext fun z ↦ by simpa using integral_Iic_mul_levyMeasureTail_eq_Ioi a r _ z]
  simpa using ofReal_deriv_tail_conv_driftedVgDensity ha hb ht hat hr 1 (Or.inl rfl) θ x

private lemma ofReal_generalizedWeylDerivNeg_driftedVgDensity {a b t r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (hr : 0 < r) (θ x : ℝ) :
    ((generalizedWeylDerivNeg a r (driftedVgDensity a b θ t) x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((a : ℂ) * Complex.log (1 + Complex.I * (ξ : ℂ) / r) *
          (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) := by
  rw [generalizedWeylDerivNeg_apply, Complex.ofReal_neg,
    show (fun z : ℝ ↦ ∫ s in Ioi z,
        driftedVgDensity a b θ t s * levyMeasureTail (gammaRateLevyMeasure a r) (s - z)) =
      fun z : ℝ ↦ ∫ y in Ioi (0 : ℝ),
        driftedVgDensity a b θ t (z - (-1) * y) * levyMeasureTail (gammaRateLevyMeasure a r) y from
      funext fun z ↦ by
        simpa [sub_neg_eq_add] using integral_Ioi_mul_levyMeasureTail_eq_Ioi a r _ z,
    ofReal_deriv_tail_conv_driftedVgDensity ha hb ht hat hr (-1) (Or.inr rfl) θ x,
    ← mul_neg, ← integral_neg]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul]
  rw [show 1 - (-Complex.I) * (ξ : ℂ) / r = 1 + Complex.I * (ξ : ℂ) / r by ring]; ring

private lemma ofReal_phillipsGammaOp_vgDensity {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    ((phillipsGammaOp a b (vgDensity a b t) x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (-(a : ℂ) * (Real.log (1 + ξ ^ 2 / b) : ℂ) * (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))) := by
  let α : ℝ := min (1 / 2) ((2 * a * t - 1) / 2)
  have hα0 : 0 < α := lt_min (by norm_num) (by linarith)
  have hα2 : α ≤ 2 := (min_le_left _ _).trans (by norm_num)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let φ : ℝ → ℂ := fun ξ ↦ (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))
  let K : ℝ → ℝ → ℂ := fun s ξ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
    (((Real.exp (-(s * ξ ^ 2)) - 1) * (a * Real.exp (-b * s) / s) : ℝ) : ℂ) * φ ξ
  have hφ_int : Integrable φ volume := integrable_vgDensity_charFun ha hb ht hat
  have hdom_s := (integrableOn_rpow_mul_exp_neg_Ioi (q := α / 2 - 1) (by linarith) hb).const_mul a
  have hdom_ξ := integrable_abs_rpow_mul_one_add_sq_div_rpow hb (q := a * t) hα0.le
    (by linarith [min_le_right (1 / 2 : ℝ) ((2 * a * t - 1) / 2)])
  have hK_int : Integrable (Function.uncurry K) (μ.prod volume) := by
    refine (hdom_s.mul_prod hdom_ξ).mono'
      (((Continuous.measurable (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (p.2 : ℂ)))).mul
        (Complex.continuous_ofReal.measurable.comp (by fun_prop))).aestronglyMeasurable.mul
        hφ_int.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with
      p (hs : 0 < p.1)
    dsimp [Function.uncurry, K, φ]
    rw [norm_mul, norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg p.2]))),
      abs_of_pos (by positivity : 0 < a * Real.exp (-b * p.1) / p.1)]
    have hs_pow : p.1 ^ (α / 2) / p.1 = p.1 ^ (α / 2 - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs, sub_eq_add_neg]
    calc (1 - Real.exp (-(p.1 * p.2 ^ 2))) * (a * Real.exp (-b * p.1) / p.1) *
          ‖(1 + (p.2 : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))‖
        ≤ (p.1 ^ (α / 2) * |p.2| ^ α) * (a * Real.exp (-b * p.1) / p.1) *
            (1 + p.2 ^ 2 / b) ^ (-(a * t)) := by
          gcongr
          · exact one_sub_exp_neg_mul_sq_le hs.le hα0.le hα2
          · simpa using norm_driftedCharFun_le hb (by positivity : 0 ≤ a * t) 0 p.2
      _ = (a * (p.1 ^ (α / 2 - 1) * Real.exp (-b * p.1))) *
            (|p.2| ^ α * (1 + p.2 ^ 2 / b) ^ (-(a * t))) := by rw [← hs_pow]; ring
  have hlhs : ((phillipsGammaOp a b (vgDensity a b t) x : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ s : ℝ, ∫ ξ : ℝ, K s ξ ∂volume ∂μ := by
    rw [phillipsGammaOp_apply, Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [Complex.ofReal_mul, ofReal_heatSemigroupPDE_sub_vgDensity ha hb ht hat hs x,
      show (a : ℂ) * (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          (∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            ((Real.exp (-(s * ξ ^ 2)) - 1 : ℝ) : ℂ) * φ ξ) *
          ((Real.exp (-b * s) / s : ℝ) : ℂ)) =
        ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (((a * Real.exp (-b * s) / s : ℝ) : ℂ) *
          ∫ ξ : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
            ((Real.exp (-(s * ξ ^ 2)) - 1 : ℝ) : ℂ) * φ ξ) by push_cast; ring,
      ← integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp [K]; push_cast; ring
  rw [hlhs, integral_integral_swap hK_int]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  rw [show (fun s : ℝ ↦ K s ξ) = fun s : ℝ ↦
      (Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * φ ξ) *
        (((Real.exp (-(s * ξ ^ 2)) - 1) * (a * Real.exp (-b * s) / s) : ℝ) : ℂ) from
    funext fun s ↦ by dsimp [K]; ring, integral_const_mul, integral_complex_ofReal]
  have hreal : (∫ s in Ioi (0 : ℝ),
        (Real.exp (-(s * ξ ^ 2)) - 1) * (a * Real.exp (-b * s) / s)) =
      -(a * Real.log (1 + ξ ^ 2 / b)) := by
    have hsym := gammaLaplaceSymbol_eq_integral_Ioi ha hb (sq_nonneg ξ)
    rw [gammaLaplaceSymbol_def] at hsym
    rw [hsym, ← integral_const_mul, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [show -(s * ξ ^ 2) = -(ξ ^ 2) * s by ring]; ring
  rw [hreal]; push_cast; ring

/-- **Corollary 3.2 (global sharp threshold `1 < 2 * a * t`)**: for all `x : ℝ` (including `x = 0`),
$$\frac{\partial}{\partial t} p^\theta(t, x) =
  -\left(\mathcal{D}_{a, r_+(\theta)}^+ p^\theta(t, x) +
    \mathcal{D}_{a, r_-(\theta)}^- p^\theta(t, x)\right).$$ -/
theorem deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) (ht : 0 < t)
    (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ driftedVgDensity a b θ τ x) t =
      -(generalizedWeylDerivPos a (driftedGammaRatePos b θ) (driftedVgDensity a b θ t) x +
        generalizedWeylDerivNeg a (driftedGammaRateNeg b θ) (driftedVgDensity a b θ t) x) := by
  have hr₁ := driftedGammaRatePos_pos hb θ; have hr₂ := driftedGammaRateNeg_pos hb θ
  refine Complex.ofReal_injective ?_
  rw [ofReal_deriv_driftedVgDensity_time_of_two_mul_gt_one ha hb ht hat θ x,
    Complex.ofReal_neg, Complex.ofReal_add,
    ofReal_generalizedWeylDerivPos_driftedVgDensity ha hb ht hat hr₁ θ x,
    ofReal_generalizedWeylDerivNeg_driftedVgDensity ha hb ht hat hr₂ θ x, ← mul_add,
    ← mul_neg ((2 * Real.pi : ℝ)⁻¹ : ℂ)]
  congr 1
  have hint_log : ∀ r : ℝ, 0 < r → ∀ s : ℝ,
      Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((a : ℂ) * Complex.log (1 - (s : ℂ) * Complex.I * (ξ : ℂ) / r) *
          (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))))
        volume := fun r hr s ↦
    ((integrable_norm_clog_linear_mul_rpow hb (q := a * t) (by linarith) hr s).const_mul a).mono'
      (((Continuous.measurable (by fun_prop)).mul
        ((measurable_const.mul (Complex.measurable_log.comp (by fun_prop))).mul
          ((by fun_prop : Continuous _).cpow continuous_const fun ξ ↦
            driftedCharBase_mem_slitPlane hb θ ξ).measurable)).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul, norm_cexp_neg_I_mul, one_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ha.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_driftedCharFun_le hb (by positivity) θ ξ)
            (norm_nonneg _)) ha.le)
  have hint1 : Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
      ((a : ℂ) * Complex.log (1 - Complex.I * (ξ : ℂ) / driftedGammaRatePos b θ) *
        (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))))
      volume := by simpa using hint_log (driftedGammaRatePos b θ) hr₁ 1
  have hint2 : Integrable (fun ξ : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) *
      ((a : ℂ) * Complex.log (1 + Complex.I * (ξ : ℂ) / driftedGammaRateNeg b θ) *
        (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ))))
      volume :=
    (hint_log (driftedGammaRateNeg b θ) hr₂ (-1)).congr (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [show (1 - ((-1 : ℝ) : ℂ) * Complex.I * (ξ : ℂ) /
        (driftedGammaRateNeg b θ : ℂ)) =
        1 + Complex.I * (ξ : ℂ) / (driftedGammaRateNeg b θ : ℂ) by push_cast; ring])
  rw [← integral_add hint1 hint2, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  linear_combination -Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * (a : ℂ) *
    (1 - Complex.I * (ξ : ℂ) * ((θ : ℂ) / b) + (ξ : ℂ) ^ 2 / b) ^ (-(a * t : ℂ)) *
    (clog_driftedGammaRate hb θ ξ).symm

/-- **Theorem 3.1 (global sharp threshold `1 < 2 * a * t`)**: for all `x : ℝ` (including `x = 0`),
$$\frac{\partial}{\partial t} p(t, x) =
  -\left(\mathcal{D}_{a,\sqrt{b}}^+ p(t, x) + \mathcal{D}_{a,\sqrt{b}}^- p(t, x)\right).$$ -/
theorem deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ vgDensity a b τ x) t =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) := by
  simpa only [driftedVgDensity_zero_drift, driftedGammaRatePos_zero, driftedGammaRateNeg_zero,
    show driftedVgDensity a b 0 t = vgDensity a b t from
      funext (driftedVgDensity_zero_drift a b t)] using
    deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one ha hb 0 ht hat x

/-- **Remark 3.3 (global sharp threshold `1 < 2 * a * t`)**: zero-drift specialization $\theta = 0$
of Corollary 3.2 to Theorem 3.1 for all `x : ℝ` and `1 < 2 * a * t`. -/
theorem deriv_driftedVgDensity_time_zero_drift_of_two_mul_gt_one
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ driftedVgDensity a b 0 τ x) t =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) := by
  rw [deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
        ha hb 0 ht hat x, driftedGammaRatePos_zero, driftedGammaRateNeg_zero,
    show driftedVgDensity a b 0 t = vgDensity a b t from
      funext (driftedVgDensity_zero_drift a b t)]

/-- **Phillips Kolmogorov forward equation (global sharp threshold `1 < 2 * a * t`)**:
$\partial_t p(t, x) = -\Phi(-\Delta) p(t, x)$ for every `x : ℝ` (including `x = 0`). -/
theorem deriv_vgDensity_time_eq_phillipsGammaOp_of_two_mul_gt_one
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    deriv (fun τ : ℝ ↦ vgDensity a b τ x) t = phillipsGammaOp a b (vgDensity a b t) x := by
  refine Complex.ofReal_injective ?_
  have hdt := ofReal_deriv_driftedVgDensity_time_of_two_mul_gt_one ha hb ht hat 0 x
  simp only [driftedVgDensity_zero_drift] at hdt
  rw [hdt, ofReal_phillipsGammaOp_vgDensity ha hb ht hat x]; congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
  have hbase : (1 - Complex.I * (ξ : ℂ) * ((0 : ℝ) / b) + (ξ : ℂ) ^ 2 / b : ℂ) =
      ((1 + ξ ^ 2 / b : ℝ) : ℂ) := by push_cast; simp
  rw [hbase, ← Complex.ofReal_log (by positivity : 0 ≤ 1 + ξ ^ 2 / b)]; congr 2; push_cast; ring

/-- **Corollary 3.1 on `vgDensity` (global sharp threshold `1 < 2 * a * t`)**:
$-\Phi(-\Delta) p(t, x) = -(\mathcal{D}_{a,\sqrt{b}}^+ p(t, x) +
\mathcal{D}_{a,\sqrt{b}}^- p(t, x))$ for every `x : ℝ` (including `x = 0`). -/
theorem phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
    {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 1 < 2 * a * t) (x : ℝ) :
    phillipsGammaOp a b (vgDensity a b t) x =
      -(generalizedWeylDerivPos a (Real.sqrt b) (vgDensity a b t) x +
        generalizedWeylDerivNeg a (Real.sqrt b) (vgDensity a b t) x) := by
  rw [← deriv_vgDensity_time_eq_phillipsGammaOp_of_two_mul_gt_one ha hb ht hat x,
    deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one ha hb ht hat x]

/-! ### 4. Sharp Origin (`x = 0`) Analytical Breakdown / Counterexample Theorems -/

private lemma integral_Ioc_inv_eq_neg_log {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ s in Ioc ε 1, s⁻¹ = -Real.log ε := by
  rw [← intervalIntegral.integral_of_le hε1, integral_inv_of_pos hε0 zero_lt_one,
    one_div, Real.log_inv]

private lemma not_integrableOn_inv_Ioc : ¬ IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc 0 1) := by
  intro hint
  let M : ℝ := ∫ s in Ioc (0 : ℝ) 1, s⁻¹
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioc fun s hs ↦ inv_nonneg.mpr hs.1.le
  let ε : ℝ := Real.exp (-(M + 1))
  have hle : ∫ s in Ioc ε 1, s⁻¹ ≤ M := setIntegral_mono_set hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact inv_nonneg.mpr hs.1.le)
    (Eventually.of_forall (Ioc_subset_Ioc_left (Real.exp_pos _).le))
  rw [integral_Ioc_inv_eq_neg_log (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)),
    show Real.log ε = -(M + 1) from Real.log_exp _] at hle
  linarith

private lemma integrableOn_const_mul_inv_Ioc {a c : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ c * s⁻¹) (Ioc a 1) :=
  ((continuousOn_inv₀.mono fun s (hs : s ∈ Icc a 1) ↦ (ha.trans_le hs.1).ne').integrableOn_compact
    isCompact_Icc |>.mono_set Ioc_subset_Icc_self).const_mul c

private lemma heatKernelPDE_mul_gamma_ge_of_Ioc {a b t s x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hs : s ∈ Ioc (x ^ 2) 1) :
    (b ^ (a * t) / (2 * Real.sqrt Real.pi * Real.Gamma (a * t)) *
        Real.exp (-(1 / 4 : ℝ)) * Real.exp (-b)) * s ^ (a * t - 3 / 2) ≤
      heatKernelPDE s x * gammaSubordinatorDensity a b t s := by
  have hs0 : 0 < s := (sq_nonneg x).trans_lt hs.1
  have hspow : s ^ (a * t - 1) / s ^ (1 / 2 : ℝ) = s ^ (a * t - 3 / 2) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]; congr 1; ring
  have hexp1 : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-x ^ 2 / (4 * s)) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_le_neg_iff]
    exact (div_le_iff₀ (by positivity : 0 < 4 * s)).mpr (by linarith [hs.1]))
  have hexp2 : Real.exp (-b) ≤ Real.exp (-b * s) := Real.exp_le_exp.mpr (by nlinarith [hs.2])
  rw [heatKernelPDE_of_pos hs0 x, gammaSubordinatorDensity_of_pos ha hb ht hs0, sqrt_four_pi_mul s,
    show Real.exp (-x ^ 2 / (4 * s)) / (2 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ)) *
        (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1) * Real.exp (-b * s)) =
      (b ^ (a * t) / (2 * Real.sqrt Real.pi * Real.Gamma (a * t)) *
        Real.exp (-x ^ 2 / (4 * s)) * Real.exp (-b * s)) * s ^ (a * t - 3 / 2) by
      rw [← hspow]; ring]
  have hGamma := Real.Gamma_pos_of_pos (mul_pos ha ht); gcongr

/-- **Origin density divergence (`2 * a * t ≤ 1`)**: the subordination integral defining
`vgDensity a b t 0` is not Lebesgue integrable on `(0, ∞)`. -/
theorem not_integrableOn_vgDensity_zero_of_two_mul_le_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 2 * a * t ≤ 1) :
    ¬ IntegrableOn (fun s : ℝ ↦ heatKernelPDE s 0 * gammaSubordinatorDensity a b t s) (Ioi 0) := by
  intro hint
  let c : ℝ := b ^ (a * t) / (2 * Real.sqrt Real.pi * Real.Gamma (a * t)) *
    Real.exp (-(1 / 4 : ℝ)) * Real.exp (-b)
  have hc : 0 < c := by have := Real.Gamma_pos_of_pos (mul_pos ha ht); positivity
  refine not_integrableOn_inv_Ioc (((hint.mono_set Ioc_subset_Ioi_self).const_mul c⁻¹).mono'
    measurable_id.inv.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le)]
  have hpow : s⁻¹ ≤ s ^ (a * t - 3 / 2) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)
  exact (le_inv_mul_iff₀ hc).mpr ((mul_le_mul_of_nonneg_left hpow hc.le).trans
    (heatKernelPDE_mul_gamma_ge_of_Ioc (x := 0) ha hb ht (by simpa using hs)))

/-- **Origin density divergence (`2 * a * t ≤ 1`)** for the drifted Variance Gamma density: the
subordination integral defining `driftedVgDensity a b θ t 0` is not Lebesgue integrable on
`(0, ∞)`. -/
theorem not_integrableOn_driftedVgDensity_zero_of_two_mul_le_one {a b : ℝ} (θ : ℝ) {t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 2 * a * t ≤ 1) :
    ¬ IntegrableOn
      (fun s : ℝ ↦ driftedHeatKernelPDE θ s 0 * gammaSubordinatorDensity a b t s) (Ioi 0) := by
  intro hint; have hb' : 0 < b + θ ^ 2 / 4 := by positivity
  refine not_integrableOn_vgDensity_zero_of_two_mul_le_one ha hb' ht hat
    (IntegrableOn.congr_fun (hint.const_mul ((b / (b + θ ^ 2 / 4)) ^ (a * t))⁻¹)
      (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi)
  rw [gammaSubordinatorDensity_of_pos ha hb ht hs, gammaSubordinatorDensity_of_pos ha hb' ht hs]
  have hexp := driftedHeatKernelPDE_mul_exp_neg hs θ b 0
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul] at hexp
  rw [show ((b / (b + θ ^ 2 / 4)) ^ (a * t))⁻¹ * (driftedHeatKernelPDE θ s 0 *
        (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1) * Real.exp (-b * s))) =
      ((b / (b + θ ^ 2 / 4)) ^ (a * t))⁻¹ * ((driftedHeatKernelPDE θ s 0 * Real.exp (-b * s)) *
        (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1))) by ring, hexp,
    Real.div_rpow hb.le hb'.le]
  field_simp [(Real.rpow_pos_of_pos hb (a * t)).ne', (Real.rpow_pos_of_pos hb' (a * t)).ne',
    (Real.Gamma_pos_of_pos (mul_pos ha ht)).ne']

/-- **Origin blow-up (`2 * a * t ≤ 1`)**: `vgDensity a b t x → +∞` as `x → 0` (`x ≠ 0`). -/
theorem tendsto_vgDensity_nhdsWithin_zero_atTop {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 2 * a * t ≤ 1) :
    Tendsto (vgDensity a b t) (𝓝[≠] 0) atTop := by
  let c : ℝ := b ^ (a * t) / (2 * Real.sqrt Real.pi * Real.Gamma (a * t)) *
    Real.exp (-(1 / 4 : ℝ)) * Real.exp (-b)
  have hc : 0 < c := by have := Real.Gamma_pos_of_pos (mul_pos ha ht); positivity
  have habs : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using (continuous_abs : Continuous fun x : ℝ ↦ |x|).tendsto 0 :
        Tendsto (fun x : ℝ ↦ |x|) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact abs_pos.mpr hx)
  refine tendsto_atTop_mono' _ ?_ (Tendsto.const_mul_atTop (by positivity : 0 < 2 * c)
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp habs)))
  filter_upwards [sdiff_mem_nhdsWithin_compl
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)) {0}] with x hx
  have hx0 : x ≠ 0 := hx.2; have hx_abs : |x| < 1 := abs_lt.mpr hx.1
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hint_x : IntegrableOn (fun s ↦ heatKernelPDE s x * gammaSubordinatorDensity a b t s)
      (Ioi 0) := ((integrableOn_gammaSubordinatorDensity ha hb ht).const_mul
      (1 / (|x| * Real.sqrt Real.pi))).mono'
      ((measurable_heatKernelPDE_left x).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernelPDE_nonneg s x)
        (gammaSubordinatorDensity_nonneg a b t s))]
      exact mul_le_mul_of_nonneg_right (heatKernelPDE_le_of_abs_ge (abs_pos.mpr hx0) hs le_rfl)
        (gammaSubordinatorDensity_nonneg a b t s))
  calc (2 * c) * (-Real.log |x|)
      = c * (-Real.log (x ^ 2)) := by rw [← sq_abs x, Real.log_pow]; push_cast; ring
    _ = ∫ s in Ioc (x ^ 2) 1, c * s⁻¹ := by
        rw [integral_const_mul, integral_Ioc_inv_eq_neg_log hx2_pos hx2_lt1.le]
    _ ≤ ∫ s in Ioc (x ^ 2) 1, heatKernelPDE s x * gammaSubordinatorDensity a b t s :=
        setIntegral_mono_on (integrableOn_const_mul_inv_Ioc hx2_pos)
          (hint_x.mono_set fun _ hs ↦ hx2_pos.trans hs.1) measurableSet_Ioc fun s hs ↦
          (mul_le_mul_of_nonneg_left (by rw [← Real.rpow_neg_one]; exact
            Real.rpow_le_rpow_of_exponent_ge (hx2_pos.trans hs.1) hs.2 (by linarith)) hc.le).trans
            (heatKernelPDE_mul_gamma_ge_of_Ioc ha hb ht hs)
    _ ≤ ∫ s in Ioi (0 : ℝ), heatKernelPDE s x * gammaSubordinatorDensity a b t s :=
        setIntegral_mono_set hint_x (ae_of_all _ fun s ↦ mul_nonneg (heatKernelPDE_nonneg s x)
          (gammaSubordinatorDensity_nonneg a b t s))
            (Eventually.of_forall fun _ hs ↦ hx2_pos.trans hs.1)
    _ = vgDensity a b t x := (vgDensity_of_pos ha hb ht x).symm

/-- **Origin blow-up (`2 * a * t ≤ 1`)** for the drifted Variance Gamma density:
`driftedVgDensity a b θ t x → +∞` as `x → 0` (`x ≠ 0`). -/
theorem tendsto_driftedVgDensity_nhdsWithin_zero_atTop {a b : ℝ} (θ : ℝ) {t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hat : 2 * a * t ≤ 1) :
    Tendsto (driftedVgDensity a b θ t) (𝓝[≠] 0) atTop := by
  have hb' : 0 < b + θ ^ 2 / 4 := by positivity
  have h0 := (by fun_prop : Continuous fun x : ℝ ↦
    (b / (b + θ ^ 2 / 4)) ^ (a * t) * Real.exp (θ * x / 2)).tendsto (0 : ℝ)
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one] at h0
  exact (Tendsto.pos_mul_atTop (Real.rpow_pos_of_pos (div_pos hb hb') (a * t))
    (h0.mono_left nhdsWithin_le_nhds)
    (tendsto_vgDensity_nhdsWithin_zero_atTop ha hb' ht hat)).congr fun x ↦
    (driftedVgDensity_eq_exp_mul_vgDensity ha hb ht θ x).symm

private lemma half_mul_le_one_sub_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have hsum : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu0 3; simp [Finset.sum_range_succ] at h; linarith
  have hprod : 1 ≤ (1 - u / 2) * Real.exp u :=
    (by nlinarith [sq_nonneg u] : 1 ≤ (1 - u / 2) * (1 + u + u ^ 2 / 2)).trans
      (mul_le_mul_of_nonneg_left hsum (by linarith))
  have hexp : Real.exp (-u) ≤ 1 - u / 2 := by
    rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀' (Real.exp_pos u)).mpr (by linarith)
  linarith

/-- **Non-differentiability at `x = 0` (`1 < 2 * a * t` and `a * t ≤ 1`)**: `vgDensity a b t`
is continuous on `ℝ` yet fails to be differentiable at the origin. -/
theorem not_differentiableAt_vgDensity_zero_of_mul_le_one {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h1 : 1 < 2 * a * t) (h2 : a * t ≤ 1) :
    ¬ DifferentiableAt ℝ (vgDensity a b t) 0 := by
  intro hd
  have hd0 : deriv (vgDensity a b t) 0 = 0 := by
    have h1d0 : HasDerivAt (vgDensity a b t) (deriv (vgDensity a b t) 0) (-0) := by
      rw [neg_zero]; exact hd.hasDerivAt
    have hneg : HasDerivAt (vgDensity a b t ∘ Neg.neg) (-deriv (vgDensity a b t) 0) 0 := by
      simpa using h1d0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [show vgDensity a b t ∘ Neg.neg = vgDensity a b t from funext (vgDensity_neg_right a b t)]
      at hneg
    linarith [hd.hasDerivAt.unique hneg]
  have htend : Tendsto (fun x : ℝ ↦ (vgDensity a b t 0 - vgDensity a b t x) / x)
      (𝓝[>] 0) (𝓝 0) := by
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hd0 ▸ hd.hasDerivAt)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ hx.ne')
    refine (by simpa using hslope.neg : Tendsto
      (fun x : ℝ ↦ -(x⁻¹ • (vgDensity a b t (0 + x) - vgDensity a b t 0))) (𝓝[>] 0) (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp only [smul_eq_mul, zero_add]; ring
  let c : ℝ := b ^ (a * t) / (16 * Real.sqrt Real.pi * Real.Gamma (a * t)) * Real.exp (-b)
  have hc : 0 < c := by have := Real.Gamma_pos_of_pos (mul_pos ha ht); positivity
  refine (not_le_of_gt hc) (ge_of_tendsto htend ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hx0 : 0 < x := hx.1; have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith [hx.2]
  have hint_hk : ∀ y : ℝ,
      IntegrableOn (fun s ↦ heatKernelPDE s y * gammaSubordinatorDensity a b t s) (Ioi 0) :=
    fun y ↦ by simpa [driftedHeatKernelPDE_zero_left] using
      integrableOn_driftedHeatKernelPDE_mul_gamma_of_two_mul_gt_one ha hb ht h1 0 y
  have hint_diff : IntegrableOn (fun s ↦
      ((heatKernelPDE s 0 - heatKernelPDE s x) / x) * gammaSubordinatorDensity a b t s) (Ioi 0) :=
    IntegrableOn.congr_fun (((hint_hk 0).sub (hint_hk x)).div_const x)
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hdiff_eq : (vgDensity a b t 0 - vgDensity a b t x) / x = ∫ s in Ioi (0 : ℝ),
      ((heatKernelPDE s 0 - heatKernelPDE s x) / x) * gammaSubordinatorDensity a b t s := by
    rw [vgDensity_of_pos ha hb ht 0, vgDensity_of_pos ha hb ht x,
      ← integral_sub (hint_hk 0) (hint_hk x), ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ (c * x) * s ^ (-(3 / 2 : ℝ))) (Ioc (x ^ 2) 1) :=
    (((show ContinuousOn (fun s : ℝ ↦ s ^ (-(3 / 2 : ℝ))) (Icc (x ^ 2) 1) from fun s hs ↦
      (Real.continuousAt_rpow_const s _ (Or.inl (hx2_pos.trans_le hs.1).ne')).continuousWithinAt
      ).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _
  have hval : ∫ s in Ioc (x ^ 2) 1, (c * x) * s ^ (-(3 / 2 : ℝ)) = 2 * c * (1 - x) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hx2_le1,
      integral_rpow (Or.inr ⟨by norm_num,
        fun h0 ↦ by rw [uIcc_of_le hx2_le1] at h0; linarith [h0.1]⟩),
      Real.one_rpow, show (x ^ 2) ^ (-(3 / 2 : ℝ) + 1) = x⁻¹ by
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, ← Real.rpow_natCast x 2,
          ← Real.rpow_mul hx0.le, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]]
    field_simp [hx0.ne']; ring
  have hnn_hk : ∀ s : ℝ, 0 < s → 0 ≤ (heatKernelPDE s 0 - heatKernelPDE s x) / x := fun s hs ↦ by
    refine div_nonneg (sub_nonneg.mpr ?_) hx0.le
    rw [heatKernelPDE_of_pos hs 0, heatKernelPDE_of_pos hs x]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by
      rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) (by positivity))))
      (Real.sqrt_nonneg _)
  calc c ≤ 2 * c * (1 - x) := by nlinarith [hx.2]
    _ = ∫ s in Ioc (x ^ 2) 1, (c * x) * s ^ (-(3 / 2 : ℝ)) := hval.symm
    _ ≤ ∫ s in Ioc (x ^ 2) 1,
          ((heatKernelPDE s 0 - heatKernelPDE s x) / x) * gammaSubordinatorDensity a b t s := by
        refine setIntegral_mono_on hrpow_int (hint_diff.mono_set fun _ hs ↦ hx2_pos.trans hs.1)
          measurableSet_Ioc fun s hs ↦ ?_
        have hs0 : 0 < s := hx2_pos.trans hs.1
        have hexp_diff : x ^ 2 / (8 * s) ≤ 1 - Real.exp (-x ^ 2 / (4 * s)) := by
          have h := half_mul_le_one_sub_exp_neg (u := x ^ 2 / (4 * s)) (by positivity)
            ((div_le_one (by positivity : 0 < 4 * s)).mpr (by linarith [hs.1]))
          rw [← neg_div] at h; linarith [show x ^ 2 / (4 * s) / 2 = x ^ 2 / (8 * s) by ring]
        have hhk_diff : x / (16 * Real.sqrt Real.pi * s ^ (3 / 2 : ℝ)) ≤
            (heatKernelPDE s 0 - heatKernelPDE s x) / x := by
          rw [heatKernelPDE_of_pos hs0 0, heatKernelPDE_of_pos hs0 x]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
            Real.exp_zero]
          rw [← sub_div, sqrt_four_pi_mul s]
          have hspow : s * s ^ (1 / 2 : ℝ) = s ^ (3 / 2 : ℝ) := by
            nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs0]; congr 1; norm_num
          rw [show x / (16 * Real.sqrt Real.pi * s ^ (3 / 2 : ℝ)) =
              x ^ 2 / (8 * s) / (2 * Real.sqrt Real.pi * s ^ (1 / 2 : ℝ)) / x by
            rw [← hspow]; field_simp [hx0.ne', hs0.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
              (Real.rpow_pos_of_pos hs0 (1 / 2)).ne']; ring]
          gcongr
        have hspow2 : s ^ (a * t - 1) / s ^ (3 / 2 : ℝ) = s ^ (a * t - 5 / 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hs0.le, ← Real.rpow_add hs0]; congr 1; ring
        rw [gammaSubordinatorDensity_of_pos ha hb ht hs0]
        calc (c * x) * s ^ (-(3 / 2 : ℝ))
            ≤ (c * x) * s ^ (a * t - 5 / 2) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hs0 hs.2 (by linarith)) (by positivity)
          _ = (x / (16 * Real.sqrt Real.pi * s ^ (3 / 2 : ℝ))) *
                (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1) * Real.exp (-b)) := by
              dsimp [c]; rw [← hspow2]; ring
          _ ≤ ((heatKernelPDE s 0 - heatKernelPDE s x) / x) *
                (b ^ (a * t) / Real.Gamma (a * t) * s ^ (a * t - 1) * Real.exp (-b * s)) := by
              have hGamma := Real.Gamma_pos_of_pos (mul_pos ha ht); have hnn := hnn_hk s hs0
              have hexp_b : Real.exp (-b) ≤ Real.exp (-b * s) :=
                Real.exp_le_exp.mpr (by nlinarith [hs.2])
              gcongr
    _ ≤ ∫ s in Ioi (0 : ℝ),
          ((heatKernelPDE s 0 - heatKernelPDE s x) / x) * gammaSubordinatorDensity a b t s :=
        setIntegral_mono_set hint_diff
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦
            mul_nonneg (hnn_hk s hs) (gammaSubordinatorDensity_nonneg a b t s)))
          (Eventually.of_forall fun _ hs ↦ hx2_pos.trans hs.1)
    _ = (vgDensity a b t 0 - vgDensity a b t x) / x := hdiff_eq.symm

private lemma hasDerivAt_vgDensity_of_one_lt {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h1 : 1 < a * t) (x : ℝ) :
    HasDerivAt (vgDensity a b t)
      (∫ s in Ioi (0 : ℝ), (-(x / (2 * s)) * heatKernelPDE s x) * gammaSubordinatorDensity a b t s)
      x := by
  rw [show vgDensity a b t = fun y : ℝ ↦
      ∫ s in Ioi (0 : ℝ), heatKernelPDE s y * gammaSubordinatorDensity a b t s from
    funext (vgDensity_of_pos ha hb ht)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := x)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun y s ↦ heatKernelPDE s y * gammaSubordinatorDensity a b t s)
    (F' := fun y s ↦ (-(y / (2 * s)) * heatKernelPDE s y) * gammaSubordinatorDensity a b t s)
    (bound := fun s ↦
      (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * (s ^ (-1 : ℝ) * gammaSubordinatorDensity a b t s))
    univ_mem (Eventually.of_forall fun y ↦
      ((measurable_heatKernelPDE_left y).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable)
    (show IntegrableOn (fun s ↦ heatKernelPDE s x * gammaSubordinatorDensity a b t s) (Ioi 0)
        volume by
      simpa [driftedHeatKernelPDE_zero_left] using
        integrableOn_driftedHeatKernelPDE_mul_gamma_of_two_mul_gt_one ha hb ht (by linarith) 0 x)
    ((((measurable_const.div (measurable_const.mul measurable_id)).neg.mul
      (measurable_heatKernelPDE_left x)).mul
      (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gammaSubordinatorDensity_nonneg a b t s),
        ← deriv_heatKernelPDE_space_eq hs y, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hs y)
        (gammaSubordinatorDensity_nonneg a b t s))
    ((integrableOn_rpow_mul_gammaSubordinatorDensity (q := -1) ha hb ht (by linarith)).const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s) y _
      exact (hasDerivAt_heatKernelPDE_space hs y).mul_const _)).2

/-- **Non-twice-differentiability at `x = 0` (`1 < a * t` and `2 * a * t ≤ 3`)**: `vgDensity a b t`
is globally differentiable on `ℝ`, yet `deriv (vgDensity a b t)` fails to be differentiable at the
origin. -/
theorem not_differentiableAt_deriv_vgDensity_zero_of_two_mul_le_three {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h1 : 1 < a * t) (h2 : 2 * a * t ≤ 3) :
    ¬ DifferentiableAt ℝ (deriv (vgDensity a b t)) 0 := by
  intro hd
  have hd0 : deriv (vgDensity a b t) 0 = 0 := by
    rw [(hasDerivAt_vgDensity_of_one_lt ha hb ht h1 0).deriv]; simp
  have htend_fin : Tendsto
      (fun x : ℝ ↦ -(deriv (vgDensity a b t) x - deriv (vgDensity a b t) 0) / x)
      (𝓝[>] 0) (𝓝 (-deriv (deriv (vgDensity a b t)) 0)) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ hx.ne')).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _; simp only [smul_eq_mul, zero_add]; ring
  let c : ℝ := b ^ (a * t) / (4 * Real.sqrt Real.pi * Real.Gamma (a * t)) *
    Real.exp (-(1 / 4 : ℝ)) * Real.exp (-b)
  have hc : 0 < c := by have := Real.Gamma_pos_of_pos (mul_pos ha ht); positivity
  refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_
    (Tendsto.const_mul_atTop (by positivity : 0 < 2 * c)
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))) _ htend_fin
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1; have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith [hx.2]
  have hquot : -(deriv (vgDensity a b t) x - deriv (vgDensity a b t) 0) / x =
      ∫ s in Ioi (0 : ℝ), (1 / (2 * s)) * heatKernelPDE s x * gammaSubordinatorDensity a b t s := by
    rw [hd0, sub_zero, (hasDerivAt_vgDensity_of_one_lt ha hb ht h1 x).deriv,
      ← integral_neg, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by field_simp [hx0.ne']
  have hint_s : IntegrableOn
      (fun s : ℝ ↦ (1 / (2 * s)) * heatKernelPDE s x * gammaSubordinatorDensity a b t s) (Ioi 0) :=
    ((integrableOn_rpow_mul_gammaSubordinatorDensity (q := -1)
      ha hb ht (by linarith)).const_mul (x⁻¹ * (4 * Real.pi) ^ (-(1 / 2 : ℝ)))).mono'
      ((((measurable_const.div (measurable_const.mul measurable_id)).mul
        (measurable_heatKernelPDE_left x)).mul
        (measurable_gammaSubordinatorDensity a b t)).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (heatKernelPDE_nonneg s x))
          (gammaSubordinatorDensity_nonneg a b t s)),
        show (1 / (2 * s)) * heatKernelPDE s x = x⁻¹ * |deriv (heatKernelPDE s) x| by
          rw [deriv_heatKernelPDE_space_eq hs x, abs_mul, abs_neg,
            abs_of_pos (div_pos hx0 (by positivity)), abs_of_nonneg (heatKernelPDE_nonneg s x)]
          field_simp [hx0.ne', hs.ne'],
        mul_assoc, mul_assoc, ← mul_assoc ((4 * Real.pi) ^ (-(1 / 2 : ℝ)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (abs_deriv_heatKernelPDE_le hs x)
        (gammaSubordinatorDensity_nonneg a b t s)) (inv_nonneg.mpr hx0.le))
  calc (2 * c) * (-Real.log x)
      = c * (-Real.log (x ^ 2)) := by rw [Real.log_pow]; push_cast; ring
    _ = ∫ s in Ioc (x ^ 2) 1, c * s⁻¹ := by
        rw [integral_const_mul, integral_Ioc_inv_eq_neg_log hx2_pos hx2_lt1.le]
    _ ≤ ∫ s in Ioc (x ^ 2) 1,
          (1 / (2 * s)) * heatKernelPDE s x * gammaSubordinatorDensity a b t s := by
        refine setIntegral_mono_on (integrableOn_const_mul_inv_Ioc hx2_pos)
          (hint_s.mono_set fun _ hs ↦ hx2_pos.trans hs.1) measurableSet_Ioc fun s hs ↦ ?_
        have hs0 : 0 < s := hx2_pos.trans hs.1
        have hspow : s⁻¹ * s ^ (a * t - 3 / 2) = s ^ (a * t - 5 / 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs0]; congr 1; ring
        calc c * s⁻¹
            ≤ c * s ^ (a * t - 5 / 2) := mul_le_mul_of_nonneg_left (by
                rw [← Real.rpow_neg_one]
                exact Real.rpow_le_rpow_of_exponent_ge hs0 hs.2 (by linarith)) hc.le
          _ = (1 / (2 * s)) * ((b ^ (a * t) / (2 * Real.sqrt Real.pi * Real.Gamma (a * t)) *
                Real.exp (-(1 / 4 : ℝ)) * Real.exp (-b)) * s ^ (a * t - 3 / 2)) := by
              dsimp [c]; rw [← hspow]; ring
          _ ≤ (1 / (2 * s)) * (heatKernelPDE s x * gammaSubordinatorDensity a b t s) :=
              mul_le_mul_of_nonneg_left (heatKernelPDE_mul_gamma_ge_of_Ioc ha hb ht hs)
                (by positivity)
          _ = (1 / (2 * s)) * heatKernelPDE s x * gammaSubordinatorDensity a b t s := by ring
    _ ≤ ∫ s in Ioi (0 : ℝ),
          (1 / (2 * s)) * heatKernelPDE s x * gammaSubordinatorDensity a b t s :=
        setIntegral_mono_set hint_s
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s (hs : 0 < s) ↦
            mul_nonneg (mul_nonneg (by positivity) (heatKernelPDE_nonneg s x))
              (gammaSubordinatorDensity_nonneg a b t s)))
          (Eventually.of_forall fun _ hs ↦ hx2_pos.trans hs.1)
    _ = -(deriv (vgDensity a b t) x - deriv (vgDensity a b t) 0) / x := hquot.symm

/-- Joint concrete witness instantiating all five global non-local/Phillips equations at `x = 0`
in `(1, 1, 1, 3 / 4)` (`1 < 2 a t = 3 / 2`, `a t < 1`), origin divergence & blow-up at
`(1, 1, 1 / 2)` (`2 a t = 1`), non-differentiability at `(1, 1, 1)`, and
non-twice-differentiability at `(1, 1, 5 / 4)`. -/
theorem witness_originRegularityEquations :
    (deriv (fun τ : ℝ ↦ driftedVgDensity 1 1 1 τ 0) (3 / 4) =
      -(generalizedWeylDerivPos 1 (driftedGammaRatePos 1 1) (driftedVgDensity 1 1 1 (3 / 4)) 0 +
        generalizedWeylDerivNeg 1 (driftedGammaRateNeg 1 1) (driftedVgDensity 1 1 1 (3 / 4)) 0)) ∧
    (deriv (fun τ : ℝ ↦ vgDensity 1 1 τ 0) (3 / 4) =
      -(generalizedWeylDerivPos 1 (Real.sqrt 1) (vgDensity 1 1 (3 / 4)) 0 +
        generalizedWeylDerivNeg 1 (Real.sqrt 1) (vgDensity 1 1 (3 / 4)) 0)) ∧
    (deriv (fun τ : ℝ ↦ driftedVgDensity 1 1 0 τ 0) (3 / 4) =
      -(generalizedWeylDerivPos 1 (Real.sqrt 1) (vgDensity 1 1 (3 / 4)) 0 +
        generalizedWeylDerivNeg 1 (Real.sqrt 1) (vgDensity 1 1 (3 / 4)) 0)) ∧
    (deriv (fun τ : ℝ ↦ vgDensity 1 1 τ 0) (3 / 4) =
      phillipsGammaOp 1 1 (vgDensity 1 1 (3 / 4)) 0) ∧
    (phillipsGammaOp 1 1 (vgDensity 1 1 (3 / 4)) 0 =
      -(generalizedWeylDerivPos 1 (Real.sqrt 1) (vgDensity 1 1 (3 / 4)) 0 +
        generalizedWeylDerivNeg 1 (Real.sqrt 1) (vgDensity 1 1 (3 / 4)) 0)) ∧
    (¬ IntegrableOn (fun s : ℝ ↦ heatKernelPDE s 0 * gammaSubordinatorDensity 1 1 (1 / 2) s)
      (Ioi 0)) ∧
    Tendsto (vgDensity 1 1 (1 / 2)) (𝓝[≠] 0) atTop ∧
    Tendsto (driftedVgDensity 1 1 1 (1 / 2)) (𝓝[≠] 0) atTop ∧
    (¬ DifferentiableAt ℝ (vgDensity 1 1 1) 0) ∧
    (¬ DifferentiableAt ℝ (deriv (vgDensity 1 1 (5 / 4))) 0) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  exact ⟨deriv_driftedVgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
      h1 h1 1 (by norm_num) (by norm_num) 0,
    deriv_vgDensity_time_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
      h1 h1 (by norm_num) (by norm_num) 0,
    deriv_driftedVgDensity_time_zero_drift_of_two_mul_gt_one h1 h1 (by norm_num) (by norm_num) 0,
    deriv_vgDensity_time_eq_phillipsGammaOp_of_two_mul_gt_one h1 h1 (by norm_num) (by norm_num) 0,
    phillipsGammaOp_vgDensity_eq_neg_add_generalizedWeylDeriv_of_two_mul_gt_one
      h1 h1 (by norm_num) (by norm_num) 0,
    not_integrableOn_vgDensity_zero_of_two_mul_le_one h1 h1 (by norm_num) (by norm_num),
    tendsto_vgDensity_nhdsWithin_zero_atTop h1 h1 (by norm_num) (by norm_num),
    tendsto_driftedVgDensity_nhdsWithin_zero_atTop 1 h1 h1 (by norm_num) (by norm_num),
    not_differentiableAt_vgDensity_zero_of_mul_le_one h1 h1 h1 (by norm_num) (by norm_num),
    not_differentiableAt_deriv_vgDensity_zero_of_two_mul_le_three
      h1 h1 (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2210_09816
