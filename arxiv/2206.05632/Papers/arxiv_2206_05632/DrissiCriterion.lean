module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guanghua Shi, "Norm Inequalities Related to
Heinz and Logarithmic Means", arXiv:2206.05632 (v1), https://arxiv.org/abs/2206.05632. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2206_05632.MeanDomination

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# Drissi's Strong Domination Criterion and Full Necessity Converse

This module proves the necessity converse of Drissi's criterion for the Heinz and logarithmic means
(Section 1 of Guanghua Shi, *"Norm Inequalities Related to Heinz and Logarithmic Means"*,
`arXiv:2206.05632v1`, `main.tex:101`): $H_t \ll L \iff 1 / 4 \le t \le 3 / 4$.

For $|1 - 2t| \ge 1$, `not_isStronglyDominatedBy_heinzMean_logMean_of_one_le_abs` applies. When
$1 / 2 < |1 - 2t| < 1$ ($\alpha = 1 - 2t$), strong domination makes
$F(x) = x \cosh(\alpha x) / \sinh(x)$ positive definite and $L^1(\mathbb{R})$, so
`TauCeti.fourier_re_nonneg_of_posSemidef` yields $\mathrm{Re}(\widehat{F}(\xi)) \ge 0$, whereas
evaluating the geometric-series expansion via $\pi \cot(\pi z)$ shows
$\mathrm{Re}(\widehat{F}(\xi))$
is a positive multiple of $\cos^2(\pi \alpha / 2) + \cos(\pi \alpha) \sinh^2(\pi^2 \xi) < 0$ for
large $\xi$.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2206_05632`:
* `not_isStronglyDominatedBy_heinzMean_logMean_of_half_lt_abs`: necessity for `1 / 2 < |1 - 2 * t|`.
* `isStronglyDominatedBy_heinzMean_logMean_iff`: `H_t ≪ L ↔ 1 / 4 ≤ t ∧ t ≤ 3 / 4` (`main.tex:101`).
-/

public section

namespace Papers.arxiv_2206_05632

open ComplexConjugate Filter MeasureTheory Set Real
open scoped ComplexOrder FourierTransform Topology UpperHalfPlane

/-! ### Positive-definite kernel and integrability of `coshSinhRatio α 1` -/

private lemma posSemidef_coshSinhRatio_one_of_dom {t : ℝ}
    (hdom : IsStronglyDominatedBy (heinzMean t) Real.logMean) :
    Matrix.PosSemidef (fun a b : ℝ ↦ (coshSinhRatio (1 - 2 * t) 1 (a - b) : ℂ)) := by
  refine Matrix.posSemidef_ofReal_iff.mpr ?_
  have hpsd := hdom.posSemidef (fun x : ℝ ↦ Real.exp (2 * x)) fun _ ↦ Real.exp_pos _
  have heq :
      (Matrix.of fun a b : ℝ ↦
        heinzMean t (Real.exp (2 * a)) (Real.exp (2 * b)) /
          Real.logMean (Real.exp (2 * a)) (Real.exp (2 * b))) =
        fun a b : ℝ ↦ coshSinhRatio (1 - 2 * t) 1 (a - b) := by
    ext a b
    rw [Matrix.of_apply, ← genLogMean_zero (Real.exp_pos _) (Real.exp_pos _), heinzMean_exp,
      genLogMean_exp, mul_div_mul_left _ _ (Real.exp_pos _).ne', coshSinhRatio_def]
    rw [show (2 * a - 2 * b) / 2 = a - b by ring, show (1 - 2 * (0 : ℝ)) = 1 by ring]
  exact heq ▸ hpsd

private lemma cosh_mul_le_exp_abs_mul (α x : ℝ) (hx : 0 ≤ x) :
    Real.cosh (α * x) ≤ Real.exp (|α| * x) := by
  rw [show Real.cosh (α * x) = Real.cosh (|α| * x) by
    rw [← Real.cosh_abs, abs_mul, abs_of_nonneg hx], Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (show -(|α| * x) ≤ |α| * x by
    linarith [mul_nonneg (abs_nonneg α) hx])]

private lemma coshSinhRatio_one_exp_bound {α : ℝ} (hα : |α| < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      coshSinhRatio α 1 x ≤ C * Real.exp (-((1 - |α|) / 2) * x) := by
  let a : ℝ := (1 - |α|) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hx1 : (0 : ℝ) < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨max (Real.exp 1) (2 * (1 - Real.exp (-2))⁻¹ * a⁻¹),
    le_trans (Real.exp_pos 1).le (le_max_left _ _), fun x hx ↦ ?_⟩
  have hcosh := cosh_mul_le_exp_abs_mul α x hx
  by_cases hx_ge : 1 ≤ x
  · rw [coshSinhRatio_of_ne_zero one_ne_zero (lt_of_lt_of_le zero_lt_one hx_ge).ne', one_mul]
    have hsinh : Real.exp x * (1 - Real.exp (-2)) / 2 ≤ Real.sinh x := by
      rw [Real.sinh_eq]
      have hexp : Real.exp (-x) ≤ Real.exp x * Real.exp (-2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have hax : x * Real.exp (-a * x) ≤ a⁻¹ := by
      have hax_le : a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
      calc x * Real.exp (-a * x)
          = a⁻¹ * (a * x) * Real.exp (-a * x) := by field_simp [ha.ne']
        _ ≤ a⁻¹ * Real.exp (a * x) * Real.exp (-a * x) := by gcongr
        _ = a⁻¹ := by
          rw [mul_assoc, ← Real.exp_add, show a * x + -a * x = 0 by ring, Real.exp_zero, mul_one]
    have hexp_eq : Real.exp (|α| * x) = Real.exp x * (Real.exp (-a * x) * Real.exp (-a * x)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [a]; ring
    calc x * Real.cosh (α * x) / Real.sinh x
        ≤ x * Real.exp (|α| * x) / (Real.exp x * (1 - Real.exp (-2)) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcosh hx) (by positivity) hsinh
      _ = 2 * (1 - Real.exp (-2))⁻¹ * ((x * Real.exp (-a * x)) * Real.exp (-a * x)) := by
          rw [hexp_eq]; field_simp [hx1.ne', (Real.exp_pos x).ne']
      _ ≤ 2 * (1 - Real.exp (-2))⁻¹ * (a⁻¹ * Real.exp (-a * x)) := by gcongr
      _ ≤ max (Real.exp 1) (2 * (1 - Real.exp (-2))⁻¹ * a⁻¹) * Real.exp (-a * x) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hx_lt : x < 1 := lt_of_not_ge hx_ge
    rw [coshSinhRatio_def, one_mul]
    have hexp_le : Real.exp ((|α| + a) * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr <| by
      have : |α| + a ≤ 1 := by dsimp [a]; linarith [abs_nonneg α]
      nlinarith
    calc Real.cosh (α * x) / Real.sinhc x
        ≤ Real.cosh (α * x) := div_le_self (Real.cosh_pos _).le (Real.one_le_sinhc x)
      _ ≤ Real.exp (|α| * x) := hcosh
      _ = Real.exp ((|α| + a) * x) * Real.exp (-a * x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 1 * Real.exp (-a * x) := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
      _ ≤ max (Real.exp 1) (2 * (1 - Real.exp (-2))⁻¹ * a⁻¹) * Real.exp (-a * x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

private lemma integrable_coshSinhRatio_one {α : ℝ} (hα : |α| < 1) :
    Integrable (fun x : ℝ ↦ (coshSinhRatio α 1 x : ℂ)) := by
  obtain ⟨C, _, hbound⟩ := coshSinhRatio_one_exp_bound hα
  have ha : 0 < (1 - |α|) / 2 := by linarith
  have hcont : Continuous (fun x : ℝ ↦ (coshSinhRatio α 1 x : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_coshSinhRatio α 1)
  have hIoi : IntegrableOn (fun x : ℝ ↦ (coshSinhRatio α 1 x : ℂ)) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul C)
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coshSinhRatio_pos _ _ _)]
    exact hbound x hx.le
  have hIic : IntegrableOn (fun x : ℝ ↦ (coshSinhRatio α 1 x : ℂ)) (Set.Iic 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Iic ha 0).const_mul C)
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coshSinhRatio_pos _ _ _),
      ← coshSinhRatio_neg α 1 x]
    simpa [mul_neg, neg_mul] using hbound (-x) (neg_nonneg.mpr hx)
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-! ### Fourier transform reduction and exponential-trigonometric series -/

private lemma re_fourier_coshSinhRatio_eq {α ξ : ℝ} (hα : |α| < 1) :
    (𝓕 (fun x : ℝ ↦ (coshSinhRatio α 1 x : ℂ)) ξ).re =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.cos (2 * π * ξ * x) * coshSinhRatio α 1 x := by
  let F : ℝ → ℂ := fun x ↦ (coshSinhRatio α 1 x : ℂ)
  have hint : Integrable fun v : ℝ ↦
      Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) * F v := by
    have heq :
        (fun v : ℝ ↦ Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) * F v) =
          fun v : ℝ ↦ 𝐞 (-inner ℝ v ξ) • F v := by
      ext v; simp only [smul_eq_mul, Circle.smul_def, Real.fourierChar_apply, Real.inner_apply,
        mul_neg, neg_mul, mul_assoc]
    rw [heq]
    exact (Real.fourierIntegral_convergent_iff (μ := volume) (f := F) ξ).mpr
      (integrable_coshSinhRatio_one hα)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hre :
      (∫ v : ℝ, Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) • F v).re =
        ∫ v : ℝ, (Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) * F v).re := by
    simpa only [smul_eq_mul, Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint).symm
  let g : ℝ → ℝ := fun x ↦ Real.cos (2 * π * ξ * x) * coshSinhRatio α 1 x
  have hg_eq :
      (fun v : ℝ ↦ (Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) * F v).re) = g := by
    ext v; simp only [F, g, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    rw [show -2 * π * v * ξ = -(2 * π * ξ * v) by ring, Real.cos_neg]
  have hg_abs : (fun x : ℝ ↦ g |x|) = g := by
    ext x; rcases le_total 0 x with hx | hx
    · simp [abs_of_nonneg hx]
    · simp only [abs_of_nonpos hx, g, mul_neg, Real.cos_neg, coshSinhRatio_neg]
  rw [hre, hg_eq, ← hg_abs, integral_comp_abs]

private lemma integrableOn_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-r * x)) (Set.Ioi 0) := by
  have hcont : Continuous fun x : ℝ ↦ x * Real.exp (-r * x) :=
    continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine Integrable.mono'
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hr)) 0).const_mul (2 / r))
    hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le)]
  have hle : (r / 2) * x ≤ Real.exp ((r / 2) * x) := by linarith [Real.add_one_le_exp ((r / 2) * x)]
  have h_inv : x * Real.exp (-(r / 2) * x) ≤ 2 / r := by
    calc x * Real.exp (-(r / 2) * x)
        = (2 / r) * ((r / 2) * x) * Real.exp (-(r / 2) * x) := by field_simp [hr.ne']
      _ ≤ (2 / r) * Real.exp ((r / 2) * x) * Real.exp (-(r / 2) * x) := by gcongr
      _ = 2 / r := by
          rw [mul_assoc, ← Real.exp_add, show r / 2 * x + -(r / 2) * x = 0 by ring,
            Real.exp_zero, mul_one]
  calc x * Real.exp (-r * x)
      = (x * Real.exp (-(r / 2) * x)) * Real.exp (-(r / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (2 / r) * Real.exp (-(r / 2) * x) := by gcongr

private lemma integrableOn_cos_mul_exp_neg {r η : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ ↦ Real.cos (η * x) * (x * Real.exp (-r * x))) (Set.Ioi 0) := by
  have hcont : Continuous fun x : ℝ ↦ Real.cos (η * x) * (x * Real.exp (-r * x)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  refine Integrable.mono' (integrableOn_mul_exp_neg_mul_Ioi hr)
    hcont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le)]
  exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private lemma integral_Ioi_cos_mul_exp_neg {r η : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), Real.cos (η * x) * (x * Real.exp (-r * x)) =
      ((1 : ℂ) / ((r : ℂ) - (η : ℂ) * Complex.I) ^ 2).re := by
  let w : ℂ := (r : ℂ) - (η : ℂ) * Complex.I
  have hw_ne : w ≠ 0 := fun h ↦ hr.ne' (by simpa [w] using congrArg Complex.re h)
  let G : ℝ → ℂ := fun x ↦ -Complex.exp (-w * (x : ℂ)) * ((x : ℂ) / w + 1 / w ^ 2)
  let G' : ℝ → ℂ := fun x ↦ (x : ℂ) * Complex.exp (-w * (x : ℂ))
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt G (G' x) x := fun x _ ↦ by
    have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hexp : HasDerivAt (fun y : ℝ ↦ -Complex.exp (-w * (y : ℂ)))
        (-(Complex.exp (-w * (x : ℂ)) * (-w))) x :=
      ((Complex.hasDerivAt_exp (-w * (x : ℂ))).comp x (by simpa using hx.const_mul (-w))).neg
    refine (hexp.mul (by simpa using (hx.div_const w).add_const (1 / w ^ 2))).congr_deriv ?_
    dsimp only [G']; field_simp [hw_ne]; ring
  have hG'_int : IntegrableOn G' (Set.Ioi 0) := by
    have hcont : Continuous G' := Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    refine Integrable.mono' (integrableOn_mul_exp_neg_mul_Ioi hr)
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    have hre_arg : (-w * (x : ℂ)).re = -r * x := by simp [w, mul_comm]
    simp only [G', norm_mul, Complex.norm_real, Complex.norm_exp, hre_arg, Real.norm_eq_abs,
      abs_of_pos hx_pos, le_rfl]
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-r * x) / ‖w‖) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr).div_const ‖w‖
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-r * x) / ‖w‖ ^ 2) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_comm] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).div_const _
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [zero_add] using h1.add h2) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hre_arg : (-w * (x : ℂ)).re = -r * x := by simp [w, mul_comm]
    calc ‖G x‖
        = Real.exp (-r * x) * ‖(x : ℂ) / w + 1 / w ^ 2‖ := by
          rw [← hre_arg]; simp [G, norm_neg, Complex.norm_exp]
      _ ≤ Real.exp (-r * x) * (‖(x : ℂ) / w‖ + ‖(1 : ℂ) / w ^ 2‖) := by
        gcongr; exact norm_add_le _ _
      _ = x * Real.exp (-r * x) / ‖w‖ + Real.exp (-r * x) / ‖w‖ ^ 2 := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]; ring
  have hI_C : ∫ x in Set.Ioi (0 : ℝ), G' x = 1 / w ^ 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hG'_int hG_lim]; simp [G]
  have hG'_re : Set.EqOn (fun x : ℝ ↦ (G' x).re)
      (fun x : ℝ ↦ Real.cos (η * x) * (x * Real.exp (-r * x))) (Set.Ioi 0) := fun x _ ↦ by
    have hexp : Complex.exp (-w * (x : ℂ)) =
        ((Real.exp (-r * x) : ℝ) : ℂ) * Complex.exp (((η * x : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; simp only [w]; push_cast; ring
    have hre1 : ((x : ℂ) * ((Real.exp (-r * x) : ℝ) : ℂ) *
        Complex.exp (((η * x : ℝ) : ℂ) * Complex.I)).re =
        (x * Real.exp (-r * x)) * (Complex.exp (((η * x : ℝ) : ℂ) * Complex.I)).re := by
      rw [← Complex.ofReal_mul, mul_comm ((x * Real.exp (-r * x) : ℝ) : ℂ),
        Complex.re_mul_ofReal, mul_comm]
    simp only [G', hexp, ← mul_assoc]; rw [hre1, Complex.exp_ofReal_mul_I_re]; ring
  rw [← setIntegral_congr_fun measurableSet_Ioi hG'_re]
  have hre : (∫ x in Set.Ioi (0 : ℝ), G' x).re = ∫ x in Set.Ioi (0 : ℝ), (G' x).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hG'_int).symm
  rw [← hre, hI_C]

private lemma integral_Ioi_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-r * x) = 1 / r ^ 2 := by
  have h := integral_Ioi_cos_mul_exp_neg (η := 0) hr
  simp only [zero_mul, Real.cos_zero, one_mul, Complex.ofReal_zero, sub_zero,
    ← Complex.ofReal_pow] at h
  rwa [show (1 : ℂ) / ((r ^ 2 : ℝ) : ℂ) = ((1 / r ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h

private lemma summable_one_div_add_sub_sq {α : ℝ} (hα : |α| < 1) :
    Summable fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1 - α) ^ 2 + 1 / (2 * (k : ℝ) + 1 + α) ^ 2 := by
  have h_sub : ∀ c : ℝ, (-1 : ℝ) < c → Summable fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1 + c) ^ 2 := by
    intro c hc
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Real.summable_nat_pow_inv (p := 2)).mpr Nat.one_lt_two).comp_injective
        (add_left_injective 1))
    have hge : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 + c := by push_cast; linarith
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1 + c) ^ 2
        ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hge 2)
      _ = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := one_div _
  simpa [sub_eq_add_neg] using
    (h_sub (-α) (by linarith [(abs_lt.mp hα).2])).add (h_sub α (abs_lt.mp hα).1)

private lemma integral_Ioi_cos_mul_coshSinhRatio_eq_tsum {α η : ℝ} (hα : |α| < 1) :
    ∫ x in Set.Ioi (0 : ℝ), Real.cos (η * x) * coshSinhRatio α 1 x =
      ∑' k : ℕ, (((1 : ℂ) / ((2 * (k : ℝ) + 1 - α : ℂ) - (η : ℂ) * Complex.I) ^ 2).re +
        ((1 : ℂ) / ((2 * (k : ℝ) + 1 + α : ℂ) - (η : ℂ) * Complex.I) ^ 2).re) := by
  let f1 : ℕ → ℝ → ℝ := fun k x ↦ Real.cos (η * x) * (x * Real.exp (-(2 * (k : ℝ) + 1 - α) * x))
  let f2 : ℕ → ℝ → ℝ := fun k x ↦ Real.cos (η * x) * (x * Real.exp (-(2 * (k : ℝ) + 1 + α) * x))
  let f : ℕ → ℝ → ℝ := fun k x ↦ f1 k x + f2 k x
  have hr1 : ∀ k : ℕ, 0 < 2 * (k : ℝ) + 1 - α := fun k ↦ by linarith [(abs_lt.mp hα).2]
  have hr2 : ∀ k : ℕ, 0 < 2 * (k : ℝ) + 1 + α := fun k ↦ by linarith [(abs_lt.mp hα).1]
  have hf1_int : ∀ k : ℕ, IntegrableOn (f1 k) (Set.Ioi 0) :=
    fun k ↦ integrableOn_cos_mul_exp_neg (hr1 k)
  have hf2_int : ∀ k : ℕ, IntegrableOn (f2 k) (Set.Ioi 0) :=
    fun k ↦ integrableOn_cos_mul_exp_neg (hr2 k)
  have hf_sum : Summable fun k : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ), ‖f k x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (summable_one_div_add_sub_sq hα)
    have hdom :=
      (integrableOn_mul_exp_neg_mul_Ioi (hr1 k)).add (integrableOn_mul_exp_neg_mul_Ioi (hr2 k))
    have hle_int : ∫ x in Set.Ioi (0 : ℝ), ‖f k x‖ ≤ ∫ x in Set.Ioi (0 : ℝ),
        (x * Real.exp (-(2 * (k : ℝ) + 1 - α) * x) +
          x * Real.exp (-(2 * (k : ℝ) + 1 + α) * x)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := hx
      have hexp_pos : 0 ≤ x * Real.exp (-(2 * (k : ℝ) + 1 - α) * x) +
          x * Real.exp (-(2 * (k : ℝ) + 1 + α) * x) := by positivity
      have hfactor : f k x = Real.cos (η * x) * (x * Real.exp (-(2 * (k : ℝ) + 1 - α) * x) +
          x * Real.exp (-(2 * (k : ℝ) + 1 + α) * x)) := by dsimp [f, f1, f2]; ring
      rw [hfactor, Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp_pos]
      exact mul_le_of_le_one_left hexp_pos (Real.abs_cos_le_one _)
    rwa [integral_add (integrableOn_mul_exp_neg_mul_Ioi (hr1 k))
      (integrableOn_mul_exp_neg_mul_Ioi (hr2 k)),
      integral_Ioi_mul_exp_neg (hr1 k), integral_Ioi_mul_exp_neg (hr2 k)] at hle_int
  have htsum_eq : Set.EqOn (fun x : ℝ ↦ ∑' k : ℕ, f k x)
      (fun x : ℝ ↦ Real.cos (η * x) * coshSinhRatio α 1 x) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hexp_lt : Real.exp (-2 * x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hscale := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left
      (Real.cos (η * x) * x * (Real.exp (-(1 - α) * x) + Real.exp (-(1 + α) * x)))
    have hterm : (fun k : ℕ ↦
        (Real.cos (η * x) * x * (Real.exp (-(1 - α) * x) + Real.exp (-(1 + α) * x))) *
          (Real.exp (-2 * x)) ^ k) = fun k : ℕ ↦ f k x := by
      ext k
      have hpow : (Real.exp (-2 * x)) ^ k = Real.exp (-(2 * (k : ℝ)) * x) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have e1 : Real.exp (-(2 * (k : ℝ) + 1 - α) * x) =
          Real.exp (-(1 - α) * x) * Real.exp (-(2 * (k : ℝ)) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(2 * (k : ℝ) + 1 + α) * x) =
          Real.exp (-(1 + α) * x) * Real.exp (-(2 * (k : ℝ)) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hpow]; dsimp [f, f1, f2]; rw [e1, e2]; ring
    rw [hterm] at hscale
    change ∑' k : ℕ, f k x = Real.cos (η * x) * coshSinhRatio α 1 x
    rw [hscale.tsum_eq, coshSinhRatio_of_ne_zero one_ne_zero hx_pos.ne', one_mul]
    have hcosh : Real.cosh (α * x) =
        Real.exp x * (Real.exp (-(1 - α) * x) + Real.exp (-(1 + α) * x)) / 2 := by
      rw [Real.cosh_eq, mul_add, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> congr 1 <;> ring
    have hsinh : Real.sinh x = Real.exp x * (1 - Real.exp (-2 * x)) / 2 := by
      rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]; congr 2; congr 1; ring
    rw [hcosh, hsinh]; field_simp [(Real.exp_pos x).ne', sub_ne_zero.mpr hexp_lt.ne']
  have hcomm := MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun k ↦ (hf1_int k).add (hf2_int k)) hf_sum
  change ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ), f k x =
      ∫ x in Set.Ioi (0 : ℝ), ∑' k : ℕ, f k x at hcomm
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq] at hcomm
  rw [← hcomm]
  refine tsum_congr fun k ↦ ?_
  dsimp [f]
  rw [integral_add (hf1_int k) (hf2_int k), integral_Ioi_cos_mul_exp_neg (η := η) (hr1 k),
    integral_Ioi_cos_mul_exp_neg (η := η) (hr2 k)]
  push_cast; rfl

/-! ### Cotangent series evaluation and sign contradiction -/

private lemma summable_int_one_div_add_sq_uhp {z : ℂ} (_hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Summable fun n : ℤ ↦ (1 : ℂ) / (z + (n : ℂ)) ^ 2 := by
  have hnat : ∀ y s : ℝ,
      Summable fun n : ℕ ↦ (1 : ℂ) / ((y : ℂ) + (s : ℂ) * Complex.I + n) ^ 2 := by
    intro y s
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |y|)
    rw [← summable_nat_add_iff N]
    refine Summable.of_norm_bounded
      ((((Real.summable_nat_pow_inv (p := 2)).mpr Nat.one_lt_two).mul_left (4 : ℝ)).comp_injective
        (add_left_injective N)) fun n ↦ ?_
    have h0 : 0 < N := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero] at hN; linarith [abs_nonneg y]
    have hNpos : (0 : ℝ) < (n + N : ℕ) := by exact_mod_cast Nat.add_pos_right n h0
    have hlow : ((n + N : ℕ) : ℝ) / 2 ≤ y + ((n + N : ℕ) : ℝ) := by
      push_cast; linarith [neg_abs_le y]
    have hle : y + ((n + N : ℕ) : ℝ) ≤ ‖(y : ℂ) + (s : ℂ) * Complex.I + ((n + N : ℕ) : ℂ)‖ := by
      have hre : ((y : ℂ) + (s : ℂ) * Complex.I + ((n + N : ℕ) : ℂ)).re =
          y + ((n + N : ℕ) : ℝ) := by simp
      rw [← hre]; exact Complex.re_le_norm _
    rw [norm_div, norm_one, norm_pow]
    calc 1 / ‖(y : ℂ) + (s : ℂ) * Complex.I + ((n + N : ℕ) : ℂ)‖ ^ 2
        ≤ 1 / (((n + N : ℕ) : ℝ) / 2) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (hlow.trans hle) 2)
      _ = 4 * (((n + N : ℕ) : ℝ) ^ 2)⁻¹ := by ring
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(hnat z.re z.im).congr fun n ↦ ?_, (hnat (-z.re) (-z.im)).congr fun n ↦ ?_⟩
  · conv_rhs => rw [hz_eq]
    push_cast; rfl
  · congr 1
    rw [show (z + ((-(n : ℤ) : ℤ) : ℂ)) ^ 2 = (-(z + ((-(n : ℤ) : ℤ) : ℂ))) ^ 2 by ring]
    conv_rhs => rw [hz_eq]
    push_cast; ring

private lemma tsum_int_one_div_add_sq_uhp {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∑' n : ℤ, (1 : ℂ) / (z + (n : ℂ)) ^ 2 = (π : ℂ) ^ 2 / Complex.sin ((π : ℂ) * z) ^ 2 := by
  have hiter := iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k := 1) le_rfl hz
  rw [iteratedDerivWithin_one,
    derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz] at hiter
  have hsin : Complex.sin ((π : ℂ) * z) ≠ 0 :=
    sin_pi_mul_ne_zero (UpperHalfPlane.coe_mem_integerComplement ⟨z, hz⟩)
  have hderiv : HasDerivAt (fun w : ℂ ↦ (π : ℂ) * Complex.cot ((π : ℂ) * w))
      (-((π : ℂ) ^ 2 / Complex.sin ((π : ℂ) * z) ^ 2)) z := by
    rw [show (fun w : ℂ ↦ (π : ℂ) * Complex.cot ((π : ℂ) * w)) =
        fun w : ℂ ↦ (π : ℂ) * (Complex.cos ((π : ℂ) * w) / Complex.sin ((π : ℂ) * w)) from
      funext fun w ↦ by rw [Complex.cot]]
    have hmul : HasDerivAt (fun w : ℂ ↦ (π : ℂ) * w) (π : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (π : ℂ)
    refine (((Complex.hasDerivAt_cos ((π : ℂ) * z)).comp z hmul).div
      ((Complex.hasDerivAt_sin ((π : ℂ) * z)).comp z hmul) hsin |>.const_mul (π : ℂ)).congr_deriv ?_
    have hcos_sq : Complex.cos ((π : ℂ) * z) ^ 2 = 1 - Complex.sin ((π : ℂ) * z) ^ 2 :=
      eq_sub_of_add_eq' (Complex.sin_sq_add_cos_sq ((π : ℂ) * z))
    simp only [Function.comp_apply]; field_simp [hsin]; rw [hcos_sq]; ring
  rw [hderiv.deriv] at hiter
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul,
    Nat.reduceAdd] at hiter
  exact neg_inj.mp hiter.symm

private lemma tsum_coshSinhRatio_series_eq {α η : ℝ} (hη : 0 < η) :
    ∑' k : ℕ, (((1 : ℂ) / ((2 * (k : ℝ) + 1 - α : ℂ) - (η : ℂ) * Complex.I) ^ 2).re +
        ((1 : ℂ) / ((2 * (k : ℝ) + 1 + α : ℂ) - (η : ℂ) * Complex.I) ^ 2).re) =
      (1 / 4 : ℝ) * (Real.pi ^ 2 *
          (Real.cos (π * α / 2) ^ 2 + Real.cos (π * α) * Real.sinh (π * η / 2) ^ 2)) /
          ((Real.cos (π * α / 2) * Real.cosh (π * η / 2)) ^ 2 +
            (Real.sin (π * α / 2) * Real.sinh (π * η / 2)) ^ 2) ^ 2 := by
  let z : ℂ := (((1 - α) / 2 : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * Complex.I
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by change 0 < z.im; simp [z, hη]
  have hg_sum : Summable fun n : ℤ ↦ (1 : ℂ) / (z + (n : ℂ)) ^ 2 :=
    summable_int_one_div_add_sq_uhp hz
  have hsplit (u : ℂ) : (1 : ℂ) / (4 * u) = ((1 / 4 : ℝ) : ℂ) * ((1 : ℂ) / u) := by
    push_cast; rw [div_mul_div_comm, one_mul]
  have hterm1 : ∀ k : ℕ,
      ((1 : ℂ) / ((2 * (k : ℝ) + 1 - α : ℂ) - (η : ℂ) * Complex.I) ^ 2).re =
        (1 / 4 : ℝ) * ((1 : ℂ) / (z + (k : ℤ)) ^ 2).re := fun k ↦ by
    have hlin : (2 * (k : ℝ) + 1 - α : ℂ) - (η : ℂ) * Complex.I =
        conj (2 * (z + ((k : ℤ) : ℂ))) := by
      simp only [z, map_mul, map_add, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hconj : ((2 * (k : ℝ) + 1 - α : ℂ) - (η : ℂ) * Complex.I) ^ 2 =
        conj (4 * (z + ((k : ℤ) : ℂ)) ^ 2) := by rw [hlin, ← map_pow]; congr 1; ring
    rw [hconj, show (1 : ℂ) / conj (4 * (z + ((k : ℤ) : ℂ)) ^ 2) =
        conj ((1 : ℂ) / (4 * (z + ((k : ℤ) : ℂ)) ^ 2)) by simp,
      Complex.conj_re, hsplit, Complex.re_ofReal_mul]
  have hterm2 : ∀ k : ℕ,
      ((1 : ℂ) / ((2 * (k : ℝ) + 1 + α : ℂ) - (η : ℂ) * Complex.I) ^ 2).re =
        (1 / 4 : ℝ) * ((1 : ℂ) / (z + (-((k : ℤ) + 1) : ℤ)) ^ 2).re := fun k ↦ by
    have hlin : (2 * (k : ℝ) + 1 + α : ℂ) - (η : ℂ) * Complex.I =
        -(2 * (z + ((-((k : ℤ) + 1) : ℤ) : ℂ))) := by simp only [z]; push_cast; ring
    have hsq : ((2 * (k : ℝ) + 1 + α : ℂ) - (η : ℂ) * Complex.I) ^ 2 =
        4 * (z + ((-((k : ℤ) + 1) : ℤ) : ℂ)) ^ 2 := by rw [hlin, neg_sq]; ring
    rw [hsq, hsplit, Complex.re_ofReal_mul]
  simp_rw [hterm1, hterm2, ← mul_add, tsum_mul_left]
  change (1 / 4 : ℝ) * ∑' n : ℕ, (Complex.reCLM ((1 : ℂ) / (z + (n : ℤ)) ^ 2) +
      Complex.reCLM ((1 : ℂ) / (z + (-((n : ℤ) + 1) : ℤ)) ^ 2)) = _
  have htsum_re : ∑' n : ℤ, Complex.reCLM ((1 : ℂ) / (z + (n : ℤ)) ^ 2) =
      (∑' n : ℤ, (1 : ℂ) / (z + (n : ℤ)) ^ 2).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.map_tsum hg_sum).symm
  rw [tsum_nat_add_neg_add_one (Complex.reCLM.summable hg_sum), htsum_re,
    tsum_int_one_div_add_sq_uhp hz]
  let A : ℝ := Real.cos (π * α / 2) * Real.cosh (π * η / 2)
  let B : ℝ := Real.sin (π * α / 2) * Real.sinh (π * η / 2)
  have hsin_eq : Complex.sin ((π : ℂ) * z) = (A : ℂ) + (B : ℂ) * Complex.I := by
    have harg : (π : ℂ) * z =
        (π / 2 : ℂ) - (((π * α / 2 : ℝ) : ℂ) + ((-(π * η / 2) : ℝ) : ℂ) * Complex.I) := by
      simp only [z]; push_cast; ring
    rw [harg, Complex.sin_pi_div_two_sub, Complex.cos_add_mul_I]
    simp only [A, B, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh, Real.cosh_neg, Real.sinh_neg]
    push_cast; ring
  have hw2 : Complex.sin ((π : ℂ) * z) ^ 2 =
      ((A ^ 2 - B ^ 2 : ℝ) : ℂ) + ((2 * A * B : ℝ) : ℂ) * Complex.I := by
    rw [hsin_eq]; ring_nf; rw [Complex.I_sq]; push_cast; ring
  have hnormSq : Complex.normSq (Complex.sin ((π : ℂ) * z) ^ 2) = (A ^ 2 + B ^ 2) ^ 2 := by
    rw [hw2, Complex.normSq_add_mul_I]; ring
  have hw2_re : (Complex.sin ((π : ℂ) * z) ^ 2).re = A ^ 2 - B ^ 2 := by
    rw [hw2, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_quot : ((π : ℂ) ^ 2 / Complex.sin ((π : ℂ) * z) ^ 2).re =
      π ^ 2 * (A ^ 2 - B ^ 2) / (A ^ 2 + B ^ 2) ^ 2 := by
    rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hnormSq,
      hw2_re]; ring
  have hdiff : A ^ 2 - B ^ 2 =
      Real.cos (π * α / 2) ^ 2 + Real.cos (π * α) * Real.sinh (π * η / 2) ^ 2 := by
    have hcos2 : Real.cos (π * α) = Real.cos (π * α / 2) ^ 2 - Real.sin (π * α / 2) ^ 2 := by
      simpa [show 2 * (π * α / 2) = π * α by ring] using Real.cos_two_mul' (x := π * α / 2)
    dsimp [A, B]; rw [mul_pow, mul_pow, Real.cosh_sq' (π * η / 2), hcos2]; ring
  rw [hre_quot, hdiff]; dsimp [A, B]; ring

/-! ### Full necessity and equivalence for Drissi's criterion -/

/-- For every parameter `t` satisfying `1 / 2 < |1 - 2 * t|`, `heinzMean t` is not strongly
dominated by `Real.logMean`. -/
theorem not_isStronglyDominatedBy_heinzMean_logMean_of_half_lt_abs {t : ℝ}
    (ht : 1 / 2 < |1 - 2 * t|) :
    ¬ IsStronglyDominatedBy (heinzMean t) Real.logMean := by
  by_cases h1 : 1 ≤ |1 - 2 * t|
  · exact not_isStronglyDominatedBy_heinzMean_logMean_of_one_le_abs h1
  · have hα_one : |1 - 2 * t| < 1 := lt_of_not_ge h1
    let α : ℝ := 1 - 2 * t
    intro hdom
    have hcos_neg : Real.cos (π * α) < 0 := by
      rw [show Real.cos (π * α) = Real.cos (π * |α|) by
        rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    let c : ℝ := -Real.cos (π * α)
    have hc : 0 < c := neg_pos.mpr hcos_neg
    let y : ℝ := 2 * max 1 (2 / c)
    have hy_pos : 0 < y := by dsimp [y]; linarith [le_max_left (1 : ℝ) (2 / c)]
    let ξ : ℝ := y / π ^ 2
    let η : ℝ := 2 * π * ξ
    have hη : 0 < η := by dsimp [η, ξ]; positivity [Real.pi_pos]
    have hη_eq : π * η / 2 = y := by dsimp [η, ξ]; field_simp [Real.pi_ne_zero]
    have hsinh_ge : y / 2 ≤ Real.sinh y := by
      rw [Real.sinh_eq]
      linarith [Real.add_one_le_exp y, Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith)]
    have hsinh_sq : 2 / c ≤ Real.sinh y ^ 2 := by
      have hy2_ge_one : 1 ≤ y / 2 := by dsimp [y]; nlinarith [le_max_left (1 : ℝ) (2 / c)]
      have hy2_ge_c : 2 / c ≤ y / 2 := by dsimp [y]; nlinarith [le_max_right (1 : ℝ) (2 / c)]
      have hge1 : 1 ≤ Real.sinh y := hy2_ge_one.trans hsinh_ge
      nlinarith
    have hnum_neg : Real.cos (π * α / 2) ^ 2 +
        Real.cos (π * α) * Real.sinh (π * η / 2) ^ 2 < 0 := by
      rw [hη_eq]
      have hcos_le : Real.cos (π * α / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hc_mul : 2 ≤ c * Real.sinh y ^ 2 := (div_le_iff₀' hc).mp hsinh_sq
      have : Real.cos (π * α) = -c := by dsimp [c]; ring
      linarith
    have hfourier_nonneg := TauCeti.fourier_re_nonneg_of_posSemidef
      (fun x : ℝ ↦ (coshSinhRatio α 1 x : ℂ)) (posSemidef_coshSinhRatio_one_of_dom hdom)
      (Complex.continuous_ofReal.comp (continuous_coshSinhRatio α 1)) ξ
    rw [re_fourier_coshSinhRatio_eq hα_one,
      integral_Ioi_cos_mul_coshSinhRatio_eq_tsum (η := η) hα_one,
      tsum_coshSinhRatio_series_eq hη] at hfourier_nonneg
    have hden_pos : 0 < ((Real.cos (π * α / 2) * Real.cosh (π * η / 2)) ^ 2 +
        (Real.sin (π * α / 2) * Real.sinh (π * η / 2)) ^ 2) ^ 2 := by
      have hsinh_pos : 0 < Real.sinh (π * η / 2) :=
        Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])
      have htrig := Real.cos_sq_add_sin_sq (π * α / 2)
      refine sq_pos_of_pos ?_
      rcases eq_or_ne (Real.cos (π * α / 2)) 0 with h0 | h0
      · rw [h0] at htrig
        nlinarith [sq_nonneg (Real.cos (π * α / 2) * Real.cosh (π * η / 2)),
          sq_pos_of_pos hsinh_pos]
      · have h1 := sq_pos_of_ne_zero (mul_ne_zero h0 (Real.cosh_pos (π * η / 2)).ne')
        linarith [sq_nonneg (Real.sin (π * α / 2) * Real.sinh (π * η / 2))]
    have hmul : 0 ≤ (Real.pi ^ 2 / 2) *
        (Real.cos (π * α / 2) ^ 2 + Real.cos (π * α) * Real.sinh (π * η / 2) ^ 2) := by
      have hm := mul_nonneg hfourier_nonneg hden_pos.le
      rw [mul_assoc 2, div_mul_cancel₀ _ hden_pos.ne'] at hm
      rwa [show 2 * (1 / 4 * (π ^ 2 *
          (Real.cos (π * α / 2) ^ 2 + Real.cos (π * α) * Real.sinh (π * η / 2) ^ 2))) =
          (π ^ 2 / 2) *
            (Real.cos (π * α / 2) ^ 2 + Real.cos (π * α) * Real.sinh (π * η / 2) ^ 2) by ring]
        at hm
    have hnum_nonneg := (mul_nonneg_iff_of_pos_left (by positivity [Real.pi_pos])).mp hmul
    linarith

/-- Drissi's strong domination criterion (`s = 0`): `heinzMean t ≪ Real.logMean` if and only if
`1 / 4 ≤ t ∧ t ≤ 3 / 4`. -/
theorem isStronglyDominatedBy_heinzMean_logMean_iff (t : ℝ) :
    IsStronglyDominatedBy (heinzMean t) Real.logMean ↔ 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
  constructor
  · intro hdom
    by_contra hnot
    have hlt : 1 / 2 < |1 - 2 * t| := by
      rcases lt_or_ge t (1 / 4) with ht1 | ht1
      · rw [abs_of_pos (by linarith)]; linarith
      · have ht2 : 3 / 4 < t := lt_of_not_ge fun h ↦ hnot ⟨ht1, h⟩
        rw [abs_of_neg (by linarith)]; linarith
    exact not_isStronglyDominatedBy_heinzMean_logMean_of_half_lt_abs hlt hdom
  · rintro ⟨ht1, ht2⟩
    exact isStronglyDominatedBy_heinzMean_logMean ht1 ht2

end Papers.arxiv_2206_05632
