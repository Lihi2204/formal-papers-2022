module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.ModelReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Characteristic Quasipolynomial and Root Analysis

Formalization of Section 6 of Niko Sauer, *"Epidemics: towards understanding
undulation and decay"*, `arXiv:2206.03133v1`, under standard Lean axioms.

## Main declarations and source correspondence

* Characteristic quasipolynomial & Laplace initial term (`\eqref{Laplaced}`,
  `\eqref{i}`–`\eqref{Curve^2}`): `charQuasiPoly` (`_def`, `_apply`), `hasDerivAt_charQuasiPoly*`,
  `differentiable_charQuasiPoly`, `analyticAt_charQuasiPoly`, `charQuasiPoly_conj`,
  `laplaceInitTerm` (`_def`, `_apply`, `_conj`), `differentiable_laplaceInitTerm`,
  `analyticAt_laplaceInitTerm`, `charQuasiPoly_eq_zero_iff`, `charQuasiPoly_curve_sq`.
* Transcendental fixed-point bounds: `existsUnique_pos_mul_exp_neg_eq`,
  `maxShiftParam` (`_pos`, `_eq`, `_eq_iff`, `_lt`), `div_one_add_le_maxShiftParam`,
  `no_pos_mul_exp_eq_of_one_div_exp_lt`.
* Characteristic curve positivity: `charCurveSq` (`_def`, `_apply`),
  `maxAbscissa` (`_def`, `_apply`, `_lt_charGain`), `charCurveSq_nonneg_of_mem_Icc`,
  `charCurveSq_eq_zero_iff_of_ge`, `charCurveSq_pos_of_lt*`, `charCurveSq_neg_of_gt`.
* Characteristic curve properties (`\label{Properties}`, Remarks A–B): `charCurve` (`_def`,
  `_apply`, `_sq`, `_pos`, `_maxAbscissa`), `tendsto_charCurve_atBot`, `hasDerivAt_charCurve`,
  `deriv_charCurve_neg`, `strictAntiOn_charCurve`, `maxAbscissa_pos_iff*`,
  `charQuasiPoly_root_re_le_maxAbscissa`, `charQuasiPoly_root_re_lt_charGain`.
* Critical delay threshold (`\eqref{at_zero}`–`\eqref{crit-tau}`): `critBranchFn`, `critB`,
  `critTau` (`_def`, `_apply`), `critBranchFn_zero_critB`, `pi_div_two_lt_charGain_critB`,
  `exists_pos_root_of_tau_add`.
* Root structure theorem (`\label{About_roots}`, parts (a)–(d)):
  `deriv_charQuasiPoly_eq_of_eq_zero`, `charQuasiPoly_simple_roots`,
  `charQuasiPoly_roots_re_lt`, `charRootIm`, `charRootRe`, `charRoot` (`_def`, `_apply`, `_re`,
  `_im`), `charRootIm_mem_Ioo`, `charRootIm_eq_charCurve`, `charRoot_eq_zero`,
  `charQuasiPoly_conj_root_eq_zero`, `charRootRe_lt_maxAbscissa`, `charRootRe_strictAnti`,
  `tendsto_charRootRe_atBot`, `charQuasiPoly_eq_zero_iff_exists_charRoot`,
  `charQuasiPoly_finite_nonneg_re_roots`, `exists_nonneg_re_root_in_band`,
  `charQuasiPoly_root_re_neg_of_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Characteristic Quasipolynomial and Laplace Initial Term -/

/-- Characteristic quasipolynomial `h(s) = s + b + c * exp(-s)` associated with the linearized
homogeneous delay differential equation `f'(t) + b * f(t) + c * f(t - 1) = 0`. -/
@[expose] def charQuasiPoly (b c : ℝ) (s : ℂ) : ℂ :=
  s + (b : ℂ) + (c : ℂ) * Complex.exp (-s)

/-- Definitional unfolding of `charQuasiPoly`. -/
theorem charQuasiPoly_def (b c : ℝ) :
    charQuasiPoly b c = fun s ↦ s + (b : ℂ) + (c : ℂ) * Complex.exp (-s) := rfl

/-- Pointwise evaluation of `charQuasiPoly`. -/
@[simp, grind =] theorem charQuasiPoly_apply (b c : ℝ) (s : ℂ) :
    charQuasiPoly b c s = s + (b : ℂ) + (c : ℂ) * Complex.exp (-s) := rfl

/-- Complex derivative of `charQuasiPoly b c` at `s`. -/
theorem hasDerivAt_charQuasiPoly (b c : ℝ) (s : ℂ) :
    HasDerivAt (charQuasiPoly b c) (1 - (c : ℂ) * Complex.exp (-s)) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z + (b : ℂ)) 1 s := (hasDerivAt_id s).add_const (b : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (c : ℂ) * Complex.exp (-z))
      ((c : ℂ) * (Complex.exp (-s) * (-1))) s :=
    ((hasDerivAt_id s).neg.cexp).const_mul (c : ℂ)
  refine (h1.add h2).congr_deriv ?_; ring

/-- Complex differentiability of `charQuasiPoly b c` on `ℂ`. -/
theorem differentiable_charQuasiPoly (b c : ℝ) : Differentiable ℂ (charQuasiPoly b c) :=
  fun s ↦ (hasDerivAt_charQuasiPoly b c s).differentiableAt

/-- Analyticity of `charQuasiPoly b c` at every `s : ℂ`. -/
theorem analyticAt_charQuasiPoly (b c : ℝ) (s : ℂ) : AnalyticAt ℂ (charQuasiPoly b c) s :=
  (differentiable_charQuasiPoly b c).analyticAt s

/-- At any zero `s` of `charQuasiPoly b c`, its complex derivative equals `1 + b + s`. -/
theorem hasDerivAt_charQuasiPoly_of_eq_zero {b c : ℝ} {s : ℂ}
    (hs : charQuasiPoly b c s = 0) :
    HasDerivAt (charQuasiPoly b c) (1 + (b : ℂ) + s) s := by
  refine (hasDerivAt_charQuasiPoly b c s).congr_deriv ?_
  rw [charQuasiPoly_apply] at hs; linear_combination -hs

/-- Complex conjugation symmetry of the characteristic quasipolynomial with real parameters. -/
theorem charQuasiPoly_conj (b c : ℝ) (s : ℂ) :
    charQuasiPoly b c (starRingEnd ℂ s) = starRingEnd ℂ (charQuasiPoly b c s) := by
  simp only [charQuasiPoly_apply, map_add, map_mul, map_neg, Complex.conj_ofReal,
    ← Complex.exp_conj]

/-- Laplace initial history term
`H(s) = φ(0) - c * exp(-s) * ∫ t in (-1)..0, exp(-s * t) * φ(t)`. -/
@[expose] def laplaceInitTerm (_b c : ℝ) (φ : ℝ → ℝ) (s : ℂ) : ℂ :=
  (φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
    ∫ t in (-1 : ℝ)..0, Complex.exp (-s * (t : ℂ)) * (φ t : ℂ)

/-- Definitional unfolding of `laplaceInitTerm`. -/
theorem laplaceInitTerm_def (b c : ℝ) (φ : ℝ → ℝ) :
    laplaceInitTerm b c φ = fun s ↦
      (φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
        ∫ t in (-1 : ℝ)..0, Complex.exp (-s * (t : ℂ)) * (φ t : ℂ) := rfl

/-- Pointwise evaluation of `laplaceInitTerm`. -/
@[simp, grind =] theorem laplaceInitTerm_apply (b c : ℝ) (φ : ℝ → ℝ) (s : ℂ) :
    laplaceInitTerm b c φ s =
      (φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
        ∫ t in (-1 : ℝ)..0, Complex.exp (-s * (t : ℂ)) * (φ t : ℂ) := rfl

private lemma norm_cexp_neg_mul_le {z z₀ : ℂ} {t : ℝ}
    (ht : t ∈ Set.Ioc (-1 : ℝ) 0) (hz : ‖z - z₀‖ ≤ 1) :
    ‖Complex.exp (-z * (t : ℂ))‖ ≤ Real.exp (‖z₀‖ + 1) := by
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖z₀‖ := by linarith
      _ = ‖z₀‖ + 1 := by ring
  have hre : (-z * (t : ℂ)).re ≤ ‖z₀‖ + 1 := by
    rw [show (-z * (t : ℂ)).re = -z.re * t by simp]
    calc -z.re * t ≤ |(-z.re) * t| := le_abs_self _
      _ = |z.re| * |t| := by rw [abs_mul, abs_neg]
      _ ≤ ‖z‖ * 1 := mul_le_mul (Complex.abs_re_le_norm z) ht_abs (abs_nonneg t) (norm_nonneg z)
      _ ≤ ‖z₀‖ + 1 := by linarith
  rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hre

/-- Complex differentiability of `laplaceInitTerm b c φ` on `ℂ` when `φ` is continuous on
`[-1, 0]`. -/
theorem differentiable_laplaceInitTerm {b c : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0)) :
    Differentiable ℂ (laplaceInitTerm b c φ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 0)
  have hφ_int : Integrable φ μ := hφ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hφ_meas : AEStronglyMeasurable φ μ := hφ_int.aestronglyMeasurable
  let F : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -(t : ℂ) * Complex.exp (-z * (t : ℂ)) * (φ t : ℂ)
  have hint_diff : Differentiable ℂ (fun z : ℂ ↦ ∫ t in (-1 : ℝ)..0, F z t) := by
    intro z₀
    let bound : ℝ → ℝ := fun t ↦ Real.exp (‖z₀‖ + 1) * |φ t|
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ :=
      Filter.Eventually.of_forall fun z ↦
        (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas)
    have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hexp := norm_cexp_neg_mul_le ht hz.le
      calc ‖F' z t‖ = |t| * ‖Complex.exp (-z * (t : ℂ))‖ * |φ t| := by
            simp [F', Complex.norm_real]
        _ ≤ 1 * Real.exp (‖z₀‖ + 1) * |φ t| := by gcongr
        _ = bound t := by ring
    have hF_int : Integrable (F z₀) μ := by
      refine Integrable.mono' (hφ_int.abs.const_mul (Real.exp (‖z₀‖ + 1)))
        hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hexp := norm_cexp_neg_mul_le ht (by simp : ‖z₀ - z₀‖ ≤ 1)
      calc ‖F z₀ t‖ = ‖Complex.exp (-z₀ * (t : ℂ))‖ * |φ t| := by
            simp [F, Complex.norm_real]
        _ ≤ Real.exp (‖z₀‖ + 1) * |φ t| := by gcongr
    have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
      (by fun_prop : Continuous fun t : ℝ ↦
        -(t : ℂ) * Complex.exp (-z₀ * (t : ℂ))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas)
    have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (F · t) (F' z t) z := by
      refine Filter.Eventually.of_forall fun t z _ ↦ ?_
      have hlin : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      refine (hlin.cexp.mul_const (φ t : ℂ)).congr_deriv ?_; ring
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
      (hφ_int.abs.const_mul _) h_diff).2
    have heq : (fun z : ℂ ↦ ∫ t in (-1 : ℝ)..0, F z t) = fun z ↦ ∫ t, F z t ∂μ := by
      ext z; exact intervalIntegral.integral_of_le (by norm_num)
    rw [heq]; exact hderiv.differentiableAt
  rw [laplaceInitTerm_def]
  exact (differentiable_const _).sub
    (((differentiable_id.neg.cexp).const_mul (c : ℂ)).mul hint_diff)

/-- Analyticity of `laplaceInitTerm b c φ` at every `s : ℂ` when `φ` is continuous on `[-1, 0]`. -/
theorem analyticAt_laplaceInitTerm {b c : ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1) 0)) (s : ℂ) :
    AnalyticAt ℂ (laplaceInitTerm b c φ) s :=
  (differentiable_laplaceInitTerm hφ).analyticAt s

/-- Complex conjugation symmetry of `laplaceInitTerm`. -/
theorem laplaceInitTerm_conj (b c : ℝ) (φ : ℝ → ℝ) (s : ℂ) :
    laplaceInitTerm b c φ (starRingEnd ℂ s) = starRingEnd ℂ (laplaceInitTerm b c φ s) := by
  simp only [laplaceInitTerm_apply, map_sub, map_mul, map_neg, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 2
  rw [intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [← Complex.exp_conj]

/-- Real and imaginary part system `\eqref{i}`–`\eqref{ii}` for
`charQuasiPoly b c (x + y * I) = 0`. -/
theorem charQuasiPoly_eq_zero_iff (b c x y : ℝ) :
    charQuasiPoly b c (x + y * Complex.I) = 0 ↔
      (x + b) + c * Real.exp (-x) * Real.cos y = 0 ∧
        y - c * Real.exp (-x) * Real.sin y = 0 := by
  rw [charQuasiPoly_apply, Complex.ext_iff]
  have hexp : Complex.exp (-((x : ℂ) + (y : ℂ) * Complex.I)) =
      (Real.exp (-x) : ℂ) * ((Real.cos y : ℂ) - (Real.sin y : ℂ) * Complex.I) := by
    have harg :
        -((x : ℂ) + (y : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Characteristic curve equation `\eqref{Curve^2}` satisfied by any zero `x + y * I` of
`charQuasiPoly b c`. -/
theorem charQuasiPoly_curve_sq (b c x y : ℝ) :
    charQuasiPoly b c (x + y * Complex.I) = 0 →
      y ^ 2 = c ^ 2 * Real.exp (-2 * x) - (x + b) ^ 2 := by
  rw [charQuasiPoly_eq_zero_iff]
  rintro ⟨hre, him⟩
  have hcos : c * Real.exp (-x) * Real.cos y = -(x + b) := by linarith
  have hsin : c * Real.exp (-x) * Real.sin y = y := by linarith
  have hexp2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  calc y ^ 2 = (c * Real.exp (-x) * Real.sin y) ^ 2 := by rw [hsin]
    _ = (c * Real.exp (-x)) ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) -
          (c * Real.exp (-x) * Real.cos y) ^ 2 := by ring
    _ = (c * Real.exp (-x)) ^ 2 * 1 - (-(x + b)) ^ 2 := by rw [Real.sin_sq_add_cos_sq, hcos]
    _ = c ^ 2 * Real.exp (-2 * x) - (x + b) ^ 2 := by rw [hexp2]; ring

/-! ### Transcendental Fixed-Point Bounds -/

private lemma strictAnti_mul_exp_neg_sub {B : ℝ} (hB : 0 < B) :
    StrictAnti (fun u : ℝ ↦ B * Real.exp (-u) - u) := by
  intro u v huv
  linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg huv)) hB]

/-- For every `B > 0`, the equation `B * exp(-u) = u` has a unique positive real solution. -/
theorem existsUnique_pos_mul_exp_neg_eq {B : ℝ} (hB : 0 < B) :
    ∃! u : ℝ, 0 < u ∧ B * Real.exp (-u) = u := by
  let f : ℝ → ℝ := fun u ↦ B * Real.exp (-u) - u
  have hf0 : 0 < f 0 := by simp [f, hB]
  have hfB : f B < 0 := by
    have hmul : B * Real.exp (-B) < B * 1 :=
      mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hB)) hB
    dsimp only [f]; linarith
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hB.le
    (by fun_prop : Continuous f).continuousOn ⟨hfB.le, hf0.le⟩
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le hu_mem.1 with rfl | hpos
    · exact False.elim (hf0.ne' hu_eq)
    · exact hpos
  refine ⟨u, ⟨hu_pos, sub_eq_zero.mp hu_eq⟩, ?_⟩
  rintro v ⟨_, hv_eq⟩
  exact (strictAnti_mul_exp_neg_sub hB).injective ((sub_eq_zero.mpr hv_eq).trans hu_eq.symm)

/-- Unique positive solution `u_M` to `B * exp(-u) = u` for `B > 0`, and `0` otherwise. -/
def maxShiftParam (B : ℝ) : ℝ :=
  if hB : 0 < B then (existsUnique_pos_mul_exp_neg_eq hB).exists.choose else 0

/-- Positivity of `maxShiftParam B` when `B > 0`. -/
theorem maxShiftParam_pos {B : ℝ} (hB : 0 < B) : 0 < maxShiftParam B := by
  rw [maxShiftParam]; split_ifs; exact (existsUnique_pos_mul_exp_neg_eq hB).exists.choose_spec.1

/-- Fixed-point equation `B * exp(-maxShiftParam B) = maxShiftParam B` when `B > 0`. -/
theorem maxShiftParam_eq {B : ℝ} (hB : 0 < B) :
    B * Real.exp (-maxShiftParam B) = maxShiftParam B := by
  rw [maxShiftParam]; split_ifs; exact (existsUnique_pos_mul_exp_neg_eq hB).exists.choose_spec.2

/-- Uniqueness characterization of `maxShiftParam B` among positive real numbers. -/
theorem maxShiftParam_eq_iff {B u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    B * Real.exp (-u) = u ↔ u = maxShiftParam B := by
  constructor
  · intro heq
    exact (existsUnique_pos_mul_exp_neg_eq hB).unique ⟨hu, heq⟩
      ⟨maxShiftParam_pos hB, maxShiftParam_eq hB⟩
  · rintro rfl; exact maxShiftParam_eq hB

/-- Lower bound `B / (1 + B) ≤ maxShiftParam B` for `B > 0`. -/
theorem div_one_add_le_maxShiftParam {B : ℝ} (hB : 0 < B) :
    B / (1 + B) ≤ maxShiftParam B := by
  set u := maxShiftParam B
  have hmul : B * (1 - u) ≤ B * Real.exp (-u) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) hB.le
  rw [maxShiftParam_eq hB] at hmul; rw [div_le_iff₀ (by linarith)]; linarith

/-- Strict upper bound `maxShiftParam B < B` for `B > 0`. -/
theorem maxShiftParam_lt {B : ℝ} (hB : 0 < B) : maxShiftParam B < B := by
  have hexp : Real.exp (-maxShiftParam B) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (maxShiftParam_pos hB))
  calc maxShiftParam B = B * Real.exp (-maxShiftParam B) := (maxShiftParam_eq hB).symm
    _ < B * 1 := mul_lt_mul_of_pos_left hexp hB
    _ = B := mul_one B

/-- When `B > exp(-1)`, the equation `B * exp u = u` has no positive real solution. -/
theorem no_pos_mul_exp_eq_of_one_div_exp_lt {B : ℝ} (hB : Real.exp (-1) < B)
    {u : ℝ} (_hu : 0 < u) : B * Real.exp u ≠ u := by
  intro heq
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : Real.exp (u - 1) = Real.exp (-1) * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hlt := mul_lt_mul_of_pos_right hB (Real.exp_pos u)
  linarith

/-! ### Positivity of the Characteristic Curve -/

/-- Squared vertical coordinate `k^(2)(x) = c^2 * exp(-2 * x) - (x + b)^2` along the
characteristic curve. -/
@[expose] def charCurveSq (b c x : ℝ) : ℝ := c ^ 2 * Real.exp (-2 * x) - (x + b) ^ 2

/-- Definitional unfolding of `charCurveSq`. -/
theorem charCurveSq_def (b c : ℝ) :
    charCurveSq b c = fun x ↦ c ^ 2 * Real.exp (-2 * x) - (x + b) ^ 2 := rfl

/-- Pointwise evaluation of `charCurveSq`. -/
@[simp, grind =] theorem charCurveSq_apply (b c x : ℝ) :
    charCurveSq b c x = c ^ 2 * Real.exp (-2 * x) - (x + b) ^ 2 := rfl

private lemma charCurveSq_eq_shift (b c x : ℝ) :
    charCurveSq b c x =
      ((c * Real.exp b) * Real.exp (-(x + b)) + (x + b)) *
        ((c * Real.exp b) * Real.exp (-(x + b)) - (x + b)) := by
  have hexp1 : (c * Real.exp b) * Real.exp (-(x + b)) = c * Real.exp (-x) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  rw [charCurveSq_apply, hexp1, hexp2]; ring

/-- Rightmost abscissa `x_M = u_M - b` where the characteristic curve meets the real axis. -/
@[expose] def maxAbscissa (b c : ℝ) : ℝ := maxShiftParam (c * Real.exp b) - b

/-- Definitional unfolding of `maxAbscissa`. -/
theorem maxAbscissa_def (b c : ℝ) :
    maxAbscissa b c = maxShiftParam (c * Real.exp b) - b := rfl

/-- Pointwise evaluation of `maxAbscissa`. -/
@[simp, grind =] theorem maxAbscissa_apply (b c : ℝ) :
    maxAbscissa b c = maxShiftParam (c * Real.exp b) - b := rfl

/-- Upper bound `maxAbscissa b c < c * exp b` when `b > 0` and `c > 0`. -/
theorem maxAbscissa_lt_charGain {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    maxAbscissa b c < c * Real.exp b := by
  rw [maxAbscissa_apply]; linarith [maxShiftParam_lt (mul_pos hc (Real.exp_pos b))]

/-- Nonnegativity of `charCurveSq b c x` on `[-b, maxAbscissa b c]` when `c > 0`. -/
theorem charCurveSq_nonneg_of_mem_Icc {b c x : ℝ} (hc : 0 < c)
    (hbx : -b ≤ x) (hxM : x ≤ maxAbscissa b c) :
    0 ≤ charCurveSq b c x := by
  have hB : 0 < c * Real.exp b := mul_pos hc (Real.exp_pos b)
  set u := x + b
  set uM := maxShiftParam (c * Real.exp b)
  have hu_le : u ≤ uM := by rw [maxAbscissa_apply] at hxM; linarith
  have hpos_sum : 0 < (c * Real.exp b) * Real.exp (-u) + u :=
    add_pos_of_pos_of_nonneg (mul_pos hB (Real.exp_pos (-u))) (by linarith)
  have hanti := (strictAnti_mul_exp_neg_sub hB).antitone hu_le
  have hzero : (c * Real.exp b) * Real.exp (-uM) - uM = 0 :=
    sub_eq_zero.mpr (maxShiftParam_eq hB)
  rw [charCurveSq_eq_shift]
  exact mul_nonneg hpos_sum.le (by linarith)

/-- Characterization of zeros of `charCurveSq b c x` for `x ≥ -b` and `c > 0`. -/
theorem charCurveSq_eq_zero_iff_of_ge {b c x : ℝ} (hc : 0 < c) (hbx : -b ≤ x) :
    charCurveSq b c x = 0 ↔ x = maxAbscissa b c := by
  have hB : 0 < c * Real.exp b := mul_pos hc (Real.exp_pos b)
  have hpos_sum : (c * Real.exp b) * Real.exp (-(x + b)) + (x + b) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos hB (Real.exp_pos (-(x + b)))) (by linarith)).ne'
  rw [charCurveSq_eq_shift, mul_eq_zero, or_iff_right hpos_sum, sub_eq_zero]
  constructor
  · intro heq
    have hu_pos : 0 < x + b := by rw [← heq]; exact mul_pos hB (Real.exp_pos (-(x + b)))
    have hu_eq : x + b = maxShiftParam (c * Real.exp b) := (maxShiftParam_eq_iff hB hu_pos).mp heq
    rw [maxAbscissa_apply]; linarith
  · rintro rfl
    rw [maxAbscissa_apply, show maxShiftParam (c * Real.exp b) - b + b =
      maxShiftParam (c * Real.exp b) by ring]
    exact maxShiftParam_eq hB

/-- Strict positivity of `charCurveSq b c x` for `x + b < 0` when `c * exp b > exp(-1)`. -/
theorem charCurveSq_pos_of_lt_neg {b c x : ℝ}
    (hB : Real.exp (-1) < c * Real.exp b) (hxb : x + b < 0) :
    0 < charCurveSq b c x := by
  set B := c * Real.exp b
  set u := -(x + b)
  have hu_pos : 0 < u := neg_pos.mpr hxb
  have hB_pos : 0 < B := lt_trans (Real.exp_pos (-1)) hB
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : Real.exp (u - 1) = Real.exp (-1) * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hlt : Real.exp (-1) * Real.exp u < B * Real.exp u :=
    mul_lt_mul_of_pos_right hB (Real.exp_pos u)
  have hfac : charCurveSq b c x = (B * Real.exp u + u) * (B * Real.exp u - u) := by
    rw [charCurveSq_eq_shift, show -(x + b) = u from rfl, show x + b = -u by linarith]; ring
  rw [hfac]
  exact mul_pos (add_pos (mul_pos hB_pos (Real.exp_pos u)) hu_pos) (by linarith)

/-- Strict positivity of `charCurveSq b c x` for all `x < maxAbscissa b c` when `c > 0` and
`c * exp b > exp(-1)`. -/
theorem charCurveSq_pos_of_lt {b c x : ℝ} (hc : 0 < c)
    (hB : Real.exp (-1) < c * Real.exp b) (hx : x < maxAbscissa b c) :
    0 < charCurveSq b c x := by
  rcases lt_or_ge (x + b) 0 with hlt | hge
  · exact charCurveSq_pos_of_lt_neg hB hlt
  · have hbx : -b ≤ x := by linarith
    exact lt_of_le_of_ne (charCurveSq_nonneg_of_mem_Icc hc hbx hx.le)
      (Ne.symm (mt (charCurveSq_eq_zero_iff_of_ge hc hbx).mp hx.ne))

/-- Strict negativity of `charCurveSq b c x` for `x > maxAbscissa b c` when `c > 0`. -/
theorem charCurveSq_neg_of_gt {b c x : ℝ} (hc : 0 < c) (hx : maxAbscissa b c < x) :
    charCurveSq b c x < 0 := by
  have hB : 0 < c * Real.exp b := mul_pos hc (Real.exp_pos b)
  set u := x + b
  set uM := maxShiftParam (c * Real.exp b)
  have hu_gt : uM < u := by rw [maxAbscissa_apply] at hx; linarith
  have hpos_sum : 0 < (c * Real.exp b) * Real.exp (-u) + u :=
    add_pos (mul_pos hB (Real.exp_pos (-u))) (lt_trans (maxShiftParam_pos hB) hu_gt)
  have hanti := strictAnti_mul_exp_neg_sub hB hu_gt
  have hzero : (c * Real.exp b) * Real.exp (-uM) - uM = 0 :=
    sub_eq_zero.mpr (maxShiftParam_eq hB)
  rw [charCurveSq_eq_shift]
  exact mul_neg_of_pos_of_neg hpos_sum (by linarith)

/-! ### Properties of the Characteristic Curve -/

/-- Upper branch `k(x) = sqrt(charCurveSq b c x)` of the characteristic curve in the complex
plane. -/
@[expose] def charCurve (b c x : ℝ) : ℝ := Real.sqrt (charCurveSq b c x)

/-- Definitional unfolding of `charCurve`. -/
theorem charCurve_def (b c : ℝ) :
    charCurve b c = fun x ↦ Real.sqrt (charCurveSq b c x) := rfl

/-- Pointwise evaluation of `charCurve`. -/
@[simp, grind =] theorem charCurve_apply (b c x : ℝ) :
    charCurve b c x = Real.sqrt (charCurveSq b c x) := rfl

/-- Squaring `charCurve b c x` recovers `charCurveSq b c x` whenever `charCurveSq b c x ≥ 0`. -/
theorem charCurve_sq {b c x : ℝ} (hx : 0 ≤ charCurveSq b c x) :
    charCurve b c x ^ 2 = charCurveSq b c x := Real.sq_sqrt hx

/-- Positivity of `charCurve b c x` for `x < maxAbscissa b c` when `c > 0` and
`c * exp b > exp(-1)`. -/
theorem charCurve_pos {b c x : ℝ} (hc : 0 < c)
    (hB : Real.exp (-1) < c * Real.exp b) (hx : x < maxAbscissa b c) :
    0 < charCurve b c x := Real.sqrt_pos.mpr (charCurveSq_pos_of_lt hc hB hx)

/-- Vanishing of `charCurve b c` at the rightmost abscissa `maxAbscissa b c`. -/
theorem charCurve_maxAbscissa {b c : ℝ} (hc : 0 < c) :
    charCurve b c (maxAbscissa b c) = 0 := by
  have hB : 0 < c * Real.exp b := mul_pos hc (Real.exp_pos b)
  have hbx : -b ≤ maxAbscissa b c := by
    rw [maxAbscissa_apply]; linarith [maxShiftParam_pos hB]
  rw [charCurve_apply, (charCurveSq_eq_zero_iff_of_ge hc hbx).mpr rfl, Real.sqrt_zero]

/-- Divergence `k(x) → +∞` as `x → -∞` when `c > 0`. -/
theorem tendsto_charCurve_atBot {b c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (charCurve b c) Filter.atBot Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M; rw [Filter.eventually_atBot]
  set B := c * Real.exp b
  have hB_pos : 0 < B := mul_pos hc (Real.exp_pos b)
  set K := max M 0 + 1
  refine ⟨-max K (8 / B + 4) - b, fun x hx ↦ ?_⟩
  set u := -(x + b)
  have hu_K : K ≤ u := le_trans (le_max_left _ _) (by linarith)
  have hu_B : 8 / B + 4 ≤ u := le_trans (le_max_right _ _) (by linarith)
  have hu_pos : 0 < u := by linarith [le_max_right M 0]
  have hexp1 : u / 2 < Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hexp2 : u ^ 2 / 4 ≤ Real.exp u := by
    rw [show u = u / 2 + u / 2 by ring, Real.exp_add]; nlinarith
  have hexp4 : u ^ 4 / 16 ≤ Real.exp (2 * u) := by
    rw [show 2 * u = u + u by ring, Real.exp_add]; nlinarith [sq_nonneg (u ^ 2 / 4)]
  have hBu : 8 ≤ B * u := by
    have h2 : B * (8 / B) ≤ B * u := mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
    rwa [mul_div_cancel₀ _ hB_pos.ne'] at h2
  have hB2u2 : 4 ≤ B ^ 2 * (u ^ 2 / 16) := by nlinarith
  have hquad : K ^ 2 ≤ B ^ 2 * Real.exp (2 * u) - u ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hexp4 (sq_nonneg B)
    have h2 : 4 * u ^ 2 ≤ B ^ 2 * (u ^ 4 / 16) := by
      calc 4 * u ^ 2 ≤ (B ^ 2 * (u ^ 2 / 16)) * u ^ 2 :=
            mul_le_mul_of_nonneg_right hB2u2 (sq_nonneg u)
        _ = B ^ 2 * (u ^ 4 / 16) := by ring
    nlinarith [le_max_right M 0]
  have hcsq : charCurveSq b c x = B ^ 2 * Real.exp (2 * u) - u ^ 2 := by
    have h1 : Real.exp (-2 * x) = Real.exp (2 * b) * Real.exp (2 * u) := by
      rw [← Real.exp_add]; dsimp only [u]; ring_nf
    rw [charCurveSq_apply, h1, show 2 * b = b + b by ring, Real.exp_add]; dsimp only [B, u]; ring
  rw [charCurve_apply, hcsq]
  exact le_trans (le_trans (le_max_left M 0) (by linarith)) (Real.le_sqrt_of_sq_le hquad)

/-- Derivative of `charCurve b c` at `x < maxAbscissa b c` under `c > 0` and `c * exp b > 1`. -/
theorem hasDerivAt_charCurve {b c x : ℝ} (hc : 0 < c) (hB : 1 < c * Real.exp b)
    (hx : x < maxAbscissa b c) :
    HasDerivAt (charCurve b c)
      (-(c ^ 2 * Real.exp (-2 * x) + (x + b)) / charCurve b c x) x := by
  have hsq_pos := charCurveSq_pos_of_lt hc (lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) hB) hx
  have hsq_deriv : HasDerivAt (charCurveSq b c)
      (-2 * (c ^ 2 * Real.exp (-2 * x) + (x + b))) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ c ^ 2 * Real.exp (-2 * y))
        (c ^ 2 * (Real.exp (-2 * x) * (-2))) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2)).exp.const_mul (c ^ 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ (y + b) ^ 2) (2 * (x + b) ^ 1 * 1) x :=
      ((hasDerivAt_id x).add_const b).pow 2
    refine (h1.sub h2).congr_deriv ?_; ring
  refine (hsq_deriv.sqrt hsq_pos.ne').congr_deriv ?_; rw [← charCurve_apply]; ring

/-- Strict negativity of `deriv (charCurve b c) x` for `x < maxAbscissa b c` when `c > 0` and
`c * exp b > 1`. -/
theorem deriv_charCurve_neg {b c x : ℝ} (hc : 0 < c) (hB : 1 < c * Real.exp b)
    (hx : x < maxAbscissa b c) :
    deriv (charCurve b c) x < 0 := by
  have hk_pos := charCurve_pos hc (lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) hB) hx
  rw [(hasDerivAt_charCurve hc hB hx).deriv]
  have hnum : 0 < c ^ 2 * Real.exp (-2 * x) + (x + b) := by
    have hshift : c ^ 2 * Real.exp (-2 * x) + (x + b) =
        (c * Real.exp b) ^ 2 * Real.exp (-2 * (x + b)) + (x + b) := by
      have hexp : Real.exp (-2 * x) = Real.exp b * Real.exp b * Real.exp (-2 * (x + b)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [hexp]; ring
    rw [hshift]
    rcases le_or_gt 0 (x + b) with hge | hlt
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (by linarith)) (Real.exp_pos _)) hge
    · set u := -(x + b)
      have hu_pos : 0 < u := neg_pos.mpr hlt
      have hexp : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
      have hB2 : 1 < (c * Real.exp b) ^ 2 := by nlinarith
      have hmul := mul_lt_mul hB2 hexp (by positivity : 0 < 1 + 2 * u) (by positivity)
      rw [show -2 * (x + b) = 2 * u by dsimp only [u]; ring]; linarith
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hk_pos

/-- Strict antitonicity of `charCurve b c` on `(-∞, maxAbscissa b c]` when `c > 0` and
`c * exp b > 1`. -/
theorem strictAntiOn_charCurve {b c : ℝ} (hc : 0 < c) (hB : 1 < c * Real.exp b) :
    StrictAntiOn (charCurve b c) (Set.Iic (maxAbscissa b c)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) ?_ ?_
  · simp only [charCurve_def, charCurveSq_def]; fun_prop
  · intro x hx; rw [interior_Iic] at hx; exact deriv_charCurve_neg hc hB hx

private lemma maxAbscissa_sub_iff {b c : ℝ} (hc : 0 < c) :
    (0 < maxAbscissa b c ↔ b < c) ∧ (maxAbscissa b c ≤ 0 ↔ c ≤ b) := by
  have hB : 0 < c * Real.exp b := mul_pos hc (Real.exp_pos b)
  set B := c * Real.exp b
  set uM := maxShiftParam B
  have hzero : B * Real.exp (-uM) - uM = 0 := sub_eq_zero.mpr (maxShiftParam_eq hB)
  have hb_eq : B * Real.exp (-b) - b = c - b := by
    dsimp only [B]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [maxAbscissa_apply, sub_pos, sub_nonpos]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · linarith [strictAnti_mul_exp_neg_sub hB h]
  · by_contra! hub; linarith [(strictAnti_mul_exp_neg_sub hB).antitone hub]
  · linarith [(strictAnti_mul_exp_neg_sub hB).antitone h]
  · by_contra! hbu; linarith [strictAnti_mul_exp_neg_sub hB hbu]

/-- Positivity of `maxAbscissa b c` holds if and only if `b < c` (for `b > 0`, `c > 0`). -/
theorem maxAbscissa_pos_iff {b c : ℝ} (_hb : 0 < b) (hc : 0 < c) :
    0 < maxAbscissa b c ↔ b < c := (maxAbscissa_sub_iff hc).1

/-- Positivity of `maxAbscissa` in terms of the original epidemic rates `β`, `γ`, and `βtilde`:
`0 < maxAbscissa (βtilde * starBeta β γ) (βtilde * starGamma β γ) ↔ β < γ`. -/
theorem maxAbscissa_pos_iff_lt {β γ βtilde : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hβtilde : 0 < βtilde) :
    0 < maxAbscissa (βtilde * starBeta β γ) (βtilde * starGamma β γ) ↔ β < γ := by
  have hb : 0 < βtilde * starBeta β γ := mul_pos hβtilde (starBeta_pos hβ hγ)
  have hc : 0 < βtilde * starGamma β γ := mul_pos hβtilde (starGamma_pos hβ hγ)
  rw [maxAbscissa_pos_iff hb hc, mul_lt_mul_iff_right₀ hβtilde,
    starBeta_apply, starGamma_apply, div_lt_div_iff_of_pos_right (add_pos hβ hγ)]

/-- Every zero `s` of `charQuasiPoly b c` satisfies `s.re ≤ maxAbscissa b c` when `c > 0`. -/
theorem charQuasiPoly_root_re_le_maxAbscissa {b c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : charQuasiPoly b c s = 0) :
    s.re ≤ maxAbscissa b c := by
  by_contra! hgt
  have hneg := charCurveSq_neg_of_gt hc hgt
  have hsq : s.im ^ 2 = charCurveSq b c s.re := by
    rw [charCurveSq_apply]
    exact charQuasiPoly_curve_sq b c s.re s.im (by simpa [Complex.re_add_im s] using hs)
  linarith [sq_nonneg s.im]

/-- Every zero `s` of `charQuasiPoly b c` satisfies `s.re < c * exp b` when `b > 0`, `c > 0`,
and `c * exp b > 1`. -/
theorem charQuasiPoly_root_re_lt_charGain {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (_hB : 1 < c * Real.exp b) {s : ℂ} (hs : charQuasiPoly b c s = 0) :
    s.re < c * Real.exp b :=
  lt_of_le_of_lt (charQuasiPoly_root_re_le_maxAbscissa hc hs) (maxAbscissa_lt_charGain hb hc)

/-! ### Critical Delay Threshold (`\eqref{at_zero}`–`\eqref{crit-tau}`) -/

/-- Branch function `r(x; b, ρ) = (x + b) * exp(x + b) + (ρ * b * exp b) * cos(k(x; b, ρ))`
whose zeros in `(-b, maxAbscissa b (ρ * b))` yield characteristic roots on the upper branch. -/
@[expose] def critBranchFn (b ρ x : ℝ) : ℝ :=
  (x + b) * Real.exp (x + b) + (ρ * b * Real.exp b) * Real.cos (charCurve b (ρ * b) x)

/-- Definitional unfolding of `critBranchFn`. -/
theorem critBranchFn_def (b ρ : ℝ) :
    critBranchFn b ρ = fun x ↦
      (x + b) * Real.exp (x + b) + (ρ * b * Real.exp b) * Real.cos (charCurve b (ρ * b) x) := rfl

/-- Pointwise evaluation of `critBranchFn`. -/
@[simp, grind =] theorem critBranchFn_apply (b ρ x : ℝ) :
    critBranchFn b ρ x =
      (x + b) * Real.exp (x + b) + (ρ * b * Real.exp b) * Real.cos (charCurve b (ρ * b) x) := rfl

/-- Critical dimensionless parameter `b_0(ρ) = (ρ^2 - 1)^(-1/2) * arccos(-ρ⁻¹)` for `ρ > 1`. -/
@[expose] def critB (ρ : ℝ) : ℝ := (ρ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) * Real.arccos (-ρ⁻¹)

/-- Definitional unfolding of `critB`. -/
theorem critB_def :
    critB = fun ρ ↦ (ρ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) * Real.arccos (-ρ⁻¹) := rfl

/-- Pointwise evaluation of `critB`. -/
@[simp, grind =] theorem critB_apply (ρ : ℝ) :
    critB ρ = (ρ ^ 2 - 1) ^ (-(1 / 2 : ℝ)) * Real.arccos (-ρ⁻¹) := rfl

/-- Critical delay threshold `τ_0(β, ρ) = (1 + ρ) * b_0(ρ) / β` for `ρ > 1` and `β > 0`. -/
@[expose] def critTau (β ρ : ℝ) : ℝ := (1 + ρ) * critB ρ / β

/-- Definitional unfolding of `critTau`. -/
theorem critTau_def : critTau = fun β ρ ↦ (1 + ρ) * critB ρ / β := rfl

/-- Pointwise evaluation of `critTau`. -/
@[simp, grind =] theorem critTau_apply (β ρ : ℝ) : critTau β ρ = (1 + ρ) * critB ρ / β := rfl

private lemma critB_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < critB ρ := by
  have h1 : 0 < ρ ^ 2 - 1 := by nlinarith
  have h2 : -ρ⁻¹ < 1 := by linarith [inv_pos.mpr (by linarith : 0 < ρ)]
  rw [critB_apply]; exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.arccos_pos.mpr h2)

private lemma charCurve_zero_eq_rpow {b ρ : ℝ} (hb : 0 < b) (hρ : 1 < ρ) :
    charCurve b (ρ * b) 0 = (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * b := by
  have hsq : charCurveSq b (ρ * b) 0 = (ρ ^ 2 - 1) * b ^ 2 := by
    rw [charCurveSq_apply]; ring_nf; simp
  rw [charCurve_apply, hsq, Real.sqrt_mul (by nlinarith), Real.sqrt_sq hb.le, Real.sqrt_eq_rpow]

private lemma rpow_half_mul_critB {ρ : ℝ} (hρ : 1 < ρ) :
    (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ = Real.arccos (-ρ⁻¹) := by
  rw [critB_apply, ← mul_assoc, ← Real.rpow_add (by nlinarith : 0 < ρ ^ 2 - 1)]; norm_num

/-- At `b = critB ρ` (with `ρ > 1`), the branch function vanishes at `x = 0`, placing a
conjugate pair of characteristic roots on the imaginary axis. -/
theorem critBranchFn_zero_critB {ρ : ℝ} (hρ : 1 < ρ) :
    critBranchFn (critB ρ) ρ 0 = 0 := by
  have hb : 0 < critB ρ := critB_pos hρ
  have hk : charCurve (critB ρ) (ρ * critB ρ) 0 = Real.arccos (-ρ⁻¹) := by
    rw [charCurve_zero_eq_rpow hb hρ, rpow_half_mul_critB hρ]
  have hinv1 : -1 ≤ -ρ⁻¹ := by linarith [inv_le_one_of_one_le₀ hρ.le]
  have hinv2 : -ρ⁻¹ ≤ 1 := by linarith [inv_pos.mpr (by linarith : 0 < ρ)]
  have hρne : ρ ≠ 0 := by linarith
  rw [critBranchFn_apply, zero_add, hk, Real.cos_arccos hinv1 hinv2]
  field_simp [hρne]; ring

/-- At the critical parameter `b = critB ρ` (`ρ > 1`), the characteristic gain exceeds `π / 2`. -/
theorem pi_div_two_lt_charGain_critB {ρ : ℝ} (hρ : 1 < ρ) :
    Real.pi / 2 < (ρ * critB ρ) * Real.exp (critB ρ) := by
  have hb : 0 < critB ρ := critB_pos hρ
  have harc_gt : Real.pi / 2 < Real.arccos (-ρ⁻¹) := by
    rw [Real.arccos_neg]
    linarith [Real.arccos_lt_pi_div_two.mpr (inv_pos.mpr (by linarith : 0 < ρ))]
  have hrpow_lt : (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) < ρ := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (ρ ^ 2 - 1) < Real.sqrt (ρ ^ 2) := Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
      _ = ρ := Real.sqrt_sq (by linarith)
  have hmul_lt : Real.pi / 2 < ρ * critB ρ := by
    calc Real.pi / 2 < Real.arccos (-ρ⁻¹) := harc_gt
      _ = (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ := (rpow_half_mul_critB hρ).symm
      _ < ρ * critB ρ := mul_lt_mul_of_pos_right hrpow_lt hb
  have hexp_gt : 1 < Real.exp (critB ρ) := Real.one_lt_exp_iff.mpr hb
  calc Real.pi / 2 < ρ * critB ρ := hmul_lt
    _ = (ρ * critB ρ) * 1 := (mul_one _).symm
    _ < (ρ * critB ρ) * Real.exp (critB ρ) :=
        mul_lt_mul_of_pos_left hexp_gt (by linarith [Real.pi_pos])

private lemma exists_pos_root_of_critBranchFn_neg {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hbc : b < c)
    (hk0 : charCurve b c 0 ≤ Real.pi)
    (hr0 : critBranchFn b (c / b) 0 < 0) :
    ∃ s : ℂ, 0 < s.re ∧ charQuasiPoly b c s = 0 := by
  set ρ := c / b
  have hρb : ρ * b = c := div_mul_cancel₀ c hb.ne'
  have hB_gt1 : 1 < c * Real.exp b := by
    have hk0_nn : 0 ≤ charCurve b c 0 := Real.sqrt_nonneg _
    have hcos_neg : Real.cos (charCurve b c 0) < 0 := by
      rw [critBranchFn_apply, hρb] at hr0
      have hbexp : 0 < (0 + b) * Real.exp (0 + b) := mul_pos (by linarith) (Real.exp_pos _)
      nlinarith [mul_pos hc (Real.exp_pos b)]
    have hk0_gt : Real.pi / 2 < charCurve b c 0 := by
      by_contra! hle
      linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩]
    have hcsq_pos : 0 < charCurveSq b c 0 :=
      Real.sqrt_pos.mp (by rw [← charCurve_apply]; linarith [Real.pi_pos])
    have hcsq0 : charCurveSq b c 0 < c ^ 2 := by
      rw [charCurveSq_apply]; simp only [mul_zero, Real.exp_zero, mul_one, zero_add]
      linarith [sq_pos_of_pos hb]
    have hc_gt : Real.pi / 2 < c := by
      have hlt : charCurve b c 0 < c := by
        rw [charCurve_apply]
        calc Real.sqrt (charCurveSq b c 0) < Real.sqrt (c ^ 2) :=
              Real.sqrt_lt_sqrt hcsq_pos.le hcsq0
          _ = c := Real.sqrt_sq hc.le
      linarith
    have hexp_gt : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
    have hpi_gt : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    nlinarith
  set xM := maxAbscissa b c
  have hxM_pos : 0 < xM := (maxAbscissa_pos_iff hb hc).mpr hbc
  have hr_cont : Continuous (critBranchFn b ρ) := by
    simp only [critBranchFn_def, charCurve_def, charCurveSq_def]; fun_prop
  have hrM_pos : 0 < critBranchFn b ρ xM := by
    rw [critBranchFn_apply, hρb, charCurve_maxAbscissa hc, Real.cos_zero, mul_one]
    have h1 : 0 < xM + b := by
      dsimp only [xM]; rw [maxAbscissa_apply]
      linarith [maxShiftParam_pos (mul_pos hc (Real.exp_pos b))]
    exact add_pos (mul_pos h1 (Real.exp_pos _)) (mul_pos hc (Real.exp_pos b))
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc hxM_pos.le hr_cont.continuousOn ⟨hr0.le, hrM_pos.le⟩
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx_mem.1 with rfl | hpos
    · exact False.elim (hr0.ne hx_eq)
    · exact hpos
  have hx_lt : x < xM := by
    rcases eq_or_lt_of_le hx_mem.2 with rfl | hlt
    · exact False.elim (hrM_pos.ne' hx_eq)
    · exact hlt
  set y := charCurve b c x
  have hB_exp := lt_trans (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)) hB_gt1
  have hy_pos : 0 < y := charCurve_pos hc hB_exp hx_lt
  have hy_lt_pi : y < Real.pi := by
    linarith [(strictAntiOn_charCurve hc hB_gt1) hxM_pos.le hx_lt.le hx_pos]
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt_pi
  have hre_eq : (x + b) + c * Real.exp (-x) * Real.cos y = 0 := by
    rw [critBranchFn_apply, hρb] at hx_eq
    have hmul : Real.exp (x + b) * ((x + b) + c * Real.exp (-x) * Real.cos y) = 0 := by
      calc Real.exp (x + b) * ((x + b) + c * Real.exp (-x) * Real.cos y)
          = (x + b) * Real.exp (x + b) +
              c * (Real.exp (x + b) * Real.exp (-x)) * Real.cos y := by ring
        _ = (x + b) * Real.exp (x + b) + c * Real.exp b * Real.cos y := by
            rw [← Real.exp_add, show x + b + -x = b by ring]
        _ = 0 := hx_eq
    exact (mul_eq_zero.mp hmul).resolve_left (Real.exp_pos _).ne'
  have hsq_eq : y ^ 2 = (c * Real.exp (-x) * Real.sin y) ^ 2 := by
    have hy2 : y ^ 2 = c ^ 2 * Real.exp (-2 * x) - (x + b) ^ 2 := by
      rw [← charCurveSq_apply]; exact charCurve_sq (charCurveSq_pos_of_lt hc hB_exp hx_lt).le
    have hcos : x + b = -(c * Real.exp (-x) * Real.cos y) := by linarith
    have hexp2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    rw [hy2, hcos, hexp2]
    calc c ^ 2 * (Real.exp (-x) * Real.exp (-x)) - (-(c * Real.exp (-x) * Real.cos y)) ^ 2
        = (c * Real.exp (-x)) ^ 2 * (1 - Real.cos y ^ 2) := by ring
      _ = (c * Real.exp (-x)) ^ 2 * Real.sin y ^ 2 := by rw [← Real.sin_sq_add_cos_sq y]; ring
      _ = (c * Real.exp (-x) * Real.sin y) ^ 2 := by ring
  have him_eq : y - c * Real.exp (-x) * Real.sin y = 0 := by
    have hrhs_pos := mul_pos (mul_pos hc (Real.exp_pos (-x))) hsin_pos
    have heq : y = c * Real.exp (-x) * Real.sin y := by nlinarith
    linarith
  exact ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hx_pos,
    (charQuasiPoly_eq_zero_iff b c x y).mpr ⟨hre_eq, him_eq⟩⟩

/-- When `β < γ` (`ρ = γ / β > 1`) and `τ = critTau β ρ + σ` with `σ > 0` satisfying the
upper threshold bound, `charQuasiPoly` admits a characteristic root with strictly positive real
part. -/
theorem exists_pos_root_of_tau_add {β γ σ : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hσ0 : 0 < σ)
    (hσ1 : β * σ ≤ ((γ / β + 1) / (γ / β - 1)) ^ (1 / 2 : ℝ) *
      (Real.pi - ((γ / β) ^ 2 - 1) ^ (1 / 2 : ℝ) * critB (γ / β))) :
    ∃ s : ℂ, 0 < s.re ∧
      charQuasiPoly
        (scaledBeta β (critTau β (γ / β) + σ) * starBeta β γ)
        (scaledBeta β (critTau β (γ / β) + σ) * starGamma β γ) s = 0 := by
  set ρ := γ / β
  have hγ : 0 < γ := lt_trans hβ hβγ
  have hρ : 1 < ρ := (one_lt_div hβ).mpr hβγ
  have hρne : ρ ≠ 0 := by linarith
  have hρ1_sub : 0 < ρ - 1 := sub_pos.mpr hρ
  have hρ1_add : 0 < ρ + 1 := by linarith
  have hρ2_sub : 0 < ρ ^ 2 - 1 := by nlinarith
  set b := scaledBeta β (critTau β ρ + σ) * starBeta β γ
  set c := scaledBeta β (critTau β ρ + σ) * starGamma β γ
  have hcb : c = ρ * b := by
    dsimp only [b, c, ρ]; simp only [scaledBeta_apply, starBeta_apply, starGamma_apply]
    field_simp [hβ.ne', (add_pos hβ hγ).ne']
  have hb_eq : b = critB ρ + β * σ / (1 + ρ) := by
    dsimp only [b, ρ]; simp only [scaledBeta_apply, critTau_apply, starBeta_apply]
    field_simp [hβ.ne', hρ1_add.ne', (add_pos hβ hγ).ne']
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact add_pos (critB_pos hρ) (div_pos (mul_pos hβ hσ0) (by linarith))
  have hc_pos : 0 < c := by rw [hcb]; exact mul_pos (by linarith) hb_pos
  have hbc : b < c := by rw [hcb]; exact lt_mul_of_one_lt_left hb_pos hρ
  have hk0_eq : charCurve b c 0 =
      (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ +
        ((ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ)) * (β * σ) := by
    rw [hcb, charCurve_zero_eq_rpow hb_pos hρ, hb_eq]; ring
  have hfac_inv :
      ((ρ + 1) / (ρ - 1)) ^ (1 / 2 : ℝ) * ((ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ)) = 1 := by
    rw [Real.div_rpow hρ1_add.le hρ1_sub.le,
      show ρ ^ 2 - 1 = (ρ - 1) * (ρ + 1) by ring, Real.mul_rpow hρ1_sub.le hρ1_add.le]
    have hadd : (ρ + 1) ^ (1 / 2 : ℝ) * (ρ + 1) ^ (1 / 2 : ℝ) = 1 + ρ := by
      rw [← Real.rpow_add hρ1_add]; norm_num; ring
    have hp1 := (Real.rpow_pos_of_pos hρ1_add (1 / 2 : ℝ)).ne'
    have hm1 := (Real.rpow_pos_of_pos hρ1_sub (1 / 2 : ℝ)).ne'
    rw [← hadd]; field_simp [hp1, hm1]
  have hk0_le_pi : charCurve b c 0 ≤ Real.pi := by
    have hcoeff_pos : 0 < (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ) :=
      div_pos (Real.rpow_pos_of_pos hρ2_sub _) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hσ1 hcoeff_pos.le
    have hassoc : ((ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ)) *
        (((ρ + 1) / (ρ - 1)) ^ (1 / 2 : ℝ) *
          (Real.pi - (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ)) =
        Real.pi - (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ := by
      calc ((ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ)) *
            (((ρ + 1) / (ρ - 1)) ^ (1 / 2 : ℝ) *
              (Real.pi - (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ))
          = (((ρ + 1) / (ρ - 1)) ^ (1 / 2 : ℝ) * ((ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ))) *
              (Real.pi - (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ) := by ring
        _ = Real.pi - (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ := by rw [hfac_inv, one_mul]
    rw [hk0_eq]; linarith
  have hr0_neg : critBranchFn b (c / b) 0 < 0 := by
    have hcb' : c / b = ρ := by rw [hcb, mul_div_cancel_right₀ _ hb_pos.ne']
    rw [hcb', critBranchFn_apply, zero_add]
    have hinc_pos : 0 < ((ρ ^ 2 - 1) ^ (1 / 2 : ℝ) / (1 + ρ)) * (β * σ) :=
      mul_pos (div_pos (Real.rpow_pos_of_pos hρ2_sub _) (by linarith)) (mul_pos hβ hσ0)
    have harc_lt_k0 : Real.arccos (-ρ⁻¹) < charCurve b c 0 := by
      rw [hk0_eq, rpow_half_mul_critB hρ]; linarith
    have hk0_le_pi' : charCurve b (ρ * b) 0 ≤ Real.pi := by rwa [← hcb]
    have hcos_lt : Real.cos (charCurve b (ρ * b) 0) < Real.cos (Real.arccos (-ρ⁻¹)) :=
      Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
        ⟨Real.sqrt_nonneg _, hk0_le_pi'⟩ (by rwa [← hcb])
    rw [Real.cos_arccos (by linarith [inv_le_one_of_one_le₀ hρ.le])
      (by linarith [inv_pos.mpr (by linarith : 0 < ρ)])] at hcos_lt
    have hfac : b * Real.exp b + (ρ * b * Real.exp b) * Real.cos (charCurve b (ρ * b) 0) =
        b * Real.exp b * (1 + ρ * Real.cos (charCurve b (ρ * b) 0)) := by ring
    rw [hfac]
    have hmul : ρ * Real.cos (charCurve b (ρ * b) 0) < ρ * (-ρ⁻¹) :=
      mul_lt_mul_of_pos_left hcos_lt (by linarith)
    have hinv : ρ * (-ρ⁻¹) = -1 := by field_simp [hρne]
    have hbr_neg : 1 + ρ * Real.cos (charCurve b (ρ * b) 0) < 0 := by linarith [hmul, hinv]
    exact mul_neg_of_pos_of_neg (mul_pos hb_pos (Real.exp_pos _)) hbr_neg
  exact exists_pos_root_of_critBranchFn_neg hb_pos hc_pos hbc hk0_le_pi hr0_neg

/-! ### Root Structure Theorem -/

/-- At any zero `s` of `charQuasiPoly b c`, `deriv (charQuasiPoly b c) s = 1 + b + s`. -/
theorem deriv_charQuasiPoly_eq_of_eq_zero {b c : ℝ} {s : ℂ}
    (hs : charQuasiPoly b c s = 0) :
    deriv (charQuasiPoly b c) s = 1 + (b : ℂ) + s :=
  (hasDerivAt_charQuasiPoly_of_eq_zero hs).deriv

/-- Every zero of `charQuasiPoly b c` is simple whenever `c * exp b > 1`. -/
theorem charQuasiPoly_simple_roots {b c : ℝ} (hB : 1 < c * Real.exp b) {s : ℂ}
    (hs : charQuasiPoly b c s = 0) :
    deriv (charQuasiPoly b c) s ≠ 0 := by
  rw [deriv_charQuasiPoly_eq_of_eq_zero hs]
  intro hderiv
  have hs_eq : s = (-(1 + b) : ℝ) := by push_cast; linear_combination hderiv
  rw [hs_eq, charQuasiPoly_apply] at hs
  have hexp_re : (Complex.exp (-((-(1 + b) : ℝ) : ℂ))).re = Real.exp (1 + b) := by
    have h1 : (-((-(1 + b) : ℝ) : ℂ)) = ((1 + b : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre : (((-(1 + b) : ℝ) : ℂ) + (b : ℂ) +
      (c : ℂ) * Complex.exp (-((-(1 + b) : ℝ) : ℂ))).re = 0 := by rw [hs, Complex.zero_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hexp_re] at hre
  rw [Real.exp_add 1 b] at hre
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  nlinarith

/-- For `b > 0` and `c > 0`, there exists `p > 0` such that all zeros of `charQuasiPoly b c`
satisfy `s.re < p`. -/
theorem charQuasiPoly_roots_re_lt {b c : ℝ} (_hb : 0 < b) (hc : 0 < c) :
    ∃ p : ℝ, 0 < p ∧ ∀ s : ℂ, charQuasiPoly b c s = 0 → s.re < p := by
  refine ⟨max (maxAbscissa b c) 0 + 1, by positivity, fun s hs ↦ ?_⟩
  linarith [charQuasiPoly_root_re_le_maxAbscissa hc hs, le_max_left (maxAbscissa b c) 0]

private def branchEq (B y : ℝ) : ℝ :=
  Real.log (B * Real.sin y / y) + y * Real.cos y / Real.sin y

private lemma sin_sub_two_pi_mul_nat (y : ℝ) (n : ℕ) :
    Real.sin (y - 2 * n * Real.pi) = Real.sin y := by
  have h : y = (y - 2 * n * Real.pi) + n * (2 * Real.pi) := by ring
  conv_rhs => rw [h, Real.sin_add_nat_mul_two_pi]

private lemma sin_pos_of_mem_Ioo_nat {y : ℝ} {n : ℕ}
    (hy : y ∈ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi)) :
    0 < Real.sin y := by
  rw [← sin_sub_two_pi_mul_nat y n]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])

private lemma hasDerivAt_branchEq {B y : ℝ} (hB : 0 < B) {n : ℕ}
    (hy : y ∈ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi)) :
    HasDerivAt (branchEq B)
      (-((y - Real.sin y * Real.cos y) ^ 2 + Real.sin y ^ 4) / (y * Real.sin y ^ 2)) y := by
  have hy_pos : 0 < y := by nlinarith [Real.pi_pos, hy.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsin_pos : 0 < Real.sin y := sin_pos_of_mem_Ioo_nat hy
  have harg_ne : B * Real.sin y / y ≠ 0 := (div_pos (mul_pos hB hsin_pos) hy_pos).ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (B * Real.sin t / t))
      (((B * Real.cos y * y - B * Real.sin y * 1) / y ^ 2) / (B * Real.sin y / y)) y :=
    (((Real.hasDerivAt_sin y).const_mul B).div (hasDerivAt_id y) hy_pos.ne').log harg_ne
  have hcot : HasDerivAt (fun t : ℝ ↦ t * Real.cos t / Real.sin t)
      (((1 * Real.cos y + y * (-Real.sin y)) * Real.sin y -
        (y * Real.cos y) * Real.cos y) / Real.sin y ^ 2) y :=
    ((hasDerivAt_id y).mul (Real.hasDerivAt_cos y)).div (Real.hasDerivAt_sin y) hsin_pos.ne'
  refine (hlog.add hcot).congr_deriv ?_
  have hpyth := Real.sin_sq_add_cos_sq y
  have h1 : ((B * Real.cos y * y - B * Real.sin y * 1) / y ^ 2) / (B * Real.sin y / y) =
      (y * Real.cos y - Real.sin y) / (y * Real.sin y) := by
    field_simp [hB.ne', hy_pos.ne', hsin_pos.ne']
  have h2 : (((1 * Real.cos y + y * (-Real.sin y)) * Real.sin y -
      (y * Real.cos y) * Real.cos y) / Real.sin y ^ 2) =
      (Real.cos y * Real.sin y - y) / Real.sin y ^ 2 := by
    calc (((1 * Real.cos y + y * (-Real.sin y)) * Real.sin y -
          (y * Real.cos y) * Real.cos y) / Real.sin y ^ 2)
        = (Real.cos y * Real.sin y - y * (Real.sin y ^ 2 + Real.cos y ^ 2)) / Real.sin y ^ 2 := by
          ring
      _ = (Real.cos y * Real.sin y - y) / Real.sin y ^ 2 := by rw [hpyth, mul_one]
  rw [h1, h2]
  have h3 : (y * Real.cos y - Real.sin y) / (y * Real.sin y) +
      (Real.cos y * Real.sin y - y) / Real.sin y ^ 2 =
      (2 * y * Real.sin y * Real.cos y - Real.sin y ^ 2 - y ^ 2) / (y * Real.sin y ^ 2) := by
    field_simp [hy_pos.ne', hsin_pos.ne']; ring
  rw [h3]; congr 1
  calc 2 * y * Real.sin y * Real.cos y - Real.sin y ^ 2 - y ^ 2
      = 2 * y * Real.sin y * Real.cos y -
          Real.sin y ^ 2 * (Real.sin y ^ 2 + Real.cos y ^ 2) - y ^ 2 := by rw [hpyth, mul_one]
    _ = -((y - Real.sin y * Real.cos y) ^ 2 + Real.sin y ^ 4) := by ring

private lemma strictAntiOn_branchEq {B : ℝ} (hB : 0 < B) (n : ℕ) :
    StrictAntiOn (branchEq B)
      (Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun y hy ↦ (hasDerivAt_branchEq hB hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioo] at hy
  have hy_pos : 0 < y := by nlinarith [Real.pi_pos, hy.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsin_pos : 0 < Real.sin y := sin_pos_of_mem_Ioo_nat hy
  rw [(hasDerivAt_branchEq hB hy).deriv]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hsin_pos 4)))
    (mul_pos hy_pos (sq_pos_of_pos hsin_pos))

private lemma branchEq_right_neg {B : ℝ} (hB : 1 < B) (n : ℕ) :
    let δ₂ := min (Real.pi / 4) (Real.pi / (2 * B))
    let y₂ := (2 * (n : ℝ) + 1) * Real.pi - δ₂
    y₂ ∈ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi) ∧
      branchEq B y₂ < 0 := by
  intro δ₂ y₂
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  have hδ₂_le1 : δ₂ ≤ Real.pi / 4 := min_le_left _ _
  have hδ₂_le2 : δ₂ ≤ Real.pi / (2 * B) := min_le_right _ _
  refine ⟨⟨by dsimp only [y₂]; linarith [Real.pi_pos], by linarith⟩, ?_⟩
  have hshift : y₂ = (Real.pi - δ₂) + n * (2 * Real.pi) := by dsimp only [y₂]; ring
  have hsin_eq : Real.sin y₂ = Real.sin δ₂ := by
    rw [hshift, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hcos_eq : Real.cos y₂ = -Real.cos δ₂ := by
    rw [hshift, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  have hsin_pos : 0 < Real.sin δ₂ :=
    Real.sin_pos_of_pos_of_lt_pi hδ₂_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos δ₂ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy₂_ge : Real.pi / 2 ≤ y₂ := by
    have : 0 ≤ 2 * (n : ℝ) * Real.pi := by positivity
    dsimp only [y₂]; linarith
  have hy₂_pos : 0 < y₂ := by linarith [Real.pi_pos]
  have harg_pos : 0 < B * Real.sin y₂ / y₂ := by rw [hsin_eq]; positivity
  have harg_le : B * Real.sin y₂ / y₂ ≤ 1 := by
    rw [hsin_eq]
    have hsin_le : Real.sin δ₂ ≤ δ₂ := Real.sin_le hδ₂_pos.le
    calc B * Real.sin δ₂ / y₂ ≤ B * δ₂ / (Real.pi / 2) := by gcongr
      _ ≤ B * (Real.pi / (2 * B)) / (Real.pi / 2) := by gcongr
      _ = 1 := by field_simp [hB_pos.ne', Real.pi_ne_zero]
  have hlog_le : Real.log (B * Real.sin y₂ / y₂) ≤ 0 := Real.log_nonpos harg_pos.le harg_le
  have hcot_neg : y₂ * Real.cos y₂ / Real.sin y₂ < 0 := by
    rw [hsin_eq, hcos_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hsin_pos
  rw [branchEq]; linarith

private lemma branchEq_left_pos {B : ℝ} (hB : 1 < B) (n : ℕ) :
    ∃ y₁ ∈ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi),
      y₁ ≤ 2 * (n : ℝ) * Real.pi + Real.pi / 4 ∧ 0 < branchEq B y₁ := by
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  rcases eq_or_ne n 0 with rfl | hn0
  · set δ₁ := min (Real.pi / 4) (Real.sqrt (6 * (1 - 1 / B)) / 2)
    have h1B : 0 < 1 - 1 / B := sub_pos.mpr ((div_lt_one hB_pos).mpr hB)
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    have hδ₁_le1 : δ₁ ≤ Real.pi / 4 := min_le_left _ _
    have hδ₁_le2 : δ₁ ≤ Real.sqrt (6 * (1 - 1 / B)) / 2 := min_le_right _ _
    refine ⟨δ₁, ⟨by simpa using hδ₁_pos, by simpa using (by linarith [Real.pi_pos] : δ₁ < Real.pi)⟩,
      by simpa using hδ₁_le1, ?_⟩
    have hsin_gt : δ₁ - δ₁ ^ 3 / 6 < Real.sin δ₁ := Real.sin_gt_sub_cube hδ₁_pos
    have hsin_div : 1 - δ₁ ^ 2 / 6 < Real.sin δ₁ / δ₁ := by rw [lt_div_iff₀ hδ₁_pos]; nlinarith
    have hsq_le : δ₁ ^ 2 ≤ 3 / 2 * (1 - 1 / B) := by
      have h2 : δ₁ ^ 2 ≤ (Real.sqrt (6 * (1 - 1 / B)) / 2) ^ 2 :=
        sq_le_sq' (by linarith) hδ₁_le2
      rw [div_pow, Real.sq_sqrt (by linarith)] at h2; linarith
    have harg_gt : 1 < B * Real.sin δ₁ / δ₁ := by
      have hmul : B * (1 / B) < B * (Real.sin δ₁ / δ₁) :=
        mul_lt_mul_of_pos_left (by linarith) hB_pos
      rw [mul_one_div_cancel hB_pos.ne', ← mul_div_assoc] at hmul; exact hmul
    have hlog_pos : 0 < Real.log (B * Real.sin δ₁ / δ₁) := Real.log_pos harg_gt
    have hsin_pos : 0 < Real.sin δ₁ :=
      Real.sin_pos_of_pos_of_lt_pi hδ₁_pos (by linarith [Real.pi_pos])
    have hcos_pos : 0 < Real.cos δ₁ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcot_pos : 0 < δ₁ * Real.cos δ₁ / Real.sin δ₁ := by positivity
    rw [branchEq]; linarith
  · have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
    set C := 2 * B / ((2 * (n : ℝ) + 1) * Real.pi ^ 2)
    have hC_pos : 0 < C := by positivity
    set δ₁ := min (Real.pi / 4) (C * Real.pi ^ 2 / 8)
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    have hδ₁_le1 : δ₁ ≤ Real.pi / 4 := min_le_left _ _
    have hδ₁_le2 : δ₁ ≤ C * Real.pi ^ 2 / 8 := min_le_right _ _
    set y₁ := 2 * (n : ℝ) * Real.pi + δ₁
    refine ⟨y₁, ⟨by linarith, by dsimp only [y₁]; linarith [Real.pi_pos]⟩, by linarith, ?_⟩
    have hshift : y₁ = δ₁ + n * (2 * Real.pi) := by dsimp only [y₁]; ring
    have hsin_eq : Real.sin y₁ = Real.sin δ₁ := by rw [hshift, Real.sin_add_nat_mul_two_pi]
    have hcos_eq : Real.cos y₁ = Real.cos δ₁ := by rw [hshift, Real.cos_add_nat_mul_two_pi]
    have hsin_le : Real.sin δ₁ ≤ δ₁ := Real.sin_le hδ₁_pos.le
    have hsin_ge : (2 / Real.pi) * δ₁ ≤ Real.sin δ₁ :=
      Real.mul_le_sin hδ₁_pos.le (by linarith [Real.pi_pos])
    have hsin_pos : 0 < Real.sin δ₁ :=
      Real.sin_pos_of_pos_of_lt_pi hδ₁_pos (by linarith [Real.pi_pos])
    have hcos_ge : 1 / 2 ≤ Real.cos δ₁ := by
      have hlt : Real.cos (Real.pi / 3) < Real.cos δ₁ :=
        Real.strictAntiOn_cos ⟨hδ₁_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      rw [Real.cos_pi_div_three] at hlt; exact hlt.le
    have hy₁_ge : 2 * Real.pi ≤ y₁ := by dsimp only [y₁]; nlinarith [Real.pi_pos]
    have hy₁_le : y₁ ≤ (2 * (n : ℝ) + 1) * Real.pi := by dsimp only [y₁]; linarith [Real.pi_pos]
    have hcot_ge : Real.pi / δ₁ ≤ y₁ * Real.cos δ₁ / Real.sin δ₁ := by
      calc Real.pi / δ₁ ≤ (y₁ * Real.cos δ₁) / δ₁ :=
            div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hδ₁_pos.le
        _ ≤ (y₁ * Real.cos δ₁) / Real.sin δ₁ :=
            div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_le
    set z := B * Real.sin δ₁ / y₁
    have hz_pos : 0 < z := by positivity
    have hz_ge : C * δ₁ ≤ z := by
      dsimp only [z, C]
      calc 2 * B / ((2 * (n : ℝ) + 1) * Real.pi ^ 2) * δ₁
          = B * ((2 / Real.pi) * δ₁) / ((2 * (n : ℝ) + 1) * Real.pi) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ B * Real.sin δ₁ / y₁ := by gcongr
    have hsqz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
    have hlog_ge : 2 - 2 * (Real.sqrt z)⁻¹ ≤ Real.log z := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqz_pos)
      have h2 : Real.log z = -2 * Real.log (Real.sqrt z)⁻¹ := by
        rw [Real.log_inv, Real.log_sqrt hz_pos.le]; ring
      linarith [h1, h2]
    have hsqz_ge : Real.sqrt C * Real.sqrt δ₁ ≤ Real.sqrt z := by
      rw [← Real.sqrt_mul hC_pos.le]; exact Real.sqrt_le_sqrt hz_ge
    have hsq_lt : 2 * Real.sqrt δ₁ < Real.sqrt C * Real.pi := by
      have hlt_sq : (2 * Real.sqrt δ₁) ^ 2 < (Real.sqrt C * Real.pi) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hδ₁_pos.le, Real.sq_sqrt hC_pos.le]
        nlinarith [Real.pi_pos]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt δ₁),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt C * Real.pi)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
    have hinv_sq_lt : 2 * (Real.sqrt z)⁻¹ < Real.pi / δ₁ := by
      rw [← div_eq_mul_inv]
      have h1 : 2 / Real.sqrt z ≤ 2 / (Real.sqrt C * Real.sqrt δ₁) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqz_ge
      have h2 : 2 / (Real.sqrt C * Real.sqrt δ₁) < Real.pi / δ₁ := by
        rw [div_lt_div_iff₀ (by positivity) hδ₁_pos]
        have hsq : Real.sqrt δ₁ * Real.sqrt δ₁ = δ₁ := Real.mul_self_sqrt hδ₁_pos.le
        nlinarith [Real.sqrt_pos.mpr hδ₁_pos]
      linarith
    rw [branchEq, hsin_eq, hcos_eq]
    change 0 < Real.log z + y₁ * Real.cos δ₁ / Real.sin δ₁
    linarith [hlog_ge, hcot_ge, hinv_sq_lt]

private lemma existsUnique_branchEq_zero {B : ℝ} (hB : 1 < B) (n : ℕ) :
    ∃! y : ℝ,
      y ∈ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi) ∧
        branchEq B y = 0 := by
  have hB_pos : 0 < B := lt_trans zero_lt_one hB
  obtain ⟨hy₂_mem, hy₂_neg⟩ := branchEq_right_neg hB n
  obtain ⟨y₁, hy₁_mem, hy₁_le, hy₁_pos⟩ := branchEq_left_pos hB n
  set y₂ := (2 * (n : ℝ) + 1) * Real.pi - min (Real.pi / 4) (Real.pi / (2 * B))
  have hy₁₂ : y₁ ≤ y₂ := by
    dsimp only [y₂]; linarith [Real.pi_pos, min_le_left (Real.pi / 4) (Real.pi / (2 * B))]
  have hsub : Set.Icc y₁ y₂ ⊆ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi) :=
    fun y hy ↦ ⟨lt_of_lt_of_le hy₁_mem.1 hy.1, lt_of_le_of_lt hy.2 hy₂_mem.2⟩
  have hcont : ContinuousOn (branchEq B) (Set.Icc y₁ y₂) :=
    fun y hy ↦ (hasDerivAt_branchEq hB_pos (hsub hy)).continuousAt.continuousWithinAt
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hy₁₂ hcont ⟨hy₂_neg.le, hy₁_pos.le⟩
  refine ⟨y, ⟨hsub hy_mem, hy_eq⟩, ?_⟩
  rintro z ⟨hz_mem, hz_eq⟩
  exact (strictAntiOn_branchEq hB_pos n).injOn hz_mem (hsub hy_mem) (hz_eq.trans hy_eq.symm)

/-- Imaginary part `y_n ∈ (2nπ, (2n+1)π)` of the `n`-th upper-branch characteristic root when
`c > 0` and `c * exp b > 1` (and `0` otherwise). -/
def charRootIm (b c : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < c ∧ 1 < c * Real.exp b then (existsUnique_branchEq_zero h.2 n).exists.choose else 0

/-- Real part `x_n = log(c * sin(y_n) / y_n)` of the `n`-th characteristic root pair. -/
@[expose]
def charRootRe (b c : ℝ) (n : ℕ) : ℝ :=
  Real.log (c * Real.sin (charRootIm b c n) / charRootIm b c n)

/-- Definitional unfolding of `charRootRe`. -/
theorem charRootRe_def (b c : ℝ) :
    charRootRe b c = fun n ↦ Real.log (c * Real.sin (charRootIm b c n) / charRootIm b c n) := rfl

/-- Pointwise evaluation of `charRootRe`. -/
@[simp, grind =] theorem charRootRe_apply (b c : ℝ) (n : ℕ) :
    charRootRe b c n = Real.log (c * Real.sin (charRootIm b c n) / charRootIm b c n) := rfl

/-- `n`-th upper-branch characteristic root `s_n = x_n + i y_n` of `charQuasiPoly b c`. -/
@[expose] def charRoot (b c : ℝ) (n : ℕ) : ℂ :=
  (charRootRe b c n : ℂ) + (charRootIm b c n : ℂ) * Complex.I

/-- Definitional unfolding of `charRoot`. -/
theorem charRoot_def (b c : ℝ) :
    charRoot b c = fun n ↦ (charRootRe b c n : ℂ) + (charRootIm b c n : ℂ) * Complex.I := rfl

/-- Pointwise evaluation of `charRoot`. -/
@[simp, grind =] theorem charRoot_apply (b c : ℝ) (n : ℕ) :
    charRoot b c n = (charRootRe b c n : ℂ) + (charRootIm b c n : ℂ) * Complex.I := rfl

/-- Real part of `charRoot b c n`. -/
theorem charRoot_re (b c : ℝ) (n : ℕ) :
    (charRoot b c n).re = charRootRe b c n := by simp [charRoot_apply]

/-- Imaginary part of `charRoot b c n`. -/
theorem charRoot_im (b c : ℝ) (n : ℕ) :
    (charRoot b c n).im = charRootIm b c n := by simp [charRoot_apply]

/-- Band containment `charRootIm b c n ∈ (2nπ, (2n+1)π)` for all `n : ℕ`. -/
theorem charRootIm_mem_Ioo {b c : ℝ} (_hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    charRootIm b c n ∈ Set.Ioo (2 * n * Real.pi) ((2 * n + 1) * Real.pi) := by
  rw [charRootIm]; split_ifs with h
  · exact (existsUnique_branchEq_zero hB n).exists.choose_spec.1
  · exact False.elim (h ⟨hc, hB⟩)

private lemma branchEq_charRootIm {b c : ℝ} (hc : 0 < c) (hB : 1 < c * Real.exp b) (n : ℕ) :
    branchEq (c * Real.exp b) (charRootIm b c n) = 0 := by
  rw [charRootIm]; split_ifs with h
  · exact (existsUnique_branchEq_zero hB n).exists.choose_spec.2
  · exact False.elim (h ⟨hc, hB⟩)

private lemma charRootIm_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) : 0 < charRootIm b c n := by
  have hy := (charRootIm_mem_Ioo hb hc hB n).1
  nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma branchEq_charRoot_aux {b c x y : ℝ} (hc : 0 < c) (hy_pos : 0 < y)
    (hsin_pos : 0 < Real.sin y) (him : y - c * Real.exp (-x) * Real.sin y = 0) :
    Real.exp (-x) = y / (c * Real.sin y) ∧
      Real.log ((c * Real.exp b) * Real.sin y / y) =
        Real.log (c * Real.sin y / y) + b ∧
      y * Real.cos y / Real.sin y = c * Real.exp (-x) * Real.cos y := by
  have harg_pos : 0 < c * Real.sin y / y := by positivity
  have hexp : Real.exp (-x) = y / (c * Real.sin y) := by
    have hmul : c * Real.exp (-x) * Real.sin y = y := by linarith
    field_simp [hc.ne', hsin_pos.ne']; linarith
  refine ⟨hexp, ?_, ?_⟩
  · rw [show (c * Real.exp b) * Real.sin y / y = (c * Real.sin y / y) * Real.exp b by ring,
      Real.log_mul harg_pos.ne' (Real.exp_pos b).ne', Real.log_exp]
  · rw [hexp]; field_simp [hc.ne', hsin_pos.ne']

/-- Every `charRoot b c n` is a zero of `charQuasiPoly b c`. -/
theorem charRoot_eq_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    charQuasiPoly b c (charRoot b c n) = 0 := by
  set y := charRootIm b c n
  set x := charRootRe b c n
  have hy_mem := charRootIm_mem_Ioo hb hc hB n
  have hy_pos := charRootIm_pos hb hc hB n
  have hsin_pos : 0 < Real.sin y := sin_pos_of_mem_Ioo_nat hy_mem
  have harg_pos : 0 < c * Real.sin y / y := by positivity
  have hexp_negx : Real.exp (-x) = y / (c * Real.sin y) := by
    dsimp only [x]; rw [charRootRe_apply, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have him : y - c * Real.exp (-x) * Real.sin y = 0 := by
    rw [hexp_negx]; field_simp [hc.ne', hsin_pos.ne']; ring
  obtain ⟨_, hlog, hcot⟩ := branchEq_charRoot_aux hc hy_pos hsin_pos him
  have hre : (x + b) + c * Real.exp (-x) * Real.cos y = 0 := by
    have hbranch := branchEq_charRootIm hc hB n
    rw [branchEq, hlog, ← charRootRe_apply, hcot] at hbranch
    exact hbranch
  rw [charRoot_apply]
  exact (charQuasiPoly_eq_zero_iff b c x y).mpr ⟨hre, him⟩

/-- Complex conjugates `starRingEnd ℂ (charRoot b c n)` are also zeros of `charQuasiPoly b c`. -/
theorem charQuasiPoly_conj_root_eq_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    charQuasiPoly b c (starRingEnd ℂ (charRoot b c n)) = 0 := by
  rw [charQuasiPoly_conj, charRoot_eq_zero hb hc hB n, map_zero]

/-- Strict inequality `charRootRe b c n < maxAbscissa b c` for every `n : ℕ`. -/
theorem charRootRe_lt_maxAbscissa {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    charRootRe b c n < maxAbscissa b c := by
  have hle : charRootRe b c n ≤ maxAbscissa b c := by
    simpa [charRoot_re] using
      charQuasiPoly_root_re_le_maxAbscissa hc (charRoot_eq_zero hb hc hB n)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hbx : -b ≤ charRootRe b c n := by
    rw [heq, maxAbscissa_apply]; linarith [maxShiftParam_pos (mul_pos hc (Real.exp_pos b))]
  have hcsq0 : charCurveSq b c (charRootRe b c n) = 0 :=
    (charCurveSq_eq_zero_iff_of_ge hc hbx).mpr heq
  have hcurve := charQuasiPoly_curve_sq b c (charRootRe b c n) (charRootIm b c n)
    (by simpa [charRoot_apply] using charRoot_eq_zero hb hc hB n)
  rw [← charCurveSq_apply, hcsq0] at hcurve
  nlinarith [charRootIm_pos hb hc hB n]

/-- Every `charRoot b c n` lies on the upper branch `y_n = charCurve b c (x_n)`. -/
theorem charRootIm_eq_charCurve {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (n : ℕ) :
    charRootIm b c n = charCurve b c (charRootRe b c n) := by
  have hcurve := charQuasiPoly_curve_sq b c (charRootRe b c n) (charRootIm b c n)
    (by simpa [charRoot_apply] using charRoot_eq_zero hb hc hB n)
  rw [charCurve_apply, charCurveSq_apply, ← hcurve, Real.sqrt_sq (charRootIm_pos hb hc hB n).le]

/-- Strict antitonicity of the real-part sequence `n ↦ charRootRe b c n`. -/
theorem charRootRe_strictAnti {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) :
    StrictAnti (charRootRe b c) := by
  intro n m hnm
  have hyn := charRootIm_mem_Ioo hb hc hB n
  have hym := charRootIm_mem_Ioo hb hc hB m
  have hnm_real : ((n + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hnm
  have hy_lt : charRootIm b c n < charRootIm b c m := by
    have h2 : (2 * (n : ℝ) + 1) * Real.pi < 2 * (m : ℝ) * Real.pi := by
      push_cast at hnm_real; nlinarith [Real.pi_pos]
    linarith [hyn.2, hym.1]
  rw [charRootIm_eq_charCurve hb hc hB n, charRootIm_eq_charCurve hb hc hB m] at hy_lt
  have hxn_mem := (charRootRe_lt_maxAbscissa hb hc hB n).le
  have hxm_mem := (charRootRe_lt_maxAbscissa hb hc hB m).le
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hy_lt; exact lt_irrefl _ hy_lt
  · exact absurd ((strictAntiOn_charCurve hc hB) hxn_mem hxm_mem hlt) (not_lt.mpr hy_lt.le)

/-- Unbounded divergence `charRootRe b c n → -∞` as `n → ∞`. -/
theorem tendsto_charRootRe_atBot {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) :
    Filter.Tendsto (charRootRe b c) Filter.atTop Filter.atBot := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (c / (2 * Real.pi)) - Real.log n)
      Filter.atTop Filter.atBot := by
    have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atBot]; intro M; rw [Filter.tendsto_atTop] at hlog
    filter_upwards [hlog (Real.log (c / (2 * Real.pi)) - M)] with n hn
    dsimp only [Function.comp_apply] at hn; linarith
  refine tendsto_atBot_mono' Filter.atTop (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hlim
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_mem := charRootIm_mem_Ioo hb hc hB n
  have hy_gt := hy_mem.1
  have hy_pos := charRootIm_pos hb hc hB n
  have hsin_pos := sin_pos_of_mem_Ioo_nat hy_mem
  have hsin_le := Real.sin_le_one (charRootIm b c n)
  have harg_le : c * Real.sin (charRootIm b c n) / charRootIm b c n ≤
      (c / (2 * Real.pi)) / n := by
    calc c * Real.sin (charRootIm b c n) / charRootIm b c n
        ≤ c * 1 / (2 * (n : ℝ) * Real.pi) := by gcongr
      _ = (c / (2 * Real.pi)) / n := by ring
  rw [charRootRe_apply]
  calc Real.log (c * Real.sin (charRootIm b c n) / charRootIm b c n)
      ≤ Real.log ((c / (2 * Real.pi)) / n) := Real.log_le_log (by positivity) harg_le
    _ = Real.log (c / (2 * Real.pi)) - Real.log n := Real.log_div (by positivity) hn_pos.ne'

private lemma eq_charRoot_of_im_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {s : ℂ} (hs : charQuasiPoly b c s = 0) (hy_pos : 0 < s.im) :
    ∃ n : ℕ, s = charRoot b c n := by
  set x := s.re
  set y := s.im
  obtain ⟨hre, him⟩ := (charQuasiPoly_eq_zero_iff b c x y).mp
    (by simpa [x, y, Complex.re_add_im s] using hs)
  have hsin_pos : 0 < Real.sin y := by
    have hmul : c * Real.exp (-x) * Real.sin y = y := by linarith
    nlinarith [mul_pos hc (Real.exp_pos (-x))]
  set n := Nat.floor (y / (2 * Real.pi))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hy_ge : 2 * (n : ℝ) * Real.pi ≤ y := by
    have hfl := Nat.floor_le (div_nonneg hy_pos.le h2pi_pos.le)
    rw [le_div_iff₀ h2pi_pos] at hfl; linarith
  have hy_lt2 : y < (2 * (n : ℝ) + 2) * Real.pi := by
    have hlt := Nat.lt_floor_add_one (y / (2 * Real.pi))
    rw [div_lt_iff₀ h2pi_pos] at hlt; linarith
  have hy_ne1 : y ≠ 2 * (n : ℝ) * Real.pi := by
    intro h; rw [h] at hsin_pos
    have h0 : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
      rw [show 2 * (n : ℝ) * Real.pi = 0 + n * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    linarith
  have hy_lt : y < (2 * (n : ℝ) + 1) * Real.pi := by
    by_contra! hge
    rcases eq_or_lt_of_le hge with h | hgt
    · rw [← h] at hsin_pos
      have h0 : Real.sin ((2 * (n : ℝ) + 1) * Real.pi) = 0 := by
        rw [show (2 * (n : ℝ) + 1) * Real.pi = Real.pi + n * (2 * Real.pi) by ring,
          Real.sin_add_nat_mul_two_pi, Real.sin_pi]
      linarith
    · have hneg : Real.sin y < 0 := by
        rw [← sin_sub_two_pi_mul_nat y n,
          show y - 2 * (n : ℝ) * Real.pi = (y - (2 * (n : ℝ) + 1) * Real.pi) + Real.pi by ring,
          Real.sin_add_pi]
        linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < y - (2 * (n : ℝ) + 1) * Real.pi)
          (by linarith : y - (2 * (n : ℝ) + 1) * Real.pi < Real.pi)]
      linarith
  have hy_mem : y ∈ Set.Ioo (2 * (n : ℝ) * Real.pi) ((2 * (n : ℝ) + 1) * Real.pi) :=
    ⟨lt_of_le_of_ne hy_ge hy_ne1.symm, hy_lt⟩
  obtain ⟨hexp_negx, hlog, hcot⟩ := branchEq_charRoot_aux hc hy_pos hsin_pos him
  have hx_eq : x = Real.log (c * Real.sin y / y) := by
    apply Real.exp_injective
    rw [Real.exp_log (by positivity), ← inv_inv (Real.exp x), ← Real.exp_neg, hexp_negx, inv_div]
  have hbranch : branchEq (c * Real.exp b) y = 0 := by
    rw [branchEq, hlog, ← hx_eq, hcot]; exact hre
  have hy_eq : y = charRootIm b c n :=
    (existsUnique_branchEq_zero hB n).unique ⟨hy_mem, hbranch⟩
      ⟨charRootIm_mem_Ioo hb hc hB n, branchEq_charRootIm hc hB n⟩
  refine ⟨n, ?_⟩
  rw [charRoot_apply, charRootRe_apply, ← hy_eq, ← hx_eq]; exact (Complex.re_add_im s).symm

/-- Complete classification of zeros of `charQuasiPoly b c` when `b > 0`, `c > 0`, and
`c * exp b > 1`: every zero is either `charRoot b c n` or `starRingEnd ℂ (charRoot b c n)`
for some `n : ℕ`. -/
theorem charQuasiPoly_eq_zero_iff_exists_charRoot {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (s : ℂ) :
    charQuasiPoly b c s = 0 ↔
      ∃ n : ℕ, s = charRoot b c n ∨ s = starRingEnd ℂ (charRoot b c n) := by
  constructor
  · intro hs
    rcases lt_trichotomy s.im 0 with hy_neg | hy_zero | hy_pos
    · have hs_conj : charQuasiPoly b c (starRingEnd ℂ s) = 0 := by
        rw [charQuasiPoly_conj, hs, map_zero]
      obtain ⟨n, hn⟩ := eq_charRoot_of_im_pos hb hc hB hs_conj (by simp [hy_neg])
      refine ⟨n, Or.inr ?_⟩; simpa using congrArg (starRingEnd ℂ) hn
    · exfalso
      have hs' : charQuasiPoly b c ((s.re : ℂ) + (0 : ℝ) * Complex.I) = 0 := by
        simpa [← hy_zero, Complex.re_add_im s] using hs
      obtain ⟨hre, _⟩ := (charQuasiPoly_eq_zero_iff b c s.re 0).mp hs'
      rw [Real.cos_zero, mul_one] at hre
      set u := -(s.re + b)
      have hexp : (c * Real.exp b) * Real.exp u = u := by
        have h1 : (c * Real.exp b) * Real.exp u = c * Real.exp (-s.re) := by
          rw [mul_assoc, ← Real.exp_add]; dsimp only [u]; ring_nf
        rw [h1]; dsimp only [u]; linarith
      have hu_pos : 0 < u := by
        rw [← hexp]; exact mul_pos (mul_pos hc (Real.exp_pos b)) (Real.exp_pos u)
      exact no_pos_mul_exp_eq_of_one_div_exp_lt
        (lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) hB) hu_pos hexp
    · obtain ⟨n, hn⟩ := eq_charRoot_of_im_pos hb hc hB hs hy_pos; exact ⟨n, Or.inl hn⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact charRoot_eq_zero hb hc hB n
    · exact charQuasiPoly_conj_root_eq_zero hb hc hB n

/-- Under `b > 0`, `c > 0`, `b < c`, and `π / 2 < c * exp b < 3 * π / 2`, the set of zeros of
`charQuasiPoly b c` with nonnegative real part is finite. -/
theorem charQuasiPoly_finite_nonneg_re_roots {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (_hbc : b < c) (hB1 : Real.pi / 2 < c * Real.exp b)
    (_hB2 : c * Real.exp b < 3 * Real.pi / 2) :
    {s : ℂ | charQuasiPoly b c s = 0 ∧ 0 ≤ s.re}.Finite := by
  have hB : 1 < c * Real.exp b := lt_trans (by linarith [Real.pi_gt_three]) hB1
  have htend := tendsto_charRootRe_atBot hb hc hB
  rw [Filter.tendsto_atBot] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (-1))
  have hsub : {s : ℂ | charQuasiPoly b c s = 0 ∧ 0 ≤ s.re} ⊆
      ((Finset.range N).image (charRoot b c) : Set ℂ) ∪
        ((Finset.range N).image (starRingEnd ℂ ∘ charRoot b c) : Set ℂ) := by
    intro s ⟨hs, hs_re⟩
    obtain ⟨n, rfl | rfl⟩ := (charQuasiPoly_eq_zero_iff_exists_charRoot hb hc hB s).mp hs
    · have hn : n < N := by
        by_contra! hge; have hle := hN n hge; rw [charRoot_re] at hs_re; linarith
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
    · have hn : n < N := by
        by_contra! hge; have hle := hN n hge
        simp only [Complex.conj_re, charRoot_re] at hs_re; linarith
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩))
  exact (Finset.finite_toSet _).union (Finset.finite_toSet _) |>.subset hsub

/-- Non-vacuity witness for Theorem `\label{About_roots}`(d): there exist `b, c > 0` with `b < c`
and `π / 2 < c * exp b < 3 * π / 2` for which `charQuasiPoly b c` has a zero with nonnegative
real part. -/
theorem exists_nonneg_re_root_in_band :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ b < c ∧
      Real.pi / 2 < c * Real.exp b ∧ c * Real.exp b < 3 * Real.pi / 2 ∧
      {s : ℂ | charQuasiPoly b c s = 0 ∧ 0 ≤ s.re}.Nonempty := by
  have hexp_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  refine ⟨1 / 2, 5 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hexp1 := lt_trans (by norm_num : (2.718 : ℝ) < _) Real.exp_one_gt_d9
    have hexp_half : (1.6 : ℝ) < Real.exp (1 / 2 : ℝ) := by nlinarith
    linarith [Real.pi_lt_d2]
  · have hexp1 := lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (2.719 : ℝ))
    have hexp_half : Real.exp (1 / 2 : ℝ) < (1.65 : ℝ) := by nlinarith
    linarith [Real.pi_gt_d2]
  · have hk0_eq : charCurve (1 / 2) (5 / 2) 0 = Real.sqrt 6 := by
      rw [charCurve_apply, charCurveSq_apply]; norm_num
    have hk0_gt : 3 * Real.pi / 4 < charCurve (1 / 2) (5 / 2) 0 := by
      rw [hk0_eq]; have hsq := Real.lt_sqrt_of_sq_lt (by norm_num : (2.4 : ℝ) ^ 2 < 6)
      linarith [Real.pi_lt_d2]
    have hk0_le : charCurve (1 / 2) (5 / 2) 0 ≤ Real.pi := by
      rw [hk0_eq]; have hlt : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith [Real.pi_gt_three]
    have hcos_lt : Real.cos (charCurve (1 / 2) (5 / 2) 0) < -0.7 := by
      have hanti := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hk0_le⟩ hk0_gt
      have hcos_3pi4 : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
        rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_four]; ring
      have hsqrt2 := Real.lt_sqrt_of_sq_lt (by norm_num : (1.4 : ℝ) ^ 2 < 2)
      linarith
    have hr0 : critBranchFn (1 / 2) ((5 / 2) / (1 / 2)) 0 < 0 := by
      rw [critBranchFn_apply, show (5 / 2 : ℝ) / (1 / 2) * (1 / 2) = 5 / 2 by norm_num, zero_add]
      have hfac : (1 / 2 : ℝ) * Real.exp (1 / 2) +
          (5 / 2 * Real.exp (1 / 2)) * Real.cos (charCurve (1 / 2) (5 / 2) 0) =
          Real.exp (1 / 2) * (1 / 2 + 5 / 2 * Real.cos (charCurve (1 / 2) (5 / 2) 0)) := by ring
      rw [hfac]; exact mul_neg_of_pos_of_neg hexp_pos (by linarith)
    obtain ⟨s, hs_pos, hs_eq⟩ := exists_pos_root_of_critBranchFn_neg
      (by norm_num) (by norm_num) (by norm_num) hk0_le hr0
    exact ⟨s, hs_eq, hs_pos.le⟩

/-- When `b > 0`, `c > 0`, and `c ≤ b`, every zero of `charQuasiPoly b c` has strictly negative
real part. -/
theorem charQuasiPoly_root_re_neg_of_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b) :
    ∀ s : ℂ, charQuasiPoly b c s = 0 → s.re < 0 := by
  intro s hs
  have hle : s.re ≤ maxAbscissa b c := charQuasiPoly_root_re_le_maxAbscissa hc hs
  have hxM_le : maxAbscissa b c ≤ 0 := (maxAbscissa_sub_iff hc).2.mpr hcb
  rcases eq_or_lt_of_le (le_trans hle hxM_le) with hzero | hneg
  · exfalso
    have hs' : charQuasiPoly b c ((0 : ℝ) + (s.im : ℂ) * Complex.I) = 0 := by
      simpa [← hzero, Complex.re_add_im s] using hs
    have hsq := charQuasiPoly_curve_sq b c 0 s.im hs'
    simp only [mul_zero, Real.exp_zero, mul_one, zero_add] at hsq
    have him0 : s.im = 0 := by nlinarith
    have hs0 : s = 0 := Complex.ext hzero him0
    rw [hs0, charQuasiPoly_apply, zero_add, neg_zero, Complex.exp_zero, mul_one] at hs
    have hre0 : ((b : ℂ) + (c : ℂ)).re = 0 := by rw [hs, Complex.zero_re]
    simp only [Complex.add_re, Complex.ofReal_re] at hre0; linarith
  · exact hneg

end Papers.arxiv_2206_03133

end
