module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2210_09068.ImpurityModel
import PaperLib.Analysis.SpecialFunctions.ArctanResolvent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Moduli Space Metric, Asymptotics, and $L^2$ Boundary Distance (Section 3 Part 2)

This module formalizes the metric and $L^2$ geometry of the one-dimensional `sG²` moduli space
in Section 3 (Eqs. (17)–(20), lines 206–233) of C. Adam, K. Oles, T. Romanczukiewicz, and
A. Wereszczynski, "Moduli space with a boundary" (`arXiv:2210.09068v1`):

1. **The moduli space metric `moduliMetric` (Eq. (17))**: integrability, identification with
   `∫ (∂_a Φ_AKK)^2 dx`, strict positivity, `C^1` smoothness, and derivative formula.
2. **Exact asymptotic limits and sign discrepancy**: `moduliMetric a → 4π` as `a → +∞`,
   `moduliMetric a → 0` and `(-a)^3 * moduliMetric a → 8/3` as `a → -∞`, together with the
   counterexample witness and repair for the printed sign `a^(-3)` in line 231 and Eq. (20).
3. **Finite $L^2$ distance to the `2π` vacuum (Eqs. (18)–(19))**: `MemLp (phiAKK · a - 2π) 2`,
   exact `4 / x^2` tail rate at `±∞`, and `L^2` convergence to `0` as `a → -∞`.

Geodesic arc length, finite-time collapse and creation geodesics, coordinate flattening
`a = -b^{-2}`, and Eq. (21) / line-254 initial conditions live in `ModuliGeodesics.lean`.
All results are proved under standard Lean axioms (`0` `sorry`).

## Formalization Notes

* Line 231 & Eq. (20) (`moduli_space_with_boundary.tex:231–233`, `arXiv:2210.09068v1`): writes
  `g(a) ≈ (8 / 3) a^{-3}` and `L[a] ≈ 4 \dot{a}^2 / (3 a^3)` as `a → -∞`. For `a < 0`,
  `(8 / 3) * a^{-3} < 0` and `4 \dot{a}^2 / (3 a^3) < 0` (when `\dot{a} ≠ 0`), opposite in sign
  to `0 < moduliMetric a` and the positive kinetic energy, and `a^3 * moduliMetric a → -(8 / 3)`
  rather than `8 / 3`. Witnessed in `erratum_moduliMetric_asymp_sign` and repaired via `(-a)^{-3}`
  in `tendsto_neg_cube_mul_moduliMetric_atBot` and `tendsto_moduliMetric_div_repaired_atBot`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_09068

/-! ### Part 1: The Moduli Space Metric `moduliMetric`, Regularity, and Positivity -/

/-- Integrand of the canonical moduli space metric `g(a)` (Eq. (17)):
`4 / (1 + (log (cosh x) - a)^2)^2`. -/
noncomputable def moduliMetricIntegrand (a x : ℝ) : ℝ :=
  4 / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 2

theorem moduliMetricIntegrand_def :
    moduliMetricIntegrand = fun a x ↦ 4 / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 2 := by rfl

theorem moduliMetricIntegrand_apply (a x : ℝ) :
    moduliMetricIntegrand a x = 4 / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 2 := by rfl

/-- Canonical one-dimensional moduli space metric `g(a) = ∫ moduliMetricIntegrand a x dx`
(Eq. (17)). -/
noncomputable def moduliMetric (a : ℝ) : ℝ := ∫ x : ℝ, moduliMetricIntegrand a x

theorem moduliMetric_def : moduliMetric = fun a ↦ ∫ x : ℝ, moduliMetricIntegrand a x := by rfl

theorem moduliMetric_apply (a : ℝ) : moduliMetric a = ∫ x : ℝ, moduliMetricIntegrand a x := by rfl

/-- Integrand of the derivative `g'(a)` obtained by differentiating under the integral sign. -/
noncomputable def moduliMetricDerivIntegrand (a x : ℝ) : ℝ :=
  16 * (Real.log (Real.cosh x) - a) / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 3

theorem moduliMetricDerivIntegrand_def :
    moduliMetricDerivIntegrand =
      fun a x ↦ 16 * (Real.log (Real.cosh x) - a) / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 3 :=
  by rfl

theorem moduliMetricDerivIntegrand_apply (a x : ℝ) :
    moduliMetricDerivIntegrand a x =
      16 * (Real.log (Real.cosh x) - a) / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 3 := by rfl

/-- Derivative `g'(a)` of the moduli space metric `moduliMetric`. -/
noncomputable def moduliMetricDeriv (a : ℝ) : ℝ := ∫ x : ℝ, moduliMetricDerivIntegrand a x

theorem moduliMetricDeriv_def :
    moduliMetricDeriv = fun a ↦ ∫ x : ℝ, moduliMetricDerivIntegrand a x := by rfl

theorem moduliMetricDeriv_apply (a : ℝ) :
    moduliMetricDeriv a = ∫ x : ℝ, moduliMetricDerivIntegrand a x := by rfl

/-- Pointwise positivity of `moduliMetricIntegrand`. -/
theorem moduliMetricIntegrand_pos (a x : ℝ) : 0 < moduliMetricIntegrand a x := by
  rw [moduliMetricIntegrand_apply]; positivity

/-- Evenness of `moduliMetricIntegrand` in the spatial coordinate `x`. -/
theorem moduliMetricIntegrand_neg_right (a x : ℝ) :
    moduliMetricIntegrand a (-x) = moduliMetricIntegrand a x := by
  simp [moduliMetricIntegrand_apply, Real.cosh_neg]

/-- Continuity of `x ↦ moduliMetricIntegrand a x`. -/
@[continuity, fun_prop]
theorem continuous_moduliMetricIntegrand_right (a : ℝ) :
    Continuous (moduliMetricIntegrand a) := by
  rw [moduliMetricIntegrand_def]
  have hlog : Continuous fun x : ℝ ↦ Real.log (Real.cosh x) - a :=
    (Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne').sub continuous_const
  exact continuous_const.div ((continuous_const.add (hlog.pow 2)).pow 2) fun x ↦ by positivity

/-- Identification of `moduliMetricIntegrand a x` with `(∂_a Φ_AKK(x; a))^2`. -/
theorem moduliMetricIntegrand_eq_deriv_sq (a x : ℝ) :
    moduliMetricIntegrand a x = deriv (fun b ↦ phiAKK x b) a ^ 2 := by
  rw [moduliMetricIntegrand_apply, (hasDerivAt_phiAKK_a x a).deriv, div_pow]; norm_num

/-- Integrability of `moduliMetricIntegrand a` over `ℝ`. -/
theorem integrable_moduliMetricIntegrand (a : ℝ) : Integrable (moduliMetricIntegrand a) := by
  rw [show moduliMetricIntegrand a =
    fun x : ℝ ↦ 4 * (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2 from
    funext fun x ↦ by rw [moduliMetricIntegrand_apply, inv_pow, div_eq_mul_inv]]
  exact (integrable_inv_one_add_log_cosh_sub_sq_sq a).const_mul 4

/-- The moduli space metric equals `∫ (∂_a Φ_AKK(x; a))^2 dx`. -/
theorem moduliMetric_eq_integral_deriv_sq (a : ℝ) :
    moduliMetric a = ∫ x : ℝ, deriv (fun b ↦ phiAKK x b) a ^ 2 := by
  rw [moduliMetric_apply]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ moduliMetricIntegrand_eq_deriv_sq a x)

/-- Strict positivity of `moduliMetric a` for every `a : ℝ`. -/
theorem moduliMetric_pos (a : ℝ) : 0 < moduliMetric a := by
  rw [moduliMetric_apply]
  exact integral_pos_of_integrable_nonneg_ne_zero (continuous_moduliMetricIntegrand_right a)
    (integrable_moduliMetricIntegrand a) (fun x ↦ (moduliMetricIntegrand_pos a x).le)
    (x := 0) (moduliMetricIntegrand_pos a 0).ne'

/-- Nonvanishing and nonnegativity of `moduliMetric a`. -/
theorem moduliMetric_ne_zero (a : ℝ) : moduliMetric a ≠ 0 := (moduliMetric_pos a).ne'
theorem moduliMetric_nonneg (a : ℝ) : 0 ≤ moduliMetric a := (moduliMetric_pos a).le

private theorem inv_one_add_log_cosh_sub_sq_le_of_abs_le {M : ℝ} (hM : 0 ≤ M) {a x : ℝ}
    (ha : |a| ≤ M) :
    (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ≤
      max (1 + (2 * (Real.log 2 + M) + 1) ^ 2) 4 * (1 + x ^ 2)⁻¹ := by
  let B : ℝ := 2 * (Real.log 2 + M) + 1
  let C : ℝ := max (1 + B ^ 2) 4
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  rcases le_or_gt |x| B with hx | hx
  · have h1 : (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : 1 + x ^ 2 ≤ 1 + B ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have h3 : 1 ≤ (1 + B ^ 2) * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hlog := Real.abs_sub_log_two_le_log_cosh x
    have ha_le : a ≤ M := (le_abs_self a).trans ha
    have hlin : |x| / 2 ≤ Real.log (Real.cosh x) - a := by dsimp [B] at hx; linarith
    have hsq : x ^ 2 / 4 ≤ (Real.log (Real.cosh x) - a) ^ 2 := by
      have habs := pow_le_pow_left₀ (by positivity) hlin 2
      rwa [div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at habs
    have hinv : (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ≤ 4 * (1 + x ^ 2)⁻¹ := by
      have hle : (1 + x ^ 2) / 4 ≤ 1 + (Real.log (Real.cosh x) - a) ^ 2 := by linarith
      simpa [inv_div, div_eq_mul_inv, mul_comm] using inv_anti₀ (by positivity) hle
    exact hinv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem inv_one_add_sq_le (u : ℝ) : (1 + u ^ 2)⁻¹ ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
  rw [sq]; exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg u)))

private theorem abs_le_abs_add_one_of_mem_Ioo {a₀ a : ℝ} (ha : a ∈ Ioo (a₀ - 1) (a₀ + 1)) :
    |a| ≤ |a₀| + 1 :=
  abs_le.mpr ⟨by linarith [ha.1, neg_abs_le a₀], by linarith [ha.2, le_abs_self a₀]⟩

private theorem moduliMetricIntegrand_norm_le_of_abs_le {M : ℝ} (hM : 0 ≤ M) {a x : ℝ}
    (ha : |a| ≤ M) :
    ‖moduliMetricIntegrand a x‖ ≤
      4 * max (1 + (2 * (Real.log 2 + M) + 1) ^ 2) 4 * (1 + x ^ 2)⁻¹ := by
  rw [Real.norm_of_nonneg (moduliMetricIntegrand_pos a x).le, moduliMetricIntegrand_apply,
    div_eq_mul_inv, ← inv_pow]
  nlinarith [inv_one_add_sq_le (Real.log (Real.cosh x) - a),
    inv_one_add_log_cosh_sub_sq_le_of_abs_le hM ha (x := x)]

/-- Continuity of `moduliMetric` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_moduliMetric : Continuous moduliMetric := by
  rw [continuous_iff_continuousAt]; intro a₀
  let C : ℝ := 4 * max (1 + (2 * (Real.log 2 + (|a₀| + 1)) + 1) ^ 2) 4
  rw [moduliMetric_def]
  refine continuousAt_of_dominated (bound := fun x ↦ C * (1 + x ^ 2)⁻¹)
    (Eventually.of_forall fun a ↦ (continuous_moduliMetricIntegrand_right a).aestronglyMeasurable)
    ?_ (integrable_inv_one_add_sq.const_mul C) (Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [Ioo_mem_nhds (by linarith : a₀ - 1 < a₀) (by linarith : a₀ < a₀ + 1)]
      with a ha
    exact Eventually.of_forall fun x ↦
      moduliMetricIntegrand_norm_le_of_abs_le (by positivity) (abs_le_abs_add_one_of_mem_Ioo ha)
  · have hcont : Continuous fun a : ℝ ↦ 4 / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 2 :=
      continuous_const.div
        ((continuous_const.add ((continuous_const.sub continuous_id).pow 2)).pow 2)
        fun a ↦ by positivity
    simpa only [moduliMetricIntegrand_def] using hcont.continuousAt

private theorem hasDerivAt_moduliMetricIntegrand (a x : ℝ) :
    HasDerivAt (fun b ↦ moduliMetricIntegrand b x) (moduliMetricDerivIntegrand a x) a := by
  have hsub : HasDerivAt (fun b : ℝ ↦ Real.log (Real.cosh x) - b) (-1) a := by
    convert (hasDerivAt_const a (Real.log (Real.cosh x))).fun_sub (hasDerivAt_id' a) using 1; ring
  have hsq : HasDerivAt (fun b : ℝ ↦ 1 + (Real.log (Real.cosh x) - b) ^ 2)
      (2 * (Real.log (Real.cosh x) - a) * (-1)) a := by
    convert (hasDerivAt_const a (1 : ℝ)).fun_add (hsub.pow 2) using 1; ring
  have hden : HasDerivAt (fun b : ℝ ↦ (1 + (Real.log (Real.cosh x) - b) ^ 2) ^ 2)
      (4 * (Real.log (Real.cosh x) - a) * (1 + (Real.log (Real.cosh x) - a) ^ 2) * (-1)) a := by
    convert hsq.pow 2 using 1; ring
  convert (hden.fun_inv (by positivity)).const_mul 4 using 1
  · funext b; rw [moduliMetricIntegrand_apply, div_eq_mul_inv]
  · rw [moduliMetricDerivIntegrand_apply]
    field_simp [(by positivity : 1 + (Real.log (Real.cosh x) - a) ^ 2 ≠ 0)]; ring

private theorem moduliMetricDerivIntegrand_norm_le_of_abs_le {M : ℝ} (hM : 0 ≤ M) {a x : ℝ}
    (ha : |a| ≤ M) :
    ‖moduliMetricDerivIntegrand a x‖ ≤
      8 * max (1 + (2 * (Real.log 2 + M) + 1) ^ 2) 4 * (1 + x ^ 2)⁻¹ := by
  let u : ℝ := Real.log (Real.cosh x) - a
  have hden_pos : 0 < 1 + u ^ 2 := by positivity
  rw [Real.norm_eq_abs, moduliMetricDerivIntegrand_apply, abs_div, abs_mul,
    show |(16 : ℝ)| = 16 by norm_num, abs_of_nonneg (by positivity : 0 ≤ (1 + u ^ 2) ^ 3)]
  have h2u : 2 * |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (1 - |u|), sq_abs u]
  have hle1 : 16 * |u| / (1 + u ^ 2) ^ 3 ≤ 8 / (1 + u ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hden_pos]
  have hle2 : 8 / (1 + u ^ 2) ^ 2 ≤ 8 * (1 + u ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, ← inv_pow]; nlinarith [inv_one_add_sq_le u]
  have hbound := inv_one_add_log_cosh_sub_sq_le_of_abs_le hM ha (x := x)
  change (1 + u ^ 2)⁻¹ ≤ _ at hbound; nlinarith

private theorem continuous_moduliMetricDerivIntegrand_right (a : ℝ) :
    Continuous (moduliMetricDerivIntegrand a) := by
  rw [moduliMetricDerivIntegrand_def]
  have hlog : Continuous fun x : ℝ ↦ Real.log (Real.cosh x) - a :=
    (Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne').sub continuous_const
  exact (continuous_const.mul hlog).div ((continuous_const.add (hlog.pow 2)).pow 3)
    fun x ↦ by positivity

/-- Integrability of `moduliMetricDerivIntegrand a` and exact derivative `HasDerivAt` of
`moduliMetric`. -/
theorem hasDerivAt_moduliMetric_and_integrable (a₀ : ℝ) :
    Integrable (moduliMetricDerivIntegrand a₀) ∧
      HasDerivAt moduliMetric (moduliMetricDeriv a₀) a₀ := by
  let M : ℝ := |a₀| + 1
  let C : ℝ := 8 * max (1 + (2 * (Real.log 2 + M) + 1) ^ 2) 4
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := moduliMetricIntegrand)
    (F' := moduliMetricDerivIntegrand) (bound := fun x ↦ C * (1 + x ^ 2)⁻¹)
    (Ioo_mem_nhds (by linarith : a₀ - 1 < a₀) (by linarith : a₀ < a₀ + 1))
    (Eventually.of_forall fun a ↦ (continuous_moduliMetricIntegrand_right a).aestronglyMeasurable)
    (integrable_moduliMetricIntegrand a₀)
    (continuous_moduliMetricDerivIntegrand_right a₀).aestronglyMeasurable
    (Eventually.of_forall fun x a ha ↦
      moduliMetricDerivIntegrand_norm_le_of_abs_le (by positivity)
        (abs_le_abs_add_one_of_mem_Ioo ha))
    (integrable_inv_one_add_sq.const_mul C)
    (Eventually.of_forall fun x a _ ↦ hasDerivAt_moduliMetricIntegrand a x)
  exact ⟨hres.1, by simpa only [moduliMetric_def, moduliMetricDeriv_def] using hres.2⟩

theorem integrable_moduliMetricDerivIntegrand (a : ℝ) :
    Integrable (moduliMetricDerivIntegrand a) := (hasDerivAt_moduliMetric_and_integrable a).1

theorem hasDerivAt_moduliMetric (a : ℝ) : HasDerivAt moduliMetric (moduliMetricDeriv a) a :=
  (hasDerivAt_moduliMetric_and_integrable a).2

theorem deriv_moduliMetric (a : ℝ) : deriv moduliMetric a = moduliMetricDeriv a :=
  (hasDerivAt_moduliMetric a).deriv

@[fun_prop]
theorem differentiable_moduliMetric : Differentiable ℝ moduliMetric :=
  fun a ↦ (hasDerivAt_moduliMetric a).differentiableAt

/-- Continuity of `moduliMetricDeriv`. -/
@[continuity, fun_prop]
theorem continuous_moduliMetricDeriv : Continuous moduliMetricDeriv := by
  rw [continuous_iff_continuousAt]; intro a₀
  let C : ℝ := 8 * max (1 + (2 * (Real.log 2 + (|a₀| + 1)) + 1) ^ 2) 4
  rw [moduliMetricDeriv_def]
  refine continuousAt_of_dominated (bound := fun x ↦ C * (1 + x ^ 2)⁻¹)
    (Eventually.of_forall fun a ↦
      (continuous_moduliMetricDerivIntegrand_right a).aestronglyMeasurable)
    ?_ (integrable_inv_one_add_sq.const_mul C) (Eventually.of_forall fun x ↦ ?_)
  · filter_upwards [Ioo_mem_nhds (by linarith : a₀ - 1 < a₀) (by linarith : a₀ < a₀ + 1)]
      with a ha
    exact Eventually.of_forall fun x ↦ moduliMetricDerivIntegrand_norm_le_of_abs_le
      (by positivity) (abs_le_abs_add_one_of_mem_Ioo ha)
  · have hcont : Continuous fun a : ℝ ↦
        16 * (Real.log (Real.cosh x) - a) / (1 + (Real.log (Real.cosh x) - a) ^ 2) ^ 3 :=
      (continuous_const.mul (continuous_const.sub continuous_id)).div
        ((continuous_const.add ((continuous_const.sub continuous_id).pow 2)).pow 3)
        fun a ↦ by positivity
    simpa only [moduliMetricDerivIntegrand_def] using hcont.continuousAt

/-- `moduliMetric` is `C^1` on `ℝ`. -/
@[fun_prop]
theorem contDiff_moduliMetric : ContDiff ℝ 1 moduliMetric := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_moduliMetric, ?_⟩
  rw [show deriv moduliMetric = moduliMetricDeriv from funext deriv_moduliMetric]
  exact continuous_moduliMetricDeriv

/-! ### Part 2: Exact Asymptotic Limits and Boundary-Sign Discrepancy -/

private theorem integrable_inv_one_add_sq_sq :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ ^ 2) :=
  integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact inv_one_add_sq_le x)

private theorem integral_inv_one_add_sq_sq :
    ∫ x : ℝ, (1 + x ^ 2)⁻¹ ^ 2 = Real.pi / 2 := by
  have h4 : (fun x : ℝ ↦ deriv (kinkSG2 0) x ^ 2) = fun x ↦ 4 * (1 + x ^ 2)⁻¹ ^ 2 := by
    funext x; rw [(hasDerivAt_kinkSG2_explicit 0 x).deriv, sub_zero, div_pow, inv_pow]; ring
  have hint := integral_deriv_sq_kinkSG2 0; rw [h4, integral_const_mul] at hint; linarith

private theorem integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hsplit := intervalIntegral.integral_Iic_add_Ioi
    (hf.integrableOn (s := Iic 0)) (hf.integrableOn (s := Ioi 0))
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi (0 : ℝ))
    rw [show (Neg.neg ⁻¹' Ioi (0 : ℝ)) = Iio (0 : ℝ) by ext x; simp] at hcomp
    rw [← hcomp]; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (heven x).symm
  linarith

/-- Half-line reduction of `moduliMetric a` using evenness in `x`. -/
theorem moduliMetric_eq_eight_mul_integral_Ioi (a : ℝ) :
    moduliMetric a = 8 * ∫ x in Ioi (0 : ℝ), (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2 := by
  rw [moduliMetric_apply, integral_even_eq_two_mul_Ioi (integrable_moduliMetricIntegrand a)
    (moduliMetricIntegrand_neg_right a)]
  have hcongr : (fun x : ℝ ↦ moduliMetricIntegrand a x) =
      fun x ↦ 4 * (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2 := by
    funext x; rw [moduliMetricIntegrand_apply, inv_pow, div_eq_mul_inv]
  rw [hcongr, integral_const_mul]; ring

private theorem log_cosh_eq_self_sub_log_two_add (x : ℝ) :
    Real.log (Real.cosh x) = x - Real.log 2 + Real.log (1 + Real.exp (-2 * x)) := by
  have hcosh : Real.cosh x = Real.exp x * (1 + Real.exp (-2 * x)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]; ring_nf
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1p_pos : 0 < 1 + Real.exp (-2 * x) := by positivity
  rw [hcosh, Real.log_div (mul_pos hexp_pos h1p_pos).ne' two_ne_zero,
    Real.log_mul hexp_pos.ne' h1p_pos.ne', Real.log_exp]; ring

private theorem log_cosh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.cosh x) ≤ x := by
  have hcosh : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ x)]
  exact (Real.log_le_log (Real.cosh_pos x) hcosh).trans_eq (Real.log_exp x)

/-- Exact `+∞` limit of the moduli space metric (line 209): `moduliMetric a → 4 * π` as
`a → +∞`. -/
theorem tendsto_moduliMetric_atTop :
    Tendsto moduliMetric atTop (𝓝 (4 * Real.pi)) := by
  let L2 : ℝ := Real.log 2
  let bound : ℝ → ℝ := fun y ↦
    (1 + y ^ 2)⁻¹ ^ 2 + (1 + (y + L2) ^ 2)⁻¹ ^ 2 +
      (Icc (-L2) 0).indicator (fun _ ↦ (1 : ℝ)) y
  have hbound_int : Integrable bound :=
    (integrable_inv_one_add_sq_sq.add (integrable_inv_one_add_sq_sq.comp_add_right L2)).add
      (((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc (a := -L2)
        (b := 0)).integrable_indicator measurableSet_Icc)
  let F : ℝ → ℝ → ℝ := fun a y ↦
    if -(a + L2) < y then (1 + (Real.log (Real.cosh (y + a + L2)) - a) ^ 2)⁻¹ ^ 2 else 0
  have hmeas : ∀ a : ℝ, AEStronglyMeasurable (F a) volume := fun a ↦ by
    have hlog : Continuous fun y : ℝ ↦ Real.log (Real.cosh (y + a + L2)) - a :=
      ((Real.continuous_cosh.comp ((continuous_id.add continuous_const).add continuous_const)).log
        fun y ↦ (Real.cosh_pos _).ne').sub continuous_const
    have hcont := ((continuous_const.add (hlog.pow 2)).inv₀ fun y ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne').pow 2
    exact (Measurable.ite (measurableSet_Ioi.preimage measurable_id)
      hcont.measurable measurable_const).aestronglyMeasurable
  have hF_bound : ∀ a : ℝ, ∀ᵐ y ∂volume, ‖F a y‖ ≤ bound y := fun a ↦
    Eventually.of_forall fun y ↦ by
      have h_nn : 0 ≤ (1 + y ^ 2)⁻¹ ^ 2 ∧ 0 ≤ (1 + (y + L2) ^ 2)⁻¹ ^ 2 ∧
          0 ≤ (Icc (-L2) 0).indicator (fun _ ↦ (1 : ℝ)) y :=
        ⟨by positivity, by positivity, indicator_nonneg (fun _ _ ↦ zero_le_one) y⟩
      rw [Real.norm_eq_abs]; dsimp [F]
      split_ifs with hy
      · rw [abs_of_nonneg (by positivity)]
        have hrew : Real.log (Real.cosh (y + a + L2)) - a =
            y + Real.log (1 + Real.exp (-2 * (y + a + L2))) := by
          rw [log_cosh_eq_self_sub_log_two_add]; dsimp [L2]; ring
        let Δ : ℝ := Real.log (1 + Real.exp (-2 * (y + a + L2)))
        have hΔ_pos : 0 < Δ := Real.log_pos (by linarith [Real.exp_pos (-2 * (y + a + L2))])
        have hΔ_le : Δ ≤ L2 := Real.log_le_log (by positivity)
          (by linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * (y + a + L2) ≤ 0)])
        rw [hrew]; change (1 + (y + Δ) ^ 2)⁻¹ ^ 2 ≤ bound y; dsimp [bound]
        rcases le_or_gt 0 y with hy0 | hy0
        · have hpow := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
            (by nlinarith : 1 + y ^ 2 ≤ 1 + (y + Δ) ^ 2)) 2
          linarith
        · rcases le_or_gt y (-L2) with hyL | hyL
          · have hpow := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
              (by nlinarith : 1 + (y + L2) ^ 2 ≤ 1 + (y + Δ) ^ 2)) 2
            linarith
          · have hind : (Icc (-L2) 0).indicator (fun _ ↦ (1 : ℝ)) y = 1 :=
              indicator_of_mem (⟨hyL.le, hy0.le⟩ : y ∈ Icc (-L2) 0) _
            have h1 : (1 + (y + Δ) ^ 2)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
              (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
            linarith
      · rw [abs_zero]; dsimp [bound]; linarith
  have hlim : ∀ᵐ y ∂volume, Tendsto (fun a ↦ F a y) atTop (𝓝 ((1 + y ^ 2)⁻¹ ^ 2)) :=
    Eventually.of_forall fun y ↦ by
      have hev : ∀ᶠ a in atTop,
          F a y = (1 + (y + Real.log (1 + Real.exp (-2 * (y + a + L2)))) ^ 2)⁻¹ ^ 2 := by
        filter_upwards [eventually_gt_atTop (-y - L2)] with a ha
        dsimp [F]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : -(a + L2) < y) h),
          log_cosh_eq_self_sub_log_two_add]
        congr 3; dsimp [L2]; ring
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      have hexp_lim : Tendsto (fun a ↦ Real.exp (-2 * (y + a + L2))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦ ?_)
        filter_upwards [eventually_ge_atTop (-(b / 2) - y - L2)] with a ha; linarith
      have hlog_lim : Tendsto (fun a ↦ Real.log (1 + Real.exp (-2 * (y + a + L2)))) atTop (𝓝 0) :=
        by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_lim).log (by norm_num)
      have hval := (((tendsto_const_nhds (x := y)).add hlog_lim).pow 2).const_add 1
      simpa using (hval.inv₀ (by positivity : 1 + (y + 0) ^ 2 ≠ 0)).pow 2
  have hint_lim := tendsto_integral_filter_of_dominated_convergence (F := F) bound
    (Eventually.of_forall hmeas) (Eventually.of_forall hF_bound) hbound_int hlim
  have hmod_eq : ∀ a : ℝ, moduliMetric a = 8 * ∫ y : ℝ, F a y := fun a ↦ by
    rw [moduliMetric_eq_eight_mul_integral_Ioi a, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ (a + L2)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp [F]
    split_ifs with hy
    · rw [indicator_of_mem (by simpa [mem_Ioi] using by linarith : y + (a + L2) ∈ Ioi (0 : ℝ)),
        add_assoc]
    · rw [indicator_of_notMem
        (by simpa [mem_Ioi] using by linarith : y + (a + L2) ∉ Ioi (0 : ℝ))]
  have h8 := (hint_lim.const_mul 8).congr fun a ↦ (hmod_eq a).symm
  rw [integral_inv_one_add_sq_sq, show 8 * (Real.pi / 2) = 4 * Real.pi by ring] at h8
  exact h8

private theorem integrableOn_Ioi_add_half_rpow_neg_four :
    IntegrableOn (fun y : ℝ ↦ (y + 1 / 2) ^ (-4 : ℝ)) (Ioi 0) volume := by
  have hcomp := ((measurePreserving_add_right volume (1 / 2 : ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.addRight (1 / 2 : ℝ)).measurableEmbedding).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1 / 2))
  rwa [show (fun y : ℝ ↦ y + 1 / 2) ⁻¹' Ioi (1 / 2 : ℝ) = Ioi (0 : ℝ) by ext y; simp] at hcomp

private theorem integral_Ioi_add_one_rpow_neg_four :
    ∫ y in Ioi (0 : ℝ), (y + 1) ^ (-4 : ℝ) = (1 / 3 : ℝ) := by
  have hcomp := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding (fun u : ℝ ↦ u ^ (-4 : ℝ))
    (Ioi (1 : ℝ))
  rw [show (fun y : ℝ ↦ y + 1) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) by ext y; simp] at hcomp
  rw [hcomp, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]; norm_num

private theorem inv_sq_sq_eq_rpow_neg_four {u : ℝ} (hu : 0 < u) :
    ((u ^ 2)⁻¹) ^ 2 = u ^ (-4 : ℝ) := by
  rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu.le, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hu.le]
  norm_num

/-- Exact sharp asymptotic rate as `a → -∞`: `(-a)^3 * moduliMetric a → 8 / 3`. -/
theorem tendsto_neg_cube_mul_moduliMetric_atBot :
    Tendsto (fun a : ℝ ↦ (-a) ^ 3 * moduliMetric a) atBot (𝓝 (8 / 3 : ℝ)) := by
  suffices h : Tendsto (fun R : ℝ ↦ R ^ 3 * moduliMetric (-R)) atTop (𝓝 (8 / 3 : ℝ)) by
    simpa only [Function.comp_def, neg_neg] using h.comp tendsto_neg_atBot_atTop
  let G : ℝ → ℝ → ℝ := fun R y ↦ (1 / R ^ 2 + (Real.log (Real.cosh (R * y)) / R + 1) ^ 2)⁻¹ ^ 2
  have hrew : ∀ᶠ R in atTop, R ^ 3 * moduliMetric (-R) = 8 * ∫ y in Ioi (0 : ℝ), G R y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [moduliMetric_eq_eight_mul_integral_Ioi (-R)]
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ (1 + (Real.log (Real.cosh x) - -R) ^ 2)⁻¹ ^ 2) 0 hR
    simp only [mul_zero, smul_eq_mul, sub_neg_eq_add] at hscale
    have hmul : ∫ x in Ioi (0 : ℝ), (1 + (Real.log (Real.cosh x) - -R) ^ 2)⁻¹ ^ 2 =
        R * ∫ y in Ioi (0 : ℝ), (1 + (Real.log (Real.cosh (R * y)) + R) ^ 2)⁻¹ ^ 2 := by
      simp only [sub_neg_eq_add]
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    rw [hmul, show R ^ 3 * (8 * (R * ∫ y in Ioi (0 : ℝ),
        (1 + (Real.log (Real.cosh (R * y)) + R) ^ 2)⁻¹ ^ 2)) =
        8 * (R ^ 4 * ∫ y in Ioi (0 : ℝ),
          (1 + (Real.log (Real.cosh (R * y)) + R) ^ 2)⁻¹ ^ 2) by ring, ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_; dsimp [G]
    have hden : 1 + (Real.log (Real.cosh (R * y)) + R) ^ 2 ≠ 0 := by positivity
    rw [show 1 / R ^ 2 + (Real.log (Real.cosh (R * y)) / R + 1) ^ 2 =
      (1 + (Real.log (Real.cosh (R * y)) + R) ^ 2) / R ^ 2 by field_simp [hR.ne'],
      inv_div, div_pow, ← pow_mul]
    field_simp [hR.ne', hden]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hmeas : ∀ᶠ R in atTop, AEStronglyMeasurable (G R) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun R ↦ by
      have hlog : Continuous fun y : ℝ ↦ Real.log (Real.cosh (R * y)) / R + 1 :=
        (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
          fun y ↦ (Real.cosh_pos _).ne').div_const R).add continuous_const
      refine ((continuous_const.add (hlog.pow 2)).inv₀ fun y ↦ ?_).pow 2 |>.aestronglyMeasurable
      rcases eq_or_ne R 0 with rfl | hR <;>
        [norm_num; exact (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne']
  have hbound : ∀ᶠ R in atTop, ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖G R y‖ ≤ (y + 1 / 2) ^ (-4 : ℝ) := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * Real.log 2))] with R hR
    have hR_pos : 0 < R := by linarith [le_max_left (1 : ℝ) (2 * Real.log 2)]
    have hR_log : 2 * Real.log 2 ≤ R := le_trans (le_max_right _ _) hR
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ ?_)
    have hy_pos : 0 < y := hy
    rw [Real.norm_of_nonneg (by dsimp [G]; positivity)]; dsimp [G]
    have hlog := Real.abs_sub_log_two_le_log_cosh (R * y)
    rw [abs_of_pos (mul_pos hR_pos hy_pos)] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hR_pos.le
    rw [sub_div, mul_div_cancel_left₀ y hR_pos.ne'] at hdiv
    have hlog2R : Real.log 2 / R ≤ 1 / 2 :=
      (div_le_div_iff₀ hR_pos (by norm_num)).mpr (by linarith)
    have hy2 : 0 < y + 1 / 2 := by positivity
    have hlin : y + 1 / 2 ≤ Real.log (Real.cosh (R * y)) / R + 1 := by linarith
    have hsq : (y + 1 / 2) ^ 2 ≤ 1 / R ^ 2 + (Real.log (Real.cosh (R * y)) / R + 1) ^ 2 := by
      have hsq1 := pow_le_pow_left₀ hy2.le hlin 2
      linarith [show (0 : ℝ) ≤ 1 / R ^ 2 by positivity]
    have hpow := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hsq) 2
    rwa [inv_sq_sq_eq_rpow_neg_four hy2] at hpow
  have hlim : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun R ↦ G R y) atTop (𝓝 ((y + 1) ^ (-4 : ℝ))) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ by
      have hy_pos : 0 < y := hy
      have hlog_div : Tendsto (fun R : ℝ ↦ Real.log (Real.cosh (R * y)) / R) atTop (𝓝 y) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun R : ℝ ↦ y - Real.log 2 / R) (h := fun _ : ℝ ↦ y) ?_ tendsto_const_nhds ?_ ?_
        · simpa using (tendsto_const_nhds (x := y)).sub (tendsto_const_nhds.div_atTop tendsto_id)
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          have h1 := Real.abs_sub_log_two_le_log_cosh (R * y)
          rw [abs_of_pos (mul_pos hR hy_pos)] at h1
          have h2 := div_le_div_of_nonneg_right h1 hR.le
          rwa [sub_div, mul_div_cancel_left₀ y hR.ne'] at h2
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          exact (div_le_iff₀ hR).mpr
            (by linarith [log_cosh_le_self_of_nonneg (mul_pos hR hy_pos).le])
      have hR2 : Tendsto (fun R : ℝ ↦ 1 / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hG := ((hR2.add ((hlog_div.add tendsto_const_nhds).pow 2)).inv₀
        (by positivity : 0 + (y + 1) ^ 2 ≠ 0)).pow 2
      rwa [zero_add, inv_sq_sq_eq_rpow_neg_four (by positivity : 0 < y + 1)] at hG)
  have hint := tendsto_integral_filter_of_dominated_convergence (F := G)
    (fun y : ℝ ↦ (y + 1 / 2) ^ (-4 : ℝ)) hmeas hbound integrableOn_Ioi_add_half_rpow_neg_four hlim
  have h8 := hint.const_mul 8
  rw [integral_Ioi_add_one_rpow_neg_four] at h8
  convert h8 using 2; norm_num

private theorem zpow_neg_three (x : ℝ) : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]

/-- Limit of `moduliMetric a` as `a → -∞` (line 209): `moduliMetric a → 0`. -/
theorem tendsto_moduliMetric_atBot : Tendsto moduliMetric atBot (𝓝 0) := by
  have hev : ∀ᶠ a in atBot, moduliMetric a = ((-a) ^ 3 * moduliMetric a) / (-a) ^ 3 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
    rw [mul_comm ((-a) ^ 3), mul_div_cancel_right₀ _ (pow_ne_zero 3 (neg_pos.mpr ha).ne')]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  simpa using tendsto_neg_cube_mul_moduliMetric_atBot.div_atTop
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop)

/-- Sharp repaired relative asymptotic `moduliMetric a / ((8 / 3) * (-a)^(-3)) → 1` as
`a → -∞`. -/
theorem tendsto_moduliMetric_div_repaired_atBot :
    Tendsto (fun a : ℝ ↦ moduliMetric a / ((8 / 3 : ℝ) * (-a) ^ (-3 : ℤ))) atBot (𝓝 1) := by
  have hev : ∀ᶠ a in atBot,
      moduliMetric a / ((8 / 3 : ℝ) * (-a) ^ (-3 : ℤ)) =
        ((-a) ^ 3 * moduliMetric a) / (8 / 3 : ℝ) := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
    rw [zpow_neg_three]; field_simp [(neg_pos.mpr ha).ne']
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  simpa using tendsto_neg_cube_mul_moduliMetric_atBot.div_const (8 / 3 : ℝ)

/-- Repaired CCM kinetic energy asymptotic ratio as `a → -∞` for `da ≠ 0`. -/
theorem tendsto_ccmKinetic_div_repaired_atBot {da : ℝ} (hda : da ≠ 0) :
    Tendsto (fun a : ℝ ↦
      ((1 / 2 : ℝ) * moduliMetric a * da ^ 2) / ((4 / 3 : ℝ) * da ^ 2 / (-a) ^ 3))
      atBot (𝓝 1) := by
  have heq : (fun a : ℝ ↦
      ((1 / 2 : ℝ) * moduliMetric a * da ^ 2) / ((4 / 3 : ℝ) * da ^ 2 / (-a) ^ 3)) =
      fun a ↦ moduliMetric a / ((8 / 3 : ℝ) * (-a) ^ (-3 : ℤ)) := by
    funext a; rw [zpow_neg_three]; field_simp [hda]; ring
  rw [heq]; exact tendsto_moduliMetric_div_repaired_atBot

/-- Counterexample witness for line 231 and Eq. (20) (`moduli_space_with_boundary.tex:231–233`,
`arXiv:2210.09068v1`): the paper prints `g(a) ≈ (8 / 3) * a ^ (-3)` and
`L[a] ≈ 4 * \dot{a}^2 / (3 * a^3)` as `a → -∞`. For every `a < 0`, `(8 / 3) * a^(-3) < 0`
whereas `0 < moduliMetric a`, the printed kinetic term is negative while `(1/2) g(a) da^2 > 0`,
`a^3 * moduliMetric a` tends to `-(8 / 3)` (not `8 / 3`), and the ratio to `(8 / 3) * a^(-3)`
tends to `-1` (not `1`). -/
theorem erratum_moduliMetric_asymp_sign :
    (∀ a : ℝ, a < 0 → (8 / 3 : ℝ) * a ^ (-3 : ℤ) < 0 ∧ 0 < moduliMetric a) ∧
      (∀ a da : ℝ, a < 0 → da ≠ 0 →
        (4 / 3 : ℝ) * da ^ 2 * a ^ (-3 : ℤ) < 0 ∧ 0 < (1 / 2 : ℝ) * moduliMetric a * da ^ 2) ∧
      ¬ Tendsto (fun a : ℝ ↦ a ^ 3 * moduliMetric a) atBot (𝓝 (8 / 3 : ℝ)) ∧
      Tendsto (fun a : ℝ ↦ a ^ 3 * moduliMetric a) atBot (𝓝 (-(8 / 3 : ℝ))) ∧
      Tendsto (fun a : ℝ ↦ moduliMetric a / ((8 / 3 : ℝ) * a ^ (-3 : ℤ))) atBot (𝓝 (-1)) := by
  have hz3 : ∀ a : ℝ, a < 0 → a ^ (-3 : ℤ) < 0 := fun a ha ↦ by
    rw [zpow_neg_three, inv_lt_zero]; exact (by decide : Odd 3).pow_neg ha
  have hneg_cube : Tendsto (fun a : ℝ ↦ a ^ 3 * moduliMetric a) atBot (𝓝 (-(8 / 3 : ℝ))) := by
    rw [show (fun a : ℝ ↦ a ^ 3 * moduliMetric a) = fun a ↦ -((-a) ^ 3 * moduliMetric a) from
      funext fun a ↦ by ring]
    exact tendsto_neg_cube_mul_moduliMetric_atBot.neg
  have hdiv_neg : Tendsto (fun a : ℝ ↦ moduliMetric a / ((8 / 3 : ℝ) * a ^ (-3 : ℤ)))
      atBot (𝓝 (-1)) := by
    have hev : ∀ᶠ a in atBot,
        moduliMetric a / ((8 / 3 : ℝ) * a ^ (-3 : ℤ)) =
          (a ^ 3 * moduliMetric a) / (8 / 3 : ℝ) := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
      rw [zpow_neg_three]; field_simp [ha.ne]
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    convert hneg_cube.div_const (8 / 3 : ℝ) using 2; norm_num
  refine ⟨fun a ha ↦ ⟨by nlinarith [hz3 a ha], moduliMetric_pos a⟩,
    fun a da ha hda ↦ ⟨by nlinarith [hz3 a ha, sq_pos_of_ne_zero hda],
      mul_pos (mul_pos (by norm_num) (moduliMetric_pos a)) (sq_pos_of_ne_zero hda)⟩,
    ?_, hneg_cube, hdiv_neg⟩
  intro hfalse
  have heq := tendsto_nhds_unique hneg_cube hfalse
  norm_num at heq

/-! ### Part 3: Finite `L²` Distance to the Boundary Vacuum `2 * π` (Eqs. (18)–(19)) -/

/-- Squared `L²` distance between two real-valued field configurations on `ℝ` (Eq. (18)). -/
noncomputable def l2DistanceSq (φ₁ φ₂ : ℝ → ℝ) : ℝ := ∫ x : ℝ, (φ₁ x - φ₂ x) ^ 2

theorem l2DistanceSq_def : l2DistanceSq = fun φ₁ φ₂ ↦ ∫ x : ℝ, (φ₁ x - φ₂ x) ^ 2 := by rfl

theorem l2DistanceSq_apply (φ₁ φ₂ : ℝ → ℝ) :
    l2DistanceSq φ₁ φ₂ = ∫ x : ℝ, (φ₁ x - φ₂ x) ^ 2 := by rfl

/-- Exact algebraic difference `phiAKK x a - 2 * π = -(π - 2 * arctan (log (cosh x) - a))`. -/
theorem phiAKK_sub_two_pi_eq (x a : ℝ) :
    phiAKK x a - 2 * Real.pi = -(Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) := by
  rw [phiAKK_apply]; ring

/-- Squared deviation identity `(phiAKK x a - 2 * π)^2 = (π - 2 * arctan (log (cosh x) - a))^2`
connecting Eq. (18) and Eq. (19). -/
theorem phiAKK_sub_two_pi_sq_eq (x a : ℝ) :
    (phiAKK x a - 2 * Real.pi) ^ 2 =
      (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2 := by
  rw [phiAKK_sub_two_pi_eq, neg_sq]

/-- Integrability of `(phiAKK x a - 2 * π)^2` on `ℝ` (Eq. (19)). -/
theorem integrable_phiAKK_sub_two_pi_sq (a : ℝ) :
    Integrable (fun x : ℝ ↦ (phiAKK x a - 2 * Real.pi) ^ 2) := by
  let B : ℝ := max 1 (2 * (Real.log 2 + |a|) + 1)
  let C : ℝ := max ((2 * Real.pi) ^ 2 * (1 + B ^ 2)) 32
  have hcont : Continuous fun x : ℝ ↦ (phiAKK x a - 2 * Real.pi) ^ 2 :=
    ((contDiff_phiAKK.continuous.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const).pow 2
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_or_gt |x| B with hx | hx
  · have hlt := phiAKK_lt_two_pi x a
    have hpos := phiAKK_pos x a
    have habs : |phiAKK x a - 2 * Real.pi| ≤ 2 * Real.pi := by
      rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
    have hsq_le : (phiAKK x a - 2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
      nlinarith [sq_abs (phiAKK x a - 2 * Real.pi), abs_nonneg (phiAKK x a - 2 * Real.pi)]
    have h1 : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + B ^ 2) * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs x, abs_nonneg x]) (sq_nonneg _)
    exact hsq_le.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hlog := Real.abs_sub_log_two_le_log_cosh x
    have hlin : |x| / 2 ≤ Real.log (Real.cosh x) - a := by
      linarith [le_abs_self a, le_max_right (1 : ℝ) (2 * (Real.log 2 + |a|) + 1)]
    have hB1 : 1 ≤ B := le_max_left _ _
    have hu_pos : 0 < Real.log (Real.cosh x) - a := by linarith
    have hxne : x ≠ 0 := abs_pos.mp (by linarith)
    have hdiff_le : Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a) ≤ 2 * (2 / |x|) := by
      have h1div : 1 / (Real.log (Real.cosh x) - a) ≤ 2 / |x| :=
        (div_le_div_iff₀ hu_pos (by positivity)).mpr (by linarith)
      linarith [Real.pi_div_two_sub_arctan_le_one_div hu_pos]
    have hdiff_nn : 0 ≤ Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a) := by
      linarith [Real.arctan_lt_pi_div_two (Real.log (Real.cosh x) - a)]
    rw [phiAKK_sub_two_pi_sq_eq]
    have hsq1 : (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2 ≤ 16 / x ^ 2 := by
      have h := pow_le_pow_left₀ hdiff_nn hdiff_le 2
      rwa [mul_pow, div_pow, sq_abs, show (2 : ℝ) ^ 2 * (2 ^ 2 / x ^ 2) = 16 / x ^ 2 by ring] at h
    have h32 : 16 / x ^ 2 ≤ 32 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_ne_zero hxne) (by positivity)]
      nlinarith [show (1 : ℝ) ≤ x ^ 2 by nlinarith [sq_abs x]]
    exact hsq1.trans (h32.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Explicit Eq. (19) integrability form:
`∫ (π - 2 * arctan (log (cosh x) - a))^2 dx < ∞`. -/
theorem integrable_pi_sub_two_arctan_log_cosh_sq (a : ℝ) :
    Integrable (fun x : ℝ ↦ (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2) := by
  rw [show (fun x : ℝ ↦ (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2) =
    fun x ↦ (phiAKK x a - 2 * Real.pi) ^ 2 from funext fun x ↦ (phiAKK_sub_two_pi_sq_eq x a).symm]
  exact integrable_phiAKK_sub_two_pi_sq a

/-- Every `phiAKK · a` is at finite `L²` distance from the boundary vacuum `2 * π`. -/
theorem memLp_phiAKK_sub_two_pi (a : ℝ) :
    MemLp (fun x : ℝ ↦ phiAKK x a - 2 * Real.pi) 2 volume := by
  have hsub : Continuous fun x : ℝ ↦ phiAKK x a - 2 * Real.pi :=
    (contDiff_phiAKK.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  rw [memLp_two_iff_integrable_sq hsub.aestronglyMeasurable]
  exact integrable_phiAKK_sub_two_pi_sq a

/-- Strictly positive squared `L²` distance between `phiAKK · a` and the boundary vacuum `2 * π`
for every `a : ℝ`. -/
theorem l2DistanceSq_phiAKK_pos (a : ℝ) :
    0 < l2DistanceSq (fun x ↦ phiAKK x a) (fun _ ↦ 2 * Real.pi) := by
  rw [l2DistanceSq_apply]
  have hcont : Continuous fun x : ℝ ↦ (phiAKK x a - 2 * Real.pi) ^ 2 :=
    ((contDiff_phiAKK.continuous.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const).pow 2
  exact integral_pos_of_integrable_nonneg_ne_zero hcont (integrable_phiAKK_sub_two_pi_sq a)
    (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr (phiAKK_lt_two_pi 0 a).ne))

private theorem tendsto_arctan_div_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arctan 0)
  refine hslope.congr' (Eventually.of_forall fun u ↦ ?_)
  simp [slope_def_field, Real.arctan_zero]

/-- Exact tail rate as `x → +∞` (line 229):
`x^2 * (π - 2 * arctan (log (cosh x) - a))^2 → 4`. -/
theorem tendsto_sq_mul_pi_sub_two_arctan_sq_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2)
      atTop (𝓝 4) := by
  have hu_top : Tendsto (fun x : ℝ ↦ Real.log (Real.cosh x) - a) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -(Real.log 2 + a))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have h := Real.abs_sub_log_two_le_log_cosh x; rw [abs_of_nonneg hx] at h
    change x + -(Real.log 2 + a) ≤ Real.log (Real.cosh x) - a; linarith
  have hdiv : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ 1 - c / x) atTop (𝓝 1) := fun c ↦ by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hu_div_x : Tendsto (fun x : ℝ ↦ (Real.log (Real.cosh x) - a) / x) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hdiv (Real.log 2 + a)) (hdiv a) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h := Real.abs_sub_log_two_le_log_cosh x; rw [abs_of_pos hx] at h
      rw [show 1 - (Real.log 2 + a) / x = (x - (Real.log 2 + a)) / x by field_simp [hx.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [show 1 - a / x = (x - a) / x by field_simp [hx.ne']]
      exact div_le_div_of_nonneg_right (by linarith [log_cosh_le_self_of_nonneg hx.le]) hx.le
  have hx_div_u : Tendsto (fun x : ℝ ↦ x / (Real.log (Real.cosh x) - a)) atTop (𝓝 1) := by
    have hinv := hu_div_x.inv₀ one_ne_zero; rw [inv_one] at hinv
    exact hinv.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by rw [inv_div])
  have hinv_u : Tendsto (fun x : ℝ ↦ (Real.log (Real.cosh x) - a)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp hu_top)
      ((tendsto_atTop.mp hu_top 1).mono fun _ h ↦ inv_ne_zero (by linarith))
  have hlin : Tendsto
      (fun x : ℝ ↦ x * (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)))
      atTop (𝓝 2) := by
    have hprod := (hx_div_u.const_mul (2 : ℝ)).mul (tendsto_arctan_div_nhdsNE_zero.comp hinv_u)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ((tendsto_atTop.mp hu_top 1).mono fun x hx ↦ ?_)
    have hu_pos : 0 < Real.log (Real.cosh x) - a := by linarith
    have hsub : Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a) =
        2 * Real.arctan (Real.log (Real.cosh x) - a)⁻¹ := by
      linarith [Real.arctan_inv_of_pos hu_pos]
    dsimp only [Function.comp_apply]; rw [hsub]; field_simp [hu_pos.ne']
  convert hlin.pow 2 using 2 <;> [ring; norm_num]

/-- Exact tail rate as `x → -∞` (line 229) and `phiAKK` forms. -/
theorem tendsto_sq_mul_pi_sub_two_arctan_sq_atBot (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2)
      atBot (𝓝 4) := by
  rw [show (fun x : ℝ ↦ x ^ 2 * (Real.pi - 2 * Real.arctan (Real.log (Real.cosh x) - a)) ^ 2) =
    fun x ↦ (-x) ^ 2 * (Real.pi - 2 * Real.arctan (Real.log (Real.cosh (-x)) - a)) ^ 2 from
    funext fun x ↦ by simp [Real.cosh_neg]]
  exact (tendsto_sq_mul_pi_sub_two_arctan_sq_atTop a).comp tendsto_neg_atBot_atTop

theorem tendsto_sq_mul_phiAKK_sub_two_pi_sq_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * (phiAKK x a - 2 * Real.pi) ^ 2) atTop (𝓝 4) := by
  simp_rw [phiAKK_sub_two_pi_sq_eq]; exact tendsto_sq_mul_pi_sub_two_arctan_sq_atTop a

theorem tendsto_sq_mul_phiAKK_sub_two_pi_sq_atBot (a : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ 2 * (phiAKK x a - 2 * Real.pi) ^ 2) atBot (𝓝 4) := by
  simp_rw [phiAKK_sub_two_pi_sq_eq]; exact tendsto_sq_mul_pi_sub_two_arctan_sq_atBot a

/-- The squared `L²` distance from `phiAKK · a` to the boundary vacuum `2 * π` tends to `0` as
`a → -∞`. -/
theorem tendsto_l2DistanceSq_phiAKK_two_pi_atBot :
    Tendsto (fun a : ℝ ↦ l2DistanceSq (fun x ↦ phiAKK x a) (fun _ ↦ 2 * Real.pi))
      atBot (𝓝 0) := by
  simp_rw [l2DistanceSq_def]
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun a x ↦ (phiAKK x a - 2 * Real.pi) ^ 2) (l := atBot)
    (fun x ↦ (phiAKK x 0 - 2 * Real.pi) ^ 2)
    (Eventually.of_forall fun a ↦
      (((contDiff_phiAKK.continuous.comp (continuous_id.prodMk continuous_const)).sub
        continuous_const).pow 2).aestronglyMeasurable)
    ((eventually_le_atBot (0 : ℝ)).mono fun a ha ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), sub_sq_comm (phiAKK x a), sub_sq_comm (phiAKK x 0)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (phiAKK_lt_two_pi x a).le)
        (by linarith [(strictAnti_phiAKK_right x).antitone ha]) 2)
    (integrable_phiAKK_sub_two_pi_sq 0)
    (Eventually.of_forall fun x ↦ by
      have harg : Tendsto (fun a : ℝ ↦ Real.log (Real.cosh x) - a) atBot atTop := by
        simpa [sub_eq_add_neg] using
          (tendsto_atTop_add_const_left atBot (Real.log (Real.cosh x)) tendsto_neg_atBot_atTop)
      have harc := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
      have hsq := (tendsto_const_nhds (x := Real.pi).sub (harc.const_mul 2)).pow 2
      rw [show (Real.pi - 2 * (Real.pi / 2)) ^ 2 = 0 by ring] at hsq
      simpa only [Function.comp_apply, phiAKK_sub_two_pi_sq_eq] using hsq)
  simpa only [integral_zero] using h

end Papers.arxiv_2210_09068
