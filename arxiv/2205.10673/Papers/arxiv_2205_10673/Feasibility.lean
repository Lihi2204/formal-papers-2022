module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v1),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10673.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizon Bounds and Piecewise-Extremal Braking on Finite Roadways

This module formalizes, under standard Lean axioms, the finite-roadway final-horizon bounds and
piecewise-extremal braking envelope for mixed-traffic platoon formation in `arXiv:2205.10673v1`.

## Main declarations

* **Switching quantities and horizon bound formulas**:
  `switchingDuration`, `switchingDistance`, `horizonLowerBound`, `horizonUpperShort`,
  `horizonUpperLong`, `horizonUpperLongLiteral`, `horizonUpperBound`, and
  `horizonUpperBoundLiteral`, with positivity, quadratic root identities, boundary agreement at
  `L = switchingDistance`, and ordering `horizonLowerBound ≤ horizonUpperBound`.
* **Piecewise-extremal braking control and trajectory**:
  `piecewiseBrakingFeedback`, `piecewiseBrakingSpeed`, `piecewiseBrakingPos`, and
  `piecewiseBrakingControl`, proving double-integrator trajectory validity
  (`isVehicleTrajectoryOn_piecewiseBraking`), state/control constraint satisfaction, and the
  lower-envelope comparison theorem against arbitrary admissible trajectories
  (`piecewiseBraking_le_of_trajectory`).
* **Final-horizon feasibility bounds, tightness, and source discrepancy**:
  `piecewiseBrakingPos_at_horizonUpperShort`, `piecewiseBrakingPos_at_horizonUpperLong`,
  `piecewiseBraking_attains_horizonUpperBound`, `strictMonoOn_piecewiseBrakingPos`,
  `exists_cruise_attaining_horizonLowerBound`, `finalTime_mem_Icc_horizonBounds_general`,
  `finalTime_mem_Icc_horizonBounds`, `IsPlatoonControlSolution.finalTime_mem_Icc_horizonBounds`,
  `finalTime_mem_Icc_of_lt_switchingDistance`, and `counterexample_lemma1_literal_tau2`.

## Source correspondence

* `main.tex`, and `\label{eq:time_feasibility}`: `switchingDuration`,
  `switchingDistance`, `horizonLowerBound`, `horizonUpperShort`, `horizonUpperLong`,
  `horizonUpperLongLiteral`, `horizonUpperBound`, `horizonUpperBoundLiteral`,
  `exists_cruise_attaining_horizonLowerBound`, `piecewiseBraking_attains_horizonUpperBound`,
  `finalTime_mem_Icc_horizonBounds_general`, `finalTime_mem_Icc_horizonBounds`,
  `IsPlatoonControlSolution.finalTime_mem_Icc_horizonBounds`,
  `finalTime_mem_Icc_of_lt_switchingDistance`.
* `main.tex`, `\label{eq:piecewise_control}`:
  `piecewiseBrakingFeedback`, `piecewiseBrakingSpeed`, `piecewiseBrakingPos`,
  `piecewiseBrakingControl`, `isVehicleTrajectoryOn_piecewiseBraking`,
  `piecewiseBraking_bounds`, `piecewiseBraking_le_of_trajectory`,
  `strictMonoOn_piecewiseBrakingPos`.

## Formalization Notes

* **Statement discrepancy in Lemma 1 (`arXiv:2205.10673v1`)**: In Case (b) (`L > L_s`), the
  proof states
  `\tau_2 = (t^s - t^0) + (L - L_s) / v_{\min}`, which requires `v_{\min} > 0` and expands to
  `L / v_{\min} + (v_{\min} - v_1(t^0)) / u_{\min} -`
  `(v_{\min}^2 - v_1^2(t^0)) / (2 u_{\min} v_{\min})`.
  The displayed formula for `\tau_2` omits `L / v_{\min}`, leaving the negative value
  `(v_1(t^0) - v_{\min})^2 / (2 u_{\min} v_{\min}) < 0` when `u_{\min} < 0 < v_{\min} < v_1(t^0)`.
  See `horizonUpperLong`, `horizonUpperLongLiteral_neg`, and `counterexample_lemma1_literal_tau2`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10673

/-! ### 1. Switching Quantities and Horizon Bound Formulas -/

/-- Braking duration `\tau_s = (v_{\min} - v_0) / u_{\min}` from initial speed `v₀` to minimum
speed `vMin` under constant acceleration `uMin`. -/
noncomputable def switchingDuration (vMin v₀ uMin : ℝ) : ℝ := (vMin - v₀) / uMin

theorem switchingDuration_def (vMin v₀ uMin : ℝ) :
    switchingDuration vMin v₀ uMin = (vMin - v₀) / uMin := rfl

@[simp, grind =]
theorem switchingDuration_self (v₀ uMin : ℝ) : switchingDuration v₀ v₀ uMin = 0 := by
  simp [switchingDuration]

/-- Nonnegativity of `switchingDuration` when `uMin < 0` and `vMin ≤ v₀`. -/
theorem switchingDuration_nonneg {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hv : vMin ≤ v₀) :
    0 ≤ switchingDuration vMin v₀ uMin :=
  div_nonneg_of_nonpos (sub_nonpos.mpr hv) hu.le

/-- Strict positivity of `switchingDuration` when `uMin < 0` and `vMin < v₀`. -/
theorem switchingDuration_pos {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hv : vMin < v₀) :
    0 < switchingDuration vMin v₀ uMin :=
  div_pos_of_neg_of_neg (sub_neg.mpr hv) hu

theorem add_mul_switchingDuration (vMin v₀ : ℝ) {uMin : ℝ} (hu : uMin ≠ 0) :
    v₀ + uMin * switchingDuration vMin v₀ uMin = vMin := by
  rw [switchingDuration_def, mul_div_cancel₀ _ hu]; ring

/-- Braking distance `L_s = (v_{\min}^2 - v_0^2) / (2 u_{\min})` traveled while decelerating from
`v₀` to `vMin` at constant rate `uMin`. -/
noncomputable def switchingDistance (vMin v₀ uMin : ℝ) : ℝ := (vMin ^ 2 - v₀ ^ 2) / (2 * uMin)

theorem switchingDistance_def (vMin v₀ uMin : ℝ) :
    switchingDistance vMin v₀ uMin = (vMin ^ 2 - v₀ ^ 2) / (2 * uMin) := rfl

@[simp, grind =]
theorem switchingDistance_self (v₀ uMin : ℝ) : switchingDistance v₀ v₀ uMin = 0 := by
  simp [switchingDistance]

/-- Nonnegativity of `switchingDistance` when `uMin < 0`, `0 ≤ vMin`, and `vMin ≤ v₀`. -/
theorem switchingDistance_nonneg {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hvMin : 0 ≤ vMin)
    (hv : vMin ≤ v₀) : 0 ≤ switchingDistance vMin v₀ uMin := by
  rw [switchingDistance_def]
  exact div_nonneg_of_nonpos (by nlinarith) (by linarith)

/-- Strict positivity of `switchingDistance` when `uMin < 0`, `0 ≤ vMin`, and `vMin < v₀`. -/
theorem switchingDistance_pos {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hvMin : 0 ≤ vMin)
    (hv : vMin < v₀) : 0 < switchingDistance vMin v₀ uMin := by
  rw [switchingDistance_def]
  exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)

/-- Average-speed factorization `L_s = ((v_0 + v_{\min}) / 2) \tau_s`. -/
theorem switchingDistance_eq_avg_mul_duration (vMin v₀ uMin : ℝ) :
    switchingDistance vMin v₀ uMin = ((v₀ + vMin) / 2) * switchingDuration vMin v₀ uMin := by
  rw [switchingDistance_def, switchingDuration_def, div_mul_div_comm]; ring

/-- Quadratic kinematic expansion `L_s = v_0 \tau_s + (1 / 2) u_{\min} \tau_s^2` (`uMin ≠ 0`). -/
theorem switchingDistance_eq_quad {vMin v₀ uMin : ℝ} (hu : uMin ≠ 0) :
    switchingDistance vMin v₀ uMin = v₀ * switchingDuration vMin v₀ uMin +
      (1 / 2) * uMin * (switchingDuration vMin v₀ uMin) ^ 2 := by
  rw [switchingDistance_def, switchingDuration_def]
  field_simp [hu]; ring

/-- Constant-speed cruising lower bound `L / v₀` on the roadway traversal horizon. -/
noncomputable def horizonLowerBound (L v₀ : ℝ) : ℝ := L / v₀

theorem horizonLowerBound_def (L v₀ : ℝ) : horizonLowerBound L v₀ = L / v₀ := rfl

@[simp, grind =]
theorem horizonLowerBound_zero_left (v₀ : ℝ) : horizonLowerBound 0 v₀ = 0 := by
  simp [horizonLowerBound]

theorem horizonLowerBound_pos {L v₀ : ℝ} (hL : 0 < L) (hv₀ : 0 < v₀) :
    0 < horizonLowerBound L v₀ := div_pos hL hv₀

/-- Pre-switch upper horizon bound `\tau_1 = (-v_0 + \sqrt{v_0^2 + 2 u_{\min} L}) / u_{\min}` for
short roadways `L ≤ L_s`. -/
noncomputable def horizonUpperShort (L v₀ uMin : ℝ) : ℝ :=
  (-v₀ + Real.sqrt (v₀ ^ 2 + 2 * uMin * L)) / uMin

theorem horizonUpperShort_def (L v₀ uMin : ℝ) :
    horizonUpperShort L v₀ uMin = (-v₀ + Real.sqrt (v₀ ^ 2 + 2 * uMin * L)) / uMin := rfl

@[simp, grind =]
theorem horizonUpperShort_zero_left {v₀ uMin : ℝ} (hv₀ : 0 ≤ v₀) :
    horizonUpperShort 0 v₀ uMin = 0 := by
  simp [horizonUpperShort, Real.sqrt_sq hv₀]

/-- When `uMin < 0` and `L ≤ switchingDistance vMin v₀ uMin`, the discriminant `v₀^2 + 2 uMin L`
is bounded below by `vMin^2` (hence nonnegative). -/
theorem sq_le_radicand_of_le_switchingDistance {L vMin v₀ uMin : ℝ} (hu : uMin < 0)
    (hL : L ≤ switchingDistance vMin v₀ uMin) : vMin ^ 2 ≤ v₀ ^ 2 + 2 * uMin * L := by
  rw [switchingDistance_def] at hL
  have hmul : 2 * uMin * L ≥ vMin ^ 2 - v₀ ^ 2 := by
    have hneg : 2 * uMin < 0 := by linarith
    have h1 := mul_le_mul_of_nonpos_left hL hneg.le
    rwa [mul_div_cancel₀ _ hneg.ne] at h1
  linarith

/-- Strict discriminant bound `vMin^2 < v₀^2 + 2 uMin L` when `uMin < 0` and
`L < switchingDistance vMin v₀ uMin`. -/
theorem sq_lt_radicand_of_lt_switchingDistance {L vMin v₀ uMin : ℝ} (hu : uMin < 0)
    (hL : L < switchingDistance vMin v₀ uMin) : vMin ^ 2 < v₀ ^ 2 + 2 * uMin * L := by
  rw [switchingDistance_def] at hL
  have hneg : 2 * uMin < 0 := by linarith
  have h1 := mul_lt_mul_of_neg_left hL hneg
  rw [mul_div_cancel₀ _ hneg.ne] at h1
  linarith

/-- Strict positivity of `horizonUpperShort L v₀ uMin` on short roadways `0 < L ≤ L_s`. -/
theorem horizonUpperShort_pos {L vMin v₀ uMin : ℝ} (hu : uMin < 0) (hv₀ : 0 < v₀)
    (hL₀ : 0 < L) (hL : L ≤ switchingDistance vMin v₀ uMin) :
    0 < horizonUpperShort L v₀ uMin := by
  rw [horizonUpperShort_def]
  have hrad : 0 ≤ v₀ ^ 2 + 2 * uMin * L :=
    (sq_nonneg vMin).trans (sq_le_radicand_of_le_switchingDistance hu hL)
  have hlt : Real.sqrt (v₀ ^ 2 + 2 * uMin * L) < Real.sqrt (v₀ ^ 2) :=
    Real.sqrt_lt_sqrt hrad (by nlinarith)
  rw [Real.sqrt_sq hv₀.le] at hlt
  exact div_pos_of_neg_of_neg (by linarith) hu

/-- Upper bound `horizonUpperShort L v₀ uMin ≤ switchingDuration vMin v₀ uMin` when `L ≤ L_s`. -/
theorem horizonUpperShort_le_switchingDuration {L vMin v₀ uMin : ℝ} (hu : uMin < 0)
    (hvMin : 0 ≤ vMin) (hL : L ≤ switchingDistance vMin v₀ uMin) :
    horizonUpperShort L v₀ uMin ≤ switchingDuration vMin v₀ uMin := by
  rw [horizonUpperShort_def, switchingDuration_def]
  have hsqrt : vMin ≤ Real.sqrt (v₀ ^ 2 + 2 * uMin * L) := by
    rw [← Real.sqrt_sq hvMin]
    exact Real.sqrt_le_sqrt (sq_le_radicand_of_le_switchingDistance hu hL)
  exact div_le_div_of_nonpos_of_le hu.le (by linarith)

/-- Strict bound `horizonUpperShort L v₀ uMin < switchingDuration vMin v₀ uMin` when `L < L_s`. -/
theorem horizonUpperShort_lt_switchingDuration {L vMin v₀ uMin : ℝ} (hu : uMin < 0)
    (hvMin : 0 ≤ vMin) (hL : L < switchingDistance vMin v₀ uMin) :
    horizonUpperShort L v₀ uMin < switchingDuration vMin v₀ uMin := by
  rw [horizonUpperShort_def, switchingDuration_def, div_eq_mul_inv, div_eq_mul_inv]
  have hsqrt : vMin < Real.sqrt (v₀ ^ 2 + 2 * uMin * L) := by
    rw [← Real.sqrt_sq hvMin]
    exact Real.sqrt_lt_sqrt (sq_nonneg vMin) (sq_lt_radicand_of_lt_switchingDistance hu hL)
  exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr hu)

/-- Exact quadratic displacement identity `\frac{1}{2} u_{\min} \tau_1^2 + v_0 \tau_1 = L`. -/
theorem quad_horizonUpperShort {L v₀ uMin : ℝ} (hu : uMin ≠ 0)
    (hrad : 0 ≤ v₀ ^ 2 + 2 * uMin * L) :
    (1 / 2) * uMin * (horizonUpperShort L v₀ uMin) ^ 2 + v₀ * horizonUpperShort L v₀ uMin = L := by
  rw [horizonUpperShort_def]
  have hsq : Real.sqrt (v₀ ^ 2 + 2 * uMin * L) ^ 2 = v₀ ^ 2 + 2 * uMin * L := Real.sq_sqrt hrad
  field_simp [hu]
  nlinarith [hsq]

/-- At the switching distance `L = L_s`, `horizonUpperShort` equals `switchingDuration`. -/
theorem horizonUpperShort_switchingDistance {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hvMin : 0 ≤ vMin) :
    horizonUpperShort (switchingDistance vMin v₀ uMin) v₀ uMin =
      switchingDuration vMin v₀ uMin := by
  rw [horizonUpperShort_def, switchingDistance_def, switchingDuration_def]
  have hneg : 2 * uMin ≠ 0 := by linarith
  have hrad : v₀ ^ 2 + 2 * uMin * ((vMin ^ 2 - v₀ ^ 2) / (2 * uMin)) = vMin ^ 2 := by
    rw [mul_div_cancel₀ _ hneg]; ring
  rw [hrad, Real.sqrt_sq hvMin]; ring

/-- Repaired post-switch upper horizon bound `\tau_2 = \tau_s + (L - L_s) / v_{\min}` for roadways
`L > L_s`. -/
noncomputable def horizonUpperLong (L vMin v₀ uMin : ℝ) : ℝ :=
  (vMin - v₀) / uMin + (L - switchingDistance vMin v₀ uMin) / vMin

theorem horizonUpperLong_def (L vMin v₀ uMin : ℝ) :
    horizonUpperLong L vMin v₀ uMin =
      (vMin - v₀) / uMin + (L - switchingDistance vMin v₀ uMin) / vMin := rfl

theorem horizonUpperLong_eq_switchingDuration_add (L vMin v₀ uMin : ℝ) :
    horizonUpperLong L vMin v₀ uMin =
      switchingDuration vMin v₀ uMin + (L - switchingDistance vMin v₀ uMin) / vMin := rfl

/-- Expanded algebraic representation of `horizonUpperLong` retaining the `L / vMin` term. -/
theorem horizonUpperLong_eq_expanded (L vMin v₀ uMin : ℝ) :
    horizonUpperLong L vMin v₀ uMin =
      L / vMin + (vMin - v₀) / uMin - (vMin ^ 2 - v₀ ^ 2) / (2 * uMin * vMin) := by
  rw [horizonUpperLong_def, switchingDistance_def, sub_div L, div_div]; ring

/-- At the switching distance `L = L_s`, `horizonUpperLong` equals `switchingDuration`. -/
theorem horizonUpperLong_switchingDistance (vMin v₀ uMin : ℝ) :
    horizonUpperLong (switchingDistance vMin v₀ uMin) vMin v₀ uMin =
      switchingDuration vMin v₀ uMin := by
  simp [horizonUpperLong_def, switchingDuration_def]

/-- Literal printed expression `(vMin - v₀) / uMin - (vMin^2 - v₀^2) / (2 uMin vMin)` omitting
`L / vMin`. -/
noncomputable def horizonUpperLongLiteral (vMin v₀ uMin : ℝ) : ℝ :=
  (vMin - v₀) / uMin - (vMin ^ 2 - v₀ ^ 2) / (2 * uMin * vMin)

theorem horizonUpperLongLiteral_def (vMin v₀ uMin : ℝ) :
    horizonUpperLongLiteral vMin v₀ uMin =
      (vMin - v₀) / uMin - (vMin ^ 2 - v₀ ^ 2) / (2 * uMin * vMin) := rfl

/-- Decomposition of `horizonUpperLong` into `L / vMin + horizonUpperLongLiteral`. -/
theorem horizonUpperLong_eq_div_add_literal (L vMin v₀ uMin : ℝ) :
    horizonUpperLong L vMin v₀ uMin = L / vMin + horizonUpperLongLiteral vMin v₀ uMin := by
  rw [horizonUpperLong_eq_expanded, horizonUpperLongLiteral_def]; ring

/-- Factored square identity `horizonUpperLongLiteral vMin v₀ uMin = (v₀ - vMin)^2 / (2 uMin vMin)`
when `uMin ≠ 0` and `vMin ≠ 0`. -/
theorem horizonUpperLongLiteral_eq_sq_div {vMin v₀ uMin : ℝ} (hu : uMin ≠ 0) (hvMin : vMin ≠ 0) :
    horizonUpperLongLiteral vMin v₀ uMin = (v₀ - vMin) ^ 2 / (2 * uMin * vMin) := by
  rw [horizonUpperLongLiteral_def]; field_simp [hu, hvMin]; ring

/-- Whenever `uMin < 0`, `0 < vMin`, and `vMin < v₀`, `horizonUpperLongLiteral` is strictly
negative. -/
theorem horizonUpperLongLiteral_neg {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hvMin : 0 < vMin)
    (hv : vMin < v₀) : horizonUpperLongLiteral vMin v₀ uMin < 0 := by
  rw [horizonUpperLongLiteral_eq_sq_div hu.ne hvMin.ne']
  exact div_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hv)) (by nlinarith)

/-- Repaired piecewise horizon upper bound combining `horizonUpperShort` (`L ≤ L_s`) and
`horizonUpperLong` (`L > L_s`). -/
noncomputable def horizonUpperBound (L vMin v₀ uMin : ℝ) : ℝ :=
  if L ≤ switchingDistance vMin v₀ uMin then horizonUpperShort L v₀ uMin
  else horizonUpperLong L vMin v₀ uMin

theorem horizonUpperBound_def (L vMin v₀ uMin : ℝ) :
    horizonUpperBound L vMin v₀ uMin =
      if L ≤ switchingDistance vMin v₀ uMin then horizonUpperShort L v₀ uMin
      else horizonUpperLong L vMin v₀ uMin := rfl

@[simp, grind =]
theorem horizonUpperBound_of_le {L vMin v₀ uMin : ℝ} (h : L ≤ switchingDistance vMin v₀ uMin) :
    horizonUpperBound L vMin v₀ uMin = horizonUpperShort L v₀ uMin := by
  simp [horizonUpperBound, h]

@[simp, grind =]
theorem horizonUpperBound_of_gt {L vMin v₀ uMin : ℝ} (h : switchingDistance vMin v₀ uMin < L) :
    horizonUpperBound L vMin v₀ uMin = horizonUpperLong L vMin v₀ uMin := by
  simp [horizonUpperBound, not_le.mpr h]

/-- Literal printed piecewise horizon upper bound using `horizonUpperLongLiteral` for `L > L_s`. -/
noncomputable def horizonUpperBoundLiteral (L vMin v₀ uMin : ℝ) : ℝ :=
  if L ≤ switchingDistance vMin v₀ uMin then horizonUpperShort L v₀ uMin
  else horizonUpperLongLiteral vMin v₀ uMin

theorem horizonUpperBoundLiteral_def (L vMin v₀ uMin : ℝ) :
    horizonUpperBoundLiteral L vMin v₀ uMin =
      if L ≤ switchingDistance vMin v₀ uMin then horizonUpperShort L v₀ uMin
      else horizonUpperLongLiteral vMin v₀ uMin := rfl

@[simp, grind =]
theorem horizonUpperBoundLiteral_of_le {L vMin v₀ uMin : ℝ}
    (h : L ≤ switchingDistance vMin v₀ uMin) :
    horizonUpperBoundLiteral L vMin v₀ uMin = horizonUpperShort L v₀ uMin := by
  simp [horizonUpperBoundLiteral, h]

@[simp, grind =]
theorem horizonUpperBoundLiteral_of_gt {L vMin v₀ uMin : ℝ}
    (h : switchingDistance vMin v₀ uMin < L) :
    horizonUpperBoundLiteral L vMin v₀ uMin = horizonUpperLongLiteral vMin v₀ uMin := by
  simp [horizonUpperBoundLiteral, not_le.mpr h]

/-- Agreement of `horizonUpperShort`, `horizonUpperLong`, `horizonUpperBound`, and
`switchingDuration` at the boundary `L = switchingDistance vMin v₀ uMin`. -/
theorem horizonUpperBound_switchingDistance {vMin v₀ uMin : ℝ} (hu : uMin < 0) (hvMin : 0 ≤ vMin) :
    horizonUpperShort (switchingDistance vMin v₀ uMin) v₀ uMin =
        switchingDuration vMin v₀ uMin ∧
      horizonUpperLong (switchingDistance vMin v₀ uMin) vMin v₀ uMin =
        switchingDuration vMin v₀ uMin ∧
      horizonUpperBound (switchingDistance vMin v₀ uMin) vMin v₀ uMin =
        switchingDuration vMin v₀ uMin :=
  ⟨horizonUpperShort_switchingDistance hu hvMin,
    horizonUpperLong_switchingDistance vMin v₀ uMin,
    by rw [horizonUpperBound_of_le le_rfl, horizonUpperShort_switchingDistance hu hvMin]⟩

/-- The cruising horizon lower bound `L / v₀` never exceeds the repaired braking upper bound
`horizonUpperBound L vMin v₀ uMin` (`0 < L`, `uMin < 0`, `0 < vMin ≤ v₀`). -/
theorem horizonLowerBound_le_horizonUpperBound {L vMin v₀ uMin : ℝ} (hL : 0 < L) (hu : uMin < 0)
    (hvMin : 0 < vMin) (hv : vMin ≤ v₀) :
    horizonLowerBound L v₀ ≤ horizonUpperBound L vMin v₀ uMin := by
  have hv₀ : 0 < v₀ := hvMin.trans_le hv
  rw [horizonLowerBound_def, horizonUpperBound_def]
  split_ifs with hle
  · have hτ₁_pos := horizonUpperShort_pos hu hv₀ hL hle
    have hquad := quad_horizonUpperShort hu.ne
      ((sq_nonneg vMin).trans (sq_le_radicand_of_le_switchingDistance hu hle))
    have hle_mul : L ≤ v₀ * horizonUpperShort L v₀ uMin := by
      nlinarith [sq_nonneg (horizonUpperShort L v₀ uMin), hτ₁_pos]
    exact (div_le_iff₀ hv₀).mpr (by linarith)
  · push Not at hle
    rw [horizonUpperLong_eq_switchingDuration_add, div_le_iff₀ hv₀]
    have hτs_nonneg := switchingDuration_nonneg hu hv
    have hsub_pos : 0 < L - switchingDistance vMin v₀ uMin := sub_pos.mpr hle
    have hmul_vMin : L - switchingDistance vMin v₀ uMin ≤
        (L - switchingDistance vMin v₀ uMin) / vMin * v₀ := by
      rw [div_mul_eq_mul_div, ← mul_div_assoc']
      exact le_mul_of_one_le_right hsub_pos.le ((one_le_div hvMin).mpr hv)
    nlinarith [switchingDistance_eq_avg_mul_duration vMin v₀ uMin]

/-! ### 2. Piecewise-Extremal Braking Control and Trajectory -/

/-- State-feedback braking law assigning `uMin` while `v > vMin` and `0` once `v ≤ vMin`. -/
noncomputable def piecewiseBrakingFeedback (vMin uMin v : ℝ) : ℝ :=
  if vMin < v then uMin else 0

theorem piecewiseBrakingFeedback_def (vMin uMin v : ℝ) :
    piecewiseBrakingFeedback vMin uMin v = if vMin < v then uMin else 0 := rfl

@[simp, grind =]
theorem piecewiseBrakingFeedback_of_gt {vMin uMin v : ℝ} (h : vMin < v) :
    piecewiseBrakingFeedback vMin uMin v = uMin := by
  simp [piecewiseBrakingFeedback, h]

@[simp, grind =]
theorem piecewiseBrakingFeedback_of_le {vMin uMin v : ℝ} (h : v ≤ vMin) :
    piecewiseBrakingFeedback vMin uMin v = 0 := by
  simp [piecewiseBrakingFeedback, not_lt.mpr h]

/-- Closed-form speed profile of CAV `1` under maximum braking from `(t₀, v₀)` down to `vMin`. -/
noncomputable def piecewiseBrakingSpeed (t₀ vMin v₀ uMin t : ℝ) : ℝ :=
  if t ≤ t₀ then v₀
  else if t ≤ t₀ + switchingDuration vMin v₀ uMin then v₀ + uMin * (t - t₀)
  else vMin

theorem piecewiseBrakingSpeed_def (t₀ vMin v₀ uMin t : ℝ) :
    piecewiseBrakingSpeed t₀ vMin v₀ uMin t =
      if t ≤ t₀ then v₀
      else if t ≤ t₀ + switchingDuration vMin v₀ uMin then v₀ + uMin * (t - t₀)
      else vMin := rfl

@[simp, grind =]
theorem piecewiseBrakingSpeed_at_init (t₀ vMin v₀ uMin : ℝ) :
    piecewiseBrakingSpeed t₀ vMin v₀ uMin t₀ = v₀ := by
  simp [piecewiseBrakingSpeed]

theorem piecewiseBrakingSpeed_of_mem_preSwitch {t₀ vMin v₀ uMin t : ℝ}
    (ht : t ∈ Set.Icc t₀ (t₀ + switchingDuration vMin v₀ uMin)) :
    piecewiseBrakingSpeed t₀ vMin v₀ uMin t = v₀ + uMin * (t - t₀) := by
  rw [piecewiseBrakingSpeed_def]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp
  · simp [not_le.mpr hgt, ht.2]

theorem piecewiseBrakingSpeed_of_ge_switch {t₀ vMin v₀ uMin t : ℝ} (hu : uMin < 0)
    (hv : vMin ≤ v₀) (ht : t₀ + switchingDuration vMin v₀ uMin ≤ t) :
    piecewiseBrakingSpeed t₀ vMin v₀ uMin t = vMin := by
  have hτs := switchingDuration_nonneg hu hv
  rw [piecewiseBrakingSpeed_def]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · split_ifs with hle
    · have h0 : switchingDuration vMin v₀ uMin = 0 := by linarith
      rw [switchingDuration_def, div_eq_zero_iff] at h0
      rcases h0 with hsub | hu0
      · linarith
      · exact absurd hu0 hu.ne
    · linarith [add_mul_switchingDuration vMin v₀ hu.ne]
  · have ht₀ : ¬ t ≤ t₀ := not_le.mpr (by linarith)
    simp [ht₀, not_le.mpr hgt]

/-- Closed-form position profile of CAV `1` under maximum braking from `(t₀, p₀, v₀)` down to
cruising speed `vMin`. -/
noncomputable def piecewiseBrakingPos (p₀ t₀ vMin v₀ uMin t : ℝ) : ℝ :=
  if t ≤ t₀ then p₀ + v₀ * (t - t₀)
  else if t ≤ t₀ + switchingDuration vMin v₀ uMin then
    p₀ + v₀ * (t - t₀) + (1 / 2) * uMin * (t - t₀) ^ 2
  else
    p₀ + switchingDistance vMin v₀ uMin + vMin * (t - t₀ - switchingDuration vMin v₀ uMin)

theorem piecewiseBrakingPos_def (p₀ t₀ vMin v₀ uMin t : ℝ) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin t =
      if t ≤ t₀ then p₀ + v₀ * (t - t₀)
      else if t ≤ t₀ + switchingDuration vMin v₀ uMin then
        p₀ + v₀ * (t - t₀) + (1 / 2) * uMin * (t - t₀) ^ 2
      else
        p₀ + switchingDistance vMin v₀ uMin +
          vMin * (t - t₀ - switchingDuration vMin v₀ uMin) := rfl

@[simp, grind =]
theorem piecewiseBrakingPos_at_init (p₀ t₀ vMin v₀ uMin : ℝ) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin t₀ = p₀ := by
  simp [piecewiseBrakingPos]

theorem piecewiseBrakingPos_of_mem_preSwitch {p₀ t₀ vMin v₀ uMin t : ℝ}
    (ht : t ∈ Set.Icc t₀ (t₀ + switchingDuration vMin v₀ uMin)) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin t =
      p₀ + v₀ * (t - t₀) + (1 / 2) * uMin * (t - t₀) ^ 2 := by
  rw [piecewiseBrakingPos_def]
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · simp
  · simp [not_le.mpr hgt, ht.2]

theorem piecewiseBrakingPos_of_ge_switch {p₀ t₀ vMin v₀ uMin t : ℝ} (hu : uMin < 0)
    (hv : vMin ≤ v₀) (ht : t₀ + switchingDuration vMin v₀ uMin ≤ t) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin t =
      p₀ + switchingDistance vMin v₀ uMin + vMin * (t - t₀ - switchingDuration vMin v₀ uMin) := by
  have hτs := switchingDuration_nonneg hu hv
  rw [piecewiseBrakingPos_def]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · split_ifs with hle
    · have h0 : switchingDuration vMin v₀ uMin = 0 := by linarith
      have hv_eq : vMin = v₀ := by
        rw [switchingDuration_def, div_eq_zero_iff] at h0
        rcases h0 with hsub | hu0
        · linarith
        · exact absurd hu0 hu.ne
      subst hv_eq; simp
    · rw [switchingDistance_eq_quad hu.ne]; ring
  · have ht₀ : ¬ t ≤ t₀ := not_le.mpr (by linarith)
    simp [ht₀, not_le.mpr hgt]

/-- Closed-loop time-domain control signal generated by `piecewiseBrakingFeedback` along
`piecewiseBrakingSpeed`, satisfying the state-feedback law for every `t : ℝ`. -/
noncomputable def piecewiseBrakingControl (t₀ vMin v₀ uMin t : ℝ) : ℝ :=
  piecewiseBrakingFeedback vMin uMin (piecewiseBrakingSpeed t₀ vMin v₀ uMin t)

theorem piecewiseBrakingControl_def (t₀ vMin v₀ uMin t : ℝ) :
    piecewiseBrakingControl t₀ vMin v₀ uMin t =
      piecewiseBrakingFeedback vMin uMin (piecewiseBrakingSpeed t₀ vMin v₀ uMin t) := rfl

@[simp, grind =]
theorem piecewiseBrakingControl_eq_feedback (t₀ vMin v₀ uMin t : ℝ) :
    piecewiseBrakingControl t₀ vMin v₀ uMin t =
      piecewiseBrakingFeedback vMin uMin (piecewiseBrakingSpeed t₀ vMin v₀ uMin t) := rfl

theorem piecewiseBrakingControl_of_lt_switch {t₀ vMin v₀ uMin t : ℝ} (hu : uMin < 0)
    (ht₀ : t₀ ≤ t) (ht : t < t₀ + switchingDuration vMin v₀ uMin) :
    piecewiseBrakingControl t₀ vMin v₀ uMin t = uMin := by
  rw [piecewiseBrakingControl_def, piecewiseBrakingSpeed_of_mem_preSwitch ⟨ht₀, ht.le⟩]
  have hgt : vMin < v₀ + uMin * (t - t₀) := by
    have hmul : uMin * switchingDuration vMin v₀ uMin < uMin * (t - t₀) :=
      mul_lt_mul_of_neg_left (by linarith) hu
    linarith [add_mul_switchingDuration vMin v₀ hu.ne]
  exact piecewiseBrakingFeedback_of_gt hgt

theorem piecewiseBrakingControl_of_ge_switch {t₀ vMin v₀ uMin t : ℝ} (hu : uMin < 0)
    (hv : vMin ≤ v₀) (ht : t₀ + switchingDuration vMin v₀ uMin ≤ t) :
    piecewiseBrakingControl t₀ vMin v₀ uMin t = 0 := by
  rw [piecewiseBrakingControl_def, piecewiseBrakingSpeed_of_ge_switch hu hv ht,
    piecewiseBrakingFeedback_of_le le_rfl]

private lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {a d x : ℝ} (heq : f a = g a)
    (hfx : x ≤ a → HasDerivAt f d x) (hgx : a ≤ x → HasDerivAt g d x) :
    HasDerivAt (fun t ↦ if t ≤ a then f t else g t) d x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · exact (hfx hlt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ by simp [le_of_lt ht])
  · have hL : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) d (Set.Iic x) x :=
      (hfx le_rfl).hasDerivWithinAt.congr (fun t ht ↦ by simp [Set.mem_Iic.mp ht]) (by simp)
    have hR : HasDerivWithinAt (fun t ↦ if t ≤ x then f t else g t) d (Set.Ici x) x :=
      (hgx le_rfl).hasDerivWithinAt.congr
        (fun t ht ↦ by
          rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
          · simp [heq]
          · simp [not_le.mpr hgt])
        (by simp [heq])
    have hunion := hL.union hR
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · exact (hgx hgt.le).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ by simp [not_le.mpr ht])

/-- Everywhere differentiability `\dot{p}(t) = v(t)` of the piecewise-braking position profile. -/
theorem hasDerivAt_piecewiseBrakingPos {p₀ t₀ vMin v₀ uMin : ℝ} (hu : uMin < 0)
    (hv : vMin ≤ v₀) (t : ℝ) :
    HasDerivAt (piecewiseBrakingPos p₀ t₀ vMin v₀ uMin)
      (piecewiseBrakingSpeed t₀ vMin v₀ uMin t) t := by
  let τs := switchingDuration vMin v₀ uMin
  have hτs : 0 ≤ τs := switchingDuration_nonneg hu hv
  let q : ℝ → ℝ := fun τ ↦ p₀ + v₀ * (τ - t₀) + (1 / 2) * uMin * (τ - t₀) ^ 2
  let r : ℝ → ℝ := fun τ ↦ p₀ + switchingDistance vMin v₀ uMin + vMin * (τ - t₀ - τs)
  let m : ℝ → ℝ := fun τ ↦ if τ ≤ t₀ + τs then q τ else r τ
  have hq_deriv (τ : ℝ) : HasDerivAt q (v₀ + uMin * (τ - t₀)) τ := by
    have hsub : HasDerivAt (fun x ↦ x - t₀) 1 τ := (hasDerivAt_id τ).sub_const t₀
    exact (((hasDerivAt_const τ p₀).add (hsub.const_mul v₀)).add
      ((hsub.pow 2).const_mul ((1 / 2) * uMin))).congr_deriv (by ring)
  have hr_deriv (τ : ℝ) : HasDerivAt r vMin τ := by
    have hsub : HasDerivAt (fun x ↦ x - t₀ - τs) 1 τ :=
      ((hasDerivAt_id τ).sub_const t₀).sub_const τs
    exact ((hasDerivAt_const τ (p₀ + switchingDistance vMin v₀ uMin)).add
      (hsub.const_mul vMin)).congr_deriv (by ring)
  have hqr_eq : q (t₀ + τs) = r (t₀ + τs) := by
    dsimp only [q, r]; rw [switchingDistance_eq_quad hu.ne]; ring
  have hm_deriv (τ : ℝ) :
      HasDerivAt m (if τ ≤ t₀ + τs then v₀ + uMin * (τ - t₀) else vMin) τ := by
    refine hasDerivAt_ite_le hqr_eq (fun hle ↦ ?_) (fun hge ↦ ?_)
    · simpa [hle] using hq_deriv τ
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · simpa [τs, add_mul_switchingDuration vMin v₀ hu.ne] using hr_deriv (t₀ + τs)
      · simpa [not_le.mpr hgt] using hr_deriv τ
  have hlin_deriv (τ : ℝ) : HasDerivAt (fun x ↦ p₀ + v₀ * (x - t₀)) v₀ τ := by
    have hsub : HasDerivAt (fun x ↦ x - t₀) 1 τ := (hasDerivAt_id τ).sub_const t₀
    exact ((hasDerivAt_const τ p₀).add (hsub.const_mul v₀)).congr_deriv (by ring)
  have hlm_eq : p₀ + v₀ * (t₀ - t₀) = m t₀ := by
    dsimp only [m, q]; simp [show t₀ ≤ t₀ + τs by linarith]
  change HasDerivAt (fun τ ↦ if τ ≤ t₀ then p₀ + v₀ * (τ - t₀) else m τ)
      (piecewiseBrakingSpeed t₀ vMin v₀ uMin t) t
  refine hasDerivAt_ite_le hlm_eq (fun hle ↦ ?_) (fun hge ↦ ?_)
  · simpa [piecewiseBrakingSpeed_def, hle] using hlin_deriv t
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · simpa [piecewiseBrakingSpeed_def, show t₀ ≤ t₀ + τs by linarith] using hm_deriv t₀
    · simpa [piecewiseBrakingSpeed_def, not_le.mpr hgt] using hm_deriv t

/-- The piecewise-extremal braking profile satisfies `IsVehicleTrajectoryOn` on every `[t₀, t₁]`
(`uMin < 0`, `vMin ≤ v₀`). -/
theorem isVehicleTrajectoryOn_piecewiseBraking (p₀ t₀ t₁ : ℝ) {vMin v₀ uMin : ℝ}
    (hu : uMin < 0) (hv : vMin ≤ v₀) :
    IsVehicleTrajectoryOn (piecewiseBrakingPos p₀ t₀ vMin v₀ uMin)
      (piecewiseBrakingSpeed t₀ vMin v₀ uMin)
      (piecewiseBrakingControl t₀ vMin v₀ uMin) t₀ t₁ := by
  let ts := t₀ + switchingDuration vMin v₀ uMin
  have hτs := switchingDuration_nonneg hu hv
  have hts : t₀ ≤ ts := by dsimp only [ts]; linarith
  by_cases hle : t₁ ≤ ts
  · exact isVehicleTrajectoryOn_of_const_accel (v₀ := v₀) (a := uMin)
      (fun t _ ↦ hasDerivAt_piecewiseBrakingPos hu hv t)
      (fun t ht ↦ piecewiseBrakingSpeed_of_mem_preSwitch ⟨ht.1, ht.2.trans hle⟩)
      (fun τ hτ ↦ piecewiseBrakingControl_of_lt_switch hu hτ.1.le (hτ.2.trans_le hle))
  · push Not at hle
    have hpre : IsVehicleTrajectoryOn (piecewiseBrakingPos p₀ t₀ vMin v₀ uMin)
        (piecewiseBrakingSpeed t₀ vMin v₀ uMin)
        (piecewiseBrakingControl t₀ vMin v₀ uMin) t₀ ts :=
      isVehicleTrajectoryOn_of_const_accel (v₀ := v₀) (a := uMin)
        (fun t _ ↦ hasDerivAt_piecewiseBrakingPos hu hv t)
        (fun t ht ↦ piecewiseBrakingSpeed_of_mem_preSwitch ht)
        (fun τ hτ ↦ piecewiseBrakingControl_of_lt_switch hu hτ.1.le hτ.2)
    have hpost : IsVehicleTrajectoryOn (piecewiseBrakingPos p₀ t₀ vMin v₀ uMin)
        (piecewiseBrakingSpeed t₀ vMin v₀ uMin)
        (piecewiseBrakingControl t₀ vMin v₀ uMin) ts t₁ :=
      isVehicleTrajectoryOn_of_const_accel (v₀ := vMin) (a := 0)
        (fun t _ ↦ hasDerivAt_piecewiseBrakingPos hu hv t)
        (fun t ht ↦ by rw [piecewiseBrakingSpeed_of_ge_switch hu hv ht.1]; ring)
        (fun τ hτ ↦ piecewiseBrakingControl_of_ge_switch hu hv hτ.1.le)
    exact hpre.trans hpost hts hle.le

/-- State and control constraint satisfaction for the piecewise-braking profile for all `t ≥ t₀`. -/
theorem piecewiseBraking_bounds {t₀ vMin v₀ uMin t : ℝ} (hu : uMin < 0) (hv : vMin ≤ v₀)
    (ht : t₀ ≤ t) :
    piecewiseBrakingSpeed t₀ vMin v₀ uMin t ∈ Set.Icc vMin v₀ ∧
      piecewiseBrakingControl t₀ vMin v₀ uMin t ∈ Set.Icc uMin 0 := by
  constructor
  · by_cases hsw : t ≤ t₀ + switchingDuration vMin v₀ uMin
    · rw [piecewiseBrakingSpeed_of_mem_preSwitch ⟨ht, hsw⟩]
      refine ⟨?_, by nlinarith⟩
      have hmul : uMin * switchingDuration vMin v₀ uMin ≤ uMin * (t - t₀) :=
        mul_le_mul_of_nonpos_left (by linarith) hu.le
      linarith [add_mul_switchingDuration vMin v₀ hu.ne]
    · push Not at hsw
      rw [piecewiseBrakingSpeed_of_ge_switch hu hv hsw.le]
      exact ⟨le_rfl, hv⟩
  · rw [piecewiseBrakingControl_def, piecewiseBrakingFeedback_def]
    split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- Lower-envelope comparison theorem: every admissible trajectory on `[t₀, t₁]` starting at
`(p₀, v₀)` with `v(t) ≥ vMin` and `u(t) ≥ uMin` lies pointwise at or above
`(piecewiseBrakingSpeed, piecewiseBrakingPos)` in both speed and position. -/
theorem piecewiseBraking_le_of_trajectory {p v u : ℝ → ℝ} {p₀ t₀ t₁ vMin v₀ uMin : ℝ}
    (htraj : IsVehicleTrajectoryOn p v u t₀ t₁) (hp₀ : p t₀ = p₀) (hv₀ : v t₀ = v₀)
    (hu : uMin < 0) (hvMin_all : ∀ t ∈ Set.Icc t₀ t₁, vMin ≤ v t)
    (huMin_all : ∀ t ∈ Set.Icc t₀ t₁, uMin ≤ u t) :
    ∀ t ∈ Set.Icc t₀ t₁,
      piecewiseBrakingSpeed t₀ vMin v₀ uMin t ≤ v t ∧
        piecewiseBrakingPos p₀ t₀ vMin v₀ uMin t ≤ p t := by
  intro t ht
  have ht₀₁ : t₀ ≤ t₁ := ht.1.trans ht.2
  have hv_le : vMin ≤ v₀ := hv₀ ▸ hvMin_all t₀ ⟨le_rfl, ht₀₁⟩
  have hspeed : ∀ τ ∈ Set.Icc t₀ t, piecewiseBrakingSpeed t₀ vMin v₀ uMin τ ≤ v τ := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
    by_cases hsw : τ ≤ t₀ + switchingDuration vMin v₀ uMin
    · rw [piecewiseBrakingSpeed_of_mem_preSwitch ⟨hτ.1, hsw⟩, ← hv₀]
      exact htraj.vel_ge_of_control_ge hτ_mem fun s hs ↦
        huMin_all s ⟨hs.1, hs.2.trans hτ_mem.2⟩
    · push Not at hsw
      rw [piecewiseBrakingSpeed_of_ge_switch hu hv_le hsw.le]
      exact hvMin_all τ hτ_mem
  refine ⟨hspeed t ⟨ht.1, le_rfl⟩, ?_⟩
  have hpb := isVehicleTrajectoryOn_piecewiseBraking p₀ t₀ t₁ hu hv_le
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ t₁ := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  rw [htraj.pos_eq_add_integral ht, hp₀, hpb.pos_eq_add_integral ht, piecewiseBrakingPos_at_init]
  linarith [intervalIntegral.integral_mono_on ht.1
    (hpb.continuousOn_vel.mono hsub).intervalIntegrable
    (htraj.continuousOn_vel.mono hsub).intervalIntegrable hspeed (μ := MeasureTheory.volume)]

/-! ### 3. Final-Horizon Feasibility Bounds, Tightness, and Source Discrepancy -/

/-- Radicand and value nonnegativity of `horizonUpperShort L v₀ uMin` when `uMin < 0`,
`0 ≤ vMin ≤ v₀`, and `0 ≤ L ≤ switchingDistance vMin v₀ uMin`. -/
theorem horizonUpperShort_nonneg {L vMin v₀ uMin : ℝ} (hu : uMin < 0) (hvMin : 0 ≤ vMin)
    (hv : vMin ≤ v₀) (hL₀ : 0 ≤ L) (hL : L ≤ switchingDistance vMin v₀ uMin) :
    0 ≤ v₀ ^ 2 + 2 * uMin * L ∧ 0 ≤ horizonUpperShort L v₀ uMin := by
  have hv₀ : 0 ≤ v₀ := hvMin.trans hv
  have hrad : 0 ≤ v₀ ^ 2 + 2 * uMin * L :=
    (sq_nonneg vMin).trans (sq_le_radicand_of_le_switchingDistance hu hL)
  have hle : Real.sqrt (v₀ ^ 2 + 2 * uMin * L) ≤ v₀ := by
    calc Real.sqrt (v₀ ^ 2 + 2 * uMin * L) ≤ Real.sqrt (v₀ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = v₀ := Real.sqrt_sq hv₀
  rw [horizonUpperShort_def]
  exact ⟨hrad, div_nonneg_of_nonpos (by linarith) hu.le⟩

/-- Exact attainment of `p₀ + L` at `t₀ + horizonUpperShort L v₀ uMin` on short roadways
`0 ≤ L ≤ switchingDistance vMin v₀ uMin`. -/
theorem piecewiseBrakingPos_at_horizonUpperShort (p₀ t₀ : ℝ) {L vMin v₀ uMin : ℝ}
    (hu : uMin < 0) (hvMin : 0 ≤ vMin) (hv : vMin ≤ v₀) (hL₀ : 0 ≤ L)
    (hL : L ≤ switchingDistance vMin v₀ uMin) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin (t₀ + horizonUpperShort L v₀ uMin) = p₀ + L := by
  obtain ⟨hrad, h0⟩ := horizonUpperShort_nonneg hu hvMin hv hL₀ hL
  have hle := horizonUpperShort_le_switchingDuration hu hvMin hL
  rw [piecewiseBrakingPos_of_mem_preSwitch ⟨by linarith, by linarith⟩]
  have hquad := quad_horizonUpperShort hu.ne hrad
  linarith [show t₀ + horizonUpperShort L v₀ uMin - t₀ = horizonUpperShort L v₀ uMin by ring]

/-- Exact attainment of `p₀ + L` at `t₀ + horizonUpperLong L vMin v₀ uMin` on long roadways
`switchingDistance vMin v₀ uMin ≤ L` (`0 < vMin`). -/
theorem piecewiseBrakingPos_at_horizonUpperLong (p₀ t₀ : ℝ) {L vMin v₀ uMin : ℝ}
    (hu : uMin < 0) (hv : vMin ≤ v₀) (hvMin : 0 < vMin)
    (hL : switchingDistance vMin v₀ uMin ≤ L) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin (t₀ + horizonUpperLong L vMin v₀ uMin) = p₀ + L := by
  have hrem : 0 ≤ (L - switchingDistance vMin v₀ uMin) / vMin :=
    div_nonneg (sub_nonneg.mpr hL) hvMin.le
  have hge : t₀ + switchingDuration vMin v₀ uMin ≤ t₀ + horizonUpperLong L vMin v₀ uMin := by
    rw [horizonUpperLong_eq_switchingDuration_add]; linarith
  rw [piecewiseBrakingPos_of_ge_switch hu hv hge, horizonUpperLong_eq_switchingDuration_add,
    show t₀ + (switchingDuration vMin v₀ uMin + (L - switchingDistance vMin v₀ uMin) / vMin) -
      t₀ - switchingDuration vMin v₀ uMin = (L - switchingDistance vMin v₀ uMin) / vMin by ring,
    mul_div_cancel₀ _ hvMin.ne']
  ring

/-- Strict positivity of `horizonUpperBound L vMin v₀ uMin` for `0 < L`, `uMin < 0`, and
`0 < vMin ≤ v₀`. -/
theorem horizonUpperBound_pos {L vMin v₀ uMin : ℝ} (hL : 0 < L) (hu : uMin < 0)
    (hvMin : 0 < vMin) (hv : vMin ≤ v₀) : 0 < horizonUpperBound L vMin v₀ uMin :=
  (horizonLowerBound_pos hL (hvMin.trans_le hv)).trans_le
    (horizonLowerBound_le_horizonUpperBound hL hu hvMin hv)

/-- Piecewise-extremal braking attains `p₀ + L` at `t₀ + horizonUpperBound L vMin v₀ uMin` while
satisfying `IsVehicleTrajectoryOn` and state/control bounds on the horizon. -/
theorem piecewiseBraking_attains_horizonUpperBound (p₀ t₀ : ℝ) {L vMin v₀ uMin : ℝ}
    (hL : 0 < L) (hu : uMin < 0) (hvMin : 0 < vMin) (hv : vMin ≤ v₀) :
    piecewiseBrakingPos p₀ t₀ vMin v₀ uMin (t₀ + horizonUpperBound L vMin v₀ uMin) = p₀ + L ∧
      IsVehicleTrajectoryOn (piecewiseBrakingPos p₀ t₀ vMin v₀ uMin)
        (piecewiseBrakingSpeed t₀ vMin v₀ uMin)
        (piecewiseBrakingControl t₀ vMin v₀ uMin)
        t₀ (t₀ + horizonUpperBound L vMin v₀ uMin) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + horizonUpperBound L vMin v₀ uMin),
        piecewiseBrakingSpeed t₀ vMin v₀ uMin t ∈ Set.Icc vMin v₀ ∧
          piecewiseBrakingControl t₀ vMin v₀ uMin t ∈ Set.Icc uMin 0) := by
  refine ⟨?_, isVehicleTrajectoryOn_piecewiseBraking p₀ t₀ _ hu hv,
    fun t ht ↦ piecewiseBraking_bounds hu hv ht.1⟩
  rw [horizonUpperBound_def]
  split_ifs with hle
  · exact piecewiseBrakingPos_at_horizonUpperShort p₀ t₀ hu hvMin.le hv hL.le hle
  · exact piecewiseBrakingPos_at_horizonUpperLong p₀ t₀ hu hv hvMin (le_of_not_ge hle)

/-- Strict monotonicity of `piecewiseBrakingPos` on `[t₀, +∞)` when `uMin < 0` and
`0 < vMin ≤ v₀`. -/
theorem strictMonoOn_piecewiseBrakingPos (p₀ t₀ : ℝ) {vMin v₀ uMin : ℝ} (hu : uMin < 0)
    (hvMin : 0 < vMin) (hv : vMin ≤ v₀) :
    StrictMonoOn (piecewiseBrakingPos p₀ t₀ vMin v₀ uMin) (Set.Ici t₀) := by
  intro t₁ ht₁ t₂ _ hlt
  have hpb := (isVehicleTrajectoryOn_piecewiseBraking p₀ t₀ t₂ hu hv).mono ht₁ le_rfl
  have hpos := hpb.pos_ge_of_vel_ge ⟨hlt.le, le_rfl⟩ fun τ hτ ↦
    (piecewiseBraking_bounds hu hv (Set.mem_Ici.mp ht₁ |>.trans hτ.1)).1.1
  nlinarith

/-- Constant-speed cruising at `v₀` attains the minimum horizon `horizonLowerBound L v₀ = L / v₀`
while satisfying `IsVehicleTrajectoryOn` and state/control constraints. -/
theorem exists_cruise_attaining_horizonLowerBound (p₀ t₀ : ℝ) {L vMin vMax v₀ uMin : ℝ}
    (hL : 0 < L) (hv₀ : 0 < v₀) (hvMin : vMin ≤ v₀) (hvMax : v₀ ≤ vMax) (huMin : uMin ≤ 0) :
    0 < horizonLowerBound L v₀ ∧
      ∃ p v u : ℝ → ℝ,
        (∀ t, p t = p₀ + v₀ * (t - t₀) ∧ v t = v₀ ∧ u t = 0) ∧
        IsVehicleTrajectoryOn p v u t₀ (t₀ + horizonLowerBound L v₀) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + horizonLowerBound L v₀),
          v t ∈ Set.Icc vMin vMax ∧ u t ∈ Set.Icc uMin 0) ∧
        p (t₀ + horizonLowerBound L v₀) - p t₀ = L := by
  refine ⟨horizonLowerBound_pos hL hv₀, fun t ↦ p₀ + v₀ * (t - t₀), fun _ ↦ v₀, fun _ ↦ 0,
    fun _ ↦ ⟨rfl, rfl, rfl⟩, ?_, fun _ _ ↦ ⟨⟨hvMin, hvMax⟩, ⟨huMin, le_rfl⟩⟩, ?_⟩
  · exact isVehicleTrajectoryOn_of_const_accel (v₀ := v₀) (a := 0)
      (fun t _ ↦ ((hasDerivAt_const t p₀).add
        (((hasDerivAt_id t).sub_const t₀).const_mul v₀)).congr_deriv (by ring))
      (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)
  · rw [horizonLowerBound_def]
    have hsub : p₀ + v₀ * (t₀ + L / v₀ - t₀) - (p₀ + v₀ * (t₀ - t₀)) = v₀ * (L / v₀) := by ring
    rw [hsub, mul_div_cancel₀ _ hv₀.ne']

/-- General roadway horizon bounds on `[t₀, t₀ + tf]` for any trajectory traversing `L > 0` under
non-positive control `u₁(t) ∈ [uMin, 0]` and positive minimum speed `v₁(t) ≥ vMin > 0`. -/
theorem finalTime_mem_Icc_horizonBounds_general {p₁ v₁ u₁ : ℝ → ℝ} {t₀ tf L vMin uMin : ℝ}
    (htraj : IsVehicleTrajectoryOn p₁ v₁ u₁ t₀ (t₀ + tf)) (htf : 0 ≤ tf) (hL : 0 < L)
    (huMin : uMin < 0) (hvMin : 0 < vMin) (hpL : p₁ (t₀ + tf) - p₁ t₀ = L)
    (hv : ∀ t ∈ Set.Icc t₀ (t₀ + tf), vMin ≤ v₁ t)
    (hu : ∀ t ∈ Set.Icc t₀ (t₀ + tf), u₁ t ∈ Set.Icc uMin 0) :
    tf ∈ Set.Icc (horizonLowerBound L (v₁ t₀)) (horizonUpperBound L vMin (v₁ t₀) uMin) := by
  have hv₀_ge : vMin ≤ v₁ t₀ := hv t₀ ⟨le_rfl, by linarith⟩
  have hv₀_pos : 0 < v₁ t₀ := hvMin.trans_le hv₀_ge
  have ht_end : t₀ + tf ∈ Set.Icc t₀ (t₀ + tf) := ⟨by linarith, le_rfl⟩
  constructor
  · have hpos_le : p₁ (t₀ + tf) ≤ p₁ t₀ + v₁ t₀ * (t₀ + tf - t₀) :=
      htraj.pos_le_of_vel_le ht_end fun τ hτ ↦ by
        have hvel := htraj.vel_le_of_control_le hτ (uUpper := 0) fun s hs ↦
          (hu s ⟨hs.1, hs.2.trans hτ.2⟩).2
        linarith
    rw [horizonLowerBound_def, div_le_iff₀ hv₀_pos]
    linarith
  · have hpb_le := (piecewiseBraking_le_of_trajectory htraj rfl rfl huMin hv
      (fun t ht ↦ (hu t ht).1) (t₀ + tf) ht_end).2
    have hatt := (piecewiseBraking_attains_horizonUpperBound (p₁ t₀) t₀ hL huMin hvMin hv₀_ge).1
    have hT_pos := horizonUpperBound_pos hL huMin hvMin hv₀_ge
    have hmono := strictMonoOn_piecewiseBrakingPos (p₁ t₀) t₀ huMin hvMin hv₀_ge
    by_contra hgt
    push Not at hgt
    have hlt := hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
      (by linarith : t₀ + horizonUpperBound L vMin (v₁ t₀) uMin < t₀ + tf)
    linarith

/-- Horizon bounds specialized to initial time `t₀ = 0` for any trajectory traversing `L > 0`
under `u₁(t) ∈ [uMin, 0]` and `v₁(t) ≥ vMin > 0`. -/
theorem finalTime_mem_Icc_horizonBounds {p₁ v₁ u₁ : ℝ → ℝ} {tf L vMin uMin : ℝ}
    (htraj : IsVehicleTrajectoryOn p₁ v₁ u₁ 0 tf) (htf : 0 ≤ tf) (hL : 0 < L)
    (huMin : uMin < 0) (hvMin : 0 < vMin) (hpL : p₁ tf - p₁ 0 = L)
    (hv : ∀ t ∈ Set.Icc 0 tf, vMin ≤ v₁ t)
    (hu : ∀ t ∈ Set.Icc 0 tf, u₁ t ∈ Set.Icc uMin 0) :
    tf ∈ Set.Icc (horizonLowerBound L (v₁ 0)) (horizonUpperBound L vMin (v₁ 0) uMin) := by
  simpa only [zero_add] using
    finalTime_mem_Icc_horizonBounds_general (t₀ := 0) (tf := tf)
      (by simpa only [zero_add] using htraj) htf hL huMin hvMin
      (by simpa only [zero_add] using hpL) (by simpa only [zero_add] using hv)
      (by simpa only [zero_add] using hu)

/-- Horizon bounds along any multi-vehicle `IsPlatoonControlSolution` when `0 < vMin`, `uMin < 0`,
leader displacement equals `L > 0`, and `u₁(t) ≤ 0` on `[t₀, t₀ + tf]`. -/
theorem IsPlatoonControlSolution.finalTime_mem_Icc_horizonBounds {N : ℕ}
    {vMin vMax uMin uMax lc s₀ : ℝ} {ρ : ℕ → ℝ} {S : Finset ℕ} {p v u : ℕ → ℝ → ℝ}
    {t₀ tp tf L : ℝ}
    (hsol : IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf)
    (hvMin : 0 < vMin) (huMin : uMin < 0) (hL : 0 < L) (hpL : p 1 (t₀ + tf) - p 1 t₀ = L)
    (hu₁ : ∀ t ∈ Set.Icc t₀ (t₀ + tf), u 1 t ≤ 0) :
    tf ∈ Set.Icc (horizonLowerBound L (v 1 t₀)) (horizonUpperBound L vMin (v 1 t₀) uMin) := by
  rw [isPlatoonControlSolution_iff] at hsol
  obtain ⟨_, htp₀, htpf, htraj, hbds, _, _⟩ := hsol
  have h1 : 1 ∈ platoonSet N := mem_platoonSet.mpr (Or.inl rfl)
  exact finalTime_mem_Icc_horizonBounds_general (htraj 1 h1) (by linarith) hL huMin hvMin hpL
    (fun t ht ↦ (hbds t ht 1 h1).1.1) (fun t ht ↦ ⟨(hbds t ht 1 h1).2.1, hu₁ t ht⟩)

/-- Pre-switch short-roadway horizon bounds (`L < switchingDistance vMin (v₁ t₀) uMin`), valid for
all `0 ≤ vMin` including `vMin = 0`. -/
theorem finalTime_mem_Icc_of_lt_switchingDistance {p₁ v₁ u₁ : ℝ → ℝ} {t₀ tf L vMin uMin : ℝ}
    (hvMin : 0 ≤ vMin) (hL₀ : 0 < L) (hL : L < switchingDistance vMin (v₁ t₀) uMin)
    (huMin : uMin < 0) (htf : 0 ≤ tf) (htraj : IsVehicleTrajectoryOn p₁ v₁ u₁ t₀ (t₀ + tf))
    (hpL : p₁ (t₀ + tf) - p₁ t₀ = L) (hv : ∀ t ∈ Set.Icc t₀ (t₀ + tf), vMin ≤ v₁ t)
    (hu : ∀ t ∈ Set.Icc t₀ (t₀ + tf), u₁ t ∈ Set.Icc uMin 0) :
    tf ∈ Set.Icc (horizonLowerBound L (v₁ t₀)) (horizonUpperShort L (v₁ t₀) uMin) ∧
      horizonUpperBound L vMin (v₁ t₀) uMin = horizonUpperShort L (v₁ t₀) uMin := by
  refine ⟨?_, horizonUpperBound_of_le hL.le⟩
  have hv₀_ge : vMin ≤ v₁ t₀ := hv t₀ ⟨le_rfl, by linarith⟩
  have hv₀_nonneg : 0 ≤ v₁ t₀ := hvMin.trans hv₀_ge
  have hsq_lt : vMin ^ 2 < v₁ t₀ ^ 2 := by
    have hrad := sq_lt_radicand_of_lt_switchingDistance huMin hL
    nlinarith
  have hv₀_pos : 0 < v₁ t₀ := by nlinarith
  have ht_end : t₀ + tf ∈ Set.Icc t₀ (t₀ + tf) := ⟨by linarith, le_rfl⟩
  constructor
  · have hpos_le : p₁ (t₀ + tf) ≤ p₁ t₀ + v₁ t₀ * (t₀ + tf - t₀) :=
      htraj.pos_le_of_vel_le ht_end fun τ hτ ↦ by
        have hvel := htraj.vel_le_of_control_le hτ (uUpper := 0) fun s hs ↦
          (hu s ⟨hs.1, hs.2.trans hτ.2⟩).2
        linarith
    rw [horizonLowerBound_def, div_le_iff₀ hv₀_pos]
    linarith
  · let τs := switchingDuration vMin (v₁ t₀) uMin
    have hτs_nonneg : 0 ≤ τs := switchingDuration_nonneg huMin hv₀_ge
    have htf_le_sw : tf ≤ τs := by
      by_contra hgt_sw
      push Not at hgt_sw
      have hts_mem : t₀ + τs ∈ Set.Icc t₀ (t₀ + tf) := ⟨by linarith, by linarith⟩
      have hpb_sw := (piecewiseBraking_le_of_trajectory htraj rfl rfl huMin hv
        (fun t ht ↦ (hu t ht).1) (t₀ + τs) hts_mem).2
      rw [piecewiseBrakingPos_of_ge_switch huMin hv₀_ge le_rfl] at hpb_sw
      have hmono_p : p₁ (t₀ + τs) ≤ p₁ (t₀ + tf) := by
        have hsub_traj := htraj.mono (s₀ := t₀ + τs) (s₁ := t₀ + tf) (by linarith) le_rfl
        have hge0 := hsub_traj.pos_ge_of_vel_ge ⟨by linarith, le_rfl⟩ (vLower := 0) fun τ hτ ↦
          hvMin.trans (hv τ ⟨by linarith [hτ.1], hτ.2⟩)
        linarith
      linarith
    have hpb_end := (piecewiseBraking_le_of_trajectory htraj rfl rfl huMin hv
      (fun t ht ↦ (hu t ht).1) (t₀ + tf) ht_end).2
    rw [piecewiseBrakingPos_of_mem_preSwitch ⟨by linarith, by linarith⟩] at hpb_end
    have hquad := quad_horizonUpperShort huMin.ne
      ((sq_nonneg vMin).trans (sq_le_radicand_of_le_switchingDistance huMin hL.le))
    have hτ₁_lt : horizonUpperShort L (v₁ t₀) uMin < τs :=
      horizonUpperShort_lt_switchingDuration huMin hvMin hL
    have hsw_eq : v₁ t₀ + uMin * τs = vMin := add_mul_switchingDuration vMin (v₁ t₀) huMin.ne
    have havg_pos : 0 < v₁ t₀ + (1 / 2) * uMin * (tf + horizonUpperShort L (v₁ t₀) uMin) := by
      have hmul : uMin * (2 * τs) < uMin * (tf + horizonUpperShort L (v₁ t₀) uMin) :=
        mul_lt_mul_of_neg_left (by linarith) huMin
      linarith
    have hdiff_nonpos :
        (tf - horizonUpperShort L (v₁ t₀) uMin) *
          (v₁ t₀ + (1 / 2) * uMin * (tf + horizonUpperShort L (v₁ t₀) uMin)) ≤ 0 := by
      linarith [show t₀ + tf - t₀ = tf by ring]
    nlinarith

/-- Concrete multi-vehicle (`N = 2`, nonempty `hdvSet 2 = {2}`) admissible platoon-formation
solution on a long roadway (`0 < switchingDistance < L`) whose horizon `tf` satisfies the repaired
bounds while `horizonUpperBoundLiteral < 0` makes the literal printed inequality false. -/
theorem counterexample_lemma1_literal_tau2 :
    ∃ (vMin vMax uMin uMax lc s₀ tp tf L : ℝ) (ρ : ℕ → ℝ) (p v u : ℕ → ℝ → ℝ),
      (hdvSet 2).Nonempty ∧
        0 < vMin ∧ vMin < v 1 0 ∧ v 1 0 ≤ vMax ∧
        uMin < 0 ∧ 0 < uMax ∧ 0 < lc ∧ 0 < s₀ ∧
        (∀ i ∈ vehicleSet 2, 0 < ρ i) ∧
        IsPlatoonControlSolution 2 vMin vMax uMin uMax lc s₀ ρ (platoonSet 2) p v u 0 tp tf ∧
        (∀ t ∈ Set.Icc 0 tf, u 1 t ∈ Set.Icc uMin 0) ∧
        L = p 1 tf - p 1 0 ∧
        0 < switchingDistance vMin (v 1 0) uMin ∧
        switchingDistance vMin (v 1 0) uMin < L ∧
        tf ∈ Set.Icc (horizonLowerBound L (v 1 0))
          (horizonUpperBound L vMin (v 1 0) uMin) ∧
        horizonUpperBoundLiteral L vMin (v 1 0) uMin < 0 ∧
        ¬ (horizonLowerBound L (v 1 0) ≤ tf ∧
          tf ≤ horizonUpperBoundLiteral L vMin (v 1 0) uMin) := by
  let ρ : ℕ → ℝ := fun _ ↦ 1
  let p : ℕ → ℝ → ℝ := fun i t ↦
    if i = 0 then 100 + 20 * t
    else if i = 1 then 50 + 20 * t - (1 / 2) * t ^ 2
    else 149 / 6 + 18 * t + t ^ 2 - (1 / 3) * t ^ 3
  let v : ℕ → ℝ → ℝ := fun i t ↦
    if i = 0 then 20 else if i = 1 then 20 - t else 18 + 2 * t - t ^ 2
  let u : ℕ → ℝ → ℝ := fun i t ↦ if i = 0 then 0 else if i = 1 then -1 else 2 - 2 * t
  refine ⟨10, 30, -5, 3, 5, 2, 1, 2, 38, ρ, p, v, u, ⟨2, by simp⟩,
    by norm_num, by norm_num [v], by norm_num [v], by norm_num, by norm_num,
    by norm_num, by norm_num, fun _ _ ↦ by norm_num [ρ], ?_,
    fun _ _ ↦ by norm_num [Set.mem_Icc, u], by norm_num [p],
    by norm_num [switchingDistance_def, v], by norm_num [switchingDistance_def, v],
    ?_, ?_, ?_⟩
  · rw [isPlatoonControlSolution_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun i hi ↦ ?_, fun t ht i hi ↦ ?_,
      fun t ht ↦ ?_, ?_⟩
    · rw [mem_platoonSet_iff_Icc (by omega)] at hi
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · refine IsSmoothVehicleTrajectoryOn.isVehicleTrajectoryOn (fun t _ ↦ ⟨?_, ?_⟩)
          (by simp only [u, ↓reduceIte, one_ne_zero]; fun_prop)
        · have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
          change HasDerivAt (fun x ↦ 50 + 20 * x - (1 / 2) * x ^ 2) (20 - t) t
          exact (((hasDerivAt_const t (50 : ℝ)).fun_add (hid.const_mul 20)).fun_sub
            ((hid.pow 2).const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
        · have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
          change HasDerivAt (fun x ↦ 20 - x) (-1) t
          exact ((hasDerivAt_const t (20 : ℝ)).fun_sub hid).congr_deriv (by ring)
      · refine IsSmoothVehicleTrajectoryOn.isVehicleTrajectoryOn (fun t _ ↦ ⟨?_, ?_⟩)
          (by simp only [u, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
              fun_prop)
        · have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
          change HasDerivAt (fun x ↦ 149 / 6 + 18 * x + x ^ 2 - (1 / 3) * x ^ 3)
            (18 + 2 * t - t ^ 2) t
          exact ((((hasDerivAt_const t (149 / 6 : ℝ)).fun_add (hid.const_mul 18)).fun_add
            (hid.pow 2)).fun_sub ((hid.pow 3).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)
        · have hid : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id' t
          change HasDerivAt (fun x ↦ 18 + 2 * x - x ^ 2) (2 - 2 * t) t
          exact (((hasDerivAt_const t (18 : ℝ)).fun_add (hid.const_mul 2)).fun_sub
            (hid.pow 2)).congr_deriv (by ring)
    · rw [mem_platoonSet_iff_Icc (by omega)] at hi; simp only [Set.mem_Icc] at ht
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · simp only [Set.mem_Icc, v, u, ↓reduceIte, one_ne_zero]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      · simp only [Set.mem_Icc, v, u, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
          ↓reduceIte]
        exact ⟨⟨by nlinarith, by nlinarith [sq_nonneg (t - 1)]⟩, ⟨by linarith, by linarith⟩⟩
    · rw [isRearEndSafeAt_iff]; intro i hi
      rw [mem_platoonSet_iff_Icc (by omega)] at hi; simp only [Set.mem_Icc] at ht
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · norm_num [vehicleSafeGap_apply, headway_apply, ρ, p, v]
        nlinarith [ht.1, sq_nonneg t]
      · norm_num [vehicleSafeGap_apply, headway_apply, ρ, p, v]
        nlinarith [sq_nonneg (t - 1), mul_nonneg (sq_nonneg (t - 1)) ht.1]
    · have hp_cont (i : ℕ) : Continuous (p i) := by dsimp only [p]; split_ifs <;> fun_prop
      have hv_cont (i : ℕ) : Continuous (v i) := by dsimp only [v]; split_ifs <;> fun_prop
      rw [isPlatoonFormedAt_iff_of_continuousAt
        (fun i _ ↦ ⟨(hp_cont i).continuousAt, (hv_cont i).continuousAt⟩)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [mem_hdvSet] at hi; obtain rfl : i = 2 := by omega
        norm_num [ρ, p, v]
      · rw [mem_platoonSet_iff_Icc (by omega)] at hi
        rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> norm_num [v]
  · have hgt : switchingDistance 10 (v 1 0) (-5) < 38 := by norm_num [switchingDistance_def, v]
    rw [Set.mem_Icc, horizonLowerBound_def, horizonUpperBound_of_gt hgt,
      horizonUpperLong_def, switchingDistance_def]
    norm_num [v]
  · have hgt : switchingDistance 10 (v 1 0) (-5) < 38 := by norm_num [switchingDistance_def, v]
    rw [horizonUpperBoundLiteral_of_gt hgt, horizonUpperLongLiteral_def]
    norm_num [v]
  · have hgt : switchingDistance 10 (v 1 0) (-5) < 38 := by norm_num [switchingDistance_def, v]
    rw [horizonUpperBoundLiteral_of_gt hgt, horizonUpperLongLiteral_def]
    norm_num [v]

end Papers.arxiv_2205_10673
