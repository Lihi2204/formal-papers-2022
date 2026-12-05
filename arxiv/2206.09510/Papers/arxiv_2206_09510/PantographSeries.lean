module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import Papers.arxiv_2206_09510.PantographCoeff

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Local Laurent and Power Series Solutions of the Mirror Pantograph Equation

This module formalizes the power-series convergence (on disks of radius `2` and `π / 2`),
complex and real ODE verification, Laurent uniqueness and existence (`Lemma \ref{SolQ}`), and
concrete witnesses (`k = -4..2`) for the auxiliary mirror pantograph equation from Section 5 of
Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's angle of inclination*
(`arXiv:2206.09510v1`), under standard Lean axioms.

## Main declarations

* `auxPantographFPS`, `auxPantographPowerPart`, `two_le_auxPantographFPS_radius`,
  `ofReal_pi_div_two_le_auxPantographFPS_radius`,
  `hasFPowerSeriesOnBall_auxPantographPowerPart_two`,
  `hasFPowerSeriesOnBall_auxPantographPowerPart`,
  `analyticOnNhd_auxPantographPowerPart_two`, `analyticOnNhd_auxPantographPowerPart`,
  `analyticOnNhd_auxPantographPowerPart_re_two`, `analyticOnNhd_auxPantographPowerPart_re`:
  formal power series and complex/real analyticity of the regular factor on radius `2` and `π / 2`.
* `complexAuxPantographSol`, `auxPantographSol`, `isComplexAuxPantographSolOn_auxPantographSol`,
  `isAuxPantographSolOn_auxPantographSol`, `analyticOnNhd_auxPantographSol`,
  `auxPantographSol_neg_four_eq`: complex and real Laurent-series solutions, ODE satisfaction on
  radius `π / 4`, and closed form `a₀ / sin^4 θ` at `k = -4`.
* `isAuxPantographSolOn_analytic_uniqueness`, `exists_auxPantographSol_iff_eq_pantographRatio`:
  necessity, local uniqueness, and existence criterion `a = (k + 4) / 2 ^ (k + 3)`.
* `auxPantographSol_neg_four_witness`, `auxPantographSol_neg_one_witness`,
  `auxPantographSol_zero_witness`, `auxPantographSol_one_witness`,
  `auxPantographSol_two_witness`, `auxPantographSol_neg_three_two_param_witness`:
  nontrivial concrete witnesses across `k = -4..2` including the `k = -3` two-parameter family.
-/

public section

open Filter Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2206_09510

/-! ### Power series convergence and complex/real analyticity -/

/-- Formal multilinear series over `ℂ` of the regular factor `∑ c_m z^m`. -/
noncomputable def auxPantographFPS (k : ℤ) (a₀ a₁ : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun m ↦ (auxPantographCoeff k a₀ a₁ m : ℂ)

/-- Definitional unfolding of `auxPantographFPS`. -/
theorem auxPantographFPS_def (k : ℤ) (a₀ a₁ : ℝ) : auxPantographFPS k a₀ a₁ =
    FormalMultilinearSeries.ofScalars ℂ fun m ↦ (auxPantographCoeff k a₀ a₁ m : ℂ) := by
  rw [auxPantographFPS]

/-- Scalar coefficient extraction for `auxPantographFPS`. -/
@[simp, grind =] theorem auxPantographFPS_coeff (k : ℤ) (a₀ a₁ : ℝ) (m : ℕ) :
    (auxPantographFPS k a₀ a₁).coeff m = (auxPantographCoeff k a₀ a₁ m : ℂ) := by
  rw [auxPantographFPS_def, FormalMultilinearSeries.coeff_ofScalars]

/-- Regular power-series factor `∑' m, c_m z^m` of the auxiliary pantograph solution on `ℂ`. -/
noncomputable def auxPantographPowerPart (k : ℤ) (a₀ a₁ : ℝ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, (auxPantographCoeff k a₀ a₁ m : ℂ) * z ^ m

/-- Definitional unfolding of `auxPantographPowerPart`. -/
theorem auxPantographPowerPart_def (k : ℤ) (a₀ a₁ : ℝ) (z : ℂ) :
    auxPantographPowerPart k a₀ a₁ z = ∑' m : ℕ, (auxPantographCoeff k a₀ a₁ m : ℂ) * z ^ m := by
  rw [auxPantographPowerPart]

@[simp, grind =] theorem auxPantographPowerPart_zero (k : ℤ) (a₀ a₁ : ℝ) :
    auxPantographPowerPart k a₀ a₁ 0 = (a₀ : ℂ) := by
  rw [auxPantographPowerPart_def, tsum_eq_single 0] <;> simp_all

/-- The convergence radius of `auxPantographFPS k a₀ a₁` is at least `2`. -/
theorem two_le_auxPantographFPS_radius (k : ℤ) (a₀ a₁ : ℝ) :
    (2 : ℝ≥0∞) ≤ (auxPantographFPS k a₀ a₁).radius := by
  obtain ⟨M, hM, hbound⟩ := exists_pos_abs_auxPantographCoeff_le_half k a₀ a₁
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr_lt ↦ ?_
  have hr_lt_two : (r : ℝ) < 2 := by exact_mod_cast hr_lt
  refine FormalMultilinearSeries.le_radius_of_bound _ M fun m ↦ ?_
  rw [auxPantographFPS_def, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (hbound m) (pow_nonneg r.2 m)
  refine h1.trans ?_; rw [mul_assoc, ← mul_pow]
  have hratio : (1 / 2 : ℝ) * (r : ℝ) ≤ 1 := by linarith
  exact mul_le_of_le_one_right hM.le (pow_le_one₀ (mul_nonneg (by norm_num) r.2) hratio)

/-- The convergence radius of `auxPantographFPS k a₀ a₁` is at least `π / 2`. -/
theorem ofReal_pi_div_two_le_auxPantographFPS_radius (k : ℤ) (a₀ a₁ : ℝ) :
    ENNReal.ofReal (Real.pi / 2) ≤ (auxPantographFPS k a₀ a₁).radius := by
  have hle : ENNReal.ofReal (Real.pi / 2) ≤ (2 : ℝ≥0∞) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])
  exact hle.trans (two_le_auxPantographFPS_radius k a₀ a₁)

/-- `auxPantographPowerPart k a₀ a₁` has power series `auxPantographFPS k a₀ a₁` at `0` on
radius `2`. -/
theorem hasFPowerSeriesOnBall_auxPantographPowerPart_two (k : ℤ) (a₀ a₁ : ℝ) :
    HasFPowerSeriesOnBall (auxPantographPowerPart k a₀ a₁) (auxPantographFPS k a₀ a₁) 0 2 := by
  have hr_pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hr_le := two_le_auxPantographFPS_radius k a₀ a₁
  have hfps := ((auxPantographFPS k a₀ a₁).hasFPowerSeriesOnBall
    (lt_of_lt_of_le hr_pos hr_le)).mono hr_pos hr_le
  refine ⟨hr_le, hr_pos, fun {y} hy ↦ ?_⟩
  have hsum := hfps.hasSum hy; rw [zero_add] at hsum ⊢
  rwa [show (auxPantographFPS k a₀ a₁).sum y = auxPantographPowerPart k a₀ a₁ y from
    tsum_congr fun m ↦ by
      rw [auxPantographFPS_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]] at hsum

/-- `auxPantographPowerPart k a₀ a₁` has power series `auxPantographFPS k a₀ a₁` at `0` on
radius `π / 2`. -/
theorem hasFPowerSeriesOnBall_auxPantographPowerPart (k : ℤ) (a₀ a₁ : ℝ) :
    HasFPowerSeriesOnBall (auxPantographPowerPart k a₀ a₁) (auxPantographFPS k a₀ a₁) 0
      (ENNReal.ofReal (Real.pi / 2)) :=
  (hasFPowerSeriesOnBall_auxPantographPowerPart_two k a₀ a₁).mono
    (ENNReal.ofReal_pos.mpr Real.pi_div_two_pos) (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four]))

/-- On `‖z‖ < 2`, the series defining `auxPantographPowerPart k a₀ a₁ z` converges. -/
theorem hasSum_auxPantographPowerPart_of_norm_lt_two {k : ℤ} {a₀ a₁ : ℝ} {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun m : ℕ ↦ (auxPantographCoeff k a₀ a₁ m : ℂ) * z ^ m)
      (auxPantographPowerPart k a₀ a₁ z) := by
  have hy : z ∈ Metric.eball (0 : ℂ) 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, Metric.eball_ofReal, Metric.mem_ball,
      dist_zero_right]
    exact hz
  have h := (hasFPowerSeriesOnBall_auxPantographPowerPart_two k a₀ a₁).hasSum hy
  rw [zero_add] at h
  exact h.congr_fun fun m ↦ by
    rw [auxPantographFPS_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- On `‖z‖ < π / 2`, the series defining `auxPantographPowerPart k a₀ a₁ z` converges. -/
theorem hasSum_auxPantographPowerPart {k : ℤ} {a₀ a₁ : ℝ} {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    HasSum (fun m : ℕ ↦ (auxPantographCoeff k a₀ a₁ m : ℂ) * z ^ m)
      (auxPantographPowerPart k a₀ a₁ z) :=
  hasSum_auxPantographPowerPart_of_norm_lt_two (lt_trans hz (by linarith [Real.pi_lt_four]))

/-- `auxPantographPowerPart k a₀ a₁` is complex-analytic on `Metric.ball 0 2`. -/
theorem analyticOnNhd_auxPantographPowerPart_two (k : ℤ) (a₀ a₁ : ℝ) :
    AnalyticOnNhd ℂ (auxPantographPowerPart k a₀ a₁) (Metric.ball 0 2) := by
  rw [← show Metric.eball (0 : ℂ) 2 = Metric.ball 0 2 by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, Metric.eball_ofReal]]
  exact (hasFPowerSeriesOnBall_auxPantographPowerPart_two k a₀ a₁).analyticOnNhd

/-- `auxPantographPowerPart k a₀ a₁` is complex-analytic on `Metric.ball 0 (π / 2)`. -/
theorem analyticOnNhd_auxPantographPowerPart (k : ℤ) (a₀ a₁ : ℝ) :
    AnalyticOnNhd ℂ (auxPantographPowerPart k a₀ a₁) (Metric.ball 0 (Real.pi / 2)) := by
  rw [← show Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.pi / 2)) = Metric.ball 0 (Real.pi / 2) by
    simp]
  exact (hasFPowerSeriesOnBall_auxPantographPowerPart k a₀ a₁).analyticOnNhd

/-- For real `θ : ℝ`, `(auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re` agrees with the real
series `∑' m, auxPantographCoeff k a₀ a₁ m * θ ^ m`. -/
theorem auxPantographPowerPart_re_ofReal (k : ℤ) (a₀ a₁ θ : ℝ) :
    (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re =
      ∑' m : ℕ, auxPantographCoeff k a₀ a₁ m * θ ^ m := by
  rw [auxPantographPowerPart_def]
  rw [show (∑' m : ℕ, (auxPantographCoeff k a₀ a₁ m : ℂ) * (θ : ℂ) ^ m) =
      ((∑' m : ℕ, auxPantographCoeff k a₀ a₁ m * θ ^ m : ℝ) : ℂ) from by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun m ↦ by push_cast; rfl, Complex.ofReal_re]

/-- On `|θ| < 2`, `∑' m, auxPantographCoeff k a₀ a₁ m * θ ^ m` converges to
`(auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re`. -/
theorem hasSum_auxPantographPowerPart_re_of_abs_lt_two {k : ℤ} {a₀ a₁ θ : ℝ} (hθ : |θ| < 2) :
    HasSum (fun m : ℕ ↦ auxPantographCoeff k a₀ a₁ m * θ ^ m)
      (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re := by
  have hC := hasSum_auxPantographPowerPart_of_norm_lt_two (k := k) (a₀ := a₀) (a₁ := a₁)
    (z := (θ : ℂ)) (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ)
  exact (Complex.reCLM.hasSum hC).congr_fun fun m ↦ by
    simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- On `|θ| < π / 2`, `∑' m, auxPantographCoeff k a₀ a₁ m * θ ^ m` converges to
`(auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re`. -/
theorem hasSum_auxPantographPowerPart_re {k : ℤ} {a₀ a₁ θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    HasSum (fun m : ℕ ↦ auxPantographCoeff k a₀ a₁ m * θ ^ m)
      (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re :=
  hasSum_auxPantographPowerPart_re_of_abs_lt_two (lt_trans hθ (by linarith [Real.pi_lt_four]))

/-- Real power-series representation of `θ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re` on
`(-2, 2)`. -/
theorem hasFPowerSeriesOnBall_auxPantographPowerPart_re_two (k : ℤ) (a₀ a₁ : ℝ) :
    HasFPowerSeriesOnBall (fun θ : ℝ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re)
      (FormalMultilinearSeries.ofScalars ℝ (auxPantographCoeff k a₀ a₁)) 0 2 :=
  hasFPowerSeriesOnBall_re_of_complex (by
    simpa only [auxPantographFPS_def] using
      hasFPowerSeriesOnBall_auxPantographPowerPart_two k a₀ a₁)

/-- Real power-series representation of `θ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re` on
`(-π / 2, π / 2)`. -/
theorem hasFPowerSeriesOnBall_auxPantographPowerPart_re (k : ℤ) (a₀ a₁ : ℝ) :
    HasFPowerSeriesOnBall (fun θ : ℝ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re)
      (FormalMultilinearSeries.ofScalars ℝ (auxPantographCoeff k a₀ a₁)) 0
      (ENNReal.ofReal (Real.pi / 2)) :=
  hasFPowerSeriesOnBall_re_of_complex (by
    simpa only [auxPantographFPS_def] using hasFPowerSeriesOnBall_auxPantographPowerPart k a₀ a₁)

/-- The real restriction `θ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re` is real-analytic on
`Set.Ioo (-2) 2`. -/
theorem analyticOnNhd_auxPantographPowerPart_re_two (k : ℤ) (a₀ a₁ : ℝ) :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re) (Set.Ioo (-2) 2) := by
  rw [← show Metric.eball (0 : ℝ) 2 = Set.Ioo (-2) 2 by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, Metric.eball_ofReal, Real.ball_eq_Ioo,
      zero_sub, zero_add]]
  exact (hasFPowerSeriesOnBall_auxPantographPowerPart_re_two k a₀ a₁).analyticOnNhd

/-- The real restriction `θ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re` is real-analytic on
`Set.Ioo (-(π / 2)) (π / 2)`. -/
theorem analyticOnNhd_auxPantographPowerPart_re (k : ℤ) (a₀ a₁ : ℝ) :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re)
      (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  rw [← show Metric.eball (0 : ℝ) (ENNReal.ofReal (Real.pi / 2)) =
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) by
    rw [Metric.eball_ofReal, Real.ball_eq_Ioo, zero_sub, zero_add]]
  exact (hasFPowerSeriesOnBall_auxPantographPowerPart_re k a₀ a₁).analyticOnNhd

/-! ### Complex and real Laurent-series solutions and ODE verification -/

/-- Complex Laurent-series solution `z ^ k * auxPantographPowerPart k a₀ a₁ z`. -/
noncomputable def complexAuxPantographSol (k : ℤ) (a₀ a₁ : ℝ) (z : ℂ) : ℂ :=
  z ^ k * auxPantographPowerPart k a₀ a₁ z

/-- Definitional unfolding of `complexAuxPantographSol`. -/
theorem complexAuxPantographSol_def (k : ℤ) (a₀ a₁ : ℝ) (z : ℂ) :
    complexAuxPantographSol k a₀ a₁ z = z ^ k * auxPantographPowerPart k a₀ a₁ z := by
  rw [complexAuxPantographSol]

/-- Real Laurent-series solution `θ ^ k * ∑' m, auxPantographCoeff k a₀ a₁ m * θ ^ m`. -/
noncomputable def auxPantographSol (k : ℤ) (a₀ a₁ : ℝ) (θ : ℝ) : ℝ :=
  θ ^ k * (∑' m : ℕ, auxPantographCoeff k a₀ a₁ m * θ ^ m)

/-- Definitional unfolding of `auxPantographSol`. -/
theorem auxPantographSol_def (k : ℤ) (a₀ a₁ : ℝ) (θ : ℝ) :
    auxPantographSol k a₀ a₁ θ = θ ^ k * (∑' m : ℕ, auxPantographCoeff k a₀ a₁ m * θ ^ m) := by
  rw [auxPantographSol]

/-- Compatibility between `auxPantographSol` and `auxPantographPowerPart`. -/
theorem auxPantographSol_eq_zpow_mul_re (k : ℤ) (a₀ a₁ θ : ℝ) :
    auxPantographSol k a₀ a₁ θ = θ ^ k * (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re := by
  rw [auxPantographSol_def, auxPantographPowerPart_re_ofReal]

/-- Compatibility between `complexAuxPantographSol` and `auxPantographSol` on `ℝ`. -/
theorem complexAuxPantographSol_ofReal (k : ℤ) (a₀ a₁ θ : ℝ) :
    complexAuxPantographSol k a₀ a₁ (θ : ℂ) = ((auxPantographSol k a₀ a₁ θ : ℝ) : ℂ) := by
  rw [complexAuxPantographSol_def, auxPantographSol_eq_zpow_mul_re]
  rw [show auxPantographPowerPart k a₀ a₁ (θ : ℂ) =
      (((auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re : ℝ) : ℂ) from by
    rw [auxPantographPowerPart_re_ofReal, auxPantographPowerPart_def, Complex.ofReal_tsum]
    exact tsum_congr fun m ↦ by push_cast; rfl]
  push_cast; rfl

private lemma complexAuxPantographPowerPart_ode (k : ℤ) (a₀ a₁ : ℝ) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 4) :
    Complex.tan z * ((k : ℂ) * auxPantographPowerPart k a₀ a₁ z +
        z * deriv (auxPantographPowerPart k a₀ a₁) z) =
      z * (8 * (2 : ℂ) ^ k * (pantographRatio k : ℂ) *
        auxPantographPowerPart k a₀ a₁ (2 * z) - 4 * auxPantographPowerPart k a₀ a₁ z) := by
  have hz_ball2 : ‖z‖ < Real.pi / 2 := lt_trans hz (by linarith [Real.pi_pos])
  have h2z_ball2 : ‖2 * z‖ < Real.pi / 2 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  have hz_eb : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.pi / 2)) := by
    rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]; exact hz_ball2
  have hzr : (‖z‖₊ : ℝ≥0∞) < ENNReal.ofReal (Real.pi / 2) := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hz_eb
  let f := auxPantographPowerPart k a₀ a₁; let c := auxPantographCoeff k a₀ a₁
  have hfps_f : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (c m : ℂ))
      0 (ENNReal.ofReal (Real.pi / 2)) := by
    simpa only [auxPantographFPS_def] using hasFPowerSeriesOnBall_auxPantographPowerPart k a₀ a₁
  have hfps_lin := hasFPowerSeriesOnBall_smul_add_mul_deriv (k : ℂ) hfps_f
  have htan_norm : Summable fun j : ℕ ↦ ‖Complex.tanSeriesFPS.coeff j * z ^ j‖ := by
    refine (Complex.tanSeriesFPS.summable_norm_mul_pow (r := ‖z‖₊)
      (lt_of_lt_of_le hzr Complex.hasFPowerSeriesOnBall_tan.r_le)).congr fun j ↦ ?_
    conv_lhs => rw [Complex.tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_norm]
    rw [Complex.tanSeriesFPS_coeff, norm_mul, norm_pow]; simp
  have htan_tsum : Complex.tan z = ∑' j : ℕ, Complex.tanSeriesFPS.coeff j * z ^ j := by
    have h := Complex.hasFPowerSeriesOnBall_tan.hasSum hz_eb; rw [zero_add] at h
    refine h.tsum_eq.symm.trans (tsum_congr fun j ↦ ?_)
    conv_lhs => rw [Complex.tanSeriesFPS_def, FormalMultilinearSeries.ofScalars_apply_eq]
    rw [Complex.tanSeriesFPS_coeff, smul_eq_mul]
  have hlin_norm : Summable fun r : ℕ ↦ ‖(((k : ℂ) + (r : ℂ)) * (c r : ℂ)) * z ^ r‖ := by
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using
      (FormalMultilinearSeries.ofScalars ℂ fun r ↦
        ((k : ℂ) + (r : ℂ)) * (c r : ℂ)).summable_norm_mul_pow (r := ‖z‖₊)
        (lt_of_lt_of_le hzr hfps_lin.r_le)
  have hlin_tsum : (k : ℂ) * f z + z * deriv f z =
      ∑' r : ℕ, (((k : ℂ) + (r : ℂ)) * (c r : ℂ)) * z ^ r := by
    have h := hfps_lin.hasSum hz_eb; rw [zero_add] at h
    exact h.tsum_eq.symm.trans (tsum_congr fun r ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul])
  have hprod_term : ∀ n : ℕ, (∑ xy ∈ Finset.antidiagonal n,
      (Complex.tanSeriesFPS.coeff xy.1 * z ^ xy.1) *
        ((((k : ℂ) + (xy.2 : ℂ)) * (c xy.2 : ℂ)) * z ^ xy.2)) =
      (∑ xy ∈ Finset.antidiagonal n,
        Complex.tanSeriesFPS.coeff xy.1 * (((k : ℂ) + (xy.2 : ℂ)) * (c xy.2 : ℂ))) * z ^ n := by
    intro n; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun xy hxy ↦ by rw [← Finset.mem_antidiagonal.mp hxy, pow_add]; ring
  have hprod : Complex.tan z * ((k : ℂ) * f z + z * deriv f z) = ∑' n : ℕ, (∑ xy ∈
      Finset.antidiagonal n, Complex.tanSeriesFPS.coeff xy.1 *
        (((k : ℂ) + (xy.2 : ℂ)) * (c xy.2 : ℂ))) * z ^ n := by
    rw [htan_tsum, hlin_tsum, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      htan_norm hlin_norm]
    exact tsum_congr hprod_term
  have hprod_sum : Summable fun n : ℕ ↦ (∑ xy ∈ Finset.antidiagonal n,
      Complex.tanSeriesFPS.coeff xy.1 * (((k : ℂ) + (xy.2 : ℂ)) * (c xy.2 : ℂ))) * z ^ n :=
    ((summable_norm_sum_mul_antidiagonal_of_summable_norm htan_norm hlin_norm).of_norm).congr
      fun n ↦ hprod_term n
  have hcoeff_succ : ∀ m : ℕ, (∑ xy ∈ Finset.antidiagonal (m + 1),
      Complex.tanSeriesFPS.coeff xy.1 * (((k : ℂ) + (xy.2 : ℂ)) * (c xy.2 : ℂ))) =
      ((2 : ℂ) ^ (k + (m : ℤ) + 3) * (pantographRatio k : ℂ) - 4) * (c m : ℂ) := fun m ↦ by
    rw [sum_antidiagonal_complexTanSeries m (k : ℂ) (fun r ↦ (c r : ℂ))]
    have hrec := congrArg (fun x : ℝ ↦ (x : ℂ))
      (auxPantographDenom_mul_auxPantographCoeff k a₀ a₁ m)
    rw [auxPantographDenom_def] at hrec
    rw [show ∑ i ∈ Finset.Icc 1 (m / 2), (Real.tanSeriesCoeff i : ℂ) * (((k : ℂ) + (m : ℂ) -
        2 * (i : ℂ)) * (c (m - 2 * i) : ℂ)) = ((∑ i ∈ Finset.Icc 1 (m / 2),
        Real.tanSeriesCoeff i * ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) * c (m - 2 * i) : ℝ) : ℂ) from
      by push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← hrec]
    dsimp only [c]; push_cast; ring
  rw [hprod, hprod_sum.tsum_eq_zero_add, show (∑ xy ∈ Finset.antidiagonal 0,
      Complex.tanSeriesFPS.coeff xy.1 * (((k : ℂ) + (xy.2 : ℂ)) * (c xy.2 : ℂ))) * z ^ 0 = 0 by
    simp, zero_add]
  have hrhs_sum : HasSum (fun m : ℕ ↦ ((2 : ℂ) ^ (k + (m : ℤ) + 3) *
      (pantographRatio k : ℂ) - 4) * (c m : ℂ) * z ^ (m + 1))
      (z * (8 * (2 : ℂ) ^ k * (pantographRatio k : ℂ) * f (2 * z) - 4 * f z)) := by
    have hcomb := (((hasSum_auxPantographPowerPart (k := k) (a₀ := a₀) (a₁ := a₁)
        h2z_ball2).mul_left (8 * (2 : ℂ) ^ k * (pantographRatio k : ℂ))).sub
      ((hasSum_auxPantographPowerPart (k := k) (a₀ := a₀) (a₁ := a₁)
        hz_ball2).mul_left 4)).mul_left z
    refine hcomb.congr_fun fun m ↦ ?_
    rw [show (2 : ℂ) ^ (k + (m : ℤ) + 3) = 8 * (2 : ℂ) ^ k * (2 : ℂ) ^ m by
      rw [show (8 : ℂ) = (2 : ℂ) ^ (3 : ℤ) by norm_num,
        show k + (m : ℤ) + 3 = (3 : ℤ) + k + (m : ℤ) by omega,
        zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast], mul_pow, pow_succ']; ring
  rw [← hrhs_sum.tsum_eq]; exact tsum_congr fun m ↦ by rw [hcoeff_succ m]

/-- Complex ODE verification: `complexAuxPantographSol k a₀ a₁` solves the auxiliary pantograph
ODE on `Metric.ball 0 (π / 4) \ {0}` with parameter `pantographRatio k`. -/
theorem isComplexAuxPantographSolOn_auxPantographSol (k : ℤ) (a₀ a₁ : ℝ) :
    IsComplexAuxPantographSolOn (Metric.ball 0 (Real.pi / 4) \ {0}) (pantographRatio k : ℂ)
      (complexAuxPantographSol k a₀ a₁) := by
  rw [isComplexAuxPantographSolOn_iff]; intro z hz
  have hz_ball4 : ‖z‖ < Real.pi / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
  have hz0 : z ≠ 0 := hz.2
  have hf_diff := (analyticOnNhd_auxPantographPowerPart k a₀ a₁ z (by
    rw [Metric.mem_ball, dist_zero_right]; linarith [Real.pi_pos])).differentiableAt
  have hQ_deriv : deriv (complexAuxPantographSol k a₀ a₁) z = z ^ (k - 1) * ((k : ℂ) *
      auxPantographPowerPart k a₀ a₁ z + z * deriv (auxPantographPowerPart k a₀ a₁) z) := by
    have hmul_d := (hasDerivAt_zpow k z (Or.inl hz0)).mul hf_diff.hasDerivAt
    have hsol_eq : complexAuxPantographSol k a₀ a₁ =
        (fun w : ℂ ↦ w ^ k) * auxPantographPowerPart k a₀ a₁ := rfl
    rw [hsol_eq, hmul_d.deriv, show z ^ k = z ^ (k - 1) * z by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, zpow_add₀ hz0, zpow_one]]; ring
  rw [hQ_deriv, show Complex.tan z * (z ^ (k - 1) * ((k : ℂ) * auxPantographPowerPart k a₀ a₁ z +
      z * deriv (auxPantographPowerPart k a₀ a₁) z)) = z ^ (k - 1) * (Complex.tan z *
      ((k : ℂ) * auxPantographPowerPart k a₀ a₁ z +
        z * deriv (auxPantographPowerPart k a₀ a₁) z)) by ring,
    complexAuxPantographPowerPart_ode k a₀ a₁ hz_ball4, complexAuxPantographSol_def,
    complexAuxPantographSol_def, mul_zpow]
  have hzk : z ^ (k - 1) * z = z ^ k := by
    nth_rw 2 [← zpow_one z]; rw [← zpow_add₀ hz0, show k - 1 + 1 = k by omega]
  calc z ^ (k - 1) * (z * (8 * (2 : ℂ) ^ k * (pantographRatio k : ℂ) *
        auxPantographPowerPart k a₀ a₁ (2 * z) - 4 * auxPantographPowerPart k a₀ a₁ z))
      = (z ^ (k - 1) * z) * (8 * (2 : ℂ) ^ k * (pantographRatio k : ℂ) *
          auxPantographPowerPart k a₀ a₁ (2 * z) - 4 * auxPantographPowerPart k a₀ a₁ z) := by ring
    _ = 8 * (pantographRatio k : ℂ) * ((2 : ℂ) ^ k * z ^ k *
          auxPantographPowerPart k a₀ a₁ (2 * z)) -
        4 * (z ^ k * auxPantographPowerPart k a₀ a₁ z) := by rw [hzk]; ring

/-- Real ODE verification: `auxPantographSol k a₀ a₁` solves the auxiliary pantograph ODE on
`(-π / 4, π / 4) \ {0}` with parameter `pantographRatio k`. -/
theorem isAuxPantographSolOn_auxPantographSol (k : ℤ) (a₀ a₁ : ℝ) :
    IsAuxPantographSolOn (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (pantographRatio k)
      (auxPantographSol k a₀ a₁) := by
  rw [isAuxPantographSolOn_iff]; intro θ hθ
  have hC_ode := isComplexAuxPantographSolOn_iff.mp
    (isComplexAuxPantographSolOn_auxPantographSol k a₀ a₁) (θ : ℂ)
    ⟨by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact abs_lt.mpr hθ.1,
      Complex.ofReal_ne_zero.mpr hθ.2⟩
  have hf_diff := (analyticOnNhd_auxPantographPowerPart k a₀ a₁ (θ : ℂ) (by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.pi_pos, abs_lt.mpr hθ.1])).differentiableAt
  have hC_diff : DifferentiableAt ℂ (complexAuxPantographSol k a₀ a₁) (θ : ℂ) :=
    (differentiableAt_zpow.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hθ.2))).mul hf_diff
  have hR_deriv : HasDerivAt (auxPantographSol k a₀ a₁)
      (deriv (complexAuxPantographSol k a₀ a₁) (θ : ℂ)).re θ := by
    simpa [Function.comp_def, complexAuxPantographSol_ofReal] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hC_diff.hasDerivAt.comp_ofReal
  have hre_ode := congrArg Complex.re hC_ode
  rw [← Complex.ofReal_tan, Complex.re_ofReal_mul, ← hR_deriv.deriv] at hre_ode
  have h2C : complexAuxPantographSol k a₀ a₁ (2 * (θ : ℂ)) =
      ((auxPantographSol k a₀ a₁ (2 * θ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, complexAuxPantographSol_ofReal]
  rw [h2C, complexAuxPantographSol_ofReal] at hre_ode; simpa using hre_ode

/-- On `(-π / 2, π / 2) \ {0}`, `auxPantographSol k a₀ a₁` is real-analytic. -/
theorem analyticOnNhd_auxPantographSol (k : ℤ) (a₀ a₁ : ℝ) :
    AnalyticOnNhd ℝ (auxPantographSol k a₀ a₁) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) \ {0}) := by
  intro θ hθ
  have hpow : AnalyticAt ℝ (fun t : ℝ ↦ t ^ k) θ := by
    rcases le_or_gt 0 k with hk | hk
    · convert analyticAt_id.fun_pow k.toNat using 1
      ext t; simp [← zpow_natCast, Int.toNat_of_nonneg hk]
    · convert (analyticAt_id.fun_pow (-k).toNat).inv (pow_ne_zero _ hθ.2) using 1
      ext t; simp [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -k), zpow_neg]
  convert hpow.mul (analyticOnNhd_auxPantographPowerPart_re k a₀ a₁ θ hθ.1) using 1
  ext t; exact auxPantographSol_eq_zpow_mul_re k a₀ a₁ t

/-- Explicit closed form for `k = -4` (`a = 0`) on `(-π, π) \ {0}`. -/
theorem auxPantographSol_neg_four_eq {a₀ a₁ θ : ℝ} (hθ0 : θ ≠ 0) (hθ : |θ| < Real.pi) :
    auxPantographSol (-4) a₀ a₁ θ = a₀ / Real.sin θ ^ 4 := by
  rw [auxPantographSol_def, (hasSum_auxPantographCoeff_neg_four hθ0 hθ).tsum_eq]
  have hsin : Real.sin θ ≠ 0 := by
    have hC := Complex.sin_ne_zero_of_norm_lt_pi (Complex.ofReal_ne_zero.mpr hθ0)
      (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ)
    intro hs; apply hC; rw [← Complex.ofReal_sin, hs, Complex.ofReal_zero]
  rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, div_pow]; field_simp [hθ0, hsin]

/-! ### Necessity and uniqueness (repaired Lemma `\ref{SolQ}`) -/

private lemma hasFPowerSeriesAt_comp_two_mul {f : ℝ → ℝ} {c : ℕ → ℝ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 r) :
    HasFPowerSeriesAt (fun θ : ℝ ↦ f (2 * θ))
      (FormalMultilinearSeries.ofScalars ℝ fun m : ℕ ↦ (2 : ℝ) ^ m * c m) 0 := by
  let q := FormalMultilinearSeries.ofScalars ℝ fun m : ℕ ↦ (2 : ℝ) ^ m * c m
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ntop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hrad : r / 2 ≤ q.radius := ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ by
    have h2ρ : ((2 * ρ : ℝ≥0) : ℝ≥0∞) < r := calc
      ((2 * ρ : ℝ≥0) : ℝ≥0∞) = (ρ : ℝ≥0∞) * 2 := by push_cast; ring
      _ < (r / 2) * 2 := ENNReal.mul_lt_mul_left h2_ne0 h2_ntop hρ
      _ ≤ r := by rw [mul_comm]; exact ENNReal.mul_div_le
    obtain ⟨C, _, hC⟩ := (FormalMultilinearSeries.ofScalars ℝ c).norm_mul_pow_le_of_lt_radius
      (h2ρ.trans_le hf.r_le)
    refine FormalMultilinearSeries.le_radius_of_bound q C fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ m * |c m| * (ρ : ℝ) ^ m = |c m| * (2 * (ρ : ℝ)) ^ m := by rw [mul_pow]; ring
      _ ≤ C := by simpa [FormalMultilinearSeries.ofScalars_norm] using hC m
  refine ⟨r / 2, hrad, ENNReal.half_pos hf.r_pos.ne', fun {y} hy ↦ ?_⟩
  have h2e : ‖(2 : ℝ)‖ₑ = (2 : ℝ≥0∞) := by simp [eNorm_eq_nnNorm]
  have hy2 : 2 * y ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right] at hy ⊢
    calc ‖2 * y‖ₑ = ‖y‖ₑ * 2 := by rw [eNorm_mul, h2e, mul_comm]
      _ < (r / 2) * 2 := ENNReal.mul_lt_mul_left h2_ne0 h2_ntop hy
      _ ≤ r := by rw [mul_comm]; exact ENNReal.mul_div_le
  have hsum := hf.hasSum hy2; rw [zero_add] at hsum ⊢
  exact hsum.congr_fun fun m ↦ by
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]; ring

private lemma isAuxPantographSolOn_coeff_rec {k : ℤ} {a : ℝ} {Q f : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hfp : HasFPowerSeriesOnBall f p 0 r) (hQ : ∀ᶠ θ in 𝓝[≠] 0, Q θ = θ ^ k * f θ)
    (hsol : IsAuxPantographSolOn (Metric.ball 0 ε \ {0}) a Q) :
    ∀ m : ℕ, ((2 : ℝ) ^ (k + (m : ℤ) + 3) * a - ((k : ℝ) + m + 4)) * p.coeff m =
      ∑ i ∈ Finset.Icc 1 (m / 2),
        Real.tanSeriesCoeff i * ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) * p.coeff (m - 2 * i) := by
  have hfp_sc : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ p.coeff) 0 r := by
    simpa only [← formalMultilinearSeries_eq_ofScalars p] using hfp
  have hf_at : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ p.coeff) 0 := ⟨r, hfp_sc⟩
  have hmem_Q : {θ : ℝ | Q θ = θ ^ k * f θ} ∈ 𝓝[≠] (0 : ℝ) := hQ
  rw [Metric.mem_nhdsWithin_iff] at hmem_Q; obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hmem_Q
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hfp.r_pos)
  let δ : ℝ := min (ε / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
  have hδ_1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_2 : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hode_nhds : (fun θ : ℝ ↦ Real.tan θ * ((k : ℝ) * f θ + θ * deriv f θ)) =ᶠ[𝓝 0]
      (fun θ : ℝ ↦ θ * (8 * (2 : ℝ) ^ k * a * f (2 * θ) - 4 * f θ)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with θ hθ
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
    by_cases hθ0 : θ = 0
    · subst hθ0; simp
    · have hQ_near : Q =ᶠ[𝓝 θ] fun t : ℝ ↦ t ^ k * f t :=
        Eventually.mono ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds
          ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith, hθ0⟩)
          fun _ ht ↦ hδ₁ ht
      have hfd := (hfp.analyticOnNhd θ (hδ₂ (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith))).differentiableAt
      have hsol_θ := isAuxPantographSolOn_iff.mp hsol θ ⟨by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith, hθ0⟩
      rw [show deriv Q θ = (k : ℝ) * θ ^ (k - 1) * f θ + θ ^ k * deriv f θ from by
            rw [hQ_near.deriv_eq]
            exact ((hasDerivAt_zpow k θ (Or.inl hθ0)).mul hfd.hasDerivAt).deriv,
        hQ_near.eq_of_nhds, hδ₁ ⟨by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
          linarith, mul_ne_zero two_ne_zero hθ0⟩] at hsol_θ
      have hzk : θ ^ k = θ ^ (k - 1) * θ := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, zpow_add₀ hθ0, zpow_one]
      apply mul_left_cancel₀ (zpow_ne_zero (k - 1) hθ0)
      calc θ ^ (k - 1) * (Real.tan θ * ((k : ℝ) * f θ + θ * deriv f θ))
          = Real.tan θ * ((k : ℝ) * θ ^ (k - 1) * f θ + (θ ^ (k - 1) * θ) * deriv f θ) := by
              ring
        _ = Real.tan θ * ((k : ℝ) * θ ^ (k - 1) * f θ + θ ^ k * deriv f θ) := by rw [← hzk]
        _ = 8 * a * ((2 * θ) ^ k * f (2 * θ)) - 4 * (θ ^ k * f θ) := hsol_θ
        _ = θ ^ (k - 1) * (θ * (8 * (2 : ℝ) ^ k * a * f (2 * θ) - 4 * f θ)) := by
            rw [mul_zpow, hzk]; ring
  have hlin_fps := (hasFPowerSeriesOnBall_smul_add_mul_deriv (k : ℝ) hfp_sc).hasFPowerSeriesAt
  have htan_fps := Real.hasFPowerSeriesOnBall_tan.hasFPowerSeriesAt
  obtain ⟨rprod, hrprod⟩ := htan_fps.analyticAt.mul hlin_fps.analyticAt
  have hrhs_inner_fps : HasFPowerSeriesAt (fun θ : ℝ ↦ 8 * (2 : ℝ) ^ k * a * f (2 * θ) - 4 * f θ)
      (FormalMultilinearSeries.ofScalars ℝ fun m : ℕ ↦
        (8 * (2 : ℝ) ^ k * a * (2 : ℝ) ^ m - 4) * p.coeff m) 0 := by
    have h1 := (hasFPowerSeriesAt_comp_two_mul hfp_sc).const_smul (c := 8 * (2 : ℝ) ^ k * a)
    have h2 := hf_at.const_smul (c := (4 : ℝ))
    rw [← FormalMultilinearSeries.ofScalars_smul] at h1 h2; convert h1.sub h2 using 1
    rw [← FormalMultilinearSeries.ofScalars_sub]; congr 1; ext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨r_rhs_inner, hr_rhs_inner⟩ := hrhs_inner_fps
  have heq_fps := hrprod.eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesOnBall_mul_id hr_rhs_inner).hasFPowerSeriesAt hode_nhds
  intro m; have hcm := htan_fps.coeff_mul hlin_fps hrprod (m + 1)
  simp_rw [FormalMultilinearSeries.coeff_ofScalars] at hcm
  rw [heq_fps, FormalMultilinearSeries.coeff_ofScalars, ite_eq_right (Nat.succ_ne_zero m),
    Nat.add_sub_cancel, sum_antidiagonal_succ_even_odd m Real.tanSeriesFPS.coeff
      (fun r ↦ ((k : ℝ) + r) * p.coeff r) Real.tanSeriesFPS_coeff_two_mul,
    Real.tanSeriesFPS_coeff, ite_eq_left (by decide : Odd 1), show (1 : ℕ) / 2 = 0 by norm_num,
    Real.tanSeriesCoeff_zero, one_mul] at hcm
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (m / 2), Real.tanSeriesFPS.coeff (2 * i + 1) *
      (((k : ℝ) + ((m - 2 * i : ℕ) : ℝ)) * p.coeff (m - 2 * i)) =
      ∑ i ∈ Finset.Icc 1 (m / 2), Real.tanSeriesCoeff i * ((k : ℝ) + (m : ℝ) - 2 * (i : ℝ)) *
        p.coeff (m - 2 * i) := Finset.sum_congr rfl fun i hi ↦ by
    have hi2 : 2 * i ≤ m := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [Real.tanSeriesFPS_coeff_two_mul_add_one i, Nat.cast_sub hi2]; push_cast; ring
  have hpow2 : (2 : ℝ) ^ (k + (m : ℤ) + 3) = 8 * (2 : ℝ) ^ k * (2 : ℝ) ^ m := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num,
      show k + (m : ℤ) + 3 = (3 : ℤ) + k + (m : ℤ) by omega,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
  rw [hsum_eq] at hcm; rw [hpow2]; linarith

private lemma eventuallyEq_auxPantographPowerPart_re_of_coeff_eq {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (hfp : HasFPowerSeriesOnBall f p 0 r) {k : ℤ} {a₀ a₁ : ℝ}
    (hcoeff : p.coeff = auxPantographCoeff k a₀ a₁) :
    ∀ᶠ θ in 𝓝 0, f θ = (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re := by
  have hfp_sc : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ p.coeff) 0 r := by
    simpa only [← formalMultilinearSeries_eq_ofScalars p] using hfp
  have hg_fps : HasFPowerSeriesOnBall (fun θ : ℝ ↦ (auxPantographPowerPart k a₀ a₁ (θ : ℂ)).re)
      (FormalMultilinearSeries.ofScalars ℝ p.coeff) 0 (ENNReal.ofReal (Real.pi / 2)) := by
    simpa only [hcoeff] using hasFPowerSeriesOnBall_auxPantographPowerPart_re k a₀ a₁
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (lt_min hfp_sc.r_pos hg_fps.r_pos)] with θ hθ
  have h1 := hfp_sc.hasSum (Metric.eball_subset_eball (min_le_left _ _) hθ)
  have h2 := hg_fps.hasSum (Metric.eball_subset_eball (min_le_right _ _) hθ)
  rw [zero_add] at h1 h2; exact h1.unique h2

/-- Necessity and uniqueness of the formal/analytic solution to the auxiliary pantograph
equation `tan θ * Q'(θ) = 8 * a * Q(2 * θ) - 4 * Q(θ)`:
if `Q θ = θ ^ k * f θ` near `0` (`θ ≠ 0`) with `f` analytic at `0`, `f 0 ≠ 0`, and
`IsAuxPantographSolOn (Metric.ball 0 ε \ {0}) a Q` for some `ε > 0`, then `a = pantographRatio k`
and `f` agrees near `0` with `auxPantographPowerPart k (f 0) 0` (or `deriv f 0` when `k = -3`). -/
theorem isAuxPantographSolOn_analytic_uniqueness {k : ℤ} {a : ℝ} {Q f : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : AnalyticAt ℝ f 0) (hf0 : f 0 ≠ 0)
    (hQ : ∀ᶠ θ in 𝓝[≠] 0, Q θ = θ ^ k * f θ)
    (hsol : IsAuxPantographSolOn (Metric.ball 0 ε \ {0}) a Q) :
    a = pantographRatio k ∧
      (k ≠ -3 → ∀ᶠ θ in 𝓝 0, f θ = (auxPantographPowerPart k (f 0) 0 (θ : ℂ)).re) ∧
      (k = -3 → ∀ᶠ θ in 𝓝 0,
        f θ = (auxPantographPowerPart (-3) (f 0) (deriv f 0) (θ : ℂ)).re) := by
  obtain ⟨p, r, hfp⟩ := hf; have hrec := isAuxPantographSolOn_coeff_rec hε hfp hQ hsol
  have hc0 : p.coeff 0 = f 0 := by change p 0 (fun _ ↦ 1) = f 0; exact hfp.coeff_zero 1
  have hc1 : p.coeff 1 = deriv f 0 := by
    have h := hfp.factorial_smul 1 1
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_one, Nat.factorial_one, one_smul] at h
    exact h
  have ha_eq : a = pantographRatio k := by
    have h0 := hrec 0; simp only [Nat.cast_zero, add_zero, Nat.zero_div,
      Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty] at h0
    have hfac0 := (mul_eq_zero.mp h0).resolve_right (hc0 ▸ hf0)
    rw [pantographRatio_def]
    field_simp [zpow_ne_zero (k + 3) (by norm_num : (2 : ℝ) ≠ 0)]; linarith
  have hmatch : ∀ a₁ : ℝ, (k = -3 → p.coeff 1 = a₁) → p.coeff = auxPantographCoeff k (f 0) a₁ := by
    intro a₁ ha₁; ext m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | n
      · simp [hc0]
      · by_cases hk : k = -3
        · subst hk; simp [ha₁ rfl]
        · have h1 := hrec 1; rw [ha_eq] at h1
          have hden1 : auxPantographDenom k 1 * p.coeff 1 = 0 := by
            simpa [auxPantographDenom_def] using h1
          have hp1 : p.coeff 1 = 0 := (mul_eq_zero.mp hden1).resolve_left
            (auxPantographDenom_ne_zero le_rfl fun h ↦ hk h.1)
          simp [hp1, hk]
      · have hn2 := hrec (n + 2); rw [ha_eq] at hn2
        have hden : auxPantographDenom k (n + 2) * p.coeff (n + 2) =
            ∑ i ∈ Finset.Icc 1 ((n + 2) / 2), Real.tanSeriesCoeff i *
              ((k : ℝ) + ((n + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) * p.coeff ((n + 2) - 2 * i) := by
          simpa only [auxPantographDenom_def, Nat.cast_add, Nat.cast_ofNat] using hn2
        rw [auxPantographCoeff_succ_succ]; field_simp [auxPantographDenom_ne_zero (k := k)
          (m := n + 2) (by omega) (by omega)]
        rw [mul_comm (p.coeff _), hden]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1; rw [ih ((n + 2) - 2 * i) (by omega)]
  refine ⟨ha_eq, fun hk3 ↦ eventuallyEq_auxPantographPowerPart_re_of_coeff_eq hfp
    (hmatch 0 fun h ↦ False.elim (hk3 h)), ?_⟩
  rintro rfl; exact eventuallyEq_auxPantographPowerPart_re_of_coeff_eq hfp
    (hmatch (deriv f 0) fun _ ↦ hc1)

/-- Existence of a local analytic-factor Laurent solution `Q(θ) = θ ^ k * f(θ)` (`f(0) ≠ 0`)
to the auxiliary pantograph ODE holds if and only if `a = pantographRatio k`. -/
theorem exists_auxPantographSol_iff_eq_pantographRatio (k : ℤ) (a : ℝ) :
    (∃ (Q f : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ AnalyticAt ℝ f 0 ∧ f 0 ≠ 0 ∧
        (∀ θ ∈ Metric.ball (0 : ℝ) ε \ {0}, Q θ = θ ^ k * f θ) ∧
        IsAuxPantographSolOn (Metric.ball 0 ε \ {0}) a Q) ↔ a = pantographRatio k := by
  refine ⟨fun ⟨Q, f, ε, hε, hf, hf0, hQ, hsol⟩ ↦
      (isAuxPantographSolOn_analytic_uniqueness hε hf hf0
        (Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, fun θ hθ ↦ hQ θ hθ⟩) hsol).1, ?_⟩
  rintro rfl
  refine ⟨auxPantographSol k 1 0, fun θ : ℝ ↦ (auxPantographPowerPart k 1 0 (θ : ℂ)).re,
    Real.pi / 4, by positivity [Real.pi_pos], analyticOnNhd_auxPantographPowerPart_re k 1 0 0
      (by constructor <;> linarith [Real.pi_pos]),
    by simp, fun θ _ ↦ auxPantographSol_eq_zpow_mul_re k 1 0 θ, ?_⟩
  rw [show Metric.ball (0 : ℝ) (Real.pi / 4) \ {0} = Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}
    by rw [Real.ball_eq_Ioo, zero_sub, zero_add]]
  exact isAuxPantographSolOn_auxPantographSol k 1 0

/-! ### Concrete nontrivial witnesses (`k = -4..2`) -/

/-- Parabolic mirror witness (`k = -4`, `a = 0`). -/
theorem auxPantographSol_neg_four_witness : pantographRatio (-4) = 0 ∧
    auxPantographCoeff (-4) 1 0 2 = 2 / 3 ∧ (∀ θ : ℝ, θ ≠ 0 → |θ| < Real.pi →
      auxPantographSol (-4) 1 0 θ = 1 / Real.sin θ ^ 4) ∧ IsAuxPantographSolOn
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) 0 (auxPantographSol (-4) 1 0) :=
  ⟨pantographRatio_neg_four, by rw [auxPantographCoeff_two_eq, auxPantographDenom_eq]; norm_num,
    fun _ hθ0 hθ ↦ auxPantographSol_neg_four_eq hθ0 hθ,
    by simpa only [pantographRatio_neg_four] using isAuxPantographSolOn_auxPantographSol (-4) 1 0⟩

/-- Opposite-sign witness (`k = -1`, `a = 3 / 4`, `c₂ = -1 / 21 < 0`). -/
theorem auxPantographSol_neg_one_witness : pantographRatio (-1) = 3 / 4 ∧
    auxPantographCoeff (-1) 1 0 2 = -1 / 21 ∧ IsAuxPantographSolOn
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (3 / 4) (auxPantographSol (-1) 1 0) := by
  have hr : pantographRatio (-1) = 3 / 4 := by rw [pantographRatio_def]; norm_num
  exact ⟨hr, by rw [auxPantographCoeff_two_eq, auxPantographDenom_eq]; norm_num,
    by simpa only [hr] using isAuxPantographSolOn_auxPantographSol (-1) 1 0⟩

/-- Cycloidal witness (`k = 0`, `a = 1 / 2`): `auxPantographSol 0 a₀ a₁` is constant `a₀`. -/
theorem auxPantographSol_zero_witness (a₀ a₁ : ℝ) : pantographRatio 0 = 1 / 2 ∧
    (∀ θ : ℝ, auxPantographSol 0 a₀ a₁ θ = a₀) ∧ IsAuxPantographSolOn
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (1 / 2) (fun _ : ℝ ↦ a₀) := by
  have heq : auxPantographSol 0 a₀ a₁ = fun _ : ℝ ↦ a₀ := funext fun θ ↦ by
    rw [auxPantographSol_def, zpow_zero, one_mul, tsum_eq_single 0]
    · simp
    · intro m hm; rw [auxPantographCoeff_zero_eq_zero (Nat.pos_of_ne_zero hm), zero_mul]
  refine ⟨pantographRatio_zero, fun θ ↦ congrFun heq θ, ?_⟩
  have h := isAuxPantographSolOn_auxPantographSol 0 a₀ a₁
  rw [pantographRatio_zero, heq] at h; exact h

/-- First positive-exponent mirror witness (`k = 1`, `a = 5 / 16`, `c₂ = 1 / 39`). -/
theorem auxPantographSol_one_witness : pantographRatio 1 = 5 / 16 ∧
    auxPantographCoeff 1 1 0 2 = 1 / 39 ∧ IsAuxPantographSolOn
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (5 / 16) (auxPantographSol 1 1 0) :=
  ⟨pantographRatio_one, by rw [auxPantographCoeff_two_eq, auxPantographDenom_eq]; norm_num,
    by simpa only [pantographRatio_one] using isAuxPantographSolOn_auxPantographSol 1 1 0⟩

/-- Second positive-exponent mirror witness (`k = 2`, `a = 3 / 16`, `c₂ = 1 / 24`). -/
theorem auxPantographSol_two_witness : pantographRatio 2 = 3 / 16 ∧
    auxPantographCoeff 2 1 0 2 = 1 / 24 ∧ IsAuxPantographSolOn
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) (3 / 16) (auxPantographSol 2 1 0) :=
  ⟨pantographRatio_two, by rw [auxPantographCoeff_two_eq, auxPantographDenom_eq]; norm_num,
    by simpa only [pantographRatio_two] using isAuxPantographSolOn_auxPantographSol 2 1 0⟩

/-- Resonance witness at `a = 1`: `pantographRatio (-3) = pantographRatio (-2) = 1`, and at
`k = -3` the free parameter `a₁` gives distinct solutions to the auxiliary pantograph ODE. -/
theorem auxPantographSol_neg_three_two_param_witness : pantographRatio (-3) = 1 ∧
    pantographRatio (-2) = 1 ∧ auxPantographCoeff (-3) 1 0 1 = 0 ∧
    auxPantographCoeff (-3) 1 1 1 = 1 ∧ IsAuxPantographSolOn
      (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) 1 (auxPantographSol (-3) 1 0) ∧
    IsAuxPantographSolOn (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) \ {0}) 1
      (auxPantographSol (-3) 1 1) :=
  ⟨pantographRatio_neg_three, pantographRatio_neg_two, by simp, by simp,
    by simpa only [pantographRatio_neg_three] using isAuxPantographSolOn_auxPantographSol (-3) 1 0,
    by simpa only [pantographRatio_neg_three] using isAuxPantographSolOn_auxPantographSol (-3) 1 1⟩

end Papers.arxiv_2206_09510
