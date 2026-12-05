module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Wang and Mehran Mesbahi,
   "To charge in-flight or not: an inquiry into parallel-hybrid electric aircraft configurations
   via optimal control", arXiv:2208.08969 (v1), https://arxiv.org/abs/2208.08969.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2208_08969.PropulsionDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Architecture Comparison and Fuel-Consumption Conservation Laws for Parallel-Hybrid Cruise

This file formalizes specific fuel consumption (SFC) monotonicity, piecewise-smooth connected vs.
independent cruise trajectory admissibility, the control-elimination conservation law, and
analytical fuel-consumption comparisons for parallel-hybrid electric aircraft (HEA), following
Sections II-B, IV-A (Eq. (14)), V-A, and V-B of Wang and Mesbahi (`arXiv:2208.08969v1`).

## Main declarations

* `Dynamics.engineSFC`, `Dynamics.engineSFC_eq_div_add`, `Dynamics.engineSFC_strictAntiOn`,
  `Dynamics.engineSFC_charging_lt_engineAlone`, `Dynamics.engineSFC_powerSplit_lt_engineAlone`,
  `Dynamics.engineSFC_postCharging_eq_engineAlone`: affine-flow SFC and cruise mode comparisons.
* `Dynamics.printedHomogeneousFuelFlow_constant_sfc_and_zero_idle`,
  `Dynamics.exists_printedHomogeneousFuelFlow_witness`,
  `Dynamics.tableIII_remainingCharge_and_climbFuel_diff`,
  `Dynamics.printedPathCapacity400_contradicts_tableIII`,
  `Dynamics.printedCruiseFuelDiff033_ne_actual`,
  `Dynamics.printedCase2Case4TerminalCharge_contradictions`: Table III charge/fuel identities,
  discrepancy, and non-vacuity witnesses for printed fuel flow, parallel-path capacity, cruise
  fuel difference, and terminal charge.
* `Dynamics.IsPiecewisePhysicalCruiseOn`, `Dynamics.cruiseStateVec`, `Dynamics.cruiseDynamicsField`,
  `Dynamics.IsConnectedCruiseAdmissible`,
  `Dynamics.isPiecewiseAdmissibleProcess_of_isConnectedCruiseAdmissible`,
  `Dynamics.fuelConsumed_eq_bolzaCost`, `Dynamics.IsIndependentCruiseAdmissible`,
  `Dynamics.neg_cruiseBatteryCurrent_nonpos_iff`,
  `Dynamics.scaledChargeRate_nonpos_iff_cruiseBatteryCurrent_nonneg`,
  `Dynamics.IsIndependentCruiseAdmissible.isConnectedCruiseAdmissible`,
  `Dynamics.connected_fuel_le_independent_of_global_opt`,
  `Dynamics.isIndependentCruiseAdmissible_engineThenMotor`: piecewise-smooth cruise processes,
  2D `MaximumPrinciple.Basic` embedding, architecture admissibility, global optimality comparison,
  and engine-then-motor structure.
* `Dynamics.physical_mass_charge_rate_conservation`,
  `Dynamics.scaled_mass_charge_rate_conservation`, `Dynamics.cruise_fuel_from_throttle_integral_eq`,
  `Dynamics.cruise_fuel_consumption_eq`,
  `Dynamics.antitoneOn_charge_of_isIndependentCruiseAdmissible`: conservation laws and exact cruise
  fuel decomposition.
* `Dynamics.cruise_fuel_diff_terminal_charge_eq`, `Dynamics.cruise_fuel_diff_same_boundary_eq`,
  `Dynamics.abs_cruise_fuel_diff_same_boundary_le`, `Dynamics.abs_cruise_fuel_diff_contraction_le`,
  `Dynamics.abs_cruise_fuel_diff_same_boundary_contraction_le`,
  `Dynamics.conceptualHEA_cruise_box_bound_lt`, `Dynamics.conceptualHEA_cruise_charging_saving_lt`,
  `Dynamics.case2_vs_case3_fuel_excess_gt`,
  `Dynamics.independent_heavier_pack_saves_fuel_of_induced_drag_lt`,
  `Dynamics.independent_heavier_pack_saves_fuel_of_charge_bound`,
  `Dynamics.case1_vs_case3_fuel_saving`,
  `Dynamics.case1_vs_case3_combined_climb_cruise_fuel_saving`,
  `Dynamics.case2_vs_case4_fuel_saving_of_minMass`, `Dynamics.case2_vs_case4_fuel_saving`,
  `Dynamics.case2_vs_case4_combined_climb_cruise_fuel_saving`,
  `Dynamics.twoArcWitness_isPiecewisePhysicalCruiseOn`,
  `Dynamics.exists_isIndependentCruiseAdmissible_engineThenMotor_witness`,
  `Dynamics.heavierPackWitness_saves_fuel`: analytical fuel bounds, `0-400 km` Cases 1-4
  (cruise and combined climb+cruise), and concrete non-vacuity trajectory witnesses.

## Source correspondence

Formalizes material from `arXiv:2208.08969v1`:
* Section II-B: `engineSFC`, `engineSFC_strictAntiOn`.
* Section IV-A:
  `printedHomogeneousFuelFlow_constant_sfc_and_zero_idle`,
  `exists_printedHomogeneousFuelFlow_witness`.
* Section V-A: `engineSFC_charging_lt_engineAlone`,
  `engineSFC_postCharging_eq_engineAlone`, `printedCruiseFuelDiff033_ne_actual`,
  `IsPiecewisePhysicalCruiseOn`, `cruiseStateVec`, `cruiseDynamicsField`,
  `IsConnectedCruiseAdmissible`, `isPiecewiseAdmissibleProcess_of_isConnectedCruiseAdmissible`,
  `fuelConsumed_eq_bolzaCost`, `IsIndependentCruiseAdmissible`,
  `neg_cruiseBatteryCurrent_nonpos_iff`, `scaledChargeRate_nonpos_iff_cruiseBatteryCurrent_nonneg`,
  `IsIndependentCruiseAdmissible.isConnectedCruiseAdmissible`,
  `connected_fuel_le_independent_of_global_opt`, `isIndependentCruiseAdmissible_engineThenMotor`,
  `physical_mass_charge_rate_conservation`, `cruise_fuel_consumption_eq`,
  `cruise_fuel_diff_same_boundary_eq`, `abs_cruise_fuel_diff_same_boundary_le`,
  `abs_cruise_fuel_diff_contraction_le`, `conceptualHEA_cruise_charging_saving_lt`.
* Section V-B:
  `tableIII_remainingCharge_and_climbFuel_diff`, `printedPathCapacity400_contradicts_tableIII`,
  `printedCase2Case4TerminalCharge_contradictions`,
  `cruise_fuel_diff_terminal_charge_eq`, `case2_vs_case3_fuel_excess_gt`,
  `independent_heavier_pack_saves_fuel_of_induced_drag_lt`,
  `independent_heavier_pack_saves_fuel_of_charge_bound`, `case1_vs_case3_fuel_saving`,
  `case1_vs_case3_combined_climb_cruise_fuel_saving`, `case2_vs_case4_fuel_saving_of_minMass`,
  `case2_vs_case4_fuel_saving`, `case2_vs_case4_combined_climb_cruise_fuel_saving`.

## Formalization Notes

* In , fuel flow is printed as
  `-(c_1 P_{e,out} + c_2 P_{e,out}) = \tilde{c}_1 \tau + \tilde{c}_2`; this forces `\tilde{c}_2 = 0`
  and constant SFC `c_1 + c_2` (`printedHomogeneousFuelFlow_constant_sfc_and_zero_idle`), whereas
  affine flow `-(c_0 + c_1 P_{e,out})` (`c_0 > 0`) matches strictly decreasing SFC.
* In Section V-A (`main.tex:408` vs. `main.tex:362,376`), non-charging cruise fuel `311.08 kg`
  minus charging cruise fuel `310.8 kg` equals `0.28 kg`, not `0.33 kg`
  (`printedCruiseFuelDiff033_ne_actual`).
* In Section V-B prose, each parallel battery path is printed as `400 Ah`, whereas
   uses `200 Ah` per path (`printedPathCapacity400_contradicts_tableIII`).
* In Section V-B (`main.tex:446` vs. `main.tex:441,443,474,476`), Case 2 (`Q = 400 Ah`,
  `\theta_f = 1`) has terminal charge `400 Ah` (not `200 Ah`), and Case 4 (`Q = 600 Ah`,
  `\theta_f = 0.67`) has terminal charge `402 Ah` (neither `200 Ah` nor `400 Ah`)
  (`printedCase2Case4TerminalCharge_contradictions`).
-/

@[expose] public section

namespace Papers.arxiv_2208_08969

namespace Dynamics

/-! ### Engine Specific Fuel Consumption (SFC) and Erratum Witnesses -/

/-- Engine specific fuel consumption `(c₀ + c₁ * pOut) / pOut` for affine fuel flow. -/
noncomputable def engineSFC (c₀ c₁ pOut : ℝ) : ℝ := (c₀ + c₁ * pOut) / pOut

theorem engineSFC_def (c₀ c₁ pOut : ℝ) : engineSFC c₀ c₁ pOut = (c₀ + c₁ * pOut) / pOut := rfl

@[simp, grind =]
theorem engineSFC_apply (c₀ c₁ pOut : ℝ) : engineSFC c₀ c₁ pOut = (c₀ + c₁ * pOut) / pOut := rfl

/-- At nonzero output power `pOut`, `engineSFC c₀ c₁ pOut` equals `c₀ / pOut + c₁`. -/
theorem engineSFC_eq_div_add {c₀ c₁ pOut : ℝ} (hp : pOut ≠ 0) :
    engineSFC c₀ c₁ pOut = c₀ / pOut + c₁ := by
  rw [engineSFC_apply, add_div, mul_div_cancel_right₀ _ hp]

/-- For positive idle fuel flow `c₀ > 0`, `engineSFC c₀ c₁` is strictly decreasing on `(0, ∞)`. -/
theorem engineSFC_strictAntiOn {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) :
    StrictAntiOn (engineSFC c₀ c₁) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hp₁_pos : 0 < p₁ := hp₁
  have hp₂_pos : 0 < p₂ := hp₂
  rw [engineSFC_eq_div_add hp₁_pos.ne', engineSFC_eq_div_add hp₂_pos.ne']
  linarith [div_lt_div_of_pos_left hc₀ hp₁_pos hlt]

/-- Raising throttle from `τAlone` to `τCharge` during in-flight charging increases engine output
power and strictly lowers SFC whenever `c₀ > 0` and `pEmax > 0`. -/
theorem engineSFC_charging_lt_engineAlone {c₀ c₁ pEmax τAlone τCharge : ℝ}
    (hτ₀ : 0 < τAlone) (hτ : τAlone < τCharge) (hpE : 0 < pEmax) (hc₀ : 0 < c₀) :
    engineOutPower pEmax τAlone < engineOutPower pEmax τCharge ∧
      engineSFC c₀ c₁ (engineOutPower pEmax τCharge) <
        engineSFC c₀ c₁ (engineOutPower pEmax τAlone) := by
  have hp₁ : 0 < engineOutPower pEmax τAlone := by rw [engineOutPower_apply]; exact mul_pos hτ₀ hpE
  have hplt : engineOutPower pEmax τAlone < engineOutPower pEmax τCharge := by
    rw [engineOutPower_apply, engineOutPower_apply]; exact mul_lt_mul_of_pos_right hτ hpE
  exact ⟨hplt, engineSFC_strictAntiOn hc₀ hp₁ (hp₁.trans hplt) hplt⟩

/-- At fixed thrust `T` and speed `v`, power-split charging mode requires strictly higher throttle
than engine-alone mode and achieves strictly lower SFC when `c₀, ηm, U, pEmax > 0`. -/
theorem engineSFC_powerSplit_lt_engineAlone {c₀ c₁ ηp ηm U pEmax v T τAlone τCharge : ℝ}
    (hc₀ : 0 < c₀) (hηm : 0 < ηm) (hU : 0 < U) (hpE : 0 < pEmax)
    (hAlone : IsEngineAloneMode τAlone (cruiseBatteryCurrent ηp ηm U pEmax v T τAlone))
    (hSplit : IsPowerSplitMode τCharge (cruiseBatteryCurrent ηp ηm U pEmax v T τCharge)) :
    engineOutPower pEmax τAlone < engineOutPower pEmax τCharge ∧
      engineSFC c₀ c₁ (engineOutPower pEmax τCharge) <
        engineSFC c₀ c₁ (engineOutPower pEmax τAlone) := by
  rw [isEngineAloneMode_iff, cruiseBatteryCurrent_apply] at hAlone
  rw [isPowerSplitMode_iff, cruiseBatteryCurrent_apply] at hSplit
  have hden : 0 < ηm * U := mul_pos hηm hU
  have hnum_eq : T * v / ηp - τAlone * pEmax = 0 :=
    (div_eq_zero_iff.mp hAlone.2).resolve_right hden.ne'
  have hnum_neg : T * v / ηp - τCharge * pEmax < 0 := by
    rcases div_neg_iff.mp hSplit.2 with ⟨_, hneg⟩ | ⟨hneg, _⟩ <;> [linarith; exact hneg]
  exact engineSFC_charging_lt_engineAlone hAlone.1
    (lt_of_mul_lt_mul_right (by linarith : τAlone * pEmax < τCharge * pEmax) hpE.le) hpE hc₀

/-- When battery current returns to zero (engine-alone operation), equal thrust demand `T` at speed
`v` forces equal throttle `T * v / (ηp * pEmax)` and identical SFC. -/
theorem engineSFC_postCharging_eq_engineAlone {c₀ c₁ ηp ηm U pEmax v T τ₁ τ₂ : ℝ}
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0) (hpE : pEmax ≠ 0)
    (h₁ : IsEngineAloneMode τ₁ (cruiseBatteryCurrent ηp ηm U pEmax v T τ₁))
    (h₂ : IsEngineAloneMode τ₂ (cruiseBatteryCurrent ηp ηm U pEmax v T τ₂)) :
    τ₁ = T * v / (ηp * pEmax) ∧ τ₂ = T * v / (ηp * pEmax) ∧
      engineSFC c₀ c₁ (engineOutPower pEmax τ₁) = engineSFC c₀ c₁ (engineOutPower pEmax τ₂) := by
  rw [isEngineAloneMode_iff, cruiseBatteryCurrent_apply] at h₁ h₂
  have hden : ηm * U ≠ 0 := mul_ne_zero hηm hU
  have hnum₁ : T * v / ηp - τ₁ * pEmax = 0 := (div_eq_zero_iff.mp h₁.2).resolve_right hden
  have hnum₂ : T * v / ηp - τ₂ * pEmax = 0 := (div_eq_zero_iff.mp h₂.2).resolve_right hden
  have hτ₁ : τ₁ = T * v / (ηp * pEmax) := by
    field_simp [hηp, hpE]; field_simp [hηp] at hnum₁; linarith
  have hτ₂ : τ₂ = T * v / (ηp * pEmax) := by
    field_simp [hηp, hpE]; field_simp [hηp] at hnum₂; linarith
  exact ⟨hτ₁, hτ₂, by rw [hτ₁, hτ₂]⟩

/-- If `-(c₁ * P_{e,out} + c₂ * P_{e,out}) = cTilde₁ * τ + cTilde₂` holds for all
`τ ∈ [1 / 10, 1]`, then `cTilde₂ = 0` and SFC is constant (`c₁ + c₂`) on `pOut > 0`. -/
theorem printedHomogeneousFuelFlow_constant_sfc_and_zero_idle
    {pEmax c₁ c₂ cTilde₁ cTilde₂ : ℝ}
    (heq : ∀ τ ∈ Set.Icc (1 / 10 : ℝ) 1,
      -(c₁ * engineOutPower pEmax τ + c₂ * engineOutPower pEmax τ) = cTilde₁ * τ + cTilde₂) :
    cTilde₂ = 0 ∧ ∀ pOut : ℝ, 0 < pOut → (c₁ * pOut + c₂ * pOut) / pOut = c₁ + c₂ := by
  have hlow := heq (1 / 10) ⟨le_rfl, by norm_num⟩
  have hhigh := heq 1 ⟨by norm_num, le_rfl⟩
  rw [engineOutPower_apply] at hlow hhigh
  refine ⟨by linarith, fun pOut hpOut ↦ ?_⟩
  field_simp [hpOut.ne']

/-- Concrete non-vacuity witness for `printedHomogeneousFuelFlow_constant_sfc_and_zero_idle`:
positive `c₁, c₂, pEmax` realizing `-(c₁ * (τ * pEmax) + c₂ * (τ * pEmax)) = cTilde₁ * τ + cTilde₂`
on `[1 / 10, 1]` force `cTilde₂ = 0` and constant (not strictly decreasing) specific fuel
consumption on `(0, ∞)`. -/
theorem exists_printedHomogeneousFuelFlow_witness :
    ∃ c₁ c₂ pEmax cTilde₁ cTilde₂ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < pEmax ∧
      (∀ τ ∈ Set.Icc (1 / 10 : ℝ) 1,
        -(c₁ * (τ * pEmax) + c₂ * (τ * pEmax)) = cTilde₁ * τ + cTilde₂) ∧
      cTilde₂ = 0 ∧
      ¬ StrictAntiOn (fun p ↦ (c₁ * p + c₂ * p) / p) (Set.Ioi 0) := by
  refine ⟨1, 2, 560, -1680, 0, by norm_num, by norm_num, by norm_num, fun τ _ ↦ by ring, ?_, ?_⟩
  · exact (printedHomogeneousFuelFlow_constant_sfc_and_zero_idle (pEmax := 560) (c₁ := 1)
      (c₂ := 2) (cTilde₁ := -1680) (cTilde₂ := 0) fun τ _ ↦ by
        rw [engineOutPower_apply]; ring).1
  · intro hanti
    have hlt := hanti (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (1 : ℝ) < 2)
    norm_num at hlt

/-- Table III remaining-charge identities (`Q * SOC_climb`) for
`1, 2, 3` parallel paths (`76, 276, 474 Ah`) and climb fuel difference `42.02 - 32.84 =
  9.18 < 10 kg`. -/
theorem tableIII_remainingCharge_and_climbFuel_diff :
    batteryPackCapacity 1 200 * (38 / 100) = 76 ∧
      batteryPackCapacity 2 200 * (69 / 100) = 276 ∧
      batteryPackCapacity 3 200 * (79 / 100) = 474 ∧
      (4202 / 100 : ℝ) - 3284 / 100 = 918 / 100 ∧
      (4202 / 100 : ℝ) - 3284 / 100 < 10 := by
  simp only [batteryPackCapacity_apply]
  norm_num

/-- A single-path capacity of `400 Ah` yields `800 Ah` and `1200 Ah` for `2` and `3` paths rather
than `400 Ah` and `600 Ah`, whereas `200 Ah` per path yields `200, 400, 600 Ah`. -/
theorem printedPathCapacity400_contradicts_tableIII :
    batteryPackCapacity 2 400 = 800 ∧ batteryPackCapacity 2 400 ≠ 400 ∧
      batteryPackCapacity 3 400 = 1200 ∧ batteryPackCapacity 3 400 ≠ 600 ∧
      batteryPackCapacity 1 200 = 200 ∧ batteryPackCapacity 2 200 = 400 ∧
      batteryPackCapacity 3 200 = 600 := by
  simp only [batteryPackCapacity_apply]; norm_num

/-- Arithmetic discrepancy in Section V-A (`main.tex:408` vs. `main.tex:362,376`): the reported
non-charging vs. charging cruise fuel difference `311.08 - 310.8` equals `0.28 kg`, not
`0.33 kg`. -/
theorem printedCruiseFuelDiff033_ne_actual :
    (31108 / 100 : ℝ) - 3108 / 10 = 28 / 100 ∧ (28 / 100 : ℝ) ≠ 33 / 100 := by
  norm_num

/-- Arithmetic discrepancies in Section V-B (`main.tex:446` vs. `main.tex:441,443,474,476`):
Case 2 (`Q = 400 Ah, θ_f = 1`) has terminal charge `400 Ah ≠ 200 Ah`, and Case 4
(`Q = 600 Ah, θ_f = 0.67`) has terminal charge `402 Ah ≠ 200 Ah` and `402 Ah ≠ 400 Ah`. -/
theorem printedCase2Case4TerminalCharge_contradictions :
    (400 : ℝ) * 1 = 400 ∧ (400 : ℝ) ≠ 200 ∧
      (600 : ℝ) * (67 / 100) = 402 ∧ (402 : ℝ) ≠ 200 ∧ (402 : ℝ) ≠ 400 := by
  norm_num

/-! ### Piecewise-Smooth Cruise Trajectories and Architecture Admissibility -/

/-- A piecewise-smooth physical cruise trajectory `(m, q, τ)` on `[t₀, tf]` with finite breakpoint
set `F`: `m, q` are continuous on `[t₀, tf]`, `τ` is interval-integrable, and off `F` in `(t₀, tf)`
they satisfy the affine fuel-flow and cruise battery-current ODEs. -/
def IsPiecewisePhysicalCruiseOn (t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ)
    (F : Finset ℝ) (m q τ : ℝ → ℝ) : Prop :=
  ContinuousOn m (Set.Icc t₀ tf) ∧ ContinuousOn q (Set.Icc t₀ tf) ∧
    IntervalIntegrable τ MeasureTheory.volume t₀ tf ∧
    ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
      HasDerivAt m (-(c₀ + c₁ * engineOutPower pEmax (τ t))) t ∧
        HasDerivAt q
          (-cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) t

theorem isPiecewisePhysicalCruiseOn_def (t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ)
    (F : Finset ℝ) (m q τ : ℝ → ℝ) :
    IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ =
      (ContinuousOn m (Set.Icc t₀ tf) ∧ ContinuousOn q (Set.Icc t₀ tf) ∧
        IntervalIntegrable τ MeasureTheory.volume t₀ tf ∧
        ∀ t ∈ Set.Ioo t₀ tf \ (F : Set ℝ),
          HasDerivAt m (-(c₀ + c₁ * engineOutPower pEmax (τ t))) t ∧
            HasDerivAt q (-cruiseBatteryCurrent ηp ηm U pEmax v
              (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) t) := rfl

@[simp, grind =]
theorem isPiecewisePhysicalCruiseOn_iff (t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ)
    (F : Finset ℝ) (m q τ : ℝ → ℝ) :
    IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ ↔
      ContinuousOn m (Set.Icc t₀ tf) ∧ ContinuousOn q (Set.Icc t₀ tf) ∧
        IntervalIntegrable τ MeasureTheory.volume t₀ tf ∧
        ∀ t : ℝ, t₀ < t → t < tf → t ∉ F →
          HasDerivAt m (-(c₁ * (τ t * pEmax)) + -c₀) t ∧
            HasDerivAt q
              (-(((2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * m t ^ 2) * v /
                  ηp - τ t * pEmax) / (ηm * U))) t := by
  rw [isPiecewisePhysicalCruiseOn_def]
  simp only [Set.mem_sdiff, Set.mem_Ioo, Finset.mem_coe, and_imp, engineOutPower_apply,
    cruiseBatteryCurrent_apply, steadyCruiseDrag_apply, neg_add_rev]

/-- Smooth solutions of `IsPhysicalPowerAllocationOn` on `[t₀, tf]` (`t₀ ≤ tf`) with continuous
throttle `τ` satisfy `IsPiecewisePhysicalCruiseOn` with empty breakpoint set. -/
theorem IsPhysicalPowerAllocationOn.isPiecewisePhysicalCruiseOn
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ} {m q τ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hτ : ContinuousOn τ (Set.Icc t₀ tf))
    (hphys : IsPhysicalPowerAllocationOn (Set.Icc t₀ tf) ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m q τ) :
    IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ ∅ m q τ := by
  rw [isPiecewisePhysicalCruiseOn_def]
  refine ⟨fun t ht_m ↦ (hphys t ht_m).1.continuousWithinAt,
    fun t ht_m ↦ (hphys t ht_m).2.continuousWithinAt,
    hτ.intervalIntegrable_of_Icc ht, fun t ht_m ↦ ?_⟩
  have hnhds : Set.Icc t₀ tf ∈ nhds t := Icc_mem_nhds ht_m.1.1 ht_m.1.2
  have hpair := hphys t (Set.Ioo_subset_Icc_self ht_m.1)
  exact ⟨hpair.1.hasDerivAt hnhds, hpair.2.hasDerivAt hnhds⟩

/-- Restrict a piecewise-smooth physical cruise trajectory to `[a, b] ⊆ [t₀, tf]` (`a ≤ b`). -/
theorem IsPiecewisePhysicalCruiseOn.mono
    {t₀ tf a b ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ} {F : Finset ℝ} {m q τ : ℝ → ℝ}
    (hphys : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ)
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc t₀ tf) :
    IsPiecewisePhysicalCruiseOn a b ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ := by
  rw [isPiecewisePhysicalCruiseOn_def] at hphys ⊢
  rcases hphys with ⟨hm_cont, hq_cont, hτ_int, hderiv⟩
  have htt : t₀ ≤ tf :=
    (hsub (Set.left_mem_Icc.mpr hab)).1.trans (hsub (Set.left_mem_Icc.mpr hab)).2
  have huIcc : Set.uIcc a b ⊆ Set.uIcc t₀ tf := by rwa [Set.uIcc_of_le hab, Set.uIcc_of_le htt]
  have hIoo : Set.Ioo a b ⊆ Set.Ioo t₀ tf := fun t ht ↦
    ⟨(hsub (Set.left_mem_Icc.mpr hab)).1.trans_lt ht.1,
      ht.2.trans_le (hsub (Set.right_mem_Icc.mpr hab)).2⟩
  exact ⟨hm_cont.mono hsub, hq_cont.mono hsub, hτ_int.mono_set huIcc,
    fun t ht ↦ hderiv t ⟨hIoo ht.1, ht.2⟩⟩

/-- Connected cruise admissibility on `[t₀, tf]`: `τ t ∈ [τMin, τMax]` and `q t ∈ [qMin, qMax]`.
-/
def IsConnectedCruiseAdmissible (τMin τMax qMin qMax t₀ tf : ℝ) (q τ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc t₀ tf, IsConnectedControl τMin τMax (τ t)) ∧
    (∀ t ∈ Set.Icc t₀ tf, q t ∈ Set.Icc qMin qMax)

theorem isConnectedCruiseAdmissible_def (τMin τMax qMin qMax t₀ tf : ℝ) (q τ : ℝ → ℝ) :
    IsConnectedCruiseAdmissible τMin τMax qMin qMax t₀ tf q τ =
      ((∀ t ∈ Set.Icc t₀ tf, IsConnectedControl τMin τMax (τ t)) ∧
        (∀ t ∈ Set.Icc t₀ tf, q t ∈ Set.Icc qMin qMax)) := rfl

@[simp, grind =]
theorem isConnectedCruiseAdmissible_iff (τMin τMax qMin qMax t₀ tf : ℝ) (q τ : ℝ → ℝ) :
    IsConnectedCruiseAdmissible τMin τMax qMin qMax t₀ tf q τ ↔
      (∀ t : ℝ, t₀ ≤ t → t ≤ tf → τMin ≤ τ t ∧ τ t ≤ τMax) ∧
        (∀ t : ℝ, t₀ ≤ t → t ≤ tf → qMin ≤ q t ∧ q t ≤ qMax) := by
  rw [isConnectedCruiseAdmissible_def]; simp only [Set.mem_Icc, and_imp, isConnectedControl_iff]

/-- Embed scalar cruise mass `m` and remaining battery charge `q` into `EuclideanSpace ℝ (Fin 2)`.
-/
def cruiseStateVec (m q : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![m t, q t]

theorem cruiseStateVec_def (m q : ℝ → ℝ) (t : ℝ) :
    cruiseStateVec m q t = WithLp.toLp 2 ![m t, q t] := rfl

@[simp, grind =]
theorem cruiseStateVec_apply (m q : ℝ → ℝ) (t : ℝ) :
    cruiseStateVec m q t = WithLp.toLp 2 ![m t, q t] := rfl

theorem cruiseStateVec_zero (m q : ℝ → ℝ) (t : ℝ) : cruiseStateVec m q t 0 = m t := rfl

theorem cruiseStateVec_one (m q : ℝ → ℝ) (t : ℝ) : cruiseStateVec m q t 1 = q t := rfl

/-- Two-dimensional cruise vector field `(dm/dt, dq/dt)` on `EuclideanSpace ℝ (Fin 2)` for state
`x = (m, q)` and engine throttle `τ`. -/
noncomputable def cruiseDynamicsField (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun _ x τ ↦ WithLp.toLp 2
    ![-(c₀ + c₁ * engineOutPower pEmax τ),
      -cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (x 0)) τ]

theorem cruiseDynamicsField_def (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ) :
    cruiseDynamicsField ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ =
      fun _ x τ ↦ WithLp.toLp 2
        ![-(c₀ + c₁ * engineOutPower pEmax τ),
          -cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (x 0)) τ] := rfl

@[simp, grind =]
theorem cruiseDynamicsField_apply (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    cruiseDynamicsField ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ t x τ =
      WithLp.toLp 2
        ![-(c₀ + c₁ * engineOutPower pEmax τ),
          -cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (x 0)) τ] := rfl

private lemma cruiseStateVec_eq_add_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Any piecewise-smooth connected-admissible cruise trajectory `(m, q, τ)` on `[t₀, tf]`
(`t₀ ≤ tf`) with initial state `(m₀, q₀)` embeds as a `_root_.Dynamics.IsPiecewiseAdmissibleProcess`
for `cruiseDynamicsField` with zero running cost and throttle constraint set `[τMin, τMax]`. -/
theorem isPiecewiseAdmissibleProcess_of_isConnectedCruiseAdmissible
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax qMin qMax m₀ q₀ : ℝ}
    {F : Finset ℝ} {m q τ : ℝ → ℝ}
    (ht : t₀ ≤ tf)
    (hphys : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ)
    (hadm : IsConnectedCruiseAdmissible τMin τMax qMin qMax t₀ tf q τ)
    (hm₀ : m t₀ = m₀) (hq₀ : q t₀ = q₀) :
    _root_.Dynamics.IsPiecewiseAdmissibleProcess
      (cruiseDynamicsField ρ S cD0 K g v ηp ηm U pEmax c₀ c₁)
      (fun _ _ _ ↦ 0) (Set.Icc τMin τMax) t₀ tf
      (WithLp.toLp 2 ![m₀, q₀]) (cruiseStateVec m q) τ := by
  rw [_root_.Dynamics.isPiecewiseAdmissibleProcess_iff]
  rw [isPiecewisePhysicalCruiseOn_def] at hphys
  rw [isConnectedCruiseAdmissible_def] at hadm
  rcases hphys with ⟨hm_cont, hq_cont, hτ_int, hderiv⟩
  have hvec_eq : cruiseStateVec m q =
      fun t ↦ m t • EuclideanSpace.single 0 (1 : ℝ) + q t • EuclideanSpace.single 1 (1 : ℝ) := by
    funext t; rw [cruiseStateVec_apply, cruiseStateVec_eq_add_smul]
  have hm2_int : IntervalIntegrable (fun t ↦ (m t) ^ 2) MeasureTheory.volume t₀ tf :=
    (hm_cont.pow 2).intervalIntegrable_of_Icc ht
  have hf0_int : IntervalIntegrable (fun t ↦ -(c₀ + c₁ * engineOutPower pEmax (τ t)))
      MeasureTheory.volume t₀ tf := by
    have hfun : (fun t ↦ -(c₀ + c₁ * engineOutPower pEmax (τ t))) =
        fun t ↦ -(c₀ + (c₁ * pEmax) * τ t) := by
      funext t; rw [engineOutPower_apply]; ring
    rw [hfun]
    exact (intervalIntegrable_const.add (hτ_int.const_mul (c₁ * pEmax))).neg
  have hf1_int : IntervalIntegrable (fun t ↦
      -cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t))
      MeasureTheory.volume t₀ tf := by
    have hfun : (fun t ↦
        -cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) =
        fun t ↦ (τ t * pEmax) / (ηm * U) - ((2⁻¹ * ρ * S * cD0 * v ^ 2 +
          2 * K * g ^ 2 / (ρ * S * v ^ 2) * (m t) ^ 2) * v / ηp) / (ηm * U) := by
      funext t; rw [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply, sub_div]; ring
    rw [hfun]
    exact ((hτ_int.mul_const pEmax).div_const (ηm * U)).sub
      ((((intervalIntegrable_const.add (hm2_int.const_mul _)).mul_const v).div_const ηp).div_const
        (ηm * U))
  refine ⟨by rw [cruiseStateVec_apply, hm₀, hq₀], ?_, hadm.1, ?_, intervalIntegrable_const, F,
      fun t ht_mem ↦ ?_⟩
  · rw [hvec_eq]
    exact (hm_cont.smul continuousOn_const).add (hq_cont.smul continuousOn_const)
  · have hf_eq : (fun t ↦ cruiseDynamicsField ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ t
        (cruiseStateVec m q t) (τ t)) =
        fun t ↦ (-(c₀ + c₁ * engineOutPower pEmax (τ t))) • EuclideanSpace.single 0 (1 : ℝ) +
          (-cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) •
            EuclideanSpace.single 1 (1 : ℝ) := by
      funext t; rw [cruiseDynamicsField_apply, cruiseStateVec_zero, cruiseStateVec_eq_add_smul]
    rw [hf_eq]
    exact IntervalIntegrable.add ⟨hf0_int.1.smul_const _, hf0_int.2.smul_const _⟩
      ⟨hf1_int.1.smul_const _, hf1_int.2.smul_const _⟩
  · have hd : HasDerivAt (cruiseStateVec m q)
        (-(c₀ + c₁ * engineOutPower pEmax (τ t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
      rw [hvec_eq]
      exact ((hderiv t ht_mem).1.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
        ((hderiv t ht_mem).2.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    refine hd.congr_deriv ?_
    rw [cruiseDynamicsField_apply, cruiseStateVec_zero, cruiseStateVec_eq_add_smul]

/-- Total cruise fuel consumed `m t₀ - m tf` equals the Mayer-type Bolza objective
`bolzaCost (fun _ _ _ ↦ 0) (fun x ↦ m₀ - x 0) t₀ tf (cruiseStateVec m q) τ` whenever
`m t₀ = m₀`. -/
theorem fuelConsumed_eq_bolzaCost {t₀ tf m₀ : ℝ} {m q τ : ℝ → ℝ} (hm₀ : m t₀ = m₀) :
    m t₀ - m tf =
      _root_.Dynamics.bolzaCost (fun _ _ _ ↦ 0) (fun x ↦ m₀ - x 0) t₀ tf
        (cruiseStateVec m q) τ := by
  simp only [_root_.Dynamics.bolzaCost_apply, intervalIntegral.integral_zero, zero_add, hm₀]
  rfl

/-- Independent cruise admissibility on `[t₀, tf]`: `τ t ∈ [τMin, τMax]`, battery current is
nonnegative everywhere (no in-flight charging), and `q t ∈ [qMin, qMax]`. -/
def IsIndependentCruiseAdmissible (τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf : ℝ)
    (m q τ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc t₀ tf, IsIndependentControl τMin τMax (τ t)
      (cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t))) ∧
    (∀ t ∈ Set.Icc t₀ tf, q t ∈ Set.Icc qMin qMax)

theorem isIndependentCruiseAdmissible_def
    (τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf : ℝ) (m q τ : ℝ → ℝ) :
    IsIndependentCruiseAdmissible τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf m q τ =
      ((∀ t ∈ Set.Icc t₀ tf, IsIndependentControl τMin τMax (τ t)
          (cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t))) ∧
        (∀ t ∈ Set.Icc t₀ tf, q t ∈ Set.Icc qMin qMax)) := rfl

@[simp, grind =]
theorem isIndependentCruiseAdmissible_iff
    (τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf : ℝ) (m q τ : ℝ → ℝ) :
    IsIndependentCruiseAdmissible τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf m q τ ↔
      (∀ t : ℝ, t₀ ≤ t → t ≤ tf → (τMin ≤ τ t ∧ τ t ≤ τMax) ∧
          0 ≤ ((2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * m t ^ 2) * v /
                ηp - τ t * pEmax) / (ηm * U)) ∧
        (∀ t : ℝ, t₀ ≤ t → t ≤ tf → qMin ≤ q t ∧ q t ≤ qMax) := by
  rw [isIndependentCruiseAdmissible_def]
  simp only [Set.mem_Icc, and_imp, isIndependentControl_iff, cruiseBatteryCurrent_apply,
    steadyCruiseDrag_apply]

/-- Non-charging remaining-charge rate `-I ≤ 0` is equivalent to `0 ≤ I`. -/
theorem neg_cruiseBatteryCurrent_nonpos_iff (ηp ηm U pEmax v T τ : ℝ) :
    -cruiseBatteryCurrent ηp ηm U pEmax v T τ ≤ 0 ↔
      0 ≤ cruiseBatteryCurrent ηp ηm U pEmax v T τ := neg_nonpos

/-- For `0 < a₂` and `t₀ < tf`, the scaled non-charging condition `scaledChargeRate ≤ 0` holds iff
physical battery current is nonnegative. -/
theorem scaledChargeRate_nonpos_iff_cruiseBatteryCurrent_nonneg
    {a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin τMax mVal τHatVal : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : 0 < a₂) (ht : t₀ < tf)
    (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0) (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0) :
    scaledChargeRate (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
        (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
        (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
        (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U) (a₁ * mVal + b₁) τHatVal ≤ 0 ↔
      0 ≤ cruiseBatteryCurrent ηp ηm U pEmax v
        (steadyCruiseDrag ρ S cD0 K g v mVal) (τMin + (τMax - τMin) * τHatVal) := by
  have hrate :
      scaledChargeRate (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
          (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
          (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
          (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U) (a₁ * mVal + b₁) τHatVal =
        -(a₂ * (tf - t₀)) * cruiseBatteryCurrent ηp ηm U pEmax v
          (steadyCruiseDrag ρ S cD0 K g v mVal) (τMin + (τMax - τMin) * τHatVal) := by
    simp only [scaledChargeRate_apply, physK21_apply, physK20_apply, physK22_apply, physK23_apply,
      cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]
    field_simp [ha₁, hρ, hS, hv, hηp, hηm, hU]; ring
  rw [hrate]
  have hscale : 0 < a₂ * (tf - t₀) := mul_pos ha₂ (sub_pos.mpr ht)
  constructor <;> intro h <;> nlinarith

/-- Every independent-admissible cruise trajectory is connected-admissible. -/
theorem IsIndependentCruiseAdmissible.isConnectedCruiseAdmissible
    {τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf : ℝ} {m q τ : ℝ → ℝ}
    (h : IsIndependentCruiseAdmissible τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf m q
      τ) :
    IsConnectedCruiseAdmissible τMin τMax qMin qMax t₀ tf q τ := by
  rw [isIndependentCruiseAdmissible_def] at h; rw [isConnectedCruiseAdmissible_def]
  exact ⟨fun t ht ↦ (h.1 t ht).isConnectedControl, h.2⟩

/-- Global fuel minimization over connected-admissible trajectories bounds fuel consumption of every
independent-admissible trajectory with matching boundary values `(m₀, q₀, qf)`. -/
theorem connected_fuel_le_independent_of_global_opt
    {τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g c₀ c₁ t₀ tf m₀ q₀ qf : ℝ}
    {mConn mInd qInd τInd : ℝ → ℝ} {FInd : Finset ℝ}
    (hopt : ∀ (F : Finset ℝ) (m q τ : ℝ → ℝ),
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ →
      IsConnectedCruiseAdmissible τMin τMax qMin qMax t₀ tf q τ →
      m t₀ = m₀ → q t₀ = q₀ → q tf = qf → m₀ - mConn tf ≤ m₀ - m tf)
    (hInd_phys :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FInd mInd qInd τInd)
    (hInd_adm :
      IsIndependentCruiseAdmissible τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf
        mInd qInd τInd)
    (hm₀ : mInd t₀ = m₀) (hq₀ : qInd t₀ = q₀) (hqf : qInd tf = qf) :
    m₀ - mConn tf ≤ m₀ - mInd tf :=
  hopt FInd mInd qInd τInd hInd_phys hInd_adm.isConnectedCruiseAdmissible hm₀ hq₀ hqf

/-- On an engine-alone arc where `τVal = D * v / (ηp * pEmax) ∈ (0, τMax] ∩ [τMin, τMax]`, the
propulsion state satisfies `IsEngineAloneMode` and `IsIndependentControl`. -/
theorem isEngineAloneMode_and_isIndependentControl_of_engineAlone
    {τMin τMax ηp ηm U pEmax v ρ S cD0 K g mVal τVal : ℝ}
    (hηp : ηp ≠ 0) (hpE : pEmax ≠ 0) (hτ_pos : 0 < τVal) (hτ_mem : τVal ∈ Set.Icc τMin τMax)
    (hτ_eq : τVal = steadyCruiseDrag ρ S cD0 K g v mVal * v / (ηp * pEmax)) :
    let I := cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v mVal) τVal
    IsEngineAloneMode τVal I ∧ IsIndependentControl τMin τMax τVal I := by
  have hI :
      cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v mVal) τVal = 0 := by
    rw [cruiseBatteryCurrent_apply, hτ_eq]
    have hnum : steadyCruiseDrag ρ S cD0 K g v mVal * v / ηp -
        steadyCruiseDrag ρ S cD0 K g v mVal * v / (ηp * pEmax) * pEmax = 0 := by
      field_simp [hηp, hpE]; ring
    rw [hnum, zero_div]
  have hMode : IsEngineAloneMode τVal _ := (isEngineAloneMode_iff _ _).mpr ⟨hτ_pos, hI⟩
  exact ⟨hMode, hMode.isIndependentControl hτ_mem⟩

/-- On a motor-alone arc (`τVal = 0 ∈ [τMin, τMax]`, positive drag, speed, efficiencies, and
voltage), the propulsion state satisfies `IsMotorAloneMode` and `IsIndependentControl`. -/
theorem isMotorAloneMode_and_isIndependentControl_of_motorAlone
    {τMin τMax ηp ηm U pEmax v ρ S cD0 K g mVal : ℝ}
    (hD : 0 < steadyCruiseDrag ρ S cD0 K g v mVal) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hMin : τMin ≤ 0) (hMax : 0 ≤ τMax) :
    let I := cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v mVal) 0
    IsMotorAloneMode 0 I ∧ IsIndependentControl τMin τMax 0 I := by
  have hI : 0 < cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v mVal) 0 := by
    rw [cruiseBatteryCurrent_apply]; simp only [zero_mul, sub_zero]; positivity
  have hMode : IsMotorAloneMode 0 _ := (isMotorAloneMode_iff _ _).mpr ⟨rfl, hI⟩
  exact ⟨hMode, hMode.isIndependentControl hMin hMax⟩

/-- A two-arc strategy running engine-alone on `[t₀, t₁]` and motor-alone on `(t₁, tf]` with
`q t ∈ [qMin, qMax]` is independent-admissible on `[t₀, tf]`. -/
theorem isIndependentCruiseAdmissible_engineThenMotor
    {τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ t₁ tf : ℝ} {m q τ : ℝ → ℝ}
    (hv : 0 < v) (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hpE : pEmax ≠ 0)
    (hMin : τMin ≤ 0) (hMax : 0 ≤ τMax)
    (hEng : ∀ t ∈ Set.Icc t₀ t₁,
      0 < τ t ∧ τ t ≤ τMax ∧ τ t = steadyCruiseDrag ρ S cD0 K g v (m t) * v / (ηp * pEmax))
    (hMot : ∀ t ∈ Set.Ioc t₁ tf, τ t = 0 ∧ 0 < steadyCruiseDrag ρ S cD0 K g v (m t))
    (hq : ∀ t ∈ Set.Icc t₀ tf, q t ∈ Set.Icc qMin qMax) :
    IsIndependentCruiseAdmissible τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf m q τ := by
  rw [isIndependentCruiseAdmissible_def]
  refine ⟨fun t ht ↦ ?_, hq⟩
  rcases le_or_gt t t₁ with hle | hgt
  · rcases hEng t ⟨ht.1, hle⟩ with ⟨hτ_pos, hτ_max, hτ_eq⟩
    exact (isEngineAloneMode_and_isIndependentControl_of_engineAlone hηp.ne' hpE hτ_pos
      ⟨hMin.trans hτ_pos.le, hτ_max⟩ hτ_eq).2
  · rcases hMot t ⟨hgt, ht.2⟩ with ⟨hτ_zero, hD_pos⟩
    rw [hτ_zero]
    exact (isMotorAloneMode_and_isIndependentControl_of_motorAlone hD_pos hv hηp hηm hU
      hMin hMax).2

/-! ### Control-Elimination Conservation Laws and Cruise Fuel Decomposition -/

/-- Pointwise control-elimination identity: adding `c₁ * ηm * U` times the battery-charge
derivative to the fuel-mass derivative eliminates throttle `τVal` and peak power `pEmax`. -/
theorem physical_mass_charge_rate_conservation
    {ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ mVal τVal : ℝ} (hηm : ηm ≠ 0) (hU : U ≠ 0) :
    -(c₀ + c₁ * engineOutPower pEmax τVal) + c₁ * ηm * U *
        (-cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v mVal) τVal) =
      -(c₀ + c₁ * v / ηp * steadyCruiseDrag ρ S cD0 K g v mVal) := by
  rw [engineOutPower_apply, cruiseBatteryCurrent_apply]; field_simp [hηm, hU]; ring

/-- Pointwise control-elimination identity in scaled coordinates: `k₂₁ * mHat' - k₁₁ * qHat'`
eliminates scaled throttle `τ`. -/
theorem scaled_mass_charge_rate_conservation (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat τ : ℝ) :
    k₂₁ * scaledMassRate k₁₁ k₁₀ τ - k₁₁ * scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ mHat τ =
      k₂₁ * k₁₀ - k₁₁ * (k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat) := by
  rw [scaledMassRate_apply, scaledChargeRate_apply]; ring

/-- Integrating the fuel-flow ODE expresses total fuel consumed via `∫ t in t₀..tf, τ t`. -/
theorem cruise_fuel_from_throttle_integral_eq
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ} {F : Finset ℝ} {m q τ : ℝ → ℝ} (ht : t₀ ≤ tf)
    (hphys : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ) :
    m t₀ - m tf = c₀ * (tf - t₀) + c₁ * pEmax * ∫ t in t₀..tf, τ t := by
  rw [isPiecewisePhysicalCruiseOn_def] at hphys
  rcases hphys with ⟨hm_cont, -, hτ_int, hderiv⟩
  have hfun : (fun t ↦ -(c₀ + c₁ * engineOutPower pEmax (τ t))) =
      fun t ↦ -(c₀ + (c₁ * pEmax) * τ t) := by funext t; rw [engineOutPower_apply]; ring
  have hint : IntervalIntegrable (fun t ↦ -(c₀ + c₁ * engineOutPower pEmax (τ t)))
      MeasureTheory.volume t₀ tf := by
    rw [hfun]; exact (intervalIntegrable_const.add (hτ_int.const_mul (c₁ * pEmax))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (a := t₀) (b := tf) (F := F) (γ := m)
    (g := fun t ↦ -(c₀ + c₁ * engineOutPower pEmax (τ t))) ((Set.uIcc_of_le ht).symm ▸ hm_cont)
    (fun t ht_mem ↦ by rw [min_eq_left ht, max_eq_right ht] at ht_mem; exact (hderiv t ht_mem).1)
    hint
  rw [hfun, intervalIntegral.integral_neg,
    intervalIntegral.integral_add intervalIntegrable_const (hτ_int.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma intervalIntegrable_sq_of_cruise
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ} {F : Finset ℝ} {m q τ : ℝ → ℝ} (ht : t₀ ≤ tf)
    (hphys : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ) :
    IntervalIntegrable (fun t ↦ (m t) ^ 2) MeasureTheory.volume t₀ tf := by
  rw [isPiecewisePhysicalCruiseOn_def] at hphys
  exact (hphys.1.pow 2).intervalIntegrable_of_Icc ht

/-- Exact closed-form cruise fuel decomposition along any piecewise-smooth physical cruise
trajectory `(m, q, τ)` on `[t₀, tf]`. -/
theorem cruise_fuel_consumption_eq
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ} {F : Finset ℝ} {m q τ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0)
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0)
    (hphys : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ) :
    m t₀ - m tf =
      (c₀ + c₁ * ρ * S * cD0 * v ^ 3 / (2 * ηp)) * (tf - t₀) + c₁ * ηm * U * (q tf - q t₀) +
        (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * ∫ t in t₀..tf, (m t) ^ 2 := by
  have hm2_int := intervalIntegrable_sq_of_cruise ht hphys
  rw [isPiecewisePhysicalCruiseOn_def] at hphys
  rcases hphys with ⟨hm_cont, hq_cont, -, hderiv⟩
  let γ : ℝ → ℝ := fun t ↦ m t + c₁ * ηm * U * q t
  let gFun : ℝ → ℝ := fun t ↦ -(c₀ + c₁ * v / ηp * steadyCruiseDrag ρ S cD0 K g v (m t))
  have hg_rewrite : gFun = fun t ↦ -((c₀ + c₁ * ρ * S * cD0 * v ^ 3 / (2 * ηp)) +
      (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (m t) ^ 2) := by
    funext t; dsimp only [gFun]; rw [steadyCruiseDrag_apply]; field_simp [hρ, hS, hv, hηp]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (a := t₀) (b := tf) (F := F) (γ := γ) (g := gFun)
    ((Set.uIcc_of_le ht).symm ▸ (hm_cont.add (hq_cont.const_mul _)))
    (fun t ht_mem ↦ by
      rw [min_eq_left ht, max_eq_right ht] at ht_mem
      have hcomb := (hderiv t ht_mem).1.add ((hderiv t ht_mem).2.const_mul (c₁ * ηm * U))
      rwa [physical_mass_charge_rate_conservation hηm hU] at hcomb)
    (hg_rewrite ▸ (intervalIntegrable_const.add (hm2_int.const_mul _)).neg)
  rw [hg_rewrite, intervalIntegral.integral_neg,
    intervalIntegral.integral_add intervalIntegrable_const (hm2_int.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hftc
  have hsub : γ tf - γ t₀ = -(m t₀ - m tf) + c₁ * ηm * U * (q tf - q t₀) := by
    dsimp only [γ]; ring
  linarith

/-- Along any independent-admissible piecewise-smooth cruise trajectory on `[t₀, tf]`, remaining
battery charge `q` is monotone nonincreasing on `[t₀, tf]`. -/
theorem antitoneOn_charge_of_isIndependentCruiseAdmissible
    {τMin τMax qMin qMax t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ}
    {F : Finset ℝ} {m q τ : ℝ → ℝ}
    (hphys : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F m q τ)
    (hadm : IsIndependentCruiseAdmissible τMin τMax qMin qMax ηp ηm U pEmax v ρ S cD0 K g t₀ tf
      m q τ) :
    AntitoneOn q (Set.Icc t₀ tf) := by
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ Set.Icc t₀ tf := Set.Icc_subset_Icc ha.1 hb.2
  have hphys_ab := hphys.mono hab hsub
  rw [isPiecewisePhysicalCruiseOn_def] at hphys_ab; rw [isIndependentCruiseAdmissible_def] at hadm
  rcases hphys_ab with ⟨hm_cont, hq_cont, hτ_int, hderiv⟩
  let q' : ℝ → ℝ := fun t ↦
    -cruiseBatteryCurrent ηp ηm U pEmax v (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)
  have hq'_eq : q' = fun t ↦ (τ t * pEmax) / (ηm * U) - ((2⁻¹ * ρ * S * cD0 * v ^ 2 +
      2 * K * g ^ 2 / (ρ * S * v ^ 2) * (m t) ^ 2) * v / ηp) / (ηm * U) := by
    funext t; dsimp only [q']; rw [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply, sub_div]
    ring
  have hcont_rhs : ContinuousOn (fun t ↦ ((2⁻¹ * ρ * S * cD0 * v ^ 2 +
      2 * K * g ^ 2 / (ρ * S * v ^ 2) * (m t) ^ 2) * v / ηp) / (ηm * U)) (Set.Icc a b) :=
    (((continuousOn_const.add (continuousOn_const.mul (hm_cont.pow 2))).mul
      continuousOn_const).div_const ηp).div_const (ηm * U)
  have hq'_int : IntervalIntegrable q' MeasureTheory.volume a b := by
    rw [hq'_eq]
    exact ((hτ_int.mul_const pEmax).div_const (ηm * U)).sub
      (hcont_rhs.intervalIntegrable_of_Icc hab)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (a := a) (b := b) (F := F) (γ := q) (g := q') ((Set.uIcc_of_le hab).symm ▸ hq_cont)
    (fun t ht_mem ↦ by rw [min_eq_left hab, max_eq_right hab] at ht_mem; exact (hderiv t ht_mem).2)
    hq'_int
  have hnonpos : ∫ t in a..b, q' t ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := MeasureTheory.volume)]
    exact intervalIntegral.integral_mono_on hab hq'_int intervalIntegrable_const fun t ht_ab ↦
      neg_nonpos.mpr (hadm.1 t (hsub ht_ab)).2
  linarith

/-! ### Analytical Fuel-Difference Bounds and Conceptual HEA Comparisons -/

/-- Exact fuel-consumption difference between two piecewise-smooth cruise trajectories sharing
initial mass `m₀` and initial charge `q₀` with arbitrary terminal charges `qf₂` and `qf₃`. -/
theorem cruise_fuel_diff_terminal_charge_eq
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ q₀ qf₂ qf₃ : ℝ}
    {F₂ F₃ : Finset ℝ} {m₂ q₂ τ₂ m₃ q₃ τ₃ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0)
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₂ m₂ q₂ τ₂)
    (h₃ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₃ m₃ q₃ τ₃)
    (hm₂₀ : m₂ t₀ = m₀) (hm₃₀ : m₃ t₀ = m₀) (hq₂₀ : q₂ t₀ = q₀) (hq₃₀ : q₃ t₀ = q₀)
    (hq₂f : q₂ tf = qf₂) (hq₃f : q₃ tf = qf₃) :
    (m₀ - m₂ tf) - (m₀ - m₃ tf) = c₁ * ηm * U * (qf₂ - qf₃) +
      (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * ∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₃ t) ^ 2) := by
  have hf₂ := cruise_fuel_consumption_eq ht hρ hS hv hηp hηm hU h₂
  have hf₃ := cruise_fuel_consumption_eq ht hρ hS hv hηp hηm hU h₃
  rw [hm₂₀, hq₂₀, hq₂f] at hf₂; rw [hm₃₀, hq₃₀, hq₃f] at hf₃
  rw [intervalIntegral.integral_sub (intervalIntegrable_sq_of_cruise ht h₂)
    (intervalIntegrable_sq_of_cruise ht h₃)]
  linarith

/-- Exact fuel-consumption difference between two piecewise-smooth cruise trajectories sharing
`(m₀, q₀, qf)`. -/
theorem cruise_fuel_diff_same_boundary_eq
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ q₀ qf : ℝ}
    {F₁ F₂ : Finset ℝ} {m₁ q₁ τ₁ m₂ q₂ τ₂ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0)
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0)
    (h₁ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₁ m₁ q₁ τ₁)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₂ m₂ q₂ τ₂)
    (hm₁₀ : m₁ t₀ = m₀) (hm₂₀ : m₂ t₀ = m₀) (hq₁₀ : q₁ t₀ = q₀) (hq₂₀ : q₂ t₀ = q₀)
    (hq₁f : q₁ tf = qf) (hq₂f : q₂ tf = qf) :
    (m₀ - m₂ tf) - (m₀ - m₁ tf) =
      (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * ∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₁ t) ^ 2) := by
  have h := cruise_fuel_diff_terminal_charge_eq ht hρ hS hv hηp hηm hU h₂ h₁
    hm₂₀ hm₁₀ hq₂₀ hq₁₀ hq₂f hq₁f
  simpa only [sub_self, mul_zero, zero_add] using h

/-- Box-bound upper estimate on the induced-drag fuel difference between two cruise trajectories
sharing `(m₀, q₀, qf)` when both mass profiles lie in `[mMin, m₀]`. -/
theorem abs_cruise_fuel_diff_same_boundary_le
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ mMin q₀ qf : ℝ}
    {F₁ F₂ : Finset ℝ} {m₁ q₁ τ₁ m₂ q₂ τ₂ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : 0 < ρ) (hS : 0 < S) (hK : 0 ≤ K) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hc₁ : 0 ≤ c₁) (hmMin : 0 ≤ mMin)
    (h₁ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₁ m₁ q₁ τ₁)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₂ m₂ q₂ τ₂)
    (hm₁₀ : m₁ t₀ = m₀) (hm₂₀ : m₂ t₀ = m₀) (hq₁₀ : q₁ t₀ = q₀) (hq₂₀ : q₂ t₀ = q₀)
    (hq₁f : q₁ tf = qf) (hq₂f : q₂ tf = qf)
    (hb₁ : ∀ t ∈ Set.Icc t₀ tf, mMin ≤ m₁ t ∧ m₁ t ≤ m₀)
    (hb₂ : ∀ t ∈ Set.Icc t₀ tf, mMin ≤ m₂ t ∧ m₂ t ≤ m₀) :
    |(m₀ - m₂ tf) - (m₀ - m₁ tf)| ≤
      (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (m₀ ^ 2 - mMin ^ 2) * (tf - t₀) := by
  have hdiff := cruise_fuel_diff_same_boundary_eq ht hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne'
    hU.ne' h₁ h₂ hm₁₀ hm₂₀ hq₁₀ hq₂₀ hq₁f hq₂f
  have hint_sub :=
    (intervalIntegrable_sq_of_cruise ht h₂).sub (intervalIntegrable_sq_of_cruise ht h₁)
  have habs_int :
      |∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₁ t) ^ 2)| ≤ (m₀ ^ 2 - mMin ^ 2) * (tf - t₀) := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    have hmono := intervalIntegral.integral_mono_on ht hint_sub.abs
      (intervalIntegrable_const (c := m₀ ^ 2 - mMin ^ 2)) fun t ht_mem ↦ ?_
    · rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    · have h₁_sq : mMin ^ 2 ≤ (m₁ t) ^ 2 ∧ (m₁ t) ^ 2 ≤ m₀ ^ 2 :=
        ⟨pow_le_pow_left₀ hmMin (hb₁ t ht_mem).1 2,
          pow_le_pow_left₀ (hmMin.trans (hb₁ t ht_mem).1) (hb₁ t ht_mem).2 2⟩
      have h₂_sq : mMin ^ 2 ≤ (m₂ t) ^ 2 ∧ (m₂ t) ^ 2 ≤ m₀ ^ 2 :=
        ⟨pow_le_pow_left₀ hmMin (hb₂ t ht_mem).1 2,
          pow_le_pow_left₀ (hmMin.trans (hb₂ t ht_mem).1) (hb₂ t ht_mem).2 2⟩
      rw [abs_le]; constructor <;> linarith
  have hcoef : 0 ≤ 2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v) := by positivity
  rw [hdiff, abs_mul, abs_of_nonneg hcoef]; nlinarith

private lemma mul_div_one_sub_le {e₁ e₂ b : ℝ} (he₁ : e₁ ≤ e₂) (he₂ : e₂ < 1)
    (h1 : 0 < 1 - e₁) (hb : 0 ≤ b) :
    e₁ * b / (1 - e₁) ≤ e₂ * b / (1 - e₂) := by
  rw [div_le_div_iff₀ h1 (sub_pos.mpr he₂)]; nlinarith

/-- Self-consistent max-norm contraction estimate for the induced-drag integral difference between
any two piecewise-smooth cruise trajectories `(m₁, q₁, τ₁)` and `(m₂, q₂, τ₂)` on `[t₀, tf]`. -/
theorem abs_cruise_fuel_diff_contraction_le
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀₁ m₀₂ Msum B : ℝ}
    {F₁ F₂ : Finset ℝ} {m₁ q₁ τ₁ m₂ q₂ τ₂ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : 0 < ρ) (hS : 0 < S) (hK : 0 ≤ K) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hc₁ : 0 ≤ c₁) (hMsum : 0 ≤ Msum)
    (h₁ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₁ m₁ q₁ τ₁)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₂ m₂ q₂ τ₂)
    (hm₁₀ : m₁ t₀ = m₀₁) (hm₂₀ : m₂ t₀ = m₀₂)
    (hsum : ∀ t ∈ Set.Icc t₀ tf, |m₁ t + m₂ t| ≤ Msum)
    (hqB : ∀ t ∈ Set.Icc t₀ tf,
      |(m₀₂ - m₀₁) + c₁ * ηm * U * ((q₁ t - q₁ t₀) - (q₂ t - q₂ t₀))| ≤ B)
    (heps : (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * Msum * (tf - t₀) < 1) :
    (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * |∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₁ t) ^ 2)| ≤
      ((2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * Msum * (tf - t₀)) * B /
        (1 - (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * Msum * (tf - t₀)) := by
  let A : ℝ := 2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)
  let eps : ℝ := A * Msum * (tf - t₀)
  have hA : 0 ≤ A := by positivity
  have heps_nn : 0 ≤ eps := mul_nonneg (mul_nonneg hA hMsum) (sub_nonneg.mpr ht)
  have hcont_diff : ContinuousOn (fun t ↦ |m₂ t - m₁ t|) (Set.Icc t₀ tf) := by
    rw [isPiecewisePhysicalCruiseOn_def] at h₁ h₂; exact (h₂.1.sub h₁.1).abs
  obtain ⟨tMax, htMax_mem, htMax_isMax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht) hcont_diff
  let M : ℝ := |m₂ tMax - m₁ tMax|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hdiff_int_bound : ∀ b ∈ Set.Icc t₀ tf,
      |∫ s in t₀..b, ((m₁ s) ^ 2 - (m₂ s) ^ 2)| ≤ Msum * M * (tf - t₀) := by
    intro b hb
    have hint := (intervalIntegrable_sq_of_cruise hb.1
      (h₁.mono hb.1 (Set.Icc_subset_Icc le_rfl hb.2))).sub
      (intervalIntegrable_sq_of_cruise hb.1 (h₂.mono hb.1 (Set.Icc_subset_Icc le_rfl hb.2)))
    refine (intervalIntegral.abs_integral_le_integral_abs hb.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on hb.1 hint.abs
      (intervalIntegrable_const (c := Msum * M)) fun s hs ↦ ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hb.2 t₀)
        (mul_nonneg hMsum hM_nn))
    · have hs_full : s ∈ Set.Icc t₀ tf := Set.Icc_subset_Icc le_rfl hb.2 hs
      have hsq : (m₁ s) ^ 2 - (m₂ s) ^ 2 = -(m₁ s + m₂ s) * (m₂ s - m₁ s) := by ring
      rw [hsq, abs_mul, abs_neg]
      exact mul_le_mul (hsum s hs_full) (htMax_isMax hs_full) (abs_nonneg _) hMsum
  have hM_ineq : M ≤ B + eps * M := by
    have h₁t := h₁.mono htMax_mem.1 (Set.Icc_subset_Icc le_rfl htMax_mem.2)
    have h₂t := h₂.mono htMax_mem.1 (Set.Icc_subset_Icc le_rfl htMax_mem.2)
    have hf₁ := cruise_fuel_consumption_eq htMax_mem.1 hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne'
      hU.ne' h₁t
    have hf₂ := cruise_fuel_consumption_eq htMax_mem.1 hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne'
      hU.ne' h₂t
    rw [hm₁₀] at hf₁; rw [hm₂₀] at hf₂
    have hint_t := intervalIntegral.integral_sub
      (intervalIntegrable_sq_of_cruise htMax_mem.1 h₁t)
      (intervalIntegrable_sq_of_cruise htMax_mem.1 h₂t)
    have hpoint : m₂ tMax - m₁ tMax =
        (m₀₂ - m₀₁) + c₁ * ηm * U * ((q₁ tMax - q₁ t₀) - (q₂ tMax - q₂ t₀)) +
          A * ∫ s in t₀..tMax, ((m₁ s) ^ 2 - (m₂ s) ^ 2) := by
      rw [hint_t]; dsimp only [A]; linarith
    have htri := abs_add_le ((m₀₂ - m₀₁) + c₁ * ηm * U * ((q₁ tMax - q₁ t₀) - (q₂ tMax - q₂ t₀)))
      (A * ∫ s in t₀..tMax, ((m₁ s) ^ 2 - (m₂ s) ^ 2))
    rw [← hpoint, abs_mul, abs_of_nonneg hA] at htri
    exact htri.trans (add_le_add (hqB tMax htMax_mem)
      ((mul_le_mul_of_nonneg_left (hdiff_int_bound tMax htMax_mem) hA).trans_eq
        (by dsimp only [eps]; ring)))
  have hM_le : M ≤ B / (1 - eps) := by rw [le_div_iff₀ (sub_pos.mpr heps)]; linarith
  have htf_int : |∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₁ t) ^ 2)| ≤ Msum * M * (tf - t₀) := by
    have hneg : ∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₁ t) ^ 2) =
        -(∫ t in t₀..tf, ((m₁ t) ^ 2 - (m₂ t) ^ 2)) := by
      rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
    rw [hneg, abs_neg]; exact hdiff_int_bound tf (Set.right_mem_Icc.mpr ht)
  calc A * |∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₁ t) ^ 2)|
      ≤ A * (Msum * M * (tf - t₀)) := mul_le_mul_of_nonneg_left htf_int hA
    _ = eps * M := by dsimp only [eps]; ring
    _ ≤ eps * (B / (1 - eps)) := mul_le_mul_of_nonneg_left hM_le heps_nn
    _ = eps * B / (1 - eps) := by ring

/-- Specialized contraction bound when two cruise trajectories share `(m₀, q₀, qf)`. -/
theorem abs_cruise_fuel_diff_same_boundary_contraction_le
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ q₀ qf qSpan : ℝ}
    {F₁ F₂ : Finset ℝ} {m₁ q₁ τ₁ m₂ q₂ τ₂ : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : 0 < ρ) (hS : 0 < S) (hK : 0 ≤ K) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hc₁ : 0 ≤ c₁) (hm₀ : 0 ≤ m₀)
    (h₁ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₁ m₁ q₁ τ₁)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ F₂ m₂ q₂ τ₂)
    (hm₁₀ : m₁ t₀ = m₀) (hm₂₀ : m₂ t₀ = m₀) (hq₁₀ : q₁ t₀ = q₀) (hq₂₀ : q₂ t₀ = q₀)
    (hq₁f : q₁ tf = qf) (hq₂f : q₂ tf = qf)
    (hm₁_b : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ m₁ t ∧ m₁ t ≤ m₀)
    (hm₂_b : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ m₂ t ∧ m₂ t ≤ m₀)
    (hq_span : ∀ t ∈ Set.Icc t₀ tf, |q₁ t - q₂ t| ≤ qSpan)
    (heps : (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (2 * m₀) * (tf - t₀) < 1) :
    |(m₀ - m₂ tf) - (m₀ - m₁ tf)| ≤
      ((2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (2 * m₀) * (tf - t₀)) *
          (c₁ * ηm * U * qSpan) /
        (1 - (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (2 * m₀) * (tf - t₀)) := by
  have hdiff := cruise_fuel_diff_same_boundary_eq ht hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne'
    hU.ne' h₁ h₂ hm₁₀ hm₂₀ hq₁₀ hq₂₀ hq₁f hq₂f
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  refine abs_cruise_fuel_diff_contraction_le (Msum := 2 * m₀) (B := c₁ * ηm * U * qSpan)
    ht hρ hS hK hv hηp hηm hU hc₁ (by linarith) h₁ h₂ hm₁₀ hm₂₀ ?_ ?_ heps
  · intro t ht_mem
    rw [abs_of_nonneg (add_nonneg (hm₁_b t ht_mem).1 (hm₂_b t ht_mem).1)]
    linarith [(hm₁_b t ht_mem).2, (hm₂_b t ht_mem).2]
  · intro t ht_mem
    rw [sub_self, zero_add, hq₁₀, hq₂₀]
    have hq_eq : (q₁ t - q₀) - (q₂ t - q₀) = q₁ t - q₂ t := by ring
    rw [hq_eq, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hq_span t ht_mem) (by positivity)

/-- Coarse box-bound evaluation on the `400 km` conceptual HEA cruise (`m₀ = 6350`, `mMin = 6038`,
`tf - t₀ = 4000`): the induced-drag fuel difference bound is strictly under `9 kg`. -/
theorem conceptualHEA_cruise_box_bound_lt
    {t₀ tf pEmax c₀ q₀ qf : ℝ} {F₁ F₂ : Finset ℝ} {m₁ q₁ τ₁ m₂ q₂ τ₂ : ℝ → ℝ}
    (hdt : tf - t₀ = 4000)
    (h₁ : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 100 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) F₁ m₁ q₁ τ₁)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 100 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) F₂ m₂ q₂ τ₂)
    (hm₁₀ : m₁ t₀ = 6350) (hm₂₀ : m₂ t₀ = 6350) (hq₁₀ : q₁ t₀ = q₀) (hq₂₀ : q₂ t₀ = q₀)
    (hq₁f : q₁ tf = qf) (hq₂f : q₂ tf = qf)
    (hb₁ : ∀ t ∈ Set.Icc t₀ tf, (6038 : ℝ) ≤ m₁ t ∧ m₁ t ≤ 6350)
    (hb₂ : ∀ t ∈ Set.Icc t₀ tf, (6038 : ℝ) ≤ m₂ t ∧ m₂ t ≤ 6350) :
    |(6350 - m₂ tf) - (6350 - m₁ tf)| < 9 := by
  have hle := abs_cruise_fuel_diff_same_boundary_le (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h₁ h₂ hm₁₀ hm₂₀ hq₁₀ hq₂₀ hq₁f hq₂f hb₁ hb₂
  rw [hdt] at hle; linarith

/-- On the conceptual HEA `400 km` cruise (`v = 100 m/s`, `tf - t₀ = 4000 s`, `m₀ = 6350 kg`,
`Q = 400 Ah = 400 * 3600 As`), any two piecewise-smooth trajectories sharing `(m₀, q₀, qf)` with
`0 ≤ m ≤ 6350` and `q ∈ [0, 400 * 3600]` differ in fuel consumption by strictly less than `2 kg`. -/
theorem conceptualHEA_cruise_charging_saving_lt
    {t₀ tf pEmax c₀ q₀ qf : ℝ} {F₁ F₂ : Finset ℝ} {m₁ q₁ τ₁ m₂ q₂ τ₂ : ℝ → ℝ}
    (hdt : tf - t₀ = 4000)
    (h₁ : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 100 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) F₁ m₁ q₁ τ₁)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 100 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) F₂ m₂ q₂ τ₂)
    (hm₁₀ : m₁ t₀ = 6350) (hm₂₀ : m₂ t₀ = 6350) (hq₁₀ : q₁ t₀ = q₀) (hq₂₀ : q₂ t₀ = q₀)
    (hq₁f : q₁ tf = qf) (hq₂f : q₂ tf = qf)
    (hb₁ : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ m₁ t ∧ m₁ t ≤ 6350)
    (hb₂ : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ m₂ t ∧ m₂ t ≤ 6350)
    (hq₁ : ∀ t ∈ Set.Icc t₀ tf, q₁ t ∈ Set.Icc (0 : ℝ) (400 * 3600))
    (hq₂ : ∀ t ∈ Set.Icc t₀ tf, q₂ t ∈ Set.Icc (0 : ℝ) (400 * 3600)) :
    |(6350 - m₂ tf) - (6350 - m₁ tf)| < 2 := by
  have heps : (2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
      ((7 / 10) * (909 / 1000) * 32 * 100)) * (2 * 6350) * (tf - t₀) < 1 := by
    rw [hdt]; norm_num
  have hq_span : ∀ t ∈ Set.Icc t₀ tf, |q₁ t - q₂ t| ≤ (400 * 3600 : ℝ) := fun t ht_mem ↦ by
    rw [abs_le]; constructor <;> linarith [(hq₁ t ht_mem).1, (hq₁ t ht_mem).2,
      (hq₂ t ht_mem).1, (hq₂ t ht_mem).2]
  have hle := abs_cruise_fuel_diff_same_boundary_contraction_le (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h₁ h₂ hm₁₀ hm₂₀ hq₁₀ hq₂₀ hq₁f hq₂f hb₁ hb₂ hq_span heps
  rw [hdt] at hle; linarith

/-- Terminal-charge comparison for the conceptual HEA (Case 2 vs. Case 3 across `0-400 km` at
`80 m/s`, `0 ≤ tf - t₀ ≤ 5000 s`): `200 Ah` higher terminal charge uses `> 30 kg` more fuel. -/
theorem case2_vs_case3_fuel_excess_gt
    {t₀ tf pEmax c₀ q₀ qf₂ qf₃ : ℝ} {F₂ F₃ : Finset ℝ} {m₂ q₂ τ₂ m₃ q₃ τ₃ : ℝ → ℝ}
    (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 5000)
    (h₂ : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) F₂ m₂ q₂ τ₂)
    (h₃ : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) F₃ m₃ q₃ τ₃)
    (hm₂₀ : m₂ t₀ = 6350) (hm₃₀ : m₃ t₀ = 6350) (hq₂₀ : q₂ t₀ = q₀) (hq₃₀ : q₃ t₀ = q₀)
    (hq₂f : q₂ tf = qf₂) (hq₃f : q₃ tf = qf₃) (hqf_diff : qf₂ - qf₃ = 200 * 3600)
    (hb₂ : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ m₂ t ∧ m₂ t ≤ 6350)
    (hb₃ : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ m₃ t ∧ m₃ t ≤ 6350)
    (hq₂ : ∀ t ∈ Set.Icc t₀ tf, q₂ t ∈ Set.Icc (0 : ℝ) (400 * 3600))
    (hq₃ : ∀ t ∈ Set.Icc t₀ tf, q₃ t ∈ Set.Icc (0 : ℝ) (400 * 3600)) :
    30 < (6350 - m₂ tf) - (6350 - m₃ tf) := by
  have ht : t₀ ≤ tf := by linarith
  have hdiff := cruise_fuel_diff_terminal_charge_eq ht (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h₂ h₃ hm₂₀ hm₃₀ hq₂₀ hq₃₀ hq₂f hq₃f
  let eps : ℝ := (2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
    ((7 / 10) * (909 / 1000) * 32 * 80)) * (2 * 6350) * (tf - t₀)
  let epsMax : ℝ := (2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
    ((7 / 10) * (909 / 1000) * 32 * 80)) * (2 * 6350) * 5000
  let B : ℝ := (356 / (1000 * 3600 * 1000)) * (95 / 100) * 540 * (400 * 3600)
  have heps_le : eps ≤ epsMax := mul_le_mul_of_nonneg_left hdt_hi (by positivity)
  have hepsMax_lt : epsMax < 1 := by dsimp only [epsMax]; norm_num
  have heps : eps < 1 := heps_le.trans_lt hepsMax_lt
  have hB_nn : 0 ≤ B := by dsimp only [B]; norm_num
  have hcon := abs_cruise_fuel_diff_contraction_le (Msum := 2 * 6350) (B := B)
    ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h₃ h₂ hm₃₀ hm₂₀
    (fun t ht_mem ↦ by
      rw [abs_of_nonneg (add_nonneg (hb₃ t ht_mem).1 (hb₂ t ht_mem).1)]
      linarith [(hb₃ t ht_mem).2, (hb₂ t ht_mem).2])
    (fun t ht_mem ↦ by
      rw [sub_self, zero_add, hq₃₀, hq₂₀]
      have hq_eq : (q₃ t - q₀) - (q₂ t - q₀) = q₃ t - q₂ t := by ring
      rw [hq_eq, abs_mul, abs_of_nonneg (by norm_num)]
      have habs : |q₃ t - q₂ t| ≤ 400 * 3600 := by
        rw [abs_le]; constructor <;> linarith [(hq₃ t ht_mem).1, (hq₃ t ht_mem).2,
          (hq₂ t ht_mem).1, (hq₂ t ht_mem).2]
      dsimp only [B]; nlinarith) heps
  have hdrag_lt :
      |(2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
          ((7 / 10) * (909 / 1000) * 32 * 80)) * ∫ t in t₀..tf, ((m₂ t) ^ 2 - (m₃ t) ^ 2)| < 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    exact (hcon.trans (mul_div_one_sub_le heps_le hepsMax_lt (sub_pos.mpr heps) hB_nn)).trans_lt
      (by dsimp only [epsMax, B]; norm_num)
  have helec : (356 / (1000 * 3600 * 1000)) * (95 / 100) * 540 * (200 * 3600 : ℝ) > 36 := by
    norm_num
  rw [hqf_diff] at hdiff; linarith [(abs_le.mp hdrag_lt.le).1]

private lemma cruise_fuel_diff_le_of_induced_drag_bound
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ Δm₀ mMin q₀ Δq₀ qf : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : 0 < ρ) (hS : 0 < S) (hK : 0 ≤ K) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hc₁ : 0 < c₁) (hmMin : 0 ≤ mMin)
    (hConn :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FConn mConn qConn τConn)
    (hInd :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FInd mInd qInd τInd)
    (hmConn₀ : mConn t₀ = m₀) (hmInd₀ : mInd t₀ = m₀ + Δm₀)
    (hqConn₀ : qConn t₀ = q₀) (hqInd₀ : qInd t₀ = q₀ + Δq₀)
    (hqConn_f : qConn tf = qf) (hqInd_f : qInd tf = qf)
    (hmConn_lo : ∀ t ∈ Set.Icc t₀ tf, mMin ≤ mConn t)
    (hmInd_bounds : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ mInd t ∧ mInd t ≤ m₀ + Δm₀) :
    ((m₀ + Δm₀) - mInd tf) - (m₀ - mConn tf) ≤
      (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * ((m₀ + Δm₀) ^ 2 - mMin ^ 2) * (tf - t₀) -
        c₁ * ηm * U * Δq₀ := by
  have hfConn := cruise_fuel_consumption_eq ht hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne' hU.ne' hConn
  have hfInd := cruise_fuel_consumption_eq ht hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne' hU.ne' hInd
  rw [hmConn₀, hqConn₀, hqConn_f] at hfConn; rw [hmInd₀, hqInd₀, hqInd_f] at hfInd
  have hintConn := intervalIntegrable_sq_of_cruise ht hConn
  have hintInd := intervalIntegrable_sq_of_cruise ht hInd
  have hint_le : ∫ t in t₀..tf, ((mInd t) ^ 2 - (mConn t) ^ 2) ≤
      ((m₀ + Δm₀) ^ 2 - mMin ^ 2) * (tf - t₀) := by
    have hmono := intervalIntegral.integral_mono_on ht (hintInd.sub hintConn)
      (intervalIntegrable_const (c := (m₀ + Δm₀) ^ 2 - mMin ^ 2)) fun t ht_mem ↦ ?_
    · rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
    · have hConn_sq : mMin ^ 2 ≤ (mConn t) ^ 2 := pow_le_pow_left₀ hmMin (hmConn_lo t ht_mem) 2
      have hInd_sq : (mInd t) ^ 2 ≤ (m₀ + Δm₀) ^ 2 :=
        pow_le_pow_left₀ (hmInd_bounds t ht_mem).1 (hmInd_bounds t ht_mem).2 2
      linarith
  rw [intervalIntegral.integral_sub hintInd hintConn] at hint_le
  have hscaled := mul_le_mul_of_nonneg_left hint_le
    (by positivity : 0 ≤ 2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v))
  linarith

/-- General induced-drag dominance theorem: when carrying `Δm₀` extra mass with `Δq₀ > 0` extra
initial charge reaches the same terminal charge `qf` and the induced-drag penalty is strictly below
`ηm * U * Δq₀`, the heavier independent trajectory saves fuel over the lighter connected one. -/
theorem independent_heavier_pack_saves_fuel_of_induced_drag_lt
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ Δm₀ mMin q₀ Δq₀ qf : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : 0 < ρ) (hS : 0 < S) (hK : 0 ≤ K) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hc₁ : 0 < c₁)
    (hmMin : 0 ≤ mMin) (_hΔq : 0 < Δq₀)
    (hConn :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FConn mConn qConn τConn)
    (hInd :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FInd mInd qInd τInd)
    (hmConn₀ : mConn t₀ = m₀) (hmInd₀ : mInd t₀ = m₀ + Δm₀)
    (hqConn₀ : qConn t₀ = q₀) (hqInd₀ : qInd t₀ = q₀ + Δq₀)
    (hqConn_f : qConn tf = qf) (hqInd_f : qInd tf = qf)
    (hmConn_lo : ∀ t ∈ Set.Icc t₀ tf, mMin ≤ mConn t)
    (hmInd_bounds : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ mInd t ∧ mInd t ≤ m₀ + Δm₀)
    (hdrag_lt : (2 * K * g ^ 2 / (ηp * ρ * S * v)) * ((m₀ + Δm₀) ^ 2 - mMin ^ 2) * (tf - t₀) <
        ηm * U * Δq₀) :
    (m₀ + Δm₀) - mInd tf < m₀ - mConn tf := by
  have hle := cruise_fuel_diff_le_of_induced_drag_bound ht hρ hS hK hv hηp hηm hU hc₁ hmMin
    hConn hInd hmConn₀ hmInd₀ hqConn₀ hqInd₀ hqConn_f hqInd_f hmConn_lo hmInd_bounds
  have hlt : (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * ((m₀ + Δm₀) ^ 2 - mMin ^ 2) * (tf - t₀) <
      c₁ * ηm * U * Δq₀ := by
    calc _ = c₁ * ((2 * K * g ^ 2 / (ηp * ρ * S * v)) * ((m₀ +
      Δm₀) ^ 2 - mMin ^ 2) * (tf - t₀)) := by
          ring
      _ < c₁ * (ηm * U * Δq₀) := mul_lt_mul_of_pos_left hdrag_lt hc₁
      _ = c₁ * ηm * U * Δq₀ := by ring
  linarith

/-- Self-consistent charge-coupled version of the heavier-battery-pack comparison: without any tight
lower mass bound, if the contraction bound is below `c₁ * ηm * U * Δq₀`, carrying extra initial
charge saves fuel over in-flight charging to equal `qf`. -/
theorem independent_heavier_pack_saves_fuel_of_charge_bound
    {t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m₀ Δm₀ q₀ Δq₀ qf qSpan : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (ht : t₀ ≤ tf) (hρ : 0 < ρ) (hS : 0 < S) (hK : 0 ≤ K) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hc₁ : 0 < c₁) (hm₀ : 0 ≤ m₀) (hΔm₀ : 0 ≤ Δm₀)
    (hConn :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FConn mConn qConn τConn)
    (hInd :
      IsPiecewisePhysicalCruiseOn t₀ tf ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ FInd mInd qInd τInd)
    (hmConn₀ : mConn t₀ = m₀) (hmInd₀ : mInd t₀ = m₀ + Δm₀)
    (hqConn₀ : qConn t₀ = q₀) (hqInd₀ : qInd t₀ = q₀ + Δq₀)
    (hqConn_f : qConn tf = qf) (hqInd_f : qInd tf = qf)
    (hmConn_b : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ mConn t ∧ mConn t ≤ m₀)
    (hmInd_b : ∀ t ∈ Set.Icc t₀ tf, 0 ≤ mInd t ∧ mInd t ≤ m₀ + Δm₀)
    (hq_diff : ∀ t ∈ Set.Icc t₀ tf, |(qConn t - q₀) - (qInd t - (q₀ + Δq₀))| ≤ qSpan)
    (heps : (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (2 * m₀ + Δm₀) * (tf - t₀) < 1)
    (hsave :
      ((2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (2 * m₀ + Δm₀) * (tf - t₀)) *
          (Δm₀ + c₁ * ηm * U * qSpan) /
        (1 - (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) * (2 * m₀ + Δm₀) * (tf - t₀)) <
      c₁ * ηm * U * Δq₀) :
    (m₀ + Δm₀) - mInd tf < m₀ - mConn tf := by
  have hfConn := cruise_fuel_consumption_eq ht hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne' hU.ne' hConn
  have hfInd := cruise_fuel_consumption_eq ht hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne' hU.ne' hInd
  rw [hmConn₀, hqConn₀, hqConn_f] at hfConn; rw [hmInd₀, hqInd₀, hqInd_f] at hfInd
  have hc_nn : 0 ≤ c₁ * ηm * U := mul_nonneg (mul_nonneg hc₁.le hηm.le) hU.le
  have hcon := abs_cruise_fuel_diff_contraction_le (Msum := 2 * m₀ + Δm₀)
    (B := Δm₀ + c₁ * ηm * U * qSpan) ht hρ hS hK hv hηp hηm hU hc₁.le (by linarith) hConn hInd
    hmConn₀ hmInd₀
    (fun t ht_mem ↦ by
      rw [abs_of_nonneg (add_nonneg (hmConn_b t ht_mem).1 (hmInd_b t ht_mem).1)]
      linarith [(hmConn_b t ht_mem).2, (hmInd_b t ht_mem).2])
    (fun t ht_mem ↦ by
      have hm_d : (m₀ + Δm₀) - m₀ = Δm₀ := by ring
      rw [hm_d, hqConn₀, hqInd₀]
      refine (abs_add_le Δm₀ _).trans ?_
      rw [abs_of_nonneg hΔm₀, abs_mul, abs_of_nonneg hc_nn]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hq_diff t ht_mem) hc_nn) Δm₀) heps
  have hdrag_le : (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) *
      ((∫ t in t₀..tf, (mInd t) ^ 2) - ∫ t in t₀..tf, (mConn t) ^ 2) ≤
        (2 * c₁ * K * g ^ 2 / (ηp * ρ * S * v)) *
          |∫ t in t₀..tf, ((mInd t) ^ 2 - (mConn t) ^ 2)| := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sq_of_cruise ht hInd)
      (intervalIntegrable_sq_of_cruise ht hConn)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  linarith

/-- Conceptual HEA Case 1 vs. Case 3 across `0-400 km` (`v = 80 m/s`, `0 ≤ tf - t₀ ≤ 5000 s`,
`mMin = 5400 kg`): carrying `+600 kg` battery (`+200 Ah`) consumes strictly less fuel than charging
in-flight from `5750 kg`. -/
theorem case1_vs_case3_fuel_saving {t₀ tf pEmax c₀ c₁ q₀ qf : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 5000)
    (hConn : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ c₁ FConn mConn qConn τConn)
    (hInd : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ c₁ FInd mInd qInd τInd)
    (hmConn₀ : mConn t₀ = 5750) (hmInd₀ : mInd t₀ = 5750 + 600)
    (hqConn₀ : qConn t₀ = q₀) (hqInd₀ : qInd t₀ = q₀ + 200 * 3600)
    (hqConn_f : qConn tf = qf) (hqInd_f : qInd tf = qf)
    (hmConn_lo : ∀ t ∈ Set.Icc t₀ tf, (5400 : ℝ) ≤ mConn t)
    (hmInd_bounds : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mInd t ∧ mInd t ≤ 5750 + 600) :
    (5750 + 600) - mInd tf < 5750 - mConn tf :=
  independent_heavier_pack_saves_fuel_of_induced_drag_lt (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc₁ (by norm_num)
    (by norm_num) hConn hInd hmConn₀ hmInd₀ hqConn₀ hqInd₀ hqConn_f hqInd_f hmConn_lo hmInd_bounds
    (by nlinarith [show (0 : ℝ) ≤ 2 * (56 / 1000) * (981 / 100) ^ 2 /
      ((7 / 10) * (909 / 1000) * 32 * 80) * ((5750 + 600) ^ 2 - 5400 ^ 2) by norm_num])

/-- Conceptual HEA Case 1 vs. Case 3 combined climb and cruise fuel comparison across `0-320 km`
(`v = 80 m/s`, `0 ≤ tf - t₀ ≤ 4000 s`, `mMin = 5400 kg`): adding Table III climb fuel (`32.84 kg`
for 1 path vs. `37.55 kg` for 2 paths) still yields strictly lower total fuel in Case 3. -/
theorem case1_vs_case3_combined_climb_cruise_fuel_saving {t₀ tf pEmax c₀ q₀ qf : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 4000)
    (hConn : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000))
      FConn mConn qConn τConn)
    (hInd : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000))
      FInd mInd qInd τInd)
    (hmConn₀ : mConn t₀ = 5750) (hmInd₀ : mInd t₀ = 5750 + 600)
    (hqConn₀ : qConn t₀ = q₀) (hqInd₀ : qInd t₀ = q₀ + 200 * 3600)
    (hqConn_f : qConn tf = qf) (hqInd_f : qInd tf = qf)
    (hmConn_lo : ∀ t ∈ Set.Icc t₀ tf, (5400 : ℝ) ≤ mConn t)
    (hmInd_bounds : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mInd t ∧ mInd t ≤ 5750 + 600) :
    3755 / 100 + ((5750 + 600) - mInd tf) < 3284 / 100 + (5750 - mConn tf) := by
  have hle := cruise_fuel_diff_le_of_induced_drag_bound (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hConn hInd hmConn₀ hmInd₀ hqConn₀ hqInd₀ hqConn_f hqInd_f hmConn_lo hmInd_bounds
  have hnum : (2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
      ((7 / 10) * (909 / 1000) * 32 * 80)) * ((5750 + 600) ^ 2 - 5400 ^ 2) * (tf - t₀) -
      (356 / (1000 * 3600 * 1000)) * (95 / 100) * 540 * (200 * 3600) < 3284 / 100 - 3755 / 100 := by
    nlinarith [show (0 : ℝ) ≤ (2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
      ((7 / 10) * (909 / 1000) * 32 * 80)) * ((5750 + 600) ^ 2 - 5400 ^ 2) by norm_num]
  linarith

/-- Conceptual HEA Case 2 vs. Case 4 under a `6100 kg` mass floor (`0 ≤ tf - t₀ ≤ 5000 s`):
the heavier independent pack (`6950 kg`) saves fuel over the connected pack (`6350 kg`). -/
theorem case2_vs_case4_fuel_saving_of_minMass {t₀ tf pEmax c₀ c₁ q₀ qf : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 5000)
    (hConn : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ c₁ FConn mConn qConn τConn)
    (hInd : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ c₁ FInd mInd qInd τInd)
    (hmConn₀ : mConn t₀ = 6350) (hmInd₀ : mInd t₀ = 6350 + 600)
    (hqConn₀ : qConn t₀ = q₀) (hqInd₀ : qInd t₀ = q₀ + 200 * 3600)
    (hqConn_f : qConn tf = qf) (hqInd_f : qInd tf = qf)
    (hmConn_lo : ∀ t ∈ Set.Icc t₀ tf, (6100 : ℝ) ≤ mConn t)
    (hmInd_bounds : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mInd t ∧ mInd t ≤ 6350 + 600) :
    (6350 + 600) - mInd tf < 6350 - mConn tf :=
  independent_heavier_pack_saves_fuel_of_induced_drag_lt (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc₁ (by norm_num)
    (by norm_num) hConn hInd hmConn₀ hmInd₀ hqConn₀ hqInd₀ hqConn_f hqInd_f hmConn_lo hmInd_bounds
    (by nlinarith [show (0 : ℝ) ≤ 2 * (56 / 1000) * (981 / 100) ^ 2 /
      ((7 / 10) * (909 / 1000) * 32 * 80) * ((6350 + 600) ^ 2 - 6100 ^ 2) by norm_num])

private lemma case2_vs_case4_cruise_fuel_diff_lt
    {t₀ tf pEmax c₀ τMin τMax qMin qMax : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 5000)
    (hConn : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000))
      FConn mConn qConn τConn)
    (hInd : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000))
      FInd mInd qInd τInd)
    (hInd_adm : IsIndependentCruiseAdmissible τMin τMax qMin qMax (7 / 10) (95 / 100) 540 pEmax 80
      (909 / 1000) 32 (24 / 1000) (56 / 1000) (981 / 100) t₀ tf mInd qInd τInd)
    (hmConn₀ : mConn t₀ = 6350) (hmInd₀ : mInd t₀ = 6350 + 600)
    (hqConn₀ : qConn t₀ = 280 * 3600) (hqInd₀ : qInd t₀ = 280 * 3600 + 200 * 3600)
    (hqConn_f : qConn tf = 400 * 3600) (hqInd_f : qInd tf = 400 * 3600)
    (hmConn_b : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mConn t ∧ mConn t ≤ 6350)
    (hmInd_b : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mInd t ∧ mInd t ≤ 6350 + 600)
    (hqConn_b : ∀ t ∈ Set.Icc t₀ tf, qConn t ∈ Set.Icc (0 : ℝ) (400 * 3600)) :
    ((6350 + 600) - mInd tf) - (6350 - mConn tf) < -6 := by
  have ht : t₀ ≤ tf := by linarith
  have hanti := antitoneOn_charge_of_isIndependentCruiseAdmissible hInd hInd_adm
  have hfConn := cruise_fuel_consumption_eq ht (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hConn
  have hfInd := cruise_fuel_consumption_eq ht (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hInd
  rw [hmConn₀, hqConn₀, hqConn_f] at hfConn; rw [hmInd₀, hqInd₀, hqInd_f] at hfInd
  let A : ℝ := 2 * (356 / (1000 * 3600 * 1000)) * (56 / 1000) * (981 / 100) ^ 2 /
    ((7 / 10) * (909 / 1000) * 32 * 80)
  let eps : ℝ := A * (2 * 6350 + 600) * (tf - t₀)
  let epsMax : ℝ := A * (2 * 6350 + 600) * 5000
  let B : ℝ := 600 + (356 / (1000 * 3600 * 1000)) * (95 / 100) * 540 * (280 * 3600)
  have heps_le : eps ≤ epsMax := mul_le_mul_of_nonneg_left hdt_hi (by dsimp only [A]; positivity)
  have hepsMax_lt : epsMax < 1 := by dsimp only [epsMax, A]; norm_num
  have heps : eps < 1 := heps_le.trans_lt hepsMax_lt
  have hB_nn : 0 ≤ B := by dsimp only [B]; norm_num
  have hq_diff : ∀ t ∈ Set.Icc t₀ tf,
      |(qConn t - 280 * 3600) - (qInd t - (280 * 3600 + 200 * 3600))| ≤ (280 * 3600 : ℝ) := by
    intro t ht_mem
    have hi_lo : (400 * 3600 : ℝ) ≤ qInd t :=
      hqInd_f ▸ hanti ht_mem (Set.right_mem_Icc.mpr ht) ht_mem.2
    have hi_hi : qInd t ≤ (480 * 3600 : ℝ) := by
      have h0 := hanti (Set.left_mem_Icc.mpr ht) ht_mem ht_mem.1; linarith [hqInd₀]
    rw [abs_le]; constructor <;> linarith [(hqConn_b t ht_mem).1, (hqConn_b t ht_mem).2]
  have hcon : A * |∫ t in t₀..tf, ((mInd t) ^ 2 - (mConn t) ^ 2)| ≤ eps * B / (1 - eps) :=
    abs_cruise_fuel_diff_contraction_le (Msum := 2 * 6350 + 600) (B := B)
      ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hConn hInd hmConn₀ hmInd₀
      (fun t ht_mem ↦ by
        rw [abs_of_nonneg (add_nonneg (hmConn_b t ht_mem).1 (hmInd_b t ht_mem).1)]
        linarith [(hmConn_b t ht_mem).2, (hmInd_b t ht_mem).2])
      (fun t ht_mem ↦ by
        have hm_d : (6350 + 600 : ℝ) - 6350 = 600 := by ring
        rw [hm_d, hqConn₀, hqInd₀]
        refine (abs_add_le 600 _).trans ?_
        rw [abs_of_nonneg (by norm_num), abs_mul, abs_of_nonneg (by norm_num)]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (hq_diff t ht_mem) (by norm_num)) 600) heps
  have hle : A * ((∫ t in t₀..tf, (mInd t) ^ 2) - ∫ t in t₀..tf, (mConn t) ^ 2) ≤
      A * |∫ t in t₀..tf, ((mInd t) ^ 2 - (mConn t) ^ 2)| := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_sq_of_cruise ht hInd)
      (intervalIntegrable_sq_of_cruise ht hConn)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by dsimp only [A]; norm_num)
  have hdrag_lt : A * ((∫ t in t₀..tf, (mInd t) ^ 2) - ∫ t in t₀..tf, (mConn t) ^ 2) < 30 :=
    (hle.trans hcon).trans_lt ((mul_div_one_sub_le heps_le hepsMax_lt (sub_pos.mpr heps)
      hB_nn).trans_lt (by dsimp only [epsMax, B, A]; norm_num))
  have helec : (36 : ℝ) < (356 / (1000 * 3600 * 1000)) * (95 / 100) * 540 * (200 * 3600) := by
    norm_num
  norm_num at hfConn hfInd; dsimp only [A] at hdrag_lt; rw [mul_sub] at hdrag_lt; linarith

/-- Conceptual HEA Case 2 vs. Case 4 across the full `0-400 km` range (`0 ≤ tf - t₀ ≤ 5000 s`)
under only `0 ≤ mConn ≤ 6350` and `0 ≤ mInd ≤ 6950`: an independent-admissible Case 4 pack saves
fuel over a connected Case 2 pack remaining in `[0, 400 Ah]`. -/
theorem case2_vs_case4_fuel_saving {t₀ tf pEmax c₀ τMin τMax qMin qMax : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 5000)
    (hConn : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) FConn
      mConn qConn τConn)
    (hInd : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) FInd
      mInd qInd τInd)
    (hInd_adm : IsIndependentCruiseAdmissible τMin τMax qMin qMax (7 / 10) (95 / 100) 540 pEmax 80
      (909 / 1000) 32 (24 / 1000) (56 / 1000) (981 / 100) t₀ tf mInd qInd τInd)
    (hmConn₀ : mConn t₀ = 6350) (hmInd₀ : mInd t₀ = 6350 + 600)
    (hqConn₀ : qConn t₀ = 280 * 3600) (hqInd₀ : qInd t₀ = 280 * 3600 + 200 * 3600)
    (hqConn_f : qConn tf = 400 * 3600) (hqInd_f : qInd tf = 400 * 3600)
    (hmConn_b : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mConn t ∧ mConn t ≤ 6350)
    (hmInd_b : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mInd t ∧ mInd t ≤ 6350 + 600)
    (hqConn_b : ∀ t ∈ Set.Icc t₀ tf, qConn t ∈ Set.Icc (0 : ℝ) (400 * 3600)) :
    (6350 + 600) - mInd tf < 6350 - mConn tf := by
  linarith [case2_vs_case4_cruise_fuel_diff_lt hdt_lo hdt_hi hConn hInd hInd_adm
    hmConn₀ hmInd₀ hqConn₀ hqInd₀ hqConn_f hqInd_f hmConn_b hmInd_b hqConn_b]

/-- Conceptual HEA Case 2 vs. Case 4 combined climb and cruise fuel comparison across `0-400 km`
(`0 ≤ tf - t₀ ≤ 5000 s`): adding Table III climb fuel (`37.55 kg` for 2 paths vs. `42.02 kg` for
3 paths) still yields strictly lower total fuel in Case 4. -/
theorem case2_vs_case4_combined_climb_cruise_fuel_saving {t₀ tf pEmax c₀ τMin τMax qMin qMax : ℝ}
    {FConn FInd : Finset ℝ} {mConn qConn τConn mInd qInd τInd : ℝ → ℝ}
    (hdt_lo : 0 ≤ tf - t₀) (hdt_hi : tf - t₀ ≤ 5000)
    (hConn : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) FConn
      mConn qConn τConn)
    (hInd : IsPiecewisePhysicalCruiseOn t₀ tf (909 / 1000) 32 (24 / 1000) (56 / 1000)
      (981 / 100) 80 (7 / 10) (95 / 100) 540 pEmax c₀ (356 / (1000 * 3600 * 1000)) FInd
      mInd qInd τInd)
    (hInd_adm : IsIndependentCruiseAdmissible τMin τMax qMin qMax (7 / 10) (95 / 100) 540 pEmax 80
      (909 / 1000) 32 (24 / 1000) (56 / 1000) (981 / 100) t₀ tf mInd qInd τInd)
    (hmConn₀ : mConn t₀ = 6350) (hmInd₀ : mInd t₀ = 6350 + 600)
    (hqConn₀ : qConn t₀ = 280 * 3600) (hqInd₀ : qInd t₀ = 280 * 3600 + 200 * 3600)
    (hqConn_f : qConn tf = 400 * 3600) (hqInd_f : qInd tf = 400 * 3600)
    (hmConn_b : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mConn t ∧ mConn t ≤ 6350)
    (hmInd_b : ∀ t ∈ Set.Icc t₀ tf, (0 : ℝ) ≤ mInd t ∧ mInd t ≤ 6350 + 600)
    (hqConn_b : ∀ t ∈ Set.Icc t₀ tf, qConn t ∈ Set.Icc (0 : ℝ) (400 * 3600)) :
    4202 / 100 + ((6350 + 600) - mInd tf) < 3755 / 100 + (6350 - mConn tf) := by
  linarith [case2_vs_case4_cruise_fuel_diff_lt hdt_lo hdt_hi hConn hInd hInd_adm
    hmConn₀ hmInd₀ hqConn₀ hqInd₀ hqConn_f hqInd_f hmConn_b hmInd_b hqConn_b]

/-! ### Concrete Non-Vacuity Witnesses -/

private lemma hasDerivAt_linear_poly (a b t : ℝ) : HasDerivAt (fun u : ℝ ↦ a + b * u) b t := by
  simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).const_add a

private lemma hasDerivAt_cubic_poly (a b c d t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + b * u + c * u ^ 2 + d * u ^ 3)
      (b + 2 * c * t + 3 * d * t ^ 2) t := by
  have h2 : HasDerivAt (fun u : ℝ ↦ c * u ^ 2) (2 * c * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul c using 1; ring
  have h3 : HasDerivAt (fun u : ℝ ↦ d * u ^ 3) (3 * d * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul d using 1; ring
  convert ((hasDerivAt_linear_poly a b t).add h2).add h3 using 1

private lemma pwTwoArc_isPiecewisePhysicalCruiseOn {K a₀ a₁ b₀ b₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ τ₁ τ₂ : ℝ}
    (hm_join : a₀ + a₁ * 1 = b₀ + b₁ * 1)
    (hq_join : p₀ + p₁ * 1 + p₂ * 1 ^ 2 + p₃ * 1 ^ 3 = q₀ + q₁ * 1 + q₂ * 1 ^ 2 + q₃ * 1 ^ 3)
    (h1 : ∀ t : ℝ, -(1 + (1 / 200) * engineOutPower 200 τ₁) = a₁ ∧
      -cruiseBatteryCurrent 1 1 1 200 1 (steadyCruiseDrag 1 2 1 K 1 1 (a₀ + a₁ * t)) τ₁ =
        p₁ + 2 * p₂ * t + 3 * p₃ * t ^ 2)
    (h2 : ∀ t : ℝ, -(1 + (1 / 200) * engineOutPower 200 τ₂) = b₁ ∧
      -cruiseBatteryCurrent 1 1 1 200 1 (steadyCruiseDrag 1 2 1 K 1 1 (b₀ + b₁ * t)) τ₂ =
        q₁ + 2 * q₂ * t + 3 * q₃ * t ^ 2) :
    IsPiecewisePhysicalCruiseOn 0 2 1 2 1 K 1 1 1 1 1 200 1 (1 / 200) {1}
      (fun t ↦ if t ≤ 1 then a₀ + a₁ * t else b₀ + b₁ * t)
      (fun t ↦ if t ≤ 1 then p₀ + p₁ * t + p₂ * t ^ 2 + p₃ * t ^ 3
        else q₀ + q₁ * t + q₂ * t ^ 2 + q₃ * t ^ 3)
      (fun t ↦ if t ≤ 1 then τ₁ else τ₂) := by
  rw [isPiecewisePhysicalCruiseOn_def]
  have hτ_int : IntervalIntegrable (fun t : ℝ ↦ if t ≤ 1 then τ₁ else τ₂)
      MeasureTheory.volume 0 2 :=
    ((intervalIntegrable_const (a := (0 : ℝ)) (b := 1) (c := τ₁)).congr
      (by rw [Set.uIoc_of_le (by norm_num)]
          exact fun t ht ↦ (ite_eq_left_iff.mpr fun hnot ↦ absurd ht.2 hnot).symm)).trans
      ((intervalIntegrable_const (a := (1 : ℝ)) (b := 2) (c := τ₂)).congr
        (by rw [Set.uIoc_of_le (by norm_num)]
            exact fun t ht ↦ (ite_eq_right_iff.mpr fun hle ↦ by linarith [ht.1]).symm))
  refine ⟨Continuous.continuousOn (Continuous.if_le (by continuity) (by continuity) continuous_id
      continuous_const fun x hx ↦ by rw [hx]; exact hm_join),
    Continuous.continuousOn (Continuous.if_le (by continuity) (by continuity) continuous_id
      continuous_const fun x hx ↦ by rw [hx]; exact hq_join), hτ_int, fun t ht_mem ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h : t = 1 ↦
      ht_mem.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))) with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    exact ⟨((hasDerivAt_linear_poly a₀ a₁ t).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Iio_mem_nhds hlt) fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu.le h)).congr_deriv
        (h1 t).1.symm,
      ((hasDerivAt_cubic_poly p₀ p₁ p₂ p₃ t).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Iio_mem_nhds hlt) fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd hu.le h)).congr_deriv
        (h1 t).2.symm⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
    exact ⟨((hasDerivAt_linear_poly b₀ b₁ t).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioi_mem_nhds hgt) fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu.not_ge)).congr_deriv
        (h2 t).1.symm,
      ((hasDerivAt_cubic_poly q₀ q₁ q₂ q₃ t).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioi_mem_nhds hgt) fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu.not_ge)).congr_deriv
        (h2 t).2.symm⟩

private lemma const_poly_cruise (a₀ a₁ b₀ b₁ b₂ b₃ τVal : ℝ)
    (hderiv : ∀ t,
      -(1 + (1 / 200) * engineOutPower 200 τVal) = a₁ ∧
        -cruiseBatteryCurrent 1 1 1 200 1 (steadyCruiseDrag 1 2 1 (1 / 1000) 1 1 (a₀ + a₁ * t))
          τVal = b₁ + 2 * b₂ * t + 3 * b₃ * t ^ 2) :
    IsPiecewisePhysicalCruiseOn 0 1 1 2 1 (1 / 1000) 1 1 1 1 1 200 1 (1 / 200) ∅
      (fun t ↦ a₀ + a₁ * t) (fun t ↦ b₀ + b₁ * t + b₂ * t ^ 2 + b₃ * t ^ 3) (fun _ ↦ τVal) := by
  rw [isPiecewisePhysicalCruiseOn_def]
  refine ⟨fun t _ ↦ (hasDerivAt_linear_poly a₀ a₁ t).continuousAt.continuousWithinAt,
    fun t _ ↦ (hasDerivAt_cubic_poly b₀ b₁ b₂ b₃ t).continuousAt.continuousWithinAt,
    intervalIntegrable_const, fun t _ ↦ ⟨(hasDerivAt_linear_poly a₀ a₁ t).congr_deriv
      (hderiv t).1.symm, (hasDerivAt_cubic_poly b₀ b₁ b₂ b₃ t).congr_deriv (hderiv t).2.symm⟩⟩

/-- Concrete piecewise-smooth cruise trajectory on `[0, 2]` with corner breakpoint `F = {1}`,
switching from charging (`τ = 1`) on `[0, 1]` to motor-alone (`τ = 0`) on `(1, 2]`. -/
theorem twoArcWitness_isPiecewisePhysicalCruiseOn :
    let m : ℝ → ℝ := fun t ↦ if t ≤ 1 then 10 + (-2) * t else 9 + (-1) * t
    let q : ℝ → ℝ := fun t ↦ if t ≤ 1 then 100 + 99 * t + 20 * t ^ 2 + (-4 / 3) * t ^ 3
      else 291 + (-82) * t + 9 * t ^ 2 + (-1 / 3) * t ^ 3
    let τ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 else 0
    IsPiecewisePhysicalCruiseOn 0 2 1 2 1 1 1 1 1 1 1 200 1 (1 / 200) {1} m q τ ∧
      IsConnectedCruiseAdmissible 0 1 0 300 0 2 q τ := by
  intro m q τ
  refine ⟨pwTwoArc_isPiecewisePhysicalCruiseOn (by norm_num) (by norm_num)
      (fun _ ↦ ⟨by rw [engineOutPower_apply]; norm_num,
        by rw [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]; ring⟩)
      (fun _ ↦ ⟨by rw [engineOutPower_apply]; norm_num,
        by rw [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]; ring⟩), ?_⟩
  rw [isConnectedCruiseAdmissible_iff]
  refine ⟨fun t _ _ ↦ by dsimp only [τ]; split_ifs <;> norm_num, fun t ht₀ ht₂ ↦ ?_⟩
  dsimp only [q]; split_ifs with h
  · constructor <;> nlinarith [pow_nonneg ht₀ 2, pow_nonneg ht₀ 3,
      pow_le_one₀ ht₀ h (n := 2), pow_le_one₀ ht₀ h (n := 3)]
  · have hgt : 1 < t := lt_of_not_ge h
    constructor <;> nlinarith [show t ^ 2 ≤ 4 by nlinarith, one_le_pow₀ (n := 3) hgt.le,
      pow_le_pow_left₀ ht₀ ht₂ 3]

/-- Concrete non-vacuity witness on `[0, 2]` with breakpoint `F = {1}` realizing an
engine-alone-then-motor-alone independent-admissible trajectory via
`isIndependentCruiseAdmissible_engineThenMotor`. -/
theorem exists_isIndependentCruiseAdmissible_engineThenMotor_witness :
    let m : ℝ → ℝ := fun t ↦ if t ≤ 1 then 10 - (201 / 200) * t else 1999 / 200 - t
    let q : ℝ → ℝ := fun t ↦ if t ≤ 1 then 100 else 101 - t
    let τ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 / 200 else 0
    IsPiecewisePhysicalCruiseOn 0 2 1 2 1 0 1 1 1 1 1 200 1 (1 / 200) {1} m q τ ∧
      IsIndependentCruiseAdmissible 0 1 0 300 1 1 1 200 1 1 2 1 0 1 0 2 m q τ := by
  intro m q τ
  have hm_eq : m = fun t : ℝ ↦ if t ≤ 1 then 10 + (-201 / 200) * t else 1999 / 200 + (-1) * t := by
    funext t; dsimp only [m]; split_ifs <;> ring
  have hq_eq : q = fun t : ℝ ↦ if t ≤ 1 then 100 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3
      else 101 + (-1) * t + 0 * t ^ 2 + 0 * t ^ 3 := by
    funext t; dsimp only [q]; split_ifs <;> ring
  refine ⟨hm_eq ▸ hq_eq ▸ pwTwoArc_isPiecewisePhysicalCruiseOn (by norm_num) (by norm_num)
      (fun _ ↦ ⟨by rw [engineOutPower_apply]; norm_num,
        by rw [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]; norm_num⟩)
      (fun _ ↦ ⟨by rw [engineOutPower_apply]; norm_num,
        by rw [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]; norm_num⟩),
    isIndependentCruiseAdmissible_engineThenMotor (t₁ := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (fun t ht ↦ by
        have hτ : τ t = 1 / 200 := ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
        exact ⟨by rw [hτ]; norm_num, by rw [hτ]; norm_num,
          by rw [hτ, steadyCruiseDrag_apply]; norm_num⟩)
      (fun t ht ↦ ⟨ite_eq_right_iff.mpr fun h ↦ absurd h ht.1.not_ge,
        by rw [steadyCruiseDrag_apply]; norm_num⟩)
      (fun t ht ↦ by dsimp only [q]; split_ifs with h <;> constructor <;> linarith [ht.1, ht.2])⟩

/-- Concrete trajectory-pair witness on `[0, 1]` jointly realizing all hypotheses of
`independent_heavier_pack_saves_fuel_of_induced_drag_lt`. -/
theorem heavierPackWitness_saves_fuel :
    let mConn : ℝ → ℝ := fun t ↦ 10 + (-2) * t
    let qConn : ℝ → ℝ := fun t ↦ 100 + (1989 / 10) * t + (1 / 50) * t ^ 2 + (-1 / 750) * t ^ 3
    let mInd : ℝ → ℝ := fun t ↦ 11 + (-1) * t
    let qInd : ℝ → ℝ := fun t ↦
      (300029 / 1000) + (-1121 / 1000) * t + (11 / 1000) * t ^ 2 + (-1 / 3000) * t ^ 3
    IsPiecewisePhysicalCruiseOn 0 1 1 2 1 (1 / 1000) 1 1 1 1 1 200 1 (1 / 200)
        ∅ mConn qConn (fun _ ↦ 1) ∧
      IsPiecewisePhysicalCruiseOn 0 1 1 2 1 (1 / 1000) 1 1 1 1 1 200 1 (1 / 200)
        ∅ mInd qInd (fun _ ↦ 0) ∧
      IsIndependentCruiseAdmissible 0 1 0 500 1 1 1 200 1 1 2 1 (1 / 1000) 1 0 1
        mInd qInd (fun _ ↦ 0) ∧
      (10 + 1) - mInd 1 < 10 - mConn 1 := by
  intro mConn qConn mInd qInd
  have hConn_pw := const_poly_cruise 10 (-2) 100 (1989 / 10) (1 / 50) (-1 / 750) 1 fun _ ↦ by
    rw [engineOutPower_apply, cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]
    exact ⟨by ring, by ring⟩
  have hInd_pw := const_poly_cruise 11 (-1) (300029 / 1000) (-1121 / 1000) (11 / 1000)
    (-1 / 3000) 0 fun _ ↦ by
    rw [engineOutPower_apply, cruiseBatteryCurrent_apply, steadyCruiseDrag_apply]
    exact ⟨by ring, by ring⟩
  refine ⟨hConn_pw, hInd_pw, ?_, independent_heavier_pack_saves_fuel_of_induced_drag_lt
    (mMin := 8) (q₀ := qConn 0) (Δq₀ := qInd 0 - qConn 0) (qf := qConn 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by dsimp only [qInd, qConn]; norm_num)
    hConn_pw hInd_pw (by dsimp only [mConn]; norm_num) (by dsimp only [mInd]; norm_num) rfl
    (by ring) rfl (by dsimp only [qInd, qConn]; norm_num)
    (fun t ht_mem ↦ by dsimp only [mConn]; linarith [ht_mem.1, ht_mem.2])
    (fun t ht_mem ↦ by dsimp only [mInd]; constructor <;> linarith [ht_mem.1, ht_mem.2])
    (by dsimp only [qInd, qConn]; norm_num)⟩
  rw [isIndependentCruiseAdmissible_iff]
  refine ⟨fun _ _ _ ↦ ⟨⟨le_rfl, by norm_num⟩, by simp only [zero_mul, sub_zero]; positivity⟩,
    fun t ht₀ ht₁ ↦ ?_⟩
  dsimp only [qInd]
  constructor <;> nlinarith [sq_nonneg t, pow_le_one₀ (n := 2) ht₀ ht₁, pow_nonneg ht₀ 3,
    pow_le_one₀ (n := 3) ht₀ ht₁]

end Dynamics

end Papers.arxiv_2208_08969

end
