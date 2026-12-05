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

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Parallel-Hybrid Electric Aircraft Propulsion Power Balance and Cruise Scaling

This file formalizes the propulsion operating modes, battery pack series-parallel sizing relations,
longitudinal cruise dynamics, propulsion power balance, and affine state-time scaling of the
optimal power-allocation dynamics for a parallel-hybrid electric aircraft (HEA), following
Sections II, III, and IV-A (up to Eq. (12)) of Wang and Mesbahi (`arXiv:2208.08969v1`).

## Main declarations

* `Dynamics.IsEngineAloneMode`, `Dynamics.IsMotorAloneMode`, `Dynamics.IsCombinedMode`,
  `Dynamics.IsPowerSplitMode`, `Dynamics.operatingMode_cases`: the four parallel-hybrid operating
  modes, their pairwise mutual exclusivity, and exhaustive classification.
* `Dynamics.IsConnectedControl`, `Dynamics.IsIndependentControl`,
  `Dynamics.IsIndependentControl.not_isPowerSplitMode`: admissibility predicates contrasting the
  connected and independent parallel architectures.
* `Dynamics.batteryPackVoltage`, `Dynamics.batteryPackCapacity`, `Dynamics.batteryPackMass`,
  `Dynamics.conceptualHEA_batteryPack_baseline`, `Dynamics.conceptualHEA_batteryPack_tableIII`:
  series-parallel battery pack voltage, capacity, and mass scaling laws.
* `Dynamics.aeroDrag`, `Dynamics.dragPolar`, `Dynamics.aeroLift`, `Dynamics.steadyCruiseDrag`,
  `Dynamics.aeroDrag_dragPolar_of_aeroLift_eq`, `Dynamics.IsCruiseDynamicsOn`,
  `Dynamics.IsCruiseDynamicsOn.thrust_eq_drag_and_range_of_const_vel`: parabolic drag polar
  elimination and constant-speed longitudinal cruise balance.
* `Dynamics.powerDemand`, `Dynamics.engineOutPower`, `Dynamics.batteryOutPower`,
  `Dynamics.motorOutPower`, `Dynamics.propellerPower`, `Dynamics.cruiseBatteryCurrent`,
  `Dynamics.powerDemand_eq_propellerPower_iff`,
  `Dynamics.powerRelation_iff_eq_cruiseBatteryCurrent`: HEA propulsion power balance and battery
  current elimination.
* `Dynamics.hasDerivWithinAt_soc_iff_charge`, `Dynamics.scaledMassRate`,
  `Dynamics.scaledChargeRate`, `Dynamics.IsScaledPowerAllocationOn`,
  `Dynamics.IsPhysicalPowerAllocationOn`, `Dynamics.physK11`, `Dynamics.physK10`,
  `Dynamics.physK21`, `Dynamics.physK20`, `Dynamics.physK22`, `Dynamics.physK23`,
  `Dynamics.isPhysicalPowerAllocationOn_iff_scaled`,
  `Dynamics.phys_scaled_coeffs_nondegenerate_and_discriminant_pos`,
  `Dynamics.neg_le_neg_iff_affine_scaled`: SOC-to-charge ODE equivalence, exact affine state-time
  scaling of the cruise power-allocation ODEs, universal positivity of the boundary-arc quadratic
  discriminant, and affine equivalence of the terminal-mass objective.

## Source correspondence

Formalizes material from `arXiv:2208.08969v1`:
* Section II-A: operating modes and connected vs. independent
  parallel-hybrid control sets.
* Section II-B and Section V-B: series-parallel battery
  pack voltage, capacity, and mass scaling.
* Section III-A: longitudinal
  cruise ODEs and parabolic drag polar elimination.
* Section III-B: propulsion power balance and battery current formula.
* Section IV-A: SOC/charge equivalence, affine
  state-time scaling, and universal discriminant positivity for the boundary-arc ODE coefficients.

## Formalization Notes

* In , the fuel flow rate is printed as
  `-(c_1 P_{e,out} + c_2 P_{e,out}) = \tilde{c}_1 \tau + \tilde{c}_2`; the formalized physical mass
  rate uses the intended affine fuel flow `-(c_0 + c_1 P_{e,out})`.
* In Section V-B prose (`main.tex:413`), each parallel battery path is printed as having capacity
  `400 Ah` and mass `600 kg`, whereas Section II-B (`main.tex:172`), , and
   (`main.tex:421-424`) use `200 Ah` per parallel path (`1, 2, 3` paths
  yielding `200, 400, 600 Ah`). Conversely, Section II-B (`main.tex:172`) states that the 2-path
  battery pack has total weight `600 kg`, contradicting Section V-B (`600 kg` per parallel path),
  Table III (`5785, 6385, 6985 kg`, i.e., `+600 kg` per path), and Table II (`150 * 3.96 = 594 kg`
  per path).
-/

@[expose] public section

namespace Papers.arxiv_2208_08969

namespace Dynamics

/-! ### Parallel-Hybrid Operating Modes and Architecture Admissibility -/

/-- Engine-alone operating mode: the engine throttle is strictly positive and battery current is
zero. -/
def IsEngineAloneMode (τ I : ℝ) : Prop :=
  0 < τ ∧ I = 0

theorem isEngineAloneMode_def (τ I : ℝ) : IsEngineAloneMode τ I = (0 < τ ∧ I = 0) :=
  rfl

@[simp, grind =]
theorem isEngineAloneMode_iff (τ I : ℝ) : IsEngineAloneMode τ I ↔ 0 < τ ∧ I = 0 :=
  Iff.rfl

/-- Motor-alone operating mode: the engine throttle is zero and battery discharging current is
strictly positive. -/
def IsMotorAloneMode (τ I : ℝ) : Prop :=
  τ = 0 ∧ 0 < I

theorem isMotorAloneMode_def (τ I : ℝ) : IsMotorAloneMode τ I = (τ = 0 ∧ 0 < I) :=
  rfl

@[simp, grind =]
theorem isMotorAloneMode_iff (τ I : ℝ) : IsMotorAloneMode τ I ↔ τ = 0 ∧ 0 < I :=
  Iff.rfl

/-- Combined operating mode: both the engine throttle and battery discharging current are strictly
positive. -/
def IsCombinedMode (τ I : ℝ) : Prop :=
  0 < τ ∧ 0 < I

theorem isCombinedMode_def (τ I : ℝ) : IsCombinedMode τ I = (0 < τ ∧ 0 < I) :=
  rfl

@[simp, grind =]
theorem isCombinedMode_iff (τ I : ℝ) : IsCombinedMode τ I ↔ 0 < τ ∧ 0 < I :=
  Iff.rfl

/-- Power-split (in-flight charging) operating mode: the engine throttle is strictly positive and
the battery current is strictly negative. -/
def IsPowerSplitMode (τ I : ℝ) : Prop :=
  0 < τ ∧ I < 0

theorem isPowerSplitMode_def (τ I : ℝ) : IsPowerSplitMode τ I = (0 < τ ∧ I < 0) :=
  rfl

@[simp, grind =]
theorem isPowerSplitMode_iff (τ I : ℝ) : IsPowerSplitMode τ I ↔ 0 < τ ∧ I < 0 :=
  Iff.rfl

/-- Engine-alone and motor-alone modes are mutually exclusive. -/
theorem IsEngineAloneMode.not_isMotorAloneMode {τ I : ℝ} (h : IsEngineAloneMode τ I) :
    ¬ IsMotorAloneMode τ I := by
  intro hm
  linarith [h.1, hm.1]

/-- Engine-alone and combined modes are mutually exclusive. -/
theorem IsEngineAloneMode.not_isCombinedMode {τ I : ℝ} (h : IsEngineAloneMode τ I) :
    ¬ IsCombinedMode τ I := by
  intro hc
  linarith [h.2, hc.2]

/-- Engine-alone and power-split modes are mutually exclusive. -/
theorem IsEngineAloneMode.not_isPowerSplitMode {τ I : ℝ} (h : IsEngineAloneMode τ I) :
    ¬ IsPowerSplitMode τ I := by
  intro hp
  linarith [h.2, hp.2]

/-- Motor-alone and combined modes are mutually exclusive. -/
theorem IsMotorAloneMode.not_isCombinedMode {τ I : ℝ} (h : IsMotorAloneMode τ I) :
    ¬ IsCombinedMode τ I := by
  intro hc
  linarith [h.1, hc.1]

/-- Motor-alone and power-split modes are mutually exclusive. -/
theorem IsMotorAloneMode.not_isPowerSplitMode {τ I : ℝ} (h : IsMotorAloneMode τ I) :
    ¬ IsPowerSplitMode τ I := by
  intro hp
  linarith [h.1, hp.1]

/-- Combined and power-split modes are mutually exclusive. -/
theorem IsCombinedMode.not_isPowerSplitMode {τ I : ℝ} (h : IsCombinedMode τ I) :
    ¬ IsPowerSplitMode τ I := by
  intro hp
  linarith [h.2, hp.2]

/-- Exhaustive classification of active parallel-hybrid propulsion modes: whenever `0 ≤ τ` and
zero throttle entails positive battery current, `(τ, I)` lies in one of the four operating modes. -/
theorem operatingMode_cases {τ I : ℝ} (hτ : 0 ≤ τ) (hI : τ = 0 → 0 < I) :
    IsEngineAloneMode τ I ∨ IsMotorAloneMode τ I ∨ IsCombinedMode τ I ∨ IsPowerSplitMode τ I := by
  rcases hτ.eq_or_lt with rfl | hτpos
  · exact Or.inr (Or.inl ⟨rfl, hI rfl⟩)
  · rcases lt_trichotomy I 0 with hIneg | rfl | hIpos
    · exact Or.inr (Or.inr (Or.inr ⟨hτpos, hIneg⟩))
    · exact Or.inl ⟨hτpos, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hτpos, hIpos⟩))

/-- Control admissibility for the connected parallel-hybrid configuration: the engine throttle `τ`
lies in `[τMin, τMax]` with unconstrained battery current sign. -/
def IsConnectedControl (τMin τMax τ : ℝ) : Prop :=
  τ ∈ Set.Icc τMin τMax

theorem isConnectedControl_def (τMin τMax τ : ℝ) :
    IsConnectedControl τMin τMax τ = (τ ∈ Set.Icc τMin τMax) :=
  rfl

@[simp, grind =]
theorem isConnectedControl_iff (τMin τMax τ : ℝ) :
    IsConnectedControl τMin τMax τ ↔ τMin ≤ τ ∧ τ ≤ τMax :=
  Set.mem_Icc

/-- Control admissibility for the independent parallel-hybrid configuration: the engine throttle
`τ` lies in `[τMin, τMax]` and battery current `I` is nonnegative (in-flight charging is
forbidden). -/
def IsIndependentControl (τMin τMax τ I : ℝ) : Prop :=
  τ ∈ Set.Icc τMin τMax ∧ 0 ≤ I

theorem isIndependentControl_def (τMin τMax τ I : ℝ) :
    IsIndependentControl τMin τMax τ I = (τ ∈ Set.Icc τMin τMax ∧ 0 ≤ I) :=
  rfl

@[simp, grind =]
theorem isIndependentControl_iff (τMin τMax τ I : ℝ) :
    IsIndependentControl τMin τMax τ I ↔ (τMin ≤ τ ∧ τ ≤ τMax) ∧ 0 ≤ I := by
  rw [isIndependentControl_def, Set.mem_Icc]

/-- Every control admissible for the independent configuration is admissible for the connected
configuration. -/
theorem IsIndependentControl.isConnectedControl {τMin τMax τ I : ℝ}
    (h : IsIndependentControl τMin τMax τ I) :
    IsConnectedControl τMin τMax τ :=
  h.1

/-- The independent parallel-hybrid configuration forbids the power-split (in-flight charging)
mode. -/
theorem IsIndependentControl.not_isPowerSplitMode {τMin τMax τ I : ℝ}
    (h : IsIndependentControl τMin τMax τ I) :
    ¬ IsPowerSplitMode τ I := by
  intro hp
  linarith [h.2, hp.2]

/-- Engine-alone operation with throttle in `[τMin, τMax]` is admissible in the independent
configuration. -/
theorem IsEngineAloneMode.isIndependentControl {τMin τMax τ I : ℝ}
    (hMode : IsEngineAloneMode τ I) (hτ : τ ∈ Set.Icc τMin τMax) :
    IsIndependentControl τMin τMax τ I :=
  ⟨hτ, le_of_eq hMode.2.symm⟩

/-- Motor-alone operation is admissible in the independent configuration whenever
`0 ∈ [τMin, τMax]`. -/
theorem IsMotorAloneMode.isIndependentControl {τMin τMax τ I : ℝ}
    (hMode : IsMotorAloneMode τ I) (hMin : τMin ≤ 0) (hMax : 0 ≤ τMax) :
    IsIndependentControl τMin τMax τ I := by
  refine ⟨?_, le_of_lt hMode.2⟩
  rw [hMode.1]
  exact ⟨hMin, hMax⟩

/-- Combined-mode operation with throttle in `[τMin, τMax]` is admissible in the independent
configuration. -/
theorem IsCombinedMode.isIndependentControl {τMin τMax τ I : ℝ}
    (hMode : IsCombinedMode τ I) (hτ : τ ∈ Set.Icc τMin τMax) :
    IsIndependentControl τMin τMax τ I :=
  ⟨hτ, le_of_lt hMode.2⟩

/-! ### Battery Pack Series-Parallel Configuration -/

/-- Nominal voltage of a battery pack with `nSeries` identical cells connected in series per
parallel path, each at voltage `cellVoltage`. -/
def batteryPackVoltage (nSeries : ℕ) (cellVoltage : ℝ) : ℝ :=
  (nSeries : ℝ) * cellVoltage

theorem batteryPackVoltage_def (nSeries : ℕ) (cellVoltage : ℝ) :
    batteryPackVoltage nSeries cellVoltage = (nSeries : ℝ) * cellVoltage :=
  rfl

@[simp, grind =]
theorem batteryPackVoltage_apply (nSeries : ℕ) (cellVoltage : ℝ) :
    batteryPackVoltage nSeries cellVoltage = (nSeries : ℝ) * cellVoltage :=
  rfl

/-- Total charge capacity of a battery pack with `nParallel` identical parallel paths, each of
capacity `pathCapacity`. -/
def batteryPackCapacity (nParallel : ℕ) (pathCapacity : ℝ) : ℝ :=
  (nParallel : ℝ) * pathCapacity

theorem batteryPackCapacity_def (nParallel : ℕ) (pathCapacity : ℝ) :
    batteryPackCapacity nParallel pathCapacity = (nParallel : ℝ) * pathCapacity :=
  rfl

@[simp, grind =]
theorem batteryPackCapacity_apply (nParallel : ℕ) (pathCapacity : ℝ) :
    batteryPackCapacity nParallel pathCapacity = (nParallel : ℝ) * pathCapacity :=
  rfl

/-- Total mass of a battery pack with `nParallel` identical parallel paths, each of mass
`pathMass`. -/
def batteryPackMass (nParallel : ℕ) (pathMass : ℝ) : ℝ :=
  (nParallel : ℝ) * pathMass

theorem batteryPackMass_def (nParallel : ℕ) (pathMass : ℝ) :
    batteryPackMass nParallel pathMass = (nParallel : ℝ) * pathMass :=
  rfl

@[simp, grind =]
theorem batteryPackMass_apply (nParallel : ℕ) (pathMass : ℝ) :
    batteryPackMass nParallel pathMass = (nParallel : ℝ) * pathMass :=
  rfl

/-- Battery pack capacity is additive in the number of parallel paths. -/
theorem batteryPackCapacity_add (n₁ n₂ : ℕ) (pathCapacity : ℝ) :
    batteryPackCapacity (n₁ + n₂) pathCapacity =
      batteryPackCapacity n₁ pathCapacity + batteryPackCapacity n₂ pathCapacity := by
  simp [Nat.cast_add, add_mul]

/-- Scaling the number of parallel paths scales total battery pack capacity proportionally. -/
theorem batteryPackCapacity_mul (k nParallel : ℕ) (pathCapacity : ℝ) :
    batteryPackCapacity (k * nParallel) pathCapacity =
      (k : ℝ) * batteryPackCapacity nParallel pathCapacity := by
  simp [Nat.cast_mul, mul_assoc]

/-- Battery pack mass is additive in the number of parallel paths. -/
theorem batteryPackMass_add (n₁ n₂ : ℕ) (pathMass : ℝ) :
    batteryPackMass (n₁ + n₂) pathMass =
      batteryPackMass n₁ pathMass + batteryPackMass n₂ pathMass := by
  simp [Nat.cast_add, add_mul]

/-- Scaling the number of parallel paths scales total battery pack mass proportionally. -/
theorem batteryPackMass_mul (k nParallel : ℕ) (pathMass : ℝ) :
    batteryPackMass (k * nParallel) pathMass = (k : ℝ) * batteryPackMass nParallel pathMass := by
  simp [Nat.cast_mul, mul_assoc]

/-- Battery pack voltage is additive in the number of series cells. -/
theorem batteryPackVoltage_add (n₁ n₂ : ℕ) (cellVoltage : ℝ) :
    batteryPackVoltage (n₁ + n₂) cellVoltage =
      batteryPackVoltage n₁ cellVoltage + batteryPackVoltage n₂ cellVoltage := by
  simp [Nat.cast_add, add_mul]

/-- Dividing total pack energy by total pack capacity recovers the nominal pack voltage
independently of the number of nonzero parallel paths `nParallel`. -/
theorem batteryPackEnergy_div_capacity {nSeries nParallel : ℕ} {cellVoltage pathCapacity : ℝ}
    (hn : nParallel ≠ 0) (hQ : pathCapacity ≠ 0) :
    (batteryPackVoltage nSeries cellVoltage * batteryPackCapacity nParallel pathCapacity) /
        batteryPackCapacity nParallel pathCapacity =
      batteryPackVoltage nSeries cellVoltage := by
  have hcap : batteryPackCapacity nParallel pathCapacity ≠ 0 := by
    simp only [batteryPackCapacity_apply, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or]
    exact ⟨hn, hQ⟩
  exact mul_div_cancel_right₀ _ hcap

/-- Baseline conceptual HEA battery pack values: 150 series cells at `3.6 V` yield `540 V`, and
2 parallel paths of `200 Ah` yield `400 Ah`. -/
theorem conceptualHEA_batteryPack_baseline :
    batteryPackVoltage 150 (36 / 10) = 540 ∧ batteryPackCapacity 2 200 = 400 := by
  simp only [batteryPackVoltage_apply, batteryPackCapacity_apply]
  norm_num

/-- Battery pack configurations for `1`, `2`, and `3` parallel paths of `200 Ah` and `600 kg` over
a `5185 kg` non-battery MTOW baseline yield capacities `200, 400, 600 Ah` and MTOWs
`5785, 6385, 6985 kg`. -/
theorem conceptualHEA_batteryPack_tableIII :
    (batteryPackCapacity 1 200 = 200 ∧ 5185 + batteryPackMass 1 600 = 5785) ∧
      (batteryPackCapacity 2 200 = 400 ∧ 5185 + batteryPackMass 2 600 = 6385) ∧
      (batteryPackCapacity 3 200 = 600 ∧ 5185 + batteryPackMass 3 600 = 6985) := by
  simp only [batteryPackCapacity_apply, batteryPackMass_apply]
  norm_num

/-- Disproof of the Section II-B (`main.tex:172`) statement that the 2-parallel-path battery pack
has total weight `600 kg`: under Section V-B (`main.tex:413`) and Table III (`main.tex:424`), each
parallel path adds `600 kg` (`6385 - 5785 = 600` and `6985 - 6385 = 600`), so a 2-path pack weighs
`1200 kg ≠ 600 kg` (and `150` NMC cells at `3.96 kg` per cell already weigh `594 kg` per path, or
`1188 kg` for 2 paths). -/
theorem printedTwoPathPackMass600_contradicts_tableIII :
    batteryPackMass 2 600 ≠ 600 ∧
      batteryPackMass 2 600 = 1200 ∧
      (6385 : ℝ) - 5785 = 600 ∧
      (6985 : ℝ) - 6385 = 600 ∧
      (150 : ℝ) * (396 / 100) = 594 := by
  simp only [batteryPackMass_apply]
  norm_num

/-! ### Longitudinal Cruise Dynamics and Parabolic Drag Polar -/

/-- Aerodynamic drag force `D = (1 / 2) * ρ * S * cD * v ^ 2`. -/
noncomputable def aeroDrag (ρ S cD v : ℝ) : ℝ :=
  (1 / 2) * ρ * S * cD * v ^ 2

theorem aeroDrag_def (ρ S cD v : ℝ) : aeroDrag ρ S cD v = (1 / 2) * ρ * S * cD * v ^ 2 :=
  rfl

@[simp, grind =]
theorem aeroDrag_apply (ρ S cD v : ℝ) : aeroDrag ρ S cD v = 2⁻¹ * ρ * S * cD * v ^ 2 := by
  rw [aeroDrag_def, one_div]

/-- Parabolic drag polar `cD = cD0 + K * cL ^ 2`. -/
def dragPolar (cD0 K cL : ℝ) : ℝ :=
  cD0 + K * cL ^ 2

theorem dragPolar_def (cD0 K cL : ℝ) : dragPolar cD0 K cL = cD0 + K * cL ^ 2 :=
  rfl

@[simp, grind =]
theorem dragPolar_apply (cD0 K cL : ℝ) : dragPolar cD0 K cL = cD0 + K * cL ^ 2 :=
  rfl

/-- Aerodynamic lift force `L = (1 / 2) * ρ * S * cL * v ^ 2`. -/
noncomputable def aeroLift (ρ S cL v : ℝ) : ℝ :=
  (1 / 2) * ρ * S * cL * v ^ 2

theorem aeroLift_def (ρ S cL v : ℝ) : aeroLift ρ S cL v = (1 / 2) * ρ * S * cL * v ^ 2 :=
  rfl

@[simp, grind =]
theorem aeroLift_apply (ρ S cL v : ℝ) : aeroLift ρ S cL v = 2⁻¹ * ρ * S * cL * v ^ 2 := by
  rw [aeroLift_def, one_div]

/-- Steady-level cruise drag as a quadratic function of aircraft mass `m`, obtained by eliminating
lift coefficient `cL` from `L = m * g` in the parabolic drag polar. -/
noncomputable def steadyCruiseDrag (ρ S cD0 K g v m : ℝ) : ℝ :=
  (1 / 2) * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * m ^ 2

theorem steadyCruiseDrag_def (ρ S cD0 K g v m : ℝ) :
    steadyCruiseDrag ρ S cD0 K g v m =
      (1 / 2) * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * m ^ 2 :=
  rfl

@[simp, grind =]
theorem steadyCruiseDrag_apply (ρ S cD0 K g v m : ℝ) :
    steadyCruiseDrag ρ S cD0 K g v m =
      2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * m ^ 2 := by
  rw [steadyCruiseDrag_def, one_div]

/-- Steady-level lift balance `L = m * g` uniquely determines the lift coefficient `cL` whenever
`ρ ≠ 0`, `S ≠ 0`, and `v ≠ 0`. -/
theorem aeroLift_eq_weight_iff {ρ S cL v m g : ℝ} (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0) :
    aeroLift ρ S cL v = m * g ↔ cL = 2 * m * g / (ρ * S * v ^ 2) := by
  rw [aeroLift_def]
  have hden : ρ * S * v ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hρ hS) (pow_ne_zero 2 hv)
  constructor <;> intro h
  · field_simp [hden]
    linarith
  · rw [h]
    field_simp [hden]

/-- Under steady-level lift balance `aeroLift ρ S cL v = m * g` with `ρ ≠ 0`, `S ≠ 0`, and
`v ≠ 0`, the parabolic drag polar evaluates to `steadyCruiseDrag ρ S cD0 K g v m`. -/
theorem aeroDrag_dragPolar_of_aeroLift_eq {ρ S cD0 K cL v m g : ℝ}
    (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0) (hL : aeroLift ρ S cL v = m * g) :
    aeroDrag ρ S (dragPolar cD0 K cL) v = steadyCruiseDrag ρ S cD0 K g v m := by
  have hcL : cL = 2 * m * g / (ρ * S * v ^ 2) := (aeroLift_eq_weight_iff hρ hS hv).mp hL
  rw [aeroDrag_def, dragPolar_def, steadyCruiseDrag_def, hcL]
  have hden : ρ * S * v ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hρ hS) (pow_ne_zero 2 hv)
  field_simp [hden]

/-- Simplified longitudinal cruise dynamics on a time set `s`: horizontal velocity `y' = v`,
longitudinal acceleration `v' = (T - D) / m`, and vertical force balance `L = W`. -/
def IsCruiseDynamicsOn (s : Set ℝ) (y v m T D L W : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt y (v t) s t ∧
      HasDerivWithinAt v ((T t - D t) / m t) s t ∧
      L t = W t

theorem isCruiseDynamicsOn_def (s : Set ℝ) (y v m T D L W : ℝ → ℝ) :
    IsCruiseDynamicsOn s y v m T D L W =
      (∀ t ∈ s,
        HasDerivWithinAt y (v t) s t ∧
          HasDerivWithinAt v ((T t - D t) / m t) s t ∧
          L t = W t) :=
  rfl

@[simp, grind =]
theorem isCruiseDynamicsOn_iff (s : Set ℝ) (y v m T D L W : ℝ → ℝ) :
    IsCruiseDynamicsOn s y v m T D L W ↔
      ∀ t ∈ s,
        HasDerivWithinAt y (v t) s t ∧
          HasDerivWithinAt v ((T t - D t) / m t) s t ∧
          L t = W t :=
  Iff.rfl

/-- Along constant-speed longitudinal cruise on `[t₀, tf]` (`t₀ < tf`) with nonzero aircraft mass,
thrust equals drag at every `t ∈ [t₀, tf]` and the horizontal range is `v₀ * (tf - t₀)`. -/
theorem IsCruiseDynamicsOn.thrust_eq_drag_and_range_of_const_vel
    {t₀ tf v₀ : ℝ} {y v m T D L W : ℝ → ℝ}
    (ht : t₀ < tf)
    (hdyn : IsCruiseDynamicsOn (Set.Icc t₀ tf) y v m T D L W)
    (hv : ∀ t ∈ Set.Icc t₀ tf, v t = v₀)
    (hm : ∀ t ∈ Set.Icc t₀ tf, m t ≠ 0) :
    (∀ t ∈ Set.Icc t₀ tf, T t = D t) ∧ y tf - y t₀ = v₀ * (tf - t₀) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc t₀ tf) := uniqueDiffOn_Icc ht
  constructor
  · intro t ht_mem
    have hv_dyn : HasDerivWithinAt v ((T t - D t) / m t) (Set.Icc t₀ tf) t := (hdyn t ht_mem).2.1
    have hv_zero : HasDerivWithinAt v 0 (Set.Icc t₀ tf) t :=
      (hasDerivWithinAt_const t (Set.Icc t₀ tf) v₀).congr hv (hv t ht_mem)
    have hq : (T t - D t) / m t = 0 :=
      (hv_dyn.derivWithin (huniq t ht_mem)).symm.trans (hv_zero.derivWithin (huniq t ht_mem))
    have hsub : T t - D t = 0 := (div_eq_zero_iff.mp hq).resolve_right (hm t ht_mem)
    linarith
  · have hderiv_zero : ∀ t ∈ Set.Icc t₀ tf,
        HasDerivWithinAt (fun u ↦ y u - v₀ * u) 0 (Set.Icc t₀ tf) t := by
      intro t ht_mem
      have hy : HasDerivWithinAt y v₀ (Set.Icc t₀ tf) t := by
        simpa only [hv t ht_mem] using (hdyn t ht_mem).1
      have hlin : HasDerivWithinAt (fun u ↦ v₀ * u) v₀ (Set.Icc t₀ tf) t := by
        simpa only [id_eq, mul_one] using (hasDerivWithinAt_id t (Set.Icc t₀ tf)).const_mul v₀
      simpa only [sub_self] using hy.fun_sub hlin
    have hnorm :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ y u - v₀ * u)
        (f' := fun _ ↦ (0 : ℝ)) (C := 0) hderiv_zero (fun _ _ ↦ by simp) (convex_Icc t₀ tf)
        (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
    linarith

/-! ### HEA Propulsion Power Balance -/

/-- Cruise propulsion power demand `P_req = T * v`. -/
def powerDemand (T v : ℝ) : ℝ :=
  T * v

theorem powerDemand_def (T v : ℝ) : powerDemand T v = T * v :=
  rfl

@[simp, grind =]
theorem powerDemand_apply (T v : ℝ) : powerDemand T v = T * v :=
  rfl

/-- Gas turbine engine output power `P_{e,out} = τ * P_{e,max}`. -/
def engineOutPower (pEmax τ : ℝ) : ℝ :=
  τ * pEmax

theorem engineOutPower_def (pEmax τ : ℝ) : engineOutPower pEmax τ = τ * pEmax :=
  rfl

@[simp, grind =]
theorem engineOutPower_apply (pEmax τ : ℝ) : engineOutPower pEmax τ = τ * pEmax :=
  rfl

/-- Battery pack electrical output power `P_bat = U * I`. -/
def batteryOutPower (U I : ℝ) : ℝ :=
  U * I

theorem batteryOutPower_def (U I : ℝ) : batteryOutPower U I = U * I :=
  rfl

@[simp, grind =]
theorem batteryOutPower_apply (U I : ℝ) : batteryOutPower U I = U * I :=
  rfl

/-- Electric motor mechanical output power `P_{m,out} = ηm * P_bat = ηm * (U * I)`. -/
def motorOutPower (ηm U I : ℝ) : ℝ :=
  ηm * batteryOutPower U I

theorem motorOutPower_def (ηm U I : ℝ) : motorOutPower ηm U I = ηm * batteryOutPower U I :=
  rfl

@[simp, grind =]
theorem motorOutPower_apply (ηm U I : ℝ) : motorOutPower ηm U I = ηm * (U * I) :=
  rfl

/-- Propeller output power `ηp * (pE + pM)`. -/
def propellerPower (ηp pE pM : ℝ) : ℝ :=
  ηp * (pE + pM)

theorem propellerPower_def (ηp pE pM : ℝ) : propellerPower ηp pE pM = ηp * (pE + pM) :=
  rfl

@[simp, grind =]
theorem propellerPower_apply (ηp pE pM : ℝ) : propellerPower ηp pE pM = ηp * (pE + pM) :=
  rfl

/-- Expanded propulsion power balance equating power demand `T * v` to propeller output power
`ηp * (τ * pEmax + ηm * U * I)`. -/
theorem powerDemand_eq_propellerPower_iff (T v ηp τ pEmax ηm U I : ℝ) :
    powerDemand T v = propellerPower ηp (engineOutPower pEmax τ) (motorOutPower ηm U I) ↔
      T * v = ηp * (τ * pEmax + ηm * U * I) := by
  simp only [powerDemand_apply, propellerPower_apply, engineOutPower_apply, motorOutPower_apply,
    mul_assoc]

/-- Battery pack current required to meet thrust `T` at cruise speed `v` and engine throttle `τ`.
-/
noncomputable def cruiseBatteryCurrent (ηp ηm U pEmax v T τ : ℝ) : ℝ :=
  (T * v / ηp - τ * pEmax) / (ηm * U)

theorem cruiseBatteryCurrent_def (ηp ηm U pEmax v T τ : ℝ) :
    cruiseBatteryCurrent ηp ηm U pEmax v T τ = (T * v / ηp - τ * pEmax) / (ηm * U) :=
  rfl

@[simp, grind =]
theorem cruiseBatteryCurrent_apply (ηp ηm U pEmax v T τ : ℝ) :
    cruiseBatteryCurrent ηp ηm U pEmax v T τ = (T * v / ηp - τ * pEmax) / (ηm * U) :=
  rfl

/-- When `ηp ≠ 0`, `ηm ≠ 0`, and `U ≠ 0`, the expanded propulsion power balance holds if and only
if the battery current equals `cruiseBatteryCurrent ηp ηm U pEmax v T τ`. -/
theorem powerRelation_iff_eq_cruiseBatteryCurrent {T v ηp τ pEmax ηm U I : ℝ}
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0) :
    T * v = ηp * (τ * pEmax + ηm * U * I) ↔ I = cruiseBatteryCurrent ηp ηm U pEmax v T τ := by
  rw [cruiseBatteryCurrent_def]
  have hηmU : ηm * U ≠ 0 := mul_ne_zero hηm hU
  constructor <;> intro h
  · field_simp [hηp, hηmU]
    linarith
  · rw [h]
    field_simp [hηp, hηmU]
    ring

/-- Combined form of propulsion power balance and battery current elimination. -/
theorem powerDemand_eq_propellerPower_iff_eq_cruiseBatteryCurrent {T v ηp τ pEmax ηm U I : ℝ}
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0) :
    powerDemand T v = propellerPower ηp (engineOutPower pEmax τ) (motorOutPower ηm U I) ↔
      I = cruiseBatteryCurrent ηp ηm U pEmax v T τ :=
  (powerDemand_eq_propellerPower_iff T v ηp τ pEmax ηm U I).trans
    (powerRelation_iff_eq_cruiseBatteryCurrent hηp hηm hU)

/-! ### Power Allocation Dynamics and Affine State-Time Scaling -/

/-- Equivalence between the battery state-of-charge ODE `θ' = -I / Q` and the remaining-charge
ODE `q' = -I` when `θ = q / Q` on `s` and `Q ≠ 0`. -/
theorem hasDerivWithinAt_soc_iff_charge {s : Set ℝ} {θ q I : ℝ → ℝ} {Q t : ℝ}
    (hQ : Q ≠ 0) (ht : t ∈ s) (hθ : ∀ x ∈ s, θ x = q x / Q) :
    HasDerivWithinAt θ (-I t / Q) s t ↔ HasDerivWithinAt q (-I t) s t := by
  constructor
  · intro hθ'
    have hmul : HasDerivWithinAt (fun x ↦ θ x * Q) (-I t / Q * Q) s t := hθ'.mul_const Q
    rw [div_mul_cancel₀ _ hQ] at hmul
    refine hmul.congr ?_ ?_
    · intro x hx
      rw [hθ x hx, div_mul_cancel₀ _ hQ]
    · rw [hθ t ht, div_mul_cancel₀ _ hQ]
  · intro hq'
    exact (hq'.div_const Q).congr hθ (hθ t ht)

/-- Scaled aircraft mass rate `k₁₁ * τ + k₁₀`. -/
def scaledMassRate (k₁₁ k₁₀ τ : ℝ) : ℝ :=
  k₁₁ * τ + k₁₀

theorem scaledMassRate_def (k₁₁ k₁₀ τ : ℝ) : scaledMassRate k₁₁ k₁₀ τ = k₁₁ * τ + k₁₀ :=
  rfl

@[simp, grind =]
theorem scaledMassRate_apply (k₁₁ k₁₀ τ : ℝ) : scaledMassRate k₁₁ k₁₀ τ = k₁₁ * τ + k₁₀ :=
  rfl

/-- Scaled battery remaining-charge rate `k₂₁ * τ + k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat`. -/
def scaledChargeRate (k₂₁ k₂₀ k₂₂ k₂₃ mHat τ : ℝ) : ℝ :=
  k₂₁ * τ + k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat

theorem scaledChargeRate_def (k₂₁ k₂₀ k₂₂ k₂₃ mHat τ : ℝ) :
    scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ mHat τ = k₂₁ * τ + k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat :=
  rfl

@[simp, grind =]
theorem scaledChargeRate_apply (k₂₁ k₂₀ k₂₂ k₂₃ mHat τ : ℝ) :
    scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ mHat τ = k₂₁ * τ + k₂₀ + k₂₂ * mHat ^ 2 + k₂₃ * mHat :=
  rfl

/-- Scaled cruise power-allocation ODE system on a time set `s`. -/
def IsScaledPowerAllocationOn (s : Set ℝ) (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ : ℝ)
    (mHat qHat τ : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt mHat (scaledMassRate k₁₁ k₁₀ (τ t)) s t ∧
      HasDerivWithinAt qHat (scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) (τ t)) s t

theorem isScaledPowerAllocationOn_def (s : Set ℝ) (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ : ℝ)
    (mHat qHat τ : ℝ → ℝ) :
    IsScaledPowerAllocationOn s k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ =
      (∀ t ∈ s,
        HasDerivWithinAt mHat (scaledMassRate k₁₁ k₁₀ (τ t)) s t ∧
          HasDerivWithinAt qHat (scaledChargeRate k₂₁ k₂₀ k₂₂ k₂₃ (mHat t) (τ t)) s t) :=
  rfl

@[simp, grind =]
theorem isScaledPowerAllocationOn_iff (s : Set ℝ) (k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ : ℝ)
    (mHat qHat τ : ℝ → ℝ) :
    IsScaledPowerAllocationOn s k₁₁ k₁₀ k₂₁ k₂₀ k₂₂ k₂₃ mHat qHat τ ↔
      ∀ t ∈ s,
        HasDerivWithinAt mHat (k₁₁ * τ t + k₁₀) s t ∧
          HasDerivWithinAt qHat (k₂₁ * τ t + k₂₀ + k₂₂ * mHat t ^ 2 + k₂₃ * mHat t) s t :=
  Iff.rfl

/-- Unscaled physical cruise power-allocation ODE system on a time set `s`, with affine fuel flow
rate `c₀ + c₁ * engineOutPower pEmax (τ t)` and steady-level cruise drag battery current. -/
def IsPhysicalPowerAllocationOn (s : Set ℝ) (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ)
    (m q τ : ℝ → ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivWithinAt m (-(c₀ + c₁ * engineOutPower pEmax (τ t))) s t ∧
      HasDerivWithinAt q
        (-cruiseBatteryCurrent ηp ηm U pEmax v
          (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) s t

theorem isPhysicalPowerAllocationOn_def (s : Set ℝ) (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ)
    (m q τ : ℝ → ℝ) :
    IsPhysicalPowerAllocationOn s ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m q τ =
      (∀ t ∈ s,
        HasDerivWithinAt m (-(c₀ + c₁ * engineOutPower pEmax (τ t))) s t ∧
          HasDerivWithinAt q
            (-cruiseBatteryCurrent ηp ηm U pEmax v
              (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t)) s t) :=
  rfl

@[simp, grind =]
theorem isPhysicalPowerAllocationOn_iff (s : Set ℝ) (ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ : ℝ)
    (m q τ : ℝ → ℝ) :
    IsPhysicalPowerAllocationOn s ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m q τ ↔
      ∀ t ∈ s,
        HasDerivWithinAt m (-(c₀ + c₁ * (τ t * pEmax))) s t ∧
          HasDerivWithinAt q
            (-(((2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * m t ^ 2) * v /
                ηp - τ t * pEmax) / (ηm * U))) s t := by
  simp only [isPhysicalPowerAllocationOn_def, engineOutPower_apply, cruiseBatteryCurrent_apply,
    steadyCruiseDrag_apply]

/-- Scaled mass-rate control coefficient `k₁₁` induced by affine state-time-control scaling. -/
def physK11 (a₁ t₀ tf c₁ pEmax τMin τMax : ℝ) : ℝ :=
  -a₁ * (tf - t₀) * c₁ * pEmax * (τMax - τMin)

theorem physK11_def (a₁ t₀ tf c₁ pEmax τMin τMax : ℝ) :
    physK11 a₁ t₀ tf c₁ pEmax τMin τMax = -a₁ * (tf - t₀) * c₁ * pEmax * (τMax - τMin) :=
  rfl

@[simp, grind =]
theorem physK11_apply (a₁ t₀ tf c₁ pEmax τMin τMax : ℝ) :
    physK11 a₁ t₀ tf c₁ pEmax τMin τMax = -a₁ * (tf - t₀) * c₁ * pEmax * (τMax - τMin) :=
  rfl

/-- Scaled mass-rate constant coefficient `k₁₀` induced by affine state-time-control scaling. -/
def physK10 (a₁ t₀ tf c₀ c₁ pEmax τMin : ℝ) : ℝ :=
  -a₁ * (tf - t₀) * (c₀ + c₁ * pEmax * τMin)

theorem physK10_def (a₁ t₀ tf c₀ c₁ pEmax τMin : ℝ) :
    physK10 a₁ t₀ tf c₀ c₁ pEmax τMin = -a₁ * (tf - t₀) * (c₀ + c₁ * pEmax * τMin) :=
  rfl

@[simp, grind =]
theorem physK10_apply (a₁ t₀ tf c₀ c₁ pEmax τMin : ℝ) :
    physK10 a₁ t₀ tf c₀ c₁ pEmax τMin = -a₁ * (tf - t₀) * (c₀ + c₁ * pEmax * τMin) :=
  rfl

/-- Scaled charge-rate control coefficient `k₂₁` induced by affine state-time-control scaling. -/
noncomputable def physK21 (a₂ t₀ tf ηm U pEmax τMin τMax : ℝ) : ℝ :=
  a₂ * (tf - t₀) * pEmax * (τMax - τMin) / (ηm * U)

theorem physK21_def (a₂ t₀ tf ηm U pEmax τMin τMax : ℝ) :
    physK21 a₂ t₀ tf ηm U pEmax τMin τMax =
      a₂ * (tf - t₀) * pEmax * (τMax - τMin) / (ηm * U) :=
  rfl

@[simp, grind =]
theorem physK21_apply (a₂ t₀ tf ηm U pEmax τMin τMax : ℝ) :
    physK21 a₂ t₀ tf ηm U pEmax τMin τMax =
      a₂ * (tf - t₀) * pEmax * (τMax - τMin) / (ηm * U) :=
  rfl

/-- Scaled charge-rate constant coefficient `k₂₀` induced by affine state-time-control scaling. -/
noncomputable def physK20 (a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin : ℝ) : ℝ :=
  a₂ * (tf - t₀) *
      (pEmax * τMin -
        v / ηp * (2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * (b₁ / a₁) ^ 2)) /
    (ηm * U)

theorem physK20_def (a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin : ℝ) :
    physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin =
      a₂ * (tf - t₀) *
          (pEmax * τMin -
            v / ηp *
              (2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * (b₁ / a₁) ^ 2)) /
        (ηm * U) :=
  rfl

@[simp, grind =]
theorem physK20_apply (a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin : ℝ) :
    physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin =
      a₂ * (tf - t₀) *
          (pEmax * τMin -
            v / ηp *
              (2⁻¹ * ρ * S * cD0 * v ^ 2 + 2 * K * g ^ 2 / (ρ * S * v ^ 2) * (b₁ / a₁) ^ 2)) /
        (ηm * U) :=
  rfl

/-- Scaled charge-rate quadratic mass coefficient `k₂₂` induced by affine state-time scaling. -/
noncomputable def physK22 (a₁ a₂ t₀ tf ρ S K g v ηp ηm U : ℝ) : ℝ :=
  -(2 * a₂ * (tf - t₀) * K * g ^ 2) / (ηp * ηm * U * ρ * S * v * a₁ ^ 2)

theorem physK22_def (a₁ a₂ t₀ tf ρ S K g v ηp ηm U : ℝ) :
    physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U =
      -(2 * a₂ * (tf - t₀) * K * g ^ 2) / (ηp * ηm * U * ρ * S * v * a₁ ^ 2) :=
  rfl

@[simp, grind =]
theorem physK22_apply (a₁ a₂ t₀ tf ρ S K g v ηp ηm U : ℝ) :
    physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U =
      -(2 * a₂ * (tf - t₀) * K * g ^ 2) / (ηp * ηm * U * ρ * S * v * a₁ ^ 2) :=
  rfl

/-- Scaled charge-rate linear mass coefficient `k₂₃` induced by affine state-time scaling. -/
noncomputable def physK23 (a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U : ℝ) : ℝ :=
  4 * a₂ * (tf - t₀) * K * g ^ 2 * b₁ / (ηp * ηm * U * ρ * S * v * a₁ ^ 2)

theorem physK23_def (a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U : ℝ) :
    physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U =
      4 * a₂ * (tf - t₀) * K * g ^ 2 * b₁ / (ηp * ηm * U * ρ * S * v * a₁ ^ 2) :=
  rfl

@[simp, grind =]
theorem physK23_apply (a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U : ℝ) :
    physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U =
      4 * a₂ * (tf - t₀) * K * g ^ 2 * b₁ / (ηp * ηm * U * ρ * S * v * a₁ ^ 2) :=
  rfl

private lemma mapsTo_affine_time {t₀ tf : ℝ} (ht : t₀ < tf) :
    Set.MapsTo (fun u ↦ t₀ + (tf - t₀) * u) (Set.Icc (0 : ℝ) 1) (Set.Icc t₀ tf) := by
  intro u hu
  constructor <;> nlinarith [hu.1, hu.2]

private lemma mapsTo_inv_affine_time {t₀ tf : ℝ} (ht : t₀ < tf) :
    Set.MapsTo (fun u ↦ (u - t₀) / (tf - t₀)) (Set.Icc t₀ tf) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  have hdt : 0 < tf - t₀ := sub_pos.mpr ht
  constructor
  · exact div_nonneg (sub_nonneg.mpr hu.1) hdt.le
  · exact (div_le_one hdt).mpr (sub_le_sub_right hu.2 t₀)

private lemma hasDerivWithinAt_affine_time (t₀ tf : ℝ) (s : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun x ↦ t₀ + (tf - t₀) * x) (tf - t₀) s u := by
  simpa only [id_eq, mul_one] using
    ((hasDerivWithinAt_id u s).const_mul (tf - t₀)).const_add t₀

private lemma hasDerivWithinAt_inv_affine_time (t₀ tf : ℝ) (s : Set ℝ) (u : ℝ) :
    HasDerivWithinAt (fun x ↦ (x - t₀) / (tf - t₀)) (1 / (tf - t₀)) s u := by
  simpa only [id_eq] using ((hasDerivWithinAt_id u s).sub_const t₀).div_const (tf - t₀)

private lemma scaledChargeRate_phys_eq
    {a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin τMax mVal τHatVal : ℝ}
    (ha₁ : a₁ ≠ 0) (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0)
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0) :
    a₂ * (-cruiseBatteryCurrent ηp ηm U pEmax v
        (steadyCruiseDrag ρ S cD0 K g v mVal) (τMin + (τMax - τMin) * τHatVal) * (tf - t₀)) =
      scaledChargeRate
        (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
        (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
        (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
        (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U)
        (a₁ * mVal + b₁) τHatVal := by
  simp only [cruiseBatteryCurrent_apply, steadyCruiseDrag_apply, scaledChargeRate_apply,
    physK21_apply, physK20_apply, physK22_apply, physK23_apply]
  field_simp [ha₁, hρ, hS, hv, hηp, hηm, hU]
  ring

/-- Chain-rule ODE equivalence between the unscaled physical cruise power-allocation dynamics on
`[t₀, tf]` and the affinely scaled dynamics on `[0, 1]`. -/
theorem isPhysicalPowerAllocationOn_iff_scaled
    {t₀ tf a₁ b₁ a₂ b₂ ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax : ℝ}
    {m q τ mHat qHat τHat : ℝ → ℝ}
    (ht : t₀ < tf) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0) (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0)
    (hmHat : ∀ tHat ∈ Set.Icc (0 : ℝ) 1, mHat tHat = a₁ * m (t₀ + (tf - t₀) * tHat) + b₁)
    (hqHat : ∀ tHat ∈ Set.Icc (0 : ℝ) 1, qHat tHat = a₂ * q (t₀ + (tf - t₀) * tHat) + b₂)
    (hτ : ∀ tHat ∈ Set.Icc (0 : ℝ) 1,
      τ (t₀ + (tf - t₀) * tHat) = τMin + (τMax - τMin) * τHat tHat) :
    IsPhysicalPowerAllocationOn (Set.Icc t₀ tf) ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ m q τ ↔
      IsScaledPowerAllocationOn (Set.Icc (0 : ℝ) 1)
        (physK11 a₁ t₀ tf c₁ pEmax τMin τMax)
        (physK10 a₁ t₀ tf c₀ c₁ pEmax τMin)
        (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
        (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
        (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
        (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U)
        mHat qHat τHat := by
  have hdt : tf - t₀ ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hmaps := mapsTo_affine_time ht
  have hmaps_inv := mapsTo_inv_affine_time ht
  constructor
  · intro hphys tHat htHat
    have ht_mem : t₀ + (tf - t₀) * tHat ∈ Set.Icc t₀ tf := hmaps htHat
    have htime := hasDerivWithinAt_affine_time t₀ tf (Set.Icc (0 : ℝ) 1) tHat
    rcases hphys _ ht_mem with ⟨hm_deriv, hq_deriv⟩
    constructor
    · have hcomp := hm_deriv.comp tHat htime hmaps
      have haff :
          HasDerivWithinAt (fun u ↦ a₁ * m (t₀ + (tf - t₀) * u) + b₁)
            (a₁ * (-(c₀ + c₁ * engineOutPower pEmax (τ (t₀ + (tf - t₀) * tHat))) * (tf - t₀)))
            (Set.Icc (0 : ℝ) 1) tHat :=
        (hcomp.const_mul a₁).add_const b₁
      have hcongr := haff.congr hmHat (hmHat tHat htHat)
      have hrate :
          a₁ * (-(c₀ + c₁ * engineOutPower pEmax (τ (t₀ + (tf - t₀) * tHat))) * (tf - t₀)) =
            scaledMassRate (physK11 a₁ t₀ tf c₁ pEmax τMin τMax)
              (physK10 a₁ t₀ tf c₀ c₁ pEmax τMin) (τHat tHat) := by
        rw [hτ tHat htHat]
        simp only [engineOutPower_apply, scaledMassRate_apply, physK11_apply, physK10_apply]
        ring
      rwa [hrate] at hcongr
    · have hcomp := hq_deriv.comp tHat htime hmaps
      have haff :
          HasDerivWithinAt (fun u ↦ a₂ * q (t₀ + (tf - t₀) * u) + b₂)
            (a₂ * (-cruiseBatteryCurrent ηp ηm U pEmax v
                (steadyCruiseDrag ρ S cD0 K g v (m (t₀ + (tf - t₀) * tHat)))
                (τ (t₀ + (tf - t₀) * tHat)) * (tf - t₀)))
            (Set.Icc (0 : ℝ) 1) tHat :=
        (hcomp.const_mul a₂).add_const b₂
      have hcongr := haff.congr hqHat (hqHat tHat htHat)
      have hrate :
          a₂ * (-cruiseBatteryCurrent ηp ηm U pEmax v
              (steadyCruiseDrag ρ S cD0 K g v (m (t₀ + (tf - t₀) * tHat)))
              (τ (t₀ + (tf - t₀) * tHat)) * (tf - t₀)) =
            scaledChargeRate
              (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
              (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
              (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
              (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U)
              (mHat tHat) (τHat tHat) := by
        rw [hτ tHat htHat, hmHat tHat htHat]
        exact scaledChargeRate_phys_eq ha₁ hρ hS hv hηp hηm hU
      rwa [hrate] at hcongr
  · intro hscal t ht_mem
    have htHat_mem : (t - t₀) / (tf - t₀) ∈ Set.Icc (0 : ℝ) 1 := hmaps_inv ht_mem
    have htime := hasDerivWithinAt_inv_affine_time t₀ tf (Set.Icc t₀ tf) t
    have hcancel : ∀ u, t₀ + (tf - t₀) * ((u - t₀) / (tf - t₀)) = u := fun u ↦ by
      rw [mul_div_cancel₀ _ hdt, add_sub_cancel]
    have hm_eq : ∀ u ∈ Set.Icc t₀ tf, m u = (mHat ((u - t₀) / (tf - t₀)) - b₁) / a₁ := by
      intro u hu
      have h := hmHat _ (hmaps_inv hu)
      rw [hcancel u] at h
      field_simp [ha₁]
      linarith
    have hq_eq : ∀ u ∈ Set.Icc t₀ tf, q u = (qHat ((u - t₀) / (tf - t₀)) - b₂) / a₂ := by
      intro u hu
      have h := hqHat _ (hmaps_inv hu)
      rw [hcancel u] at h
      field_simp [ha₂]
      linarith
    have hτ_t : τ t = τMin + (τMax - τMin) * τHat ((t - t₀) / (tf - t₀)) := by
      have h := hτ _ htHat_mem
      rwa [hcancel t] at h
    rcases hscal _ htHat_mem with ⟨hmHat_deriv, hqHat_deriv⟩
    constructor
    · have hcomp := hmHat_deriv.comp t htime hmaps_inv
      have haff :
          HasDerivWithinAt (fun u ↦ (mHat ((u - t₀) / (tf - t₀)) - b₁) / a₁)
            ((scaledMassRate (physK11 a₁ t₀ tf c₁ pEmax τMin τMax)
                (physK10 a₁ t₀ tf c₀ c₁ pEmax τMin) (τHat ((t - t₀) / (tf - t₀))) *
              (1 / (tf - t₀))) / a₁)
            (Set.Icc t₀ tf) t :=
        (hcomp.sub_const b₁).div_const a₁
      have hcongr := haff.congr hm_eq (hm_eq t ht_mem)
      have hrate :
          (scaledMassRate (physK11 a₁ t₀ tf c₁ pEmax τMin τMax)
              (physK10 a₁ t₀ tf c₀ c₁ pEmax τMin) (τHat ((t - t₀) / (tf - t₀))) *
            (1 / (tf - t₀))) / a₁ =
            -(c₀ + c₁ * engineOutPower pEmax (τ t)) := by
        rw [hτ_t]
        simp only [scaledMassRate_apply, physK11_apply, physK10_apply, engineOutPower_apply]
        field_simp [hdt, ha₁]
        ring
      rwa [hrate] at hcongr
    · have hcomp := hqHat_deriv.comp t htime hmaps_inv
      have haff :
          HasDerivWithinAt (fun u ↦ (qHat ((u - t₀) / (tf - t₀)) - b₂) / a₂)
            ((scaledChargeRate
                (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
                (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
                (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
                (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U)
                (mHat ((t - t₀) / (tf - t₀))) (τHat ((t - t₀) / (tf - t₀))) *
              (1 / (tf - t₀))) / a₂)
            (Set.Icc t₀ tf) t :=
        (hcomp.sub_const b₂).div_const a₂
      have hcongr := haff.congr hq_eq (hq_eq t ht_mem)
      have hmHat_t : mHat ((t - t₀) / (tf - t₀)) = a₁ * m t + b₁ := by
        have h := hmHat _ htHat_mem
        rwa [hcancel t] at h
      have hrate :
          (scaledChargeRate
              (physK21 a₂ t₀ tf ηm U pEmax τMin τMax)
              (physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin)
              (physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U)
              (physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U)
              (mHat ((t - t₀) / (tf - t₀))) (τHat ((t - t₀) / (tf - t₀))) *
            (1 / (tf - t₀))) / a₂ =
            -cruiseBatteryCurrent ηp ηm U pEmax v
              (steadyCruiseDrag ρ S cD0 K g v (m t)) (τ t) := by
        rw [hmHat_t, hτ_t]
        rw [← scaledChargeRate_phys_eq ha₁ hρ hS hv hηp hηm hU]
        field_simp [ha₂, hdt]
      rwa [hrate] at hcongr

/-- Exact closed form of the boundary-arc quadratic discriminant `4 * k₃₂ * k₃₀ - k₃₁ ^ 2` for
the physically induced scaled coefficients; it is independent of the affine scaling constants
`a₁, b₁, a₂, b₂`, the throttle bounds `τMin, τMax`, engine peak power `pEmax`, motor efficiency
`ηm`, and battery voltage `U`. -/
theorem phys_boundary_discriminant_eq
    {t₀ tf a₁ b₁ a₂ ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax : ℝ}
    (ht : t₀ ≠ tf) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hρ : ρ ≠ 0) (hS : S ≠ 0) (hv : v ≠ 0)
    (hηp : ηp ≠ 0) (hηm : ηm ≠ 0) (hU : U ≠ 0) (hpE : pEmax ≠ 0) (hτ : τMin ≠ τMax) :
    let k₁₁ := physK11 a₁ t₀ tf c₁ pEmax τMin τMax
    let k₁₀ := physK10 a₁ t₀ tf c₀ c₁ pEmax τMin
    let k₂₁ := physK21 a₂ t₀ tf ηm U pEmax τMin τMax
    let k₂₀ := physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin
    let k₂₂ := physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U
    let k₂₃ := physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U
    let k₃₀ := k₁₁ * k₂₀ / k₂₁ - k₁₀
    let k₃₁ := k₁₁ * k₂₃ / k₂₁
    let k₃₂ := k₁₁ * k₂₂ / k₂₁
    4 * k₃₂ * k₃₀ - k₃₁ ^ 2 =
      8 * c₁ * (tf - t₀) ^ 2 * K * g ^ 2 / (ηp * ρ * S * v) *
        (c₀ + c₁ * ρ * S * cD0 * v ^ 3 / (2 * ηp)) := by
  have hdt : tf - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  have hdτ : τMax - τMin ≠ 0 := sub_ne_zero.mpr hτ.symm
  dsimp only
  simp only [physK11_apply, physK10_apply, physK21_apply, physK20_apply, physK22_apply,
    physK23_apply]
  field_simp [hdt, hdτ, ha₁, ha₂, hρ, hS, hv, hηp, hηm, hU, hpE]
  ring

/-- Universal nondegeneracy and strict discriminant positivity of the physically induced scaled
power-allocation coefficients: for any physically positive cruise parameters and any invertible
affine state scaling (`a₁ ≠ 0`, `a₂ ≠ 0`), we have `k₁₁ ≠ 0`, `k₂₁ ≠ 0`, `k₂₂ ≠ 0`, `k₃₂ ≠ 0`,
and `0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2`. -/
theorem phys_scaled_coeffs_nondegenerate_and_discriminant_pos
    {t₀ tf a₁ b₁ a₂ ρ S cD0 K g v ηp ηm U pEmax c₀ c₁ τMin τMax : ℝ}
    (hρ : 0 < ρ) (hS : 0 < S) (hcD0 : 0 ≤ cD0) (hK : 0 < K) (hg : 0 < g) (hv : 0 < v)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hU : 0 < U) (hpE : 0 < pEmax)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hτ : τMin < τMax) (ht : t₀ < tf)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    let k₁₁ := physK11 a₁ t₀ tf c₁ pEmax τMin τMax
    let k₁₀ := physK10 a₁ t₀ tf c₀ c₁ pEmax τMin
    let k₂₁ := physK21 a₂ t₀ tf ηm U pEmax τMin τMax
    let k₂₀ := physK20 a₁ b₁ a₂ t₀ tf ρ S cD0 K g v ηp ηm U pEmax τMin
    let k₂₂ := physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U
    let k₂₃ := physK23 a₁ b₁ a₂ t₀ tf ρ S K g v ηp ηm U
    let k₃₀ := k₁₁ * k₂₀ / k₂₁ - k₁₀
    let k₃₁ := k₁₁ * k₂₃ / k₂₁
    let k₃₂ := k₁₁ * k₂₂ / k₂₁
    k₁₁ ≠ 0 ∧ k₂₁ ≠ 0 ∧ k₂₂ ≠ 0 ∧ k₃₂ ≠ 0 ∧ 0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 := by
  have hdt : 0 < tf - t₀ := sub_pos.mpr ht
  have hdτ : 0 < τMax - τMin := sub_pos.mpr hτ
  have hk₁₁ : physK11 a₁ t₀ tf c₁ pEmax τMin τMax ≠ 0 := by
    simp only [physK11_apply]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₁) hdt.ne') hc₁.ne') hpE.ne')
      hdτ.ne'
  have hk₂₁ : physK21 a₂ t₀ tf ηm U pEmax τMin τMax ≠ 0 := by
    simp only [physK21_apply]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₂ hdt.ne') hpE.ne') hdτ.ne')
      (mul_ne_zero hηm.ne' hU.ne')
  have hk₂₂ : physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U ≠ 0 := by
    simp only [physK22_apply]
    refine div_ne_zero (neg_ne_zero.mpr ?_) ?_
    · exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha₂) hdt.ne') hK.ne')
        (pow_ne_zero 2 hg.ne')
    · exact mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hηp.ne' hηm.ne') hU.ne') hρ.ne')
            hS.ne')
          hv.ne')
        (pow_ne_zero 2 ha₁)
  have hk₃₂ :
      physK11 a₁ t₀ tf c₁ pEmax τMin τMax * physK22 a₁ a₂ t₀ tf ρ S K g v ηp ηm U /
        physK21 a₂ t₀ tf ηm U pEmax τMin τMax ≠ 0 :=
    div_ne_zero (mul_ne_zero hk₁₁ hk₂₂) hk₂₁
  refine ⟨hk₁₁, hk₂₁, hk₂₂, hk₃₂, ?_⟩
  rw [phys_boundary_discriminant_eq (b₁ := b₁) (cD0 := cD0) (c₀ := c₀)
    ht.ne ha₁ ha₂ hρ.ne' hS.ne' hv.ne' hηp.ne' hηm.ne' hU.ne' hpE.ne' hτ.ne]
  positivity

/-- For positive mass scaling `a₁ > 0`, comparing negative terminal physical mass `-m` is
equivalent to comparing negative affinely scaled terminal mass `-(a₁ * m + b₁)`. -/
theorem neg_le_neg_iff_affine_scaled {a₁ b₁ m₁ m₂ : ℝ} (ha₁ : 0 < a₁) :
    -m₁ ≤ -m₂ ↔ -(a₁ * m₁ + b₁) ≤ -(a₁ * m₂ + b₁) := by
  constructor <;> intro h <;> nlinarith

end Dynamics

end Papers.arxiv_2208_08969

end
