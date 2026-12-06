module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Schönfeldt, Sunke Schlüters, and
   Keno Oltmanns, "MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems",
   arXiv:2211.14080v1, https://arxiv.org/abs/2211.14080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residential Energy Carriers and Dispatch Example (MTRESS 3.0)

Mathematical formalization of the energy-carrier definitions, reference-temperature thermal
accounting, anergy-source and heat-pump conversion constraints, electricity tariff cost, and
single-family home (`SFH`) dispatch optimization problem from Sections 2 and 4 of Patrik
Schönfeldt, Sunke Schlüters, and Keno Oltmanns,
*MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems* (`arXiv:2211.14080`).

## Main declarations

- **Heat carrier & thermal accounting**: `Papers.arxiv_2211_14080.HeatCarrier`,
  `Papers.arxiv_2211_14080.HeatCarrier.IsWellOrdered`,
  `Papers.arxiv_2211_14080.HeatCarrier.effectiveLevels`,
  `Papers.arxiv_2211_14080.HeatDemand`,
  `Papers.arxiv_2211_14080.HeatDemand.IsCompatibleWith`,
  `Papers.arxiv_2211_14080.HeatDemand.massFlowCp`,
  `Papers.arxiv_2211_14080.HeatDemand.supplyEnthalpy`,
  `Papers.arxiv_2211_14080.HeatDemand.returnEnthalpy`,
  `Papers.arxiv_2211_14080.sensibleEnthalpy`,
  `Papers.arxiv_2211_14080.sensibleEnthalpy_sub_return`,
  `Papers.arxiv_2211_14080.sensibleEnthalpy_eq_zero_of_eq_ref`.
- **Anergy sources & heat-pump conversion**: `Papers.arxiv_2211_14080.AnergySource`,
  `Papers.arxiv_2211_14080.AnergySource.IsExtractionFeasible`,
  `Papers.arxiv_2211_14080.HeatPumpConversion`,
  `Papers.arxiv_2211_14080.HeatPump`,
  `Papers.arxiv_2211_14080.HeatPump.IsWithinThermalLimit`,
  `Papers.arxiv_2211_14080.HeatPumpConversion.energy_balance`,
  `Papers.arxiv_2211_14080.HeatPumpConversion.anergy_nonneg`,
  `Papers.arxiv_2211_14080.HeatPumpConversion.pEl_eq_div`.
- **Electricity tariff & dispatch cost**: `Papers.arxiv_2211_14080.ElectricityTariff`,
  `Papers.arxiv_2211_14080.peakPower`, `Papers.arxiv_2211_14080.electricityCost`,
  `Papers.arxiv_2211_14080.electricityCost_monotone_pGrid`,
  `Papers.arxiv_2211_14080.electricityCost_eq_of_zero_demandRate`.
- **Single-family home (`SFH`) dispatch problem**:
  `Papers.arxiv_2211_14080.sfhDt`, `Papers.arxiv_2211_14080.sfhTariff`,
  `Papers.arxiv_2211_14080.sfhElecDemand`, `Papers.arxiv_2211_14080.sfhHeatCarrier`,
  `Papers.arxiv_2211_14080.sfhSpaceHeating`, `Papers.arxiv_2211_14080.sfhHotWater`,
  `Papers.arxiv_2211_14080.sfhAirSource`, `Papers.arxiv_2211_14080.sfhHeatPump`,
  `Papers.arxiv_2211_14080.sfhHeatCarrier_isWellOrdered`,
  `Papers.arxiv_2211_14080.sfhSpaceHeating_isCompatible`,
  `Papers.arxiv_2211_14080.sfhHotWater_isCompatible`,
  `Papers.arxiv_2211_14080.SFHSchedule`, `Papers.arxiv_2211_14080.IsSFHFeasible`,
  `Papers.arxiv_2211_14080.sfhMinElec`, `Papers.arxiv_2211_14080.sfhOptimalSchedule`,
  `Papers.arxiv_2211_14080.sfh_optimal_cost_exact`,
  `Papers.arxiv_2211_14080.sfh_nominal_cop_evaluation`,
  `Papers.arxiv_2211_14080.SFHCarrierSchedule`, `Papers.arxiv_2211_14080.IsSFHCarrierFeasible`,
  `Papers.arxiv_2211_14080.sfhCarrier_decoupled_embedding`,
  `Papers.arxiv_2211_14080.sfhCarrier_zero_reuse_le_cost`,
  `Papers.arxiv_2211_14080.sfhCarrier_optimal_cost_exact`,
  `Papers.arxiv_2211_14080.sfhCarrier_strictly_improves_decoupled_of_cop_lt`,
  `Papers.arxiv_2211_14080.sfhCarrier_nominal_cop_evaluation`,
  `Papers.arxiv_2211_14080.sfh_python_yaml_equivalent`.

## Source correspondence

Corresponds to `osmses_2022-mtress_3.tex`:

- Section 2 (Energy Carrier, lines 128–244):
  - Electricity carrier grid purchase & tariff structure (lines 138–145):
    `ElectricityTariff`, `peakPower`, `electricityCost`,
    `electricityCost_monotone_pGrid`, `electricityCost_eq_of_zero_demandRate`.
  - Heat carrier discrete temperature levels & reference-temperature enthalpy accounting
    (lines 146–161, 239–242): `HeatCarrier`, `HeatCarrier.IsWellOrdered`,
    `HeatCarrier.effectiveLevels`, `HeatDemand`, `HeatDemand.IsCompatibleWith`,
    `HeatDemand.massFlowCp`, `HeatDemand.supplyEnthalpy`, `HeatDemand.returnEnthalpy`,
    `sensibleEnthalpy`, `sensibleEnthalpy_sub_return`,
    `sensibleEnthalpy_eq_zero_of_eq_ref`.
  - Heat pumps & anergy sources with optional power and total-energy limits (lines 179–193):
    `AnergySource`, `AnergySource.IsExtractionFeasible`, `HeatPumpConversion`, `HeatPump`,
    `HeatPump.IsWithinThermalLimit`, `HeatPumpConversion.energy_balance`,
    `HeatPumpConversion.anergy_nonneg`, `HeatPumpConversion.pEl_eq_div`.
- Section 4 (`Example`, lines 434–642):
  - Concrete single-family home (`SFH`) model objects (lines 450–553): `sfhDt`, `sfhTariff`,
    `sfhElecDemand`, `sfhHeatCarrier`, `sfhSpaceHeating`, `sfhHotWater`, `sfhAirSource`,
    `sfhHeatPump`, `sfhHeatCarrier_isWellOrdered`, `sfhSpaceHeating_isCompatible`,
    `sfhHotWater_isCompatible`, `sfhHotWater_return_sensibleEnthalpy_zero`.
  - Decoupled-channel dispatch (`SFHSchedule`, `IsSFHFeasible`, `sfh_optimal_cost_exact`,
    `sfh_nominal_cop_evaluation`) and coupled discrete-level heat-carrier dispatch on
    `[10, 20, 30, 55]` °C with `20 °C` return-flow reuse (`SFHCarrierSchedule`,
    `IsSFHCarrierFeasible`, `sfhCarrier_decoupled_embedding`, `sfhCarrier_zero_reuse_le_cost`,
    `sfhCarrier_optimal_cost_exact`, `sfhCarrier_strictly_improves_decoupled_of_cop_lt`,
    `sfhCarrier_nominal_cop_evaluation`) calibrated at `cop_0_35 = 3.8` (lines 474–567).
  - Equivalence between Python API and YAML specifications (lines 450–553, 573–618):
    `sfhYamlDt`, `sfhYamlTariff`, `sfhYamlElecDemand`, `sfhYamlHeatCarrier`,
    `sfhYamlSpaceHeating`, `sfhYamlHotWater`, `sfhYamlAirSource`, `sfhYamlHeatPump`,
    `IsSFHYamlFeasible`, `IsSFHYamlCarrierFeasible`, `sfh_python_yaml_equivalent`.
-/

public section

namespace Papers.arxiv_2211_14080

/-! ### Heat carrier and reference-temperature thermal accounting -/

/-- A discrete-level thermal energy carrier with `K` ordered temperature levels
`tempLevels` and a baseline reference temperature `refTemp` (all in the same temperature
unit, e.g. `°C`). -/
@[ext] structure HeatCarrier (K : ℕ) where
  /-- Discrete temperature levels supported by the heat carrier. -/
  tempLevels : Fin K → ℝ
  /-- Baseline reference temperature for sensible enthalpy accounting. -/
  refTemp : ℝ

/-- Well-ordering condition for a heat carrier: the discrete temperature levels are strictly
increasing and lie at or above the reference temperature `refTemp`. -/
def HeatCarrier.IsWellOrdered {K : ℕ} (hc : HeatCarrier K) : Prop :=
  StrictMono hc.tempLevels ∧ ∀ k, hc.refTemp ≤ hc.tempLevels k

theorem HeatCarrier.isWellOrdered_def {K : ℕ} (hc : HeatCarrier K) :
    hc.IsWellOrdered ↔ StrictMono hc.tempLevels ∧ ∀ k, hc.refTemp ≤ hc.tempLevels k := by
  exact @Iff.rfl hc.IsWellOrdered

@[grind =] theorem HeatCarrier.isWellOrdered_iff {K : ℕ} {hc : HeatCarrier K} :
    hc.IsWellOrdered ↔ StrictMono hc.tempLevels ∧ ∀ k, hc.refTemp ≤ hc.tempLevels k :=
  Iff.rfl

/-- All temperatures available for heat-demand flow and return connections, consisting of
`refTemp` together with the explicit levels in `tempLevels`. -/
def HeatCarrier.effectiveLevels {K : ℕ} (hc : HeatCarrier K) : Set ℝ :=
  insert hc.refTemp (Set.range hc.tempLevels)

theorem HeatCarrier.effectiveLevels_def {K : ℕ} (hc : HeatCarrier K) :
    hc.effectiveLevels = insert hc.refTemp (Set.range hc.tempLevels) := by rfl

@[grind =] theorem HeatCarrier.mem_effectiveLevels_iff {K : ℕ} {hc : HeatCarrier K}
    {x : ℝ} : x ∈ hc.effectiveLevels ↔ x = hc.refTemp ∨ ∃ k, hc.tempLevels k = x := by
  simp [HeatCarrier.effectiveLevels]

/-- The reference temperature belongs to `effectiveLevels`. -/
theorem HeatCarrier.refTemp_mem_effectiveLevels {K : ℕ} (hc : HeatCarrier K) :
    hc.refTemp ∈ hc.effectiveLevels :=
  Set.mem_insert hc.refTemp _

/-- Every explicit discrete level belongs to `effectiveLevels`. -/
theorem HeatCarrier.tempLevel_mem_effectiveLevels {K : ℕ} (hc : HeatCarrier K) (k : Fin K) :
    hc.tempLevels k ∈ hc.effectiveLevels :=
  Set.mem_insert_of_mem hc.refTemp (Set.mem_range_self k)

/-- Every member of `effectiveLevels` of a well-ordered heat carrier is at least `refTemp`. -/
theorem HeatCarrier.IsWellOrdered.refTemp_le_of_mem_effectiveLevels {K : ℕ}
    {hc : HeatCarrier K} (h : hc.IsWellOrdered) {x : ℝ} (hx : x ∈ hc.effectiveLevels) :
    hc.refTemp ≤ x := by
  rcases HeatCarrier.mem_effectiveLevels_iff.mp hx with rfl | ⟨k, rfl⟩
  · exact le_rfl
  · exact h.2 k

/-- Unsorted temperature levels fail `HeatCarrier.IsWellOrdered`. -/
theorem not_isWellOrdered_unsorted :
    ¬ (⟨![30, 20], 10⟩ : HeatCarrier 2).IsWellOrdered := by
  intro h
  have hlt := h.1 (by decide : (0 : Fin 2) < 1)
  norm_num at hlt

/-- Temperature levels below `refTemp` fail `HeatCarrier.IsWellOrdered`. -/
theorem not_isWellOrdered_below_ref :
    ¬ (⟨![5, 20], 10⟩ : HeatCarrier 2).IsWellOrdered := by
  intro h
  have hle := h.2 0
  norm_num at hle

/-- A fixed-temperature heat demand over `T` discrete intervals with constant flow and return
temperatures and nonnegative thermal power series `power`. -/
@[ext] structure HeatDemand (T : ℕ) where
  /-- Supply flow temperature required by the demand. -/
  flowTemp : ℝ
  /-- Return temperature leaving the demand. -/
  returnTemp : ℝ
  /-- Thermal power demand time series across the `T` intervals. -/
  power : Fin T → ℝ

/-- Compatibility of a fixed-temperature heat demand with a heat carrier: the return
temperature is at least `refTemp` and strictly below `flowTemp`, both temperatures appear in
`effectiveLevels`, and demand powers are nonnegative. -/
def HeatDemand.IsCompatibleWith {T K : ℕ} (hd : HeatDemand T) (hc : HeatCarrier K) : Prop :=
  hc.refTemp ≤ hd.returnTemp ∧
    hd.returnTemp < hd.flowTemp ∧
    hd.flowTemp ∈ hc.effectiveLevels ∧
    hd.returnTemp ∈ hc.effectiveLevels ∧
    ∀ t, 0 ≤ hd.power t

theorem HeatDemand.isCompatibleWith_def {T K : ℕ} (hd : HeatDemand T) (hc : HeatCarrier K) :
    hd.IsCompatibleWith hc ↔
      hc.refTemp ≤ hd.returnTemp ∧
        hd.returnTemp < hd.flowTemp ∧
        hd.flowTemp ∈ hc.effectiveLevels ∧
        hd.returnTemp ∈ hc.effectiveLevels ∧
        ∀ t, 0 ≤ hd.power t := by
  exact @Iff.rfl (hd.IsCompatibleWith hc)

@[grind =] theorem HeatDemand.isCompatibleWith_iff {T K : ℕ} {hd : HeatDemand T}
    {hc : HeatCarrier K} :
    hd.IsCompatibleWith hc ↔
      hc.refTemp ≤ hd.returnTemp ∧
        hd.returnTemp < hd.flowTemp ∧
        hd.flowTemp ∈ hc.effectiveLevels ∧
        hd.returnTemp ∈ hc.effectiveLevels ∧
        ∀ t, 0 ≤ hd.power t := Iff.rfl

/-- For any compatible heat demand, the carrier reference temperature is strictly below the
supply flow temperature. -/
theorem HeatDemand.IsCompatibleWith.refTemp_lt_flowTemp {T K : ℕ} {hd : HeatDemand T}
    {hc : HeatCarrier K} (h : hd.IsCompatibleWith hc) : hc.refTemp < hd.flowTemp :=
  lt_of_le_of_lt h.1 h.2.1

/-- For any compatible heat demand, thermal power is nonnegative at every interval. -/
theorem HeatDemand.IsCompatibleWith.power_nonneg {T K : ℕ} {hd : HeatDemand T}
    {hc : HeatCarrier K} (h : hd.IsCompatibleWith hc) (t : Fin T) : 0 ≤ hd.power t :=
  h.2.2.2.2 t

/-- Sensible thermal power (enthalpy flow rate relative to `refTemp`) for heat-capacity flow
rate `massFlowCp` at temperature `temp`. -/
def sensibleEnthalpy (refTemp temp massFlowCp : ℝ) : ℝ :=
  massFlowCp * (temp - refTemp)

theorem sensibleEnthalpy_def (refTemp temp massFlowCp : ℝ) :
    sensibleEnthalpy refTemp temp massFlowCp = massFlowCp * (temp - refTemp) := by rfl

@[simp, grind =] theorem sensibleEnthalpy_self (refTemp m : ℝ) :
    sensibleEnthalpy refTemp refTemp m = 0 := by
  simp [sensibleEnthalpy]

/-- Net heat delivered between `flowTemp` and `returnTemp` is independent of `refTemp`. -/
theorem sensibleEnthalpy_sub_return (refTemp flowTemp returnTemp m : ℝ) :
    sensibleEnthalpy refTemp flowTemp m - sensibleEnthalpy refTemp returnTemp m =
      m * (flowTemp - returnTemp) := by
  simp only [sensibleEnthalpy]
  ring

/-- Setting `returnTemp = refTemp` yields zero sensible enthalpy on the return flow. -/
theorem sensibleEnthalpy_eq_zero_of_eq_ref {refTemp returnTemp m : ℝ}
    (h : returnTemp = refTemp) : sensibleEnthalpy refTemp returnTemp m = 0 := by
  subst h
  simp

/-- Sensible enthalpy is nonnegative whenever `refTemp ≤ temp` and `0 ≤ m`. -/
theorem sensibleEnthalpy_nonneg_of_le {refTemp temp m : ℝ} (ht : refTemp ≤ temp)
    (hm : 0 ≤ m) : 0 ≤ sensibleEnthalpy refTemp temp m :=
  mul_nonneg hm (sub_nonneg.mpr ht)

/-- Heat-capacity flow rate `m * c_p` of a fixed-temperature heat demand `hd` at interval `t`,
defined as `hd.power t / (hd.flowTemp - hd.returnTemp)` (meaningful when
`hd.returnTemp < hd.flowTemp`). -/
noncomputable def HeatDemand.massFlowCp {T : ℕ} (hd : HeatDemand T) (t : Fin T) : ℝ :=
  hd.power t / (hd.flowTemp - hd.returnTemp)

/-- Supply sensible enthalpy flow drawn from `hd.flowTemp` relative to `refTemp`. -/
noncomputable def HeatDemand.supplyEnthalpy {T : ℕ} (hd : HeatDemand T) (refTemp : ℝ)
    (t : Fin T) : ℝ :=
  sensibleEnthalpy refTemp hd.flowTemp (hd.massFlowCp t)

/-- Return sensible enthalpy flow returned to `hd.returnTemp` relative to `refTemp`. -/
noncomputable def HeatDemand.returnEnthalpy {T : ℕ} (hd : HeatDemand T) (refTemp : ℝ)
    (t : Fin T) : ℝ :=
  sensibleEnthalpy refTemp hd.returnTemp (hd.massFlowCp t)

/-- For any compatible heat demand, `massFlowCp t` is nonnegative. -/
theorem HeatDemand.IsCompatibleWith.massFlowCp_nonneg {T K : ℕ} {hd : HeatDemand T}
    {hc : HeatCarrier K} (h : hd.IsCompatibleWith hc) (t : Fin T) : 0 ≤ hd.massFlowCp t :=
  div_nonneg (h.power_nonneg t) (sub_pos.mpr h.2.1).le

/-- Whenever `hd.returnTemp < hd.flowTemp`, supply enthalpy minus return enthalpy equals the
delivered thermal power `hd.power t` independently of `refTemp`. -/
theorem HeatDemand.supplyEnthalpy_sub_returnEnthalpy {T : ℕ} (hd : HeatDemand T) (refTemp : ℝ)
    (t : Fin T) (hlt : hd.returnTemp < hd.flowTemp) :
    hd.supplyEnthalpy refTemp t - hd.returnEnthalpy refTemp t = hd.power t := by
  simp only [HeatDemand.supplyEnthalpy, HeatDemand.returnEnthalpy, HeatDemand.massFlowCp]
  rw [sensibleEnthalpy_sub_return]
  have hne : hd.flowTemp - hd.returnTemp ≠ 0 := (sub_pos.mpr hlt).ne'
  field_simp [hne]

/-- Setting `refTemp = hd.returnTemp` makes the demand's return sensible enthalpy vanish. -/
theorem HeatDemand.returnEnthalpy_eq_zero_of_eq_ref {T : ℕ} (hd : HeatDemand T) (refTemp : ℝ)
    (t : Fin T) (h : hd.returnTemp = refTemp) :
    hd.returnEnthalpy refTemp t = 0 :=
  sensibleEnthalpy_eq_zero_of_eq_ref (m := hd.massFlowCp t) h

/-- For any compatible heat demand, return sensible enthalpy relative to `hc.refTemp` is
nonnegative. -/
theorem HeatDemand.IsCompatibleWith.returnEnthalpy_nonneg {T K : ℕ} {hd : HeatDemand T}
    {hc : HeatCarrier K} (h : hd.IsCompatibleWith hc) (t : Fin T) :
    0 ≤ hd.returnEnthalpy hc.refTemp t :=
  sensibleEnthalpy_nonneg_of_le h.1 (h.massFlowCp_nonneg t)

/-! ### Anergy sources and heat-pump conversion -/

/-- A heat-pump anergy source over `T` intervals, carrying a source temperature time series
`sourceTemp`, an optional per-step extraction power limit `powerLimit`, and an optional total
extracted energy limit `totalEnergyLimit`. -/
@[ext] structure AnergySource (T : ℕ) where
  /-- Source temperature time series (e.g. ambient air or ground temperature). -/
  sourceTemp : Fin T → ℝ
  /-- Optional upper bound on extracted thermal power at each interval. -/
  powerLimit : Fin T → Option ℝ
  /-- Optional upper bound on total extracted thermal energy across the horizon. -/
  totalEnergyLimit : Option ℝ

/-- Extraction feasibility for anergy flow `qAn` over interval durations `dt`: extraction is
nonnegative, respects every active per-step power limit, and respects any active total-energy
limit. -/
def AnergySource.IsExtractionFeasible {T : ℕ} (src : AnergySource T)
    (dt qAn : Fin T → ℝ) : Prop :=
  (∀ t, 0 ≤ qAn t) ∧
    (∀ t pMax, src.powerLimit t = some pMax → qAn t ≤ pMax) ∧
    (∀ eTot, src.totalEnergyLimit = some eTot → ∑ t : Fin T, dt t * qAn t ≤ eTot)

theorem AnergySource.isExtractionFeasible_def {T : ℕ} (src : AnergySource T)
    (dt qAn : Fin T → ℝ) :
    src.IsExtractionFeasible dt qAn ↔
      (∀ t, 0 ≤ qAn t) ∧
        (∀ t pMax, src.powerLimit t = some pMax → qAn t ≤ pMax) ∧
        (∀ eTot, src.totalEnergyLimit = some eTot → ∑ t : Fin T, dt t * qAn t ≤ eTot) := by
  exact @Iff.rfl (src.IsExtractionFeasible dt qAn)

@[grind =] theorem AnergySource.isExtractionFeasible_iff {T : ℕ}
    {src : AnergySource T} {dt qAn : Fin T → ℝ} :
    src.IsExtractionFeasible dt qAn ↔
      (∀ t, 0 ≤ qAn t) ∧
        (∀ t pMax, src.powerLimit t = some pMax → qAn t ≤ pMax) ∧
        (∀ eTot, src.totalEnergyLimit = some eTot → ∑ t : Fin T, dt t * qAn t ≤ eTot) :=
  Iff.rfl

/-- When both `powerLimit` and `totalEnergyLimit` are `none`, extraction feasibility reduces
to nonnegativity of `qAn`. -/
theorem AnergySource.isExtractionFeasible_of_none {T : ℕ} {src : AnergySource T}
    {dt qAn : Fin T → ℝ} (hp : ∀ t, src.powerLimit t = none)
    (he : src.totalEnergyLimit = none) :
    src.IsExtractionFeasible dt qAn ↔ ∀ t, 0 ≤ qAn t := by
  simp [AnergySource.isExtractionFeasible_iff, hp, he]

/-- Exceeding an active per-step power limit violates `IsExtractionFeasible`. -/
theorem AnergySource.not_isExtractionFeasible_of_powerLimit_lt {T : ℕ}
    {src : AnergySource T} {dt qAn : Fin T → ℝ} {t : Fin T} {pMax : ℝ}
    (hp : src.powerLimit t = some pMax) (hgt : pMax < qAn t) :
    ¬ src.IsExtractionFeasible dt qAn := by
  intro hfeas
  exact not_le_of_gt hgt (hfeas.2.1 t pMax hp)

/-- Exceeding an active total-energy limit violates `IsExtractionFeasible`. -/
theorem AnergySource.not_isExtractionFeasible_of_totalEnergyLimit_lt {T : ℕ}
    {src : AnergySource T} {dt qAn : Fin T → ℝ} {eTot : ℝ}
    (he : src.totalEnergyLimit = some eTot) (hgt : eTot < ∑ t : Fin T, dt t * qAn t) :
    ¬ src.IsExtractionFeasible dt qAn := by
  intro hfeas
  exact not_le_of_gt hgt (hfeas.2.2 eTot he)

/-- Linearized heat-pump conversion relation at coefficient of performance `cop`: nonnegative
electrical input `pEl`, thermal output `qHeat = cop * pEl`, and anergy uptake
`qAn = (cop - 1) * pEl`. -/
def HeatPumpConversion (pEl qHeat qAn cop : ℝ) : Prop :=
  0 ≤ pEl ∧ qHeat = cop * pEl ∧ qAn = (cop - 1) * pEl

theorem heatPumpConversion_def (pEl qHeat qAn cop : ℝ) :
    HeatPumpConversion pEl qHeat qAn cop ↔
      0 ≤ pEl ∧ qHeat = cop * pEl ∧ qAn = (cop - 1) * pEl := Iff.rfl

@[grind =] theorem heatPumpConversion_iff {pEl qHeat qAn cop : ℝ} :
    HeatPumpConversion pEl qHeat qAn cop ↔
      0 ≤ pEl ∧ qHeat = cop * pEl ∧ qAn = (cop - 1) * pEl := Iff.rfl

/-- First-law energy balance of a heat pump: thermal output equals electrical input plus
extracted anergy. -/
theorem HeatPumpConversion.energy_balance {pEl qHeat qAn cop : ℝ}
    (h : HeatPumpConversion pEl qHeat qAn cop) : qHeat = pEl + qAn := by
  rcases h with ⟨_, rfl, rfl⟩
  ring

/-- Whenever `1 ≤ cop`, extracted anergy is nonnegative. -/
theorem HeatPumpConversion.anergy_nonneg {pEl qHeat qAn cop : ℝ}
    (h : HeatPumpConversion pEl qHeat qAn cop) (hcop : 1 ≤ cop) : 0 ≤ qAn := by
  rcases h with ⟨hp, _, rfl⟩
  exact mul_nonneg (sub_nonneg.mpr hcop) hp

/-- For positive `cop`, electrical input equals thermal output divided by `cop`. -/
theorem HeatPumpConversion.pEl_eq_div {pEl qHeat qAn cop : ℝ}
    (h : HeatPumpConversion pEl qHeat qAn cop) (hcop : 0 < cop) : pEl = qHeat / cop := by
  rcases h with ⟨_, rfl, _⟩
  field_simp [hcop.ne']

/-- Lower bound on electrical input needed to satisfy a required thermal output `qReq` at
positive `cop`. -/
theorem HeatPumpConversion.div_le_pEl {pEl qHeat qAn qReq cop : ℝ}
    (h : HeatPumpConversion pEl qHeat qAn cop) (hcop : 0 < cop) (hq : qReq ≤ qHeat) :
    qReq / cop ≤ pEl := by
  rw [h.pEl_eq_div hcop]
  exact div_le_div_of_nonneg_right hq hcop.le

/-- Constructing a feasible heat-pump conversion triple for a nonnegative thermal load
`qHeat` at positive `cop`. -/
theorem heatPumpConversion_div {qHeat cop : ℝ} (hq : 0 ≤ qHeat) (hcop : 0 < cop) :
    HeatPumpConversion (qHeat / cop) qHeat ((cop - 1) * (qHeat / cop)) cop := by
  refine ⟨div_nonneg hq hcop.le, ?_, rfl⟩
  field_simp [hcop.ne']

/-- Heat-pump component specification with an optional thermal output power limit
`thermalPowerLimit` and nominal rating-point parameter `nominalCop` (COP at `0 °C` source and
`35 °C` sink temperatures). -/
@[ext] structure HeatPump where
  /-- Optional upper bound on total thermal output power of the heat pump. -/
  thermalPowerLimit : Option ℝ
  /-- Nominal coefficient of performance at the `0 °C` / `35 °C` rating point. -/
  nominalCop : ℝ

/-- Upper-limit check for total heat-pump thermal output power `qTotal`. -/
def HeatPump.IsWithinThermalLimit (hp : HeatPump) (qTotal : ℝ) : Prop :=
  ∀ qMax, hp.thermalPowerLimit = some qMax → qTotal ≤ qMax

theorem HeatPump.isWithinThermalLimit_def (hp : HeatPump) (qTotal : ℝ) :
    hp.IsWithinThermalLimit qTotal ↔ ∀ qMax, hp.thermalPowerLimit = some qMax → qTotal ≤ qMax := by
  exact @Iff.rfl (hp.IsWithinThermalLimit qTotal)

/-- When `hp.thermalPowerLimit = none`, every total thermal output satisfies
`IsWithinThermalLimit`. -/
theorem HeatPump.isWithinThermalLimit_of_none {hp : HeatPump}
    (h : hp.thermalPowerLimit = none) (qTotal : ℝ) : hp.IsWithinThermalLimit qTotal := by
  intro qMax hq
  rw [h] at hq
  cases hq

/-! ### Electricity carrier tariff and dispatch cost -/

/-- Two-part electricity grid tariff consisting of a volumetric energy price `workingPrice`
and a peak-demand charge `demandRate`. -/
@[ext] structure ElectricityTariff where
  /-- Price per unit of imported electrical energy (e.g. `ct/kWh`). -/
  workingPrice : ℝ
  /-- Charge per unit of peak imported electrical power (e.g. `ct/kW`). -/
  demandRate : ℝ

/-- Peak grid import power over a nonempty finite horizon `Fin T`, defined via `Finset.sup'`
on `Finset.univ`. -/
def peakPower {T : ℕ} [NeZero T] (pGrid : Fin T → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty pGrid

theorem peakPower_def {T : ℕ} [NeZero T] (pGrid : Fin T → ℝ) :
    peakPower pGrid = Finset.univ.sup' Finset.univ_nonempty pGrid := by rfl

/-- Every interval's grid power is bounded above by `peakPower`. -/
theorem le_peakPower {T : ℕ} [NeZero T] (pGrid : Fin T → ℝ) (t : Fin T) :
    pGrid t ≤ peakPower pGrid :=
  Finset.le_sup' pGrid (Finset.mem_univ t)

/-- `peakPower pGrid ≤ c` holds iff `pGrid t ≤ c` for every interval `t`. -/
theorem peakPower_le_iff {T : ℕ} [NeZero T] {pGrid : Fin T → ℝ} {c : ℝ} :
    peakPower pGrid ≤ c ↔ ∀ t, pGrid t ≤ c := by
  rw [peakPower_def, Finset.sup'_le_iff]
  simp

/-- `peakPower` is monotone in pointwise grid import power. -/
theorem peakPower_mono {T : ℕ} [NeZero T] {p1 p2 : Fin T → ℝ}
    (h : ∀ t, p1 t ≤ p2 t) : peakPower p1 ≤ peakPower p2 :=
  peakPower_le_iff.mpr fun t ↦ le_trans (h t) (le_peakPower p2 t)

/-- Total grid electricity cost under tariff `tariff` and interval durations `dt`:
volumetric working-price charge plus peak-demand charge. -/
def electricityCost {T : ℕ} [NeZero T] (tariff : ElectricityTariff)
    (dt pGrid : Fin T → ℝ) : ℝ :=
  tariff.workingPrice * (∑ t : Fin T, dt t * pGrid t) +
    tariff.demandRate * peakPower pGrid

theorem electricityCost_def {T : ℕ} [NeZero T] (tariff : ElectricityTariff)
    (dt pGrid : Fin T → ℝ) :
    electricityCost tariff dt pGrid =
      tariff.workingPrice * (∑ t : Fin T, dt t * pGrid t) +
        tariff.demandRate * peakPower pGrid := by rfl

/-- Under nonnegative tariff rates and nonnegative interval durations `dt`, `electricityCost`
is monotone in the grid import time series `pGrid`. -/
theorem electricityCost_monotone_pGrid {T : ℕ} [NeZero T] {tariff : ElectricityTariff}
    {dt p1 p2 : Fin T → ℝ} (hwp : 0 ≤ tariff.workingPrice)
    (hdr : 0 ≤ tariff.demandRate) (hdt : ∀ t, 0 ≤ dt t) (hp : ∀ t, p1 t ≤ p2 t) :
    electricityCost tariff dt p1 ≤ electricityCost tariff dt p2 := by
  simp only [electricityCost]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hwp
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hp t) (hdt t)
  · exact mul_le_mul_of_nonneg_left (peakPower_mono hp) hdr

/-- When `demandRate = 0`, `electricityCost` reduces to the working-price energy term. -/
theorem electricityCost_eq_of_zero_demandRate {T : ℕ} [NeZero T]
    {tariff : ElectricityTariff} (hdr : tariff.demandRate = 0) (dt pGrid : Fin T → ℝ) :
    electricityCost tariff dt pGrid =
      tariff.workingPrice * (∑ t : Fin T, dt t * pGrid t) := by
  simp [electricityCost, hdr]

/-! ### Section 4 single-family home (`SFH`) dispatch example -/

/-- Time-step durations (in hours) for the two 60-minute intervals in `06:00`–`08:00`. -/
@[expose] def sfhDt : Fin 2 → ℝ := ![1, 1]

/-- Electricity tariff for location `SFH`: `working_price = 35` ct/kWh, `demand_rate = 0`. -/
@[expose] def sfhTariff : ElectricityTariff := ⟨35, 0⟩

/-- Electrical power demand (in kW) for location `SFH` over the two intervals. -/
@[expose] def sfhElecDemand : Fin 2 → ℝ := ![7, 8.4]

/-- Heat carrier for location `SFH`: discrete levels `[20, 30, 55]` °C and reference
temperature `10` °C. -/
@[expose] def sfhHeatCarrier : HeatCarrier 3 := ⟨![20, 30, 55], 10⟩

/-- Space-heating demand for location `SFH`: flow `30` °C, return `20` °C, power
`[13.37, 42]` kW. -/
@[expose] def sfhSpaceHeating : HeatDemand 2 := ⟨30, 20, ![13.37, 42]⟩

/-- Domestic hot-water demand for location `SFH`: flow `55` °C, return `10` °C, power
`[0, 12]` kW. -/
@[expose] def sfhHotWater : HeatDemand 2 := ⟨55, 10, ![0, 12]⟩

/-- Ambient-air anergy source for location `SFH`: air temperature `[3, 9]` °C with no
power or total-energy caps. -/
@[expose] def sfhAirSource : AnergySource 2 := ⟨![3, 9], fun _ ↦ none, none⟩

/-- Air-source heat pump for location `SFH`: no thermal power limit (`none`) and nominal
rating-point parameter `cop_0_35 = 3.8`. -/
@[expose] def sfhHeatPump : HeatPump := ⟨none, 3.8⟩

/-- The `SFH` heat carrier is well-ordered (`20 < 30 < 55` and `10 ≤ 20, 30, 55`). -/
theorem sfhHeatCarrier_isWellOrdered : sfhHeatCarrier.IsWellOrdered := by
  rw [HeatCarrier.isWellOrdered_iff]
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [sfhHeatCarrier]
  · intro k
    fin_cases k <;> norm_num [sfhHeatCarrier]

/-- The `SFH` space-heating demand (`30` °C / `20` °C) is compatible with
`sfhHeatCarrier`. -/
theorem sfhSpaceHeating_isCompatible : sfhSpaceHeating.IsCompatibleWith sfhHeatCarrier := by
  rw [HeatDemand.isCompatibleWith_iff]
  refine ⟨by norm_num [sfhHeatCarrier, sfhSpaceHeating],
    by norm_num [sfhSpaceHeating], ?_, ?_, ?_⟩
  · rw [HeatCarrier.mem_effectiveLevels_iff]
    right
    exact ⟨1, by norm_num [sfhHeatCarrier, sfhSpaceHeating]⟩
  · rw [HeatCarrier.mem_effectiveLevels_iff]
    right
    exact ⟨0, by norm_num [sfhHeatCarrier, sfhSpaceHeating]⟩
  · intro t
    fin_cases t <;> norm_num [sfhSpaceHeating]

/-- The `SFH` hot-water demand (`55` °C / `10` °C) is compatible with `sfhHeatCarrier`,
with return temperature matching `refTemp = 10` °C. -/
theorem sfhHotWater_isCompatible : sfhHotWater.IsCompatibleWith sfhHeatCarrier := by
  rw [HeatDemand.isCompatibleWith_iff]
  refine ⟨by norm_num [sfhHeatCarrier, sfhHotWater],
    by norm_num [sfhHotWater], ?_, ?_, ?_⟩
  · rw [HeatCarrier.mem_effectiveLevels_iff]
    right
    exact ⟨2, by norm_num [sfhHeatCarrier, sfhHotWater]⟩
  · rw [HeatCarrier.mem_effectiveLevels_iff]
    left
    norm_num [sfhHeatCarrier, sfhHotWater]
  · intro t
    fin_cases t <;> norm_num [sfhHotWater]

/-- Dispatch decision variables across the two intervals for the decoupled-channel `SFH`
heat-pump system (`qReuse = 0`): grid electrical import, heat-pump electrical inputs for
space heating (`SH`) and hot water (`HW`), thermal outputs, and anergy extractions. -/
@[ext] structure SFHSchedule where
  /-- Grid electrical import power across the two intervals (kW). -/
  pGrid : Fin 2 → ℝ
  /-- Heat-pump electrical input serving space heating (kW). -/
  pElSH : Fin 2 → ℝ
  /-- Heat-pump electrical input serving domestic hot water (kW). -/
  pElHW : Fin 2 → ℝ
  /-- Heat-pump thermal output serving space heating (kW). -/
  qSH : Fin 2 → ℝ
  /-- Heat-pump thermal output serving domestic hot water (kW). -/
  qHW : Fin 2 → ℝ
  /-- Anergy extracted for space heating (kW). -/
  qAnSH : Fin 2 → ℝ
  /-- Anergy extracted for domestic hot water (kW). -/
  qAnHW : Fin 2 → ℝ

/-- Decoupled-channel dispatch feasibility of an `SFHSchedule` (zero inter-level return-flow
enthalpy reuse, embedded into `IsSFHCarrierFeasible` via `sfhCarrier_decoupled_embedding`) for
arbitrary temperature-level COP time series `copSH` and `copHW`: nonnegative grid import,
electricity balance, thermal demand coverage, heat-pump conversion laws, and anergy-source
extraction feasibility. -/
def IsSFHFeasible (copSH copHW : Fin 2 → ℝ) (s : SFHSchedule) : Prop :=
  (∀ t, 0 ≤ s.pGrid t) ∧
    (∀ t, sfhElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
    (∀ t, sfhSpaceHeating.power t ≤ s.qSH t ∧ sfhHotWater.power t ≤ s.qHW t) ∧
    (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
      HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
    sfhAirSource.IsExtractionFeasible sfhDt (fun t ↦ s.qAnSH t + s.qAnHW t)

theorem isSFHFeasible_def (copSH copHW : Fin 2 → ℝ) (s : SFHSchedule) :
    IsSFHFeasible copSH copHW s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
        (∀ t, sfhSpaceHeating.power t ≤ s.qSH t ∧ sfhHotWater.power t ≤ s.qHW t) ∧
        (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
          HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
        sfhAirSource.IsExtractionFeasible sfhDt (fun t ↦ s.qAnSH t + s.qAnHW t) := by
  exact @Iff.rfl (IsSFHFeasible copSH copHW s)

@[grind =] theorem isSFHFeasible_iff {copSH copHW : Fin 2 → ℝ} {s : SFHSchedule} :
    IsSFHFeasible copSH copHW s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
        (∀ t, sfhSpaceHeating.power t ≤ s.qSH t ∧ sfhHotWater.power t ≤ s.qHW t) ∧
        (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
          HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
        sfhAirSource.IsExtractionFeasible sfhDt (fun t ↦ s.qAnSH t + s.qAnHW t) :=
  Iff.rfl

/-- Minimum required grid import power (in kW) at each interval of `SFH` as a function of
the positive COP time series `copSH` and `copHW`. -/
noncomputable def sfhMinElec (copSH copHW : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![7 + 13.37 / copSH 0, 8.4 + 42 / copSH 1 + 12 / copHW 1]

/-- Canonical minimum-cost dispatch schedule for `SFH` parameterized by `copSH` and
`copHW`. -/
noncomputable def sfhOptimalSchedule (copSH copHW : Fin 2 → ℝ) : SFHSchedule where
  pGrid := sfhMinElec copSH copHW
  pElSH := fun t ↦ sfhSpaceHeating.power t / copSH t
  pElHW := fun t ↦ sfhHotWater.power t / copHW t
  qSH := sfhSpaceHeating.power
  qHW := sfhHotWater.power
  qAnSH := fun t ↦ (copSH t - 1) * (sfhSpaceHeating.power t / copSH t)
  qAnHW := fun t ↦ (copHW t - 1) * (sfhHotWater.power t / copHW t)

@[simp, grind =] theorem sfhOptimalSchedule_pGrid (copSH copHW : Fin 2 → ℝ) :
    (sfhOptimalSchedule copSH copHW).pGrid = sfhMinElec copSH copHW := by rfl

/-- The all-zero schedule violates `IsSFHFeasible` regardless of COP values. -/
theorem not_isSFHFeasible_zero (copSH copHW : Fin 2 → ℝ) :
    ¬ IsSFHFeasible copSH copHW ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  intro h
  have h0 := h.2.1 0
  norm_num [sfhElecDemand] at h0

/-- For every feasible schedule with positive COPs, grid import at each interval is bounded
below by `sfhMinElec copSH copHW`. -/
theorem IsSFHFeasible.minElec_le_pGrid {copSH copHW : Fin 2 → ℝ} {s : SFHSchedule}
    (hs : IsSFHFeasible copSH copHW s) (hcop : ∀ t, 0 < copSH t ∧ 0 < copHW t) :
    ∀ t, sfhMinElec copSH copHW t ≤ s.pGrid t := by
  intro t
  fin_cases t
  · have hel := hs.2.1 0
    have hq := hs.2.2.1 0
    have hconv := hs.2.2.2.1 0
    have hsh : sfhSpaceHeating.power 0 / copSH 0 ≤ s.pElSH 0 :=
      hconv.1.div_le_pEl (hcop 0).1 hq.1
    have hhw0 : 0 ≤ s.pElHW 0 := hconv.2.1
    have h0 : sfhMinElec copSH copHW 0 =
        sfhElecDemand 0 + sfhSpaceHeating.power 0 / copSH 0 := by
      norm_num [sfhMinElec, sfhElecDemand, sfhSpaceHeating]
    dsimp only [Fin.zero_eta, Fin.isValue] at *
    linarith
  · have hel := hs.2.1 1
    have hq := hs.2.2.1 1
    have hconv := hs.2.2.2.1 1
    have hsh : sfhSpaceHeating.power 1 / copSH 1 ≤ s.pElSH 1 :=
      hconv.1.div_le_pEl (hcop 1).1 hq.1
    have hhw : sfhHotWater.power 1 / copHW 1 ≤ s.pElHW 1 :=
      hconv.2.div_le_pEl (hcop 1).2 hq.2
    have h1 : sfhMinElec copSH copHW 1 =
        sfhElecDemand 1 + sfhSpaceHeating.power 1 / copSH 1 +
          sfhHotWater.power 1 / copHW 1 := by
      norm_num [sfhMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater]
    dsimp only [Fin.mk_one, Fin.isValue] at *
    linarith

/-- Whenever `1 ≤ copSH t` and `1 ≤ copHW t` at every step, `sfhOptimalSchedule` is
feasible (`IsSFHFeasible`), establishing non-vacuity on the entire intended COP domain. -/
theorem sfhOptimalSchedule_isSFHFeasible {copSH copHW : Fin 2 → ℝ}
    (hcop : ∀ t, 1 ≤ copSH t ∧ 1 ≤ copHW t) :
    IsSFHFeasible copSH copHW (sfhOptimalSchedule copSH copHW) := by
  have hpos : ∀ t, 0 < copSH t ∧ 0 < copHW t :=
    fun t ↦ ⟨lt_of_lt_of_le zero_lt_one (hcop t).1, lt_of_lt_of_le zero_lt_one (hcop t).2⟩
  refine ⟨?_, ?_, fun _ ↦ ⟨le_rfl, le_rfl⟩, ?_, ?_⟩
  · intro t
    fin_cases t
    · simp only [sfhOptimalSchedule, sfhMinElec, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (hpos 0).1.le)
    · simp only [sfhOptimalSchedule, sfhMinElec, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      exact add_nonneg
        (add_nonneg (by norm_num) (div_nonneg (by norm_num) (hpos 1).1.le))
        (div_nonneg (by norm_num) (hpos 1).2.le)
  · intro t
    fin_cases t
    · simp [sfhOptimalSchedule, sfhMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater]
    · simp [sfhOptimalSchedule, sfhMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater]
  · intro t
    refine ⟨?_, ?_⟩
    · exact heatPumpConversion_div (sfhSpaceHeating_isCompatible.power_nonneg t) (hpos t).1
    · exact heatPumpConversion_div (sfhHotWater_isCompatible.power_nonneg t) (hpos t).2
  · rw [AnergySource.isExtractionFeasible_of_none (fun _ ↦ rfl) rfl]
    intro t
    have hsh := (heatPumpConversion_div (sfhSpaceHeating_isCompatible.power_nonneg t)
      (hpos t).1).anergy_nonneg (hcop t).1
    have hhw := (heatPumpConversion_div (sfhHotWater_isCompatible.power_nonneg t)
      (hpos t).2).anergy_nonneg (hcop t).2
    exact add_nonneg hsh hhw

/-- Pointwise electricity-cost optimality of `sfhOptimalSchedule` across all feasible
schedules whenever `1 ≤ copSH t` and `1 ≤ copHW t`. -/
theorem sfhOptimalSchedule_le_cost {copSH copHW : Fin 2 → ℝ}
    (hcop : ∀ t, 1 ≤ copSH t ∧ 1 ≤ copHW t) {s : SFHSchedule}
    (hs : IsSFHFeasible copSH copHW s) :
    electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid ≤
      electricityCost sfhTariff sfhDt s.pGrid := by
  have hpos : ∀ t, 0 < copSH t ∧ 0 < copHW t :=
    fun t ↦ ⟨lt_of_lt_of_le zero_lt_one (hcop t).1, lt_of_lt_of_le zero_lt_one (hcop t).2⟩
  refine electricityCost_monotone_pGrid (by norm_num [sfhTariff])
    (by norm_num [sfhTariff]) ?_ ?_
  · intro t
    fin_cases t <;> norm_num [sfhDt]
  · exact hs.minElec_le_pGrid hpos

/-- Closed-form electricity cost of `sfhOptimalSchedule` for arbitrary `copSH` and
`copHW`. -/
theorem sfhOptimalSchedule_cost_eq (copSH copHW : Fin 2 → ℝ) :
    electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid =
      35 * (7 + 13.37 / copSH 0 + (8.4 + 42 / copSH 1 + 12 / copHW 1)) := by
  rw [electricityCost_eq_of_zero_demandRate (by rfl : sfhTariff.demandRate = 0)]
  simp [sfhTariff, sfhDt, sfhOptimalSchedule, sfhMinElec, Fin.sum_univ_two]

/-- **Exact SFH dispatch optimality**: for every COP schedule with `1 ≤ copSH t` and
`1 ≤ copHW t`, `sfhOptimalSchedule copSH copHW` is feasible, achieves the global minimum
electricity cost among all feasible `SFHSchedule`s, and has exact cost
`35 * (7 + 13.37 / copSH 0 + (8.4 + 42 / copSH 1 + 12 / copHW 1))`. -/
theorem sfh_optimal_cost_exact {copSH copHW : Fin 2 → ℝ}
    (hcop : ∀ t, 1 ≤ copSH t ∧ 1 ≤ copHW t) :
    IsSFHFeasible copSH copHW (sfhOptimalSchedule copSH copHW) ∧
      (∀ s : SFHSchedule, IsSFHFeasible copSH copHW s →
        electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid ≤
          electricityCost sfhTariff sfhDt s.pGrid) ∧
      electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid =
        35 * (7 + 13.37 / copSH 0 + (8.4 + 42 / copSH 1 + 12 / copHW 1)) :=
  ⟨sfhOptimalSchedule_isSFHFeasible hcop,
    fun _ hs ↦ sfhOptimalSchedule_le_cost hcop hs,
    sfhOptimalSchedule_cost_eq copSH copHW⟩

/-- **Nominal-rating SFH evaluation (decoupled channels)**: for any temperature-dependent
heat-pump COP correlation `copOfTemp : ℝ → ℝ → ℝ` (mapping `(sourceTemp, flowTemp)` to COP)
calibrated to `sfhHeatPump.nominalCop` (`copOfTemp 0 35 = 3.8`) and valid (`1 ≤ copOfTemp`) at the
`SFH` operating pairs `(sfhAirSource.sourceTemp t, flowTemp)`, the induced channel COPs
`copSH t = copOfTemp (sfhAirSource.sourceTemp t) sfhSpaceHeating.flowTemp` and
`copHW t = copOfTemp (sfhAirSource.sourceTemp t) sfhHotWater.flowTemp` make
`sfhOptimalSchedule copSH copHW` feasible and cost-optimal among decoupled `SFHSchedule`s,
with exact electricity import
`15.4 + 13.37 / copOfTemp 3 30 + 42 / copOfTemp 9 30 + 12 / copOfTemp 9 55` kWh and exact
cost `35 * (15.4 + 13.37 / copOfTemp 3 30 + 42 / copOfTemp 9 30 + 12 / copOfTemp 9 55)` ct. -/
theorem sfh_nominal_cop_evaluation (copOfTemp : ℝ → ℝ → ℝ)
    (hcal : copOfTemp 0 35 = sfhHeatPump.nominalCop)
    (hcop : ∀ t : Fin 2,
      1 ≤ copOfTemp (sfhAirSource.sourceTemp t) sfhSpaceHeating.flowTemp ∧
      1 ≤ copOfTemp (sfhAirSource.sourceTemp t) sfhHotWater.flowTemp) :
    let copSH : Fin 2 → ℝ :=
      fun t ↦ copOfTemp (sfhAirSource.sourceTemp t) sfhSpaceHeating.flowTemp
    let copHW : Fin 2 → ℝ :=
      fun t ↦ copOfTemp (sfhAirSource.sourceTemp t) sfhHotWater.flowTemp
    copOfTemp 0 35 = 3.8 ∧
      IsSFHFeasible copSH copHW (sfhOptimalSchedule copSH copHW) ∧
      (∀ s : SFHSchedule, IsSFHFeasible copSH copHW s →
        electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid ≤
          electricityCost sfhTariff sfhDt s.pGrid) ∧
      ∑ t : Fin 2, sfhDt t * (sfhOptimalSchedule copSH copHW).pGrid t =
        15.4 + 13.37 / copOfTemp 3 30 + 42 / copOfTemp 9 30 + 12 / copOfTemp 9 55 ∧
      electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid =
        35 * (15.4 + 13.37 / copOfTemp 3 30 + 42 / copOfTemp 9 30 +
          12 / copOfTemp 9 55) := by
  intro copSH copHW
  have hcal' : copOfTemp 0 35 = 3.8 := by
    rw [hcal]
    norm_num [sfhHeatPump]
  obtain ⟨hfeas, hmin, hcost⟩ := sfh_optimal_cost_exact hcop
  have hsum : ∑ t : Fin 2, sfhDt t * (sfhOptimalSchedule copSH copHW).pGrid t =
      15.4 + 13.37 / copOfTemp 3 30 + 42 / copOfTemp 9 30 + 12 / copOfTemp 9 55 := by
    simp [sfhDt, sfhOptimalSchedule, sfhMinElec, Fin.sum_univ_two, copSH, copHW,
      sfhAirSource, sfhSpaceHeating, sfhHotWater]
    ring
  refine ⟨hcal', hfeas, hmin, hsum, ?_⟩
  rw [hcost]
  simp only [sfhAirSource, sfhSpaceHeating, sfhHotWater]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Coupled discrete-level heat-carrier dispatch (`[10, 20, 30, 55]` °C) -/

/-- Coupled discrete-level `SFH` dispatch schedule on `sfhHeatCarrier` (`[10, 20, 30, 55]` °C),
explicitly tracking heat-pump electrical inputs, thermal outputs, and anergy extraction across
all three positive carrier temperature levels (`20`, `30`, `55` °C), together with inter-level
`20 °C` space-heating return-flow enthalpy reuse `qReuse` for preheating hot water (`10 → 20` °C).
-/
@[ext] structure SFHCarrierSchedule where
  /-- Grid electrical import power across the two intervals (kW). -/
  pGrid : Fin 2 → ℝ
  /-- Heat-pump electrical input at level `20 °C` (kW). -/
  pEl20 : Fin 2 → ℝ
  /-- Heat-pump electrical input at level `30 °C` (kW). -/
  pEl30 : Fin 2 → ℝ
  /-- Heat-pump electrical input at level `55 °C` (kW). -/
  pEl55 : Fin 2 → ℝ
  /-- Heat-pump thermal output at level `20 °C` (kW). -/
  q20 : Fin 2 → ℝ
  /-- Heat-pump thermal output at level `30 °C` (kW). -/
  q30 : Fin 2 → ℝ
  /-- Heat-pump thermal output at level `55 °C` (kW). -/
  q55 : Fin 2 → ℝ
  /-- Anergy extracted at level `20 °C` (kW). -/
  qAn20 : Fin 2 → ℝ
  /-- Anergy extracted at level `30 °C` (kW). -/
  qAn30 : Fin 2 → ℝ
  /-- Anergy extracted at level `55 °C` (kW). -/
  qAn55 : Fin 2 → ℝ
  /-- Space-heating `20 °C` return-flow enthalpy reused to preheat hot water (`10 → 20` °C). -/
  qReuse : Fin 2 → ℝ

/-- Coupled discrete-level heat-carrier feasibility for `SFH` on `sfhHeatCarrier`
(`[10, 20, 30, 55]` °C) with COP time series `cop20`, `cop30`, `cop55`:
nonnegative grid import, electricity balance, return-flow reuse bounds at `20 °C`, cumulative
enthalpy coverage across `[55, 30, 20]` °C allowing downward cascades, per-level heat-pump
conversion and thermal-limit checks, and air-source extraction feasibility. -/
def IsSFHCarrierFeasible (cop20 cop30 cop55 : Fin 2 → ℝ) (s : SFHCarrierSchedule) : Prop :=
  (∀ t, 0 ≤ s.pGrid t) ∧
    (∀ t, sfhElecDemand t + s.pEl20 t + s.pEl30 t + s.pEl55 t ≤ s.pGrid t) ∧
    (∀ t, 0 ≤ s.qReuse t ∧
      s.qReuse t ≤ sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t ∧
      s.qReuse t ≤ sensibleEnthalpy sfhHeatCarrier.refTemp (sfhHeatCarrier.tempLevels 0)
        (sfhHotWater.massFlowCp t)) ∧
    (∀ t,
      sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t - s.qReuse t ≤ s.q55 t ∧
      (sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t - s.qReuse t) +
        (sfhSpaceHeating.supplyEnthalpy sfhHeatCarrier.refTemp t -
          sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t) ≤ s.q55 t + s.q30 t ∧
      sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t +
        (sfhSpaceHeating.supplyEnthalpy sfhHeatCarrier.refTemp t -
          sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t) ≤
          s.q55 t + s.q30 t + s.q20 t) ∧
    (∀ t,
      HeatPumpConversion (s.pEl20 t) (s.q20 t) (s.qAn20 t) (cop20 t) ∧
      HeatPumpConversion (s.pEl30 t) (s.q30 t) (s.qAn30 t) (cop30 t) ∧
      HeatPumpConversion (s.pEl55 t) (s.q55 t) (s.qAn55 t) (cop55 t) ∧
      sfhHeatPump.IsWithinThermalLimit (s.q20 t + s.q30 t + s.q55 t)) ∧
    sfhAirSource.IsExtractionFeasible sfhDt (fun t ↦ s.qAn20 t + s.qAn30 t + s.qAn55 t)

theorem isSFHCarrierFeasible_def (cop20 cop30 cop55 : Fin 2 → ℝ)
    (s : SFHCarrierSchedule) :
    IsSFHCarrierFeasible cop20 cop30 cop55 s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhElecDemand t + s.pEl20 t + s.pEl30 t + s.pEl55 t ≤ s.pGrid t) ∧
        (∀ t, 0 ≤ s.qReuse t ∧
          s.qReuse t ≤ sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t ∧
          s.qReuse t ≤ sensibleEnthalpy sfhHeatCarrier.refTemp (sfhHeatCarrier.tempLevels 0)
            (sfhHotWater.massFlowCp t)) ∧
        (∀ t,
          sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t - s.qReuse t ≤ s.q55 t ∧
          (sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t - s.qReuse t) +
            (sfhSpaceHeating.supplyEnthalpy sfhHeatCarrier.refTemp t -
              sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t) ≤ s.q55 t + s.q30 t ∧
          sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t +
            (sfhSpaceHeating.supplyEnthalpy sfhHeatCarrier.refTemp t -
              sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t) ≤
              s.q55 t + s.q30 t + s.q20 t) ∧
        (∀ t,
          HeatPumpConversion (s.pEl20 t) (s.q20 t) (s.qAn20 t) (cop20 t) ∧
          HeatPumpConversion (s.pEl30 t) (s.q30 t) (s.qAn30 t) (cop30 t) ∧
          HeatPumpConversion (s.pEl55 t) (s.q55 t) (s.qAn55 t) (cop55 t) ∧
          sfhHeatPump.IsWithinThermalLimit (s.q20 t + s.q30 t + s.q55 t)) ∧
        sfhAirSource.IsExtractionFeasible sfhDt (fun t ↦ s.qAn20 t + s.qAn30 t + s.qAn55 t) := by
  exact @Iff.rfl (IsSFHCarrierFeasible cop20 cop30 cop55 s)

private lemma sfhSpaceHeating_enthalpy_diff (t : Fin 2) :
    sfhSpaceHeating.supplyEnthalpy sfhHeatCarrier.refTemp t -
      sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t = sfhSpaceHeating.power t :=
  sfhSpaceHeating.supplyEnthalpy_sub_returnEnthalpy sfhHeatCarrier.refTemp t
    (by norm_num [sfhSpaceHeating])

private lemma sfhHotWater_supplyEnthalpy_eq (t : Fin 2) :
    sfhHotWater.supplyEnthalpy sfhHeatCarrier.refTemp t = sfhHotWater.power t := by
  have hret : sfhHotWater.returnEnthalpy sfhHeatCarrier.refTemp t = 0 :=
    sfhHotWater.returnEnthalpy_eq_zero_of_eq_ref sfhHeatCarrier.refTemp t
      (by norm_num [sfhHotWater, sfhHeatCarrier])
  have hsub := sfhHotWater.supplyEnthalpy_sub_returnEnthalpy sfhHeatCarrier.refTemp t
    (by norm_num [sfhHotWater])
  linarith

private lemma sfhHotWater_preheat_cap (t : Fin 2) :
    sensibleEnthalpy sfhHeatCarrier.refTemp (sfhHeatCarrier.tempLevels 0)
      (sfhHotWater.massFlowCp t) = (2 / 9 : ℝ) * sfhHotWater.power t := by
  simp only [sensibleEnthalpy, HeatDemand.massFlowCp, sfhHeatCarrier, sfhHotWater]
  norm_num [Matrix.cons_val_zero]
  ring

private lemma sfhSpaceHeating_returnEnthalpy_eq (t : Fin 2) :
    sfhSpaceHeating.returnEnthalpy sfhHeatCarrier.refTemp t = sfhSpaceHeating.power t := by
  simp only [HeatDemand.returnEnthalpy, sensibleEnthalpy, HeatDemand.massFlowCp,
    sfhSpaceHeating, sfhHeatCarrier]
  norm_num

/-- Any coupled heat-carrier schedule with zero return-flow reuse (`∀ t, s.qReuse t = 0`) under
`1 ≤ cop55 t ≤ cop30 t ≤ cop20 t` incurs electricity cost at least the decoupled optimum
`sfhOptimalSchedule cop30 cop55`. -/
theorem sfhCarrier_zero_reuse_le_cost {cop20 cop30 cop55 : Fin 2 → ℝ} {s : SFHCarrierSchedule}
    (hs : IsSFHCarrierFeasible cop20 cop30 cop55 s) (hzero : ∀ t, s.qReuse t = 0)
    (hcop : ∀ t, 1 ≤ cop55 t ∧ cop55 t ≤ cop30 t ∧ cop30 t ≤ cop20 t) :
    electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop30 cop55).pGrid ≤
      electricityCost sfhTariff sfhDt s.pGrid := by
  refine electricityCost_monotone_pGrid (by norm_num [sfhTariff])
    (by norm_num [sfhTariff]) ?_ ?_
  · intro t
    fin_cases t <;> norm_num [sfhDt]
  · intro t
    have h1 : 1 ≤ cop20 t ∧ 1 ≤ cop30 t ∧ 1 ≤ cop55 t :=
      ⟨le_trans (hcop t).1 (le_trans (hcop t).2.1 (hcop t).2.2),
        le_trans (hcop t).1 (hcop t).2.1, (hcop t).1⟩
    have hinv55 : 0 < cop55 t := lt_of_lt_of_le zero_lt_one h1.2.2
    have hinv30 : 0 < cop30 t := lt_of_lt_of_le zero_lt_one h1.2.1
    have hinv20 : 0 < cop20 t := lt_of_lt_of_le zero_lt_one h1.1
    have hd55_30 : 0 ≤ 1 / cop55 t - 1 / cop30 t :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hinv55 (hcop t).2.1)
    have hd30_20 : 0 ≤ 1 / cop30 t - 1 / cop20 t :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hinv30 (hcop t).2.2)
    have hel := hs.2.1 t
    have hbal := hs.2.2.2.1 t
    have hconv := hs.2.2.2.2.1 t
    rw [sfhHotWater_supplyEnthalpy_eq, sfhSpaceHeating_enthalpy_diff, hzero t, sub_zero] at hbal
    have hp20 : s.pEl20 t = s.q20 t / cop20 t := hconv.1.pEl_eq_div hinv20
    have hp30 : s.pEl30 t = s.q30 t / cop30 t := hconv.2.1.pEl_eq_div hinv30
    have hp55 : s.pEl55 t = s.q55 t / cop55 t := hconv.2.2.1.pEl_eq_div hinv55
    have hsum_abel : s.pEl20 t + s.pEl30 t + s.pEl55 t =
        s.q55 t * (1 / cop55 t - 1 / cop30 t) +
        (s.q55 t + s.q30 t) * (1 / cop30 t - 1 / cop20 t) +
        (s.q55 t + s.q30 t + s.q20 t) * (1 / cop20 t) := by
      rw [hp20, hp30, hp55]
      ring
    have hm1 := mul_le_mul_of_nonneg_right hbal.1 hd55_30
    have hm2 := mul_le_mul_of_nonneg_right hbal.2.1 hd30_20
    have hm3 := mul_le_mul_of_nonneg_right hbal.2.2 (div_nonneg zero_le_one hinv20.le)
    have habel_rhs :
        sfhHotWater.power t * (1 / cop55 t - 1 / cop30 t) +
          (sfhHotWater.power t + sfhSpaceHeating.power t) * (1 / cop30 t - 1 / cop20 t) +
          (sfhHotWater.power t + sfhSpaceHeating.power t) * (1 / cop20 t) =
        sfhSpaceHeating.power t / cop30 t + sfhHotWater.power t / cop55 t := by
      ring
    fin_cases t
    · have h0 : sfhMinElec cop30 cop55 0 =
          sfhElecDemand 0 + sfhSpaceHeating.power 0 / cop30 0 +
            sfhHotWater.power 0 / cop55 0 := by
        norm_num [sfhMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater]
      simp only [sfhOptimalSchedule_pGrid]
      dsimp only [Fin.zero_eta, Fin.isValue] at *
      linarith
    · have h1eq : sfhMinElec cop30 cop55 1 =
          sfhElecDemand 1 + sfhSpaceHeating.power 1 / cop30 1 +
            sfhHotWater.power 1 / cop55 1 := by
        norm_num [sfhMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater]
      simp only [sfhOptimalSchedule_pGrid]
      dsimp only [Fin.mk_one, Fin.isValue] at *
      linarith

/-- Maximum `20 °C` return-flow enthalpy reuse profile (`0` at `t = 0`, `8 / 3` kW at `t = 1`).
-/
noncomputable def sfhMaxReuse : Fin 2 → ℝ := ![0, 8 / 3]

/-- Minimum required grid import power (in kW) in the coupled `[10, 20, 30, 55]` °C
heat-carrier model when COP is nonincreasing in sink temperature (`cop55 ≤ cop30 ≤ cop20`). -/
noncomputable def sfhCarrierMinElec (cop20 cop30 cop55 : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![7 + 13.37 / cop30 0, 8.4 + (8 / 3) / cop20 1 + 42 / cop30 1 + (28 / 3) / cop55 1]

/-- Canonical minimum-cost dispatch schedule on `sfhHeatCarrier` (`[10, 20, 30, 55]` °C)
reusing `8 / 3` kW of `20 °C` space-heating return enthalpy at `t = 1` to preheat hot water
from `10 °C` to `20 °C`. -/
noncomputable def sfhCarrierOptimalSchedule (cop20 cop30 cop55 : Fin 2 → ℝ) :
    SFHCarrierSchedule where
  pGrid := sfhCarrierMinElec cop20 cop30 cop55
  pEl20 := fun t ↦ sfhMaxReuse t / cop20 t
  pEl30 := fun t ↦ sfhSpaceHeating.power t / cop30 t
  pEl55 := fun t ↦ (sfhHotWater.power t - sfhMaxReuse t) / cop55 t
  q20 := sfhMaxReuse
  q30 := sfhSpaceHeating.power
  q55 := fun t ↦ sfhHotWater.power t - sfhMaxReuse t
  qAn20 := fun t ↦ (cop20 t - 1) * (sfhMaxReuse t / cop20 t)
  qAn30 := fun t ↦ (cop30 t - 1) * (sfhSpaceHeating.power t / cop30 t)
  qAn55 := fun t ↦ (cop55 t - 1) * ((sfhHotWater.power t - sfhMaxReuse t) / cop55 t)
  qReuse := sfhMaxReuse

@[simp, grind =] theorem sfhCarrierOptimalSchedule_pGrid (cop20 cop30 cop55 : Fin 2 → ℝ) :
    (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid =
      sfhCarrierMinElec cop20 cop30 cop55 := by rfl

/-- Embedding of any decoupled `IsSFHFeasible` schedule into the coupled heat-carrier model
`IsSFHCarrierFeasible` with zero return-flow reuse (`qReuse = 0, q20 = 0`) and identical grid
import and electricity cost. -/
theorem sfhCarrier_decoupled_embedding {cop20 cop30 cop55 : Fin 2 → ℝ} {s : SFHSchedule}
    (hs : IsSFHFeasible cop30 cop55 s) :
    let sc : SFHCarrierSchedule :=
      { pGrid := s.pGrid
        pEl20 := 0
        pEl30 := s.pElSH
        pEl55 := s.pElHW
        q20 := 0
        q30 := s.qSH
        q55 := s.qHW
        qAn20 := 0
        qAn30 := s.qAnSH
        qAn55 := s.qAnHW
        qReuse := 0 }
    IsSFHCarrierFeasible cop20 cop30 cop55 sc ∧
      sc.pGrid = s.pGrid ∧
      electricityCost sfhTariff sfhDt sc.pGrid =
        electricityCost sfhTariff sfhDt s.pGrid := by
  intro sc
  refine ⟨⟨hs.1, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro t
    simpa [sc] using hs.2.1 t
  · intro t
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [sfhSpaceHeating_returnEnthalpy_eq]
      exact sfhSpaceHeating_isCompatible.power_nonneg t
    · rw [sfhHotWater_preheat_cap]
      exact mul_nonneg (by norm_num) (sfhHotWater_isCompatible.power_nonneg t)
  · intro t
    have hq := hs.2.2.1 t
    rw [sfhHotWater_supplyEnthalpy_eq, sfhSpaceHeating_enthalpy_diff]
    simp only [sc, Pi.zero_apply, sub_zero, add_zero]
    exact ⟨hq.2, add_le_add hq.2 hq.1, add_le_add hq.2 hq.1⟩
  · intro t
    have hc := hs.2.2.2.1 t
    refine ⟨?_, hc.1, hc.2, HeatPump.isWithinThermalLimit_of_none rfl _⟩
    simp [sc, HeatPumpConversion]
  · simpa [sc] using hs.2.2.2.2

/-- Whenever `1 ≤ cop55 t ≤ cop30 t ≤ cop20 t`, `sfhCarrierOptimalSchedule` is feasible in the
coupled heat-carrier model `IsSFHCarrierFeasible`. -/
theorem sfhCarrierOptimalSchedule_isFeasible {cop20 cop30 cop55 : Fin 2 → ℝ}
    (hcop : ∀ t, 1 ≤ cop55 t ∧ cop55 t ≤ cop30 t ∧ cop30 t ≤ cop20 t) :
    IsSFHCarrierFeasible cop20 cop30 cop55 (sfhCarrierOptimalSchedule cop20 cop30 cop55) := by
  have h1 : ∀ t, 1 ≤ cop20 t ∧ 1 ≤ cop30 t ∧ 1 ≤ cop55 t := fun t ↦
    ⟨le_trans (hcop t).1 (le_trans (hcop t).2.1 (hcop t).2.2),
      le_trans (hcop t).1 (hcop t).2.1, (hcop t).1⟩
  have hpos : ∀ t, 0 < cop20 t ∧ 0 < cop30 t ∧ 0 < cop55 t := fun t ↦
    ⟨lt_of_lt_of_le zero_lt_one (h1 t).1, lt_of_lt_of_le zero_lt_one (h1 t).2.1,
      lt_of_lt_of_le zero_lt_one (h1 t).2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    fin_cases t
    · simp only [sfhCarrierOptimalSchedule, sfhCarrierMinElec, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero]
      exact add_nonneg (by norm_num) (div_nonneg (by norm_num) (hpos 0).2.1.le)
    · simp only [sfhCarrierOptimalSchedule, sfhCarrierMinElec, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      exact add_nonneg
        (add_nonneg (add_nonneg (by norm_num) (div_nonneg (by norm_num) (hpos 1).1.le))
          (div_nonneg (by norm_num) (hpos 1).2.1.le))
        (div_nonneg (by norm_num) (hpos 1).2.2.le)
  · intro t
    fin_cases t
    · simp [sfhCarrierOptimalSchedule, sfhCarrierMinElec, sfhElecDemand, sfhSpaceHeating,
        sfhHotWater, sfhMaxReuse]
    · simp [sfhCarrierOptimalSchedule, sfhCarrierMinElec, sfhElecDemand, sfhSpaceHeating,
        sfhHotWater, sfhMaxReuse]
      ring_nf
      exact le_rfl
  · intro t
    fin_cases t
    · rw [sfhSpaceHeating_returnEnthalpy_eq, sfhHotWater_preheat_cap]
      norm_num [sfhCarrierOptimalSchedule, sfhMaxReuse, sfhSpaceHeating, sfhHotWater]
    · rw [sfhSpaceHeating_returnEnthalpy_eq, sfhHotWater_preheat_cap]
      norm_num [sfhCarrierOptimalSchedule, sfhMaxReuse, sfhSpaceHeating, sfhHotWater]
  · intro t
    rw [sfhHotWater_supplyEnthalpy_eq, sfhSpaceHeating_enthalpy_diff]
    fin_cases t
    · norm_num [sfhCarrierOptimalSchedule, sfhHotWater, sfhSpaceHeating, sfhMaxReuse]
    · norm_num [sfhCarrierOptimalSchedule, sfhHotWater, sfhSpaceHeating, sfhMaxReuse]
  · intro t
    have hreuse0 : 0 ≤ sfhMaxReuse t := by fin_cases t <;> norm_num [sfhMaxReuse]
    have hhwSub : 0 ≤ sfhHotWater.power t - sfhMaxReuse t := by
      fin_cases t <;> norm_num [sfhHotWater, sfhMaxReuse]
    exact ⟨heatPumpConversion_div hreuse0 (hpos t).1,
      heatPumpConversion_div (sfhSpaceHeating_isCompatible.power_nonneg t) (hpos t).2.1,
      heatPumpConversion_div hhwSub (hpos t).2.2,
      HeatPump.isWithinThermalLimit_of_none rfl _⟩
  · rw [AnergySource.isExtractionFeasible_of_none (fun _ ↦ rfl) rfl]
    intro t
    have hreuse0 : 0 ≤ sfhMaxReuse t := by fin_cases t <;> norm_num [sfhMaxReuse]
    have hhwSub : 0 ≤ sfhHotWater.power t - sfhMaxReuse t := by
      fin_cases t <;> norm_num [sfhHotWater, sfhMaxReuse]
    have h20 := (heatPumpConversion_div hreuse0 (hpos t).1).anergy_nonneg (h1 t).1
    have h30 := (heatPumpConversion_div (sfhSpaceHeating_isCompatible.power_nonneg t)
      (hpos t).2.1).anergy_nonneg (h1 t).2.1
    have h55 := (heatPumpConversion_div hhwSub (hpos t).2.2).anergy_nonneg (h1 t).2.2
    exact add_nonneg (add_nonneg h20 h30) h55

/-- Pointwise grid-import lower bound in the coupled discrete heat-carrier model under
`1 ≤ cop55 t ≤ cop30 t ≤ cop20 t`. -/
theorem IsSFHCarrierFeasible.minElec_le_pGrid {cop20 cop30 cop55 : Fin 2 → ℝ}
    {s : SFHCarrierSchedule} (hs : IsSFHCarrierFeasible cop20 cop30 cop55 s)
    (hcop : ∀ t, 1 ≤ cop55 t ∧ cop55 t ≤ cop30 t ∧ cop30 t ≤ cop20 t) :
    ∀ t, sfhCarrierMinElec cop20 cop30 cop55 t ≤ s.pGrid t := by
  intro t
  have h1 : ∀ k, 1 ≤ cop20 k ∧ 1 ≤ cop30 k ∧ 1 ≤ cop55 k := fun k ↦
    ⟨le_trans (hcop k).1 (le_trans (hcop k).2.1 (hcop k).2.2),
      le_trans (hcop k).1 (hcop k).2.1, (hcop k).1⟩
  have hpos : ∀ k, 0 < cop20 k ∧ 0 < cop30 k ∧ 0 < cop55 k := fun k ↦
    ⟨lt_of_lt_of_le zero_lt_one (h1 k).1, lt_of_lt_of_le zero_lt_one (h1 k).2.1,
      lt_of_lt_of_le zero_lt_one (h1 k).2.2⟩
  have hel := hs.2.1 t
  have hru := hs.2.2.1 t
  have hbal := hs.2.2.2.1 t
  have hconv := hs.2.2.2.2.1 t
  rw [sfhHotWater_supplyEnthalpy_eq, sfhSpaceHeating_enthalpy_diff] at hbal
  rw [sfhHotWater_preheat_cap] at hru
  have hinv55 : 0 < cop55 t := (hpos t).2.2
  have hinv30 : 0 < cop30 t := (hpos t).2.1
  have hinv20 : 0 < cop20 t := (hpos t).1
  have hd55_30 : 0 ≤ 1 / cop55 t - 1 / cop30 t := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hinv55 (hcop t).2.1
  have hd30_20 : 0 ≤ 1 / cop30 t - 1 / cop20 t := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hinv30 (hcop t).2.2
  have hd55_20 : 0 ≤ 1 / cop55 t - 1 / cop20 t := by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hinv55 (le_trans (hcop t).2.1 (hcop t).2.2)
  have hp20 : s.pEl20 t = s.q20 t / cop20 t := hconv.1.pEl_eq_div hinv20
  have hp30 : s.pEl30 t = s.q30 t / cop30 t := hconv.2.1.pEl_eq_div hinv30
  have hp55 : s.pEl55 t = s.q55 t / cop55 t := hconv.2.2.1.pEl_eq_div hinv55
  have hsum_abel : s.pEl20 t + s.pEl30 t + s.pEl55 t =
      s.q55 t * (1 / cop55 t - 1 / cop30 t) +
      (s.q55 t + s.q30 t) * (1 / cop30 t - 1 / cop20 t) +
      (s.q55 t + s.q30 t + s.q20 t) * (1 / cop20 t) := by
    rw [hp20, hp30, hp55]
    ring
  have hm1 : (sfhHotWater.power t - s.qReuse t) * (1 / cop55 t - 1 / cop30 t) ≤
      s.q55 t * (1 / cop55 t - 1 / cop30 t) :=
    mul_le_mul_of_nonneg_right hbal.1 hd55_30
  have hm2 : (sfhHotWater.power t - s.qReuse t + sfhSpaceHeating.power t) *
        (1 / cop30 t - 1 / cop20 t) ≤
      (s.q55 t + s.q30 t) * (1 / cop30 t - 1 / cop20 t) :=
    mul_le_mul_of_nonneg_right hbal.2.1 hd30_20
  have hm3 : (sfhHotWater.power t + sfhSpaceHeating.power t) * (1 / cop20 t) ≤
      (s.q55 t + s.q30 t + s.q20 t) * (1 / cop20 t) :=
    mul_le_mul_of_nonneg_right hbal.2.2 (div_nonneg zero_le_one hinv20.le)
  have habel_rhs :
      (sfhHotWater.power t - s.qReuse t) * (1 / cop55 t - 1 / cop30 t) +
        (sfhHotWater.power t - s.qReuse t + sfhSpaceHeating.power t) *
          (1 / cop30 t - 1 / cop20 t) +
        (sfhHotWater.power t + sfhSpaceHeating.power t) * (1 / cop20 t) =
      sfhSpaceHeating.power t / cop30 t + sfhHotWater.power t / cop55 t -
        s.qReuse t * (1 / cop55 t - 1 / cop20 t) := by
    ring
  have hreuse_cap : s.qReuse t ≤ sfhMaxReuse t := by
    fin_cases t
    · have := hru.2.2
      norm_num [sfhHotWater, sfhMaxReuse] at this ⊢
      exact this
    · have := hru.2.2
      norm_num [sfhHotWater, sfhMaxReuse] at this ⊢
      linarith
  have hm_reuse : s.qReuse t * (1 / cop55 t - 1 / cop20 t) ≤
      sfhMaxReuse t * (1 / cop55 t - 1 / cop20 t) :=
    mul_le_mul_of_nonneg_right hreuse_cap hd55_20
  have hpe : sfhSpaceHeating.power t / cop30 t + sfhHotWater.power t / cop55 t -
      sfhMaxReuse t * (1 / cop55 t - 1 / cop20 t) ≤ s.pEl20 t + s.pEl30 t + s.pEl55 t := by
    linarith
  fin_cases t
  · have h0 : sfhCarrierMinElec cop20 cop30 cop55 0 =
        sfhElecDemand 0 + sfhSpaceHeating.power 0 / cop30 0 +
          sfhHotWater.power 0 / cop55 0 - sfhMaxReuse 0 * (1 / cop55 0 - 1 / cop20 0) := by
      norm_num [sfhCarrierMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater, sfhMaxReuse]
    dsimp only [Fin.zero_eta, Fin.isValue] at *
    linarith
  · have h1eq : sfhCarrierMinElec cop20 cop30 cop55 1 =
        sfhElecDemand 1 + sfhSpaceHeating.power 1 / cop30 1 +
          sfhHotWater.power 1 / cop55 1 - sfhMaxReuse 1 * (1 / cop55 1 - 1 / cop20 1) := by
      norm_num [sfhCarrierMinElec, sfhElecDemand, sfhSpaceHeating, sfhHotWater, sfhMaxReuse]
      ring
    dsimp only [Fin.mk_one, Fin.isValue] at *
    linarith

/-- **Exact coupled heat-carrier dispatch optimality**: whenever `1 ≤ cop55 t ≤ cop30 t ≤ cop20 t`,
`sfhCarrierOptimalSchedule cop20 cop30 cop55` is feasible on the discrete `[10, 20, 30, 55]` °C
heat carrier, achieves the global minimum electricity cost among all `IsSFHCarrierFeasible`
schedules, and has exact cost
`35 * (7 + 13.37 / cop30 0 + (8.4 + (8 / 3) / cop20 1 + 42 / cop30 1 + (28 / 3) / cop55 1))`. -/
theorem sfhCarrier_optimal_cost_exact {cop20 cop30 cop55 : Fin 2 → ℝ}
    (hcop : ∀ t, 1 ≤ cop55 t ∧ cop55 t ≤ cop30 t ∧ cop30 t ≤ cop20 t) :
    IsSFHCarrierFeasible cop20 cop30 cop55 (sfhCarrierOptimalSchedule cop20 cop30 cop55) ∧
      (∀ s : SFHCarrierSchedule, IsSFHCarrierFeasible cop20 cop30 cop55 s →
        electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid ≤
          electricityCost sfhTariff sfhDt s.pGrid) ∧
      electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid =
        35 * (7 + 13.37 / cop30 0 +
          (8.4 + (8 / 3) / cop20 1 + 42 / cop30 1 + (28 / 3) / cop55 1)) := by
  refine ⟨sfhCarrierOptimalSchedule_isFeasible hcop, ?_, ?_⟩
  · intro s hs
    refine electricityCost_monotone_pGrid (by norm_num [sfhTariff])
      (by norm_num [sfhTariff]) ?_ (hs.minElec_le_pGrid hcop)
    intro t
    fin_cases t <;> norm_num [sfhDt]
  · rw [electricityCost_eq_of_zero_demandRate (by rfl : sfhTariff.demandRate = 0)]
    simp [sfhTariff, sfhDt, sfhCarrierOptimalSchedule, sfhCarrierMinElec, Fin.sum_univ_two]

/-- **Strict benefit of `20 °C` return-flow enthalpy reuse**: whenever
`1 ≤ cop55 t ≤ cop30 t ≤ cop20 t` and `cop55 1 < cop20 1`, the coupled heat-carrier optimum
strictly reduces total electricity cost relative to the decoupled optimum `sfhOptimalSchedule`,
saving `35 * (8 / 3) * (1 / cop55 1 - 1 / cop20 1)` ct. -/
theorem sfhCarrier_strictly_improves_decoupled_of_cop_lt {cop20 cop30 cop55 : Fin 2 → ℝ}
    (hcop : ∀ t, 1 ≤ cop55 t ∧ cop55 t ≤ cop30 t ∧ cop30 t ≤ cop20 t)
    (hlt : cop55 1 < cop20 1) :
    electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid =
      electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop30 cop55).pGrid -
        35 * (8 / 3) * (1 / cop55 1 - 1 / cop20 1) ∧
      electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid <
        electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop30 cop55).pGrid := by
  have h1 : ∀ t, 1 ≤ cop30 t ∧ 1 ≤ cop55 t := fun t ↦
    ⟨le_trans (hcop t).1 (hcop t).2.1, (hcop t).1⟩
  have hdec := (sfh_optimal_cost_exact h1).2.2
  have hcar := (sfhCarrier_optimal_cost_exact hcop).2.2
  have heq :
      electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid =
        electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop30 cop55).pGrid -
          35 * (8 / 3) * (1 / cop55 1 - 1 / cop20 1) := by
    rw [hcar, hdec]
    ring
  refine ⟨heq, ?_⟩
  have hpos55 : 0 < cop55 1 := lt_of_lt_of_le zero_lt_one (hcop 1).1
  have hdiff : 0 < 1 / cop55 1 - 1 / cop20 1 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hpos55 hlt)
  linarith

/-- **Nominal-rating coupled SFH evaluation**: for any COP correlation `copOfTemp : ℝ → ℝ → ℝ`
calibrated to `sfhHeatPump.nominalCop` (`= 3.8`) and valid & antitone in sink temperature
(`1 ≤ copOfTemp air 55 ≤ copOfTemp air 30 ≤ copOfTemp air 20` at `air ∈ {3, 9}` °C),
`sfhCarrierOptimalSchedule` achieves the exact coupled carrier minimum cost. -/
theorem sfhCarrier_nominal_cop_evaluation (copOfTemp : ℝ → ℝ → ℝ)
    (hcal : copOfTemp 0 35 = sfhHeatPump.nominalCop)
    (hcop : ∀ t : Fin 2,
      1 ≤ copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 2) ∧
      copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 2) ≤
        copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 1) ∧
      copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 1) ≤
        copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 0)) :
    let cop20 : Fin 2 → ℝ :=
      fun t ↦ copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 0)
    let cop30 : Fin 2 → ℝ :=
      fun t ↦ copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 1)
    let cop55 : Fin 2 → ℝ :=
      fun t ↦ copOfTemp (sfhAirSource.sourceTemp t) (sfhHeatCarrier.tempLevels 2)
    copOfTemp 0 35 = 3.8 ∧
      IsSFHCarrierFeasible cop20 cop30 cop55 (sfhCarrierOptimalSchedule cop20 cop30 cop55) ∧
      (∀ s : SFHCarrierSchedule, IsSFHCarrierFeasible cop20 cop30 cop55 s →
        electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid ≤
          electricityCost sfhTariff sfhDt s.pGrid) ∧
      electricityCost sfhTariff sfhDt (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid =
        35 * (15.4 + 13.37 / copOfTemp 3 30 +
          (8 / 3) / copOfTemp 9 20 + 42 / copOfTemp 9 30 + (28 / 3) / copOfTemp 9 55) := by
  intro cop20 cop30 cop55
  have hcal' : copOfTemp 0 35 = 3.8 := by
    rw [hcal]
    norm_num [sfhHeatPump]
  obtain ⟨hfeas, hmin, hcost⟩ := sfhCarrier_optimal_cost_exact hcop
  refine ⟨hcal', hfeas, hmin, ?_⟩
  rw [hcost]
  simp only [sfhAirSource, sfhHeatCarrier]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Equivalence of Section 4 Python and YAML specifications -/

/-- Time-step durations (in hours) parsed from the YAML `timeindex` configuration. -/
def sfhYamlDt : Fin 2 → ℝ := ![1, 1]

/-- Electricity tariff parsed from the YAML `carriers.Electricity` mapping
(`demand_rate: 0`, `working_price: 35`). -/
def sfhYamlTariff : ElectricityTariff := { demandRate := 0, workingPrice := 35 }

/-- Electrical demand time series parsed from the YAML `demands.Electricity` entry. -/
def sfhYamlElecDemand : Fin 2 → ℝ := ![7, 8.4]

/-- Heat carrier parsed from the YAML `carriers.Heat` entry (`[20., 30., 55.]`, ref `10`). -/
def sfhYamlHeatCarrier : HeatCarrier 3 :=
  { tempLevels := ![20.0, 30.0, 55.0], refTemp := 10 }

/-- Space-heating demand parsed from the YAML `demands.FixedTemperatureHeat` entry. -/
def sfhYamlSpaceHeating : HeatDemand 2 :=
  { flowTemp := 30, returnTemp := 20, power := ![13.37, 42] }

/-- Hot-water demand parsed from the YAML `demands.FixedTemperatureHeat` entry. -/
def sfhYamlHotWater : HeatDemand 2 :=
  { flowTemp := 55, returnTemp := 10, power := ![0, 12] }

/-- Ambient-air anergy source parsed from the YAML `components.AirHeatExchanger` entry with
default unconstrained power and total-energy limits (`none`). -/
def sfhYamlAirSource : AnergySource 2 := ⟨![3, 9], fun _ ↦ none, none⟩

/-- Heat pump parsed from the YAML `components.HeatPump` entry (`cop_0_35: 3.8`, unconstrained
`thermal_power_limit`). -/
def sfhYamlHeatPump : HeatPump := ⟨none, 3.8⟩

/-- Decoupled-channel dispatch feasibility defined directly from the YAML-parsed `SFH` problem
objects. -/
def IsSFHYamlFeasible (copSH copHW : Fin 2 → ℝ) (s : SFHSchedule) : Prop :=
  (∀ t, 0 ≤ s.pGrid t) ∧
    (∀ t, sfhYamlElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
    (∀ t, sfhYamlSpaceHeating.power t ≤ s.qSH t ∧ sfhYamlHotWater.power t ≤ s.qHW t) ∧
    (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
      HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
    sfhYamlAirSource.IsExtractionFeasible sfhYamlDt (fun t ↦ s.qAnSH t + s.qAnHW t)

theorem isSFHYamlFeasible_def (copSH copHW : Fin 2 → ℝ) (s : SFHSchedule) :
    IsSFHYamlFeasible copSH copHW s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhYamlElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
        (∀ t, sfhYamlSpaceHeating.power t ≤ s.qSH t ∧ sfhYamlHotWater.power t ≤ s.qHW t) ∧
        (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
          HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
        sfhYamlAirSource.IsExtractionFeasible sfhYamlDt (fun t ↦ s.qAnSH t + s.qAnHW t) := by
  exact @Iff.rfl (IsSFHYamlFeasible copSH copHW s)

@[grind =] theorem isSFHYamlFeasible_iff {copSH copHW : Fin 2 → ℝ}
    {s : SFHSchedule} :
    IsSFHYamlFeasible copSH copHW s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhYamlElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
        (∀ t, sfhYamlSpaceHeating.power t ≤ s.qSH t ∧ sfhYamlHotWater.power t ≤ s.qHW t) ∧
        (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
          HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
        sfhYamlAirSource.IsExtractionFeasible sfhYamlDt (fun t ↦ s.qAnSH t + s.qAnHW t) :=
  Iff.rfl

/-- Coupled discrete-level heat-carrier feasibility defined directly from the YAML-parsed `SFH`
problem objects. -/
def IsSFHYamlCarrierFeasible (cop20 cop30 cop55 : Fin 2 → ℝ) (s : SFHCarrierSchedule) : Prop :=
  (∀ t, 0 ≤ s.pGrid t) ∧
    (∀ t, sfhYamlElecDemand t + s.pEl20 t + s.pEl30 t + s.pEl55 t ≤ s.pGrid t) ∧
    (∀ t, 0 ≤ s.qReuse t ∧
      s.qReuse t ≤ sfhYamlSpaceHeating.returnEnthalpy sfhYamlHeatCarrier.refTemp t ∧
      s.qReuse t ≤ sensibleEnthalpy sfhYamlHeatCarrier.refTemp (sfhYamlHeatCarrier.tempLevels 0)
        (sfhYamlHotWater.massFlowCp t)) ∧
    (∀ t,
      sfhYamlHotWater.supplyEnthalpy sfhYamlHeatCarrier.refTemp t - s.qReuse t ≤ s.q55 t ∧
      (sfhYamlHotWater.supplyEnthalpy sfhYamlHeatCarrier.refTemp t - s.qReuse t) +
        (sfhYamlSpaceHeating.supplyEnthalpy sfhYamlHeatCarrier.refTemp t -
          sfhYamlSpaceHeating.returnEnthalpy sfhYamlHeatCarrier.refTemp t) ≤ s.q55 t + s.q30 t ∧
      sfhYamlHotWater.supplyEnthalpy sfhYamlHeatCarrier.refTemp t +
        (sfhYamlSpaceHeating.supplyEnthalpy sfhYamlHeatCarrier.refTemp t -
          sfhYamlSpaceHeating.returnEnthalpy sfhYamlHeatCarrier.refTemp t) ≤
          s.q55 t + s.q30 t + s.q20 t) ∧
    (∀ t,
      HeatPumpConversion (s.pEl20 t) (s.q20 t) (s.qAn20 t) (cop20 t) ∧
      HeatPumpConversion (s.pEl30 t) (s.q30 t) (s.qAn30 t) (cop30 t) ∧
      HeatPumpConversion (s.pEl55 t) (s.q55 t) (s.qAn55 t) (cop55 t) ∧
      sfhYamlHeatPump.IsWithinThermalLimit (s.q20 t + s.q30 t + s.q55 t)) ∧
    sfhYamlAirSource.IsExtractionFeasible sfhYamlDt (fun t ↦ s.qAn20 t + s.qAn30 t + s.qAn55 t)

theorem isSFHYamlCarrierFeasible_def (cop20 cop30 cop55 : Fin 2 → ℝ)
    (s : SFHCarrierSchedule) :
    IsSFHYamlCarrierFeasible cop20 cop30 cop55 s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhYamlElecDemand t + s.pEl20 t + s.pEl30 t + s.pEl55 t ≤ s.pGrid t) ∧
        (∀ t, 0 ≤ s.qReuse t ∧
          s.qReuse t ≤ sfhYamlSpaceHeating.returnEnthalpy sfhYamlHeatCarrier.refTemp t ∧
          s.qReuse t ≤ sensibleEnthalpy sfhYamlHeatCarrier.refTemp
            (sfhYamlHeatCarrier.tempLevels 0) (sfhYamlHotWater.massFlowCp t)) ∧
        (∀ t,
          sfhYamlHotWater.supplyEnthalpy sfhYamlHeatCarrier.refTemp t - s.qReuse t ≤ s.q55 t ∧
          (sfhYamlHotWater.supplyEnthalpy sfhYamlHeatCarrier.refTemp t - s.qReuse t) +
            (sfhYamlSpaceHeating.supplyEnthalpy sfhYamlHeatCarrier.refTemp t -
              sfhYamlSpaceHeating.returnEnthalpy sfhYamlHeatCarrier.refTemp t) ≤
              s.q55 t + s.q30 t ∧
          sfhYamlHotWater.supplyEnthalpy sfhYamlHeatCarrier.refTemp t +
            (sfhYamlSpaceHeating.supplyEnthalpy sfhYamlHeatCarrier.refTemp t -
              sfhYamlSpaceHeating.returnEnthalpy sfhYamlHeatCarrier.refTemp t) ≤
              s.q55 t + s.q30 t + s.q20 t) ∧
        (∀ t,
          HeatPumpConversion (s.pEl20 t) (s.q20 t) (s.qAn20 t) (cop20 t) ∧
          HeatPumpConversion (s.pEl30 t) (s.q30 t) (s.qAn30 t) (cop30 t) ∧
          HeatPumpConversion (s.pEl55 t) (s.q55 t) (s.qAn55 t) (cop55 t) ∧
          sfhYamlHeatPump.IsWithinThermalLimit (s.q20 t + s.q30 t + s.q55 t)) ∧
        sfhYamlAirSource.IsExtractionFeasible sfhYamlDt
          (fun t ↦ s.qAn20 t + s.qAn30 t + s.qAn55 t) := by
  exact @Iff.rfl (IsSFHYamlCarrierFeasible cop20 cop30 cop55 s)

/-- **Python–YAML equivalence**: the YAML configuration for the `SFH` example yields the exact
same time steps, tariff, electricity and heat demands, heat carrier levels, air source, heat
pump, feasibility predicates (both decoupled and coupled carrier), and optimal dispatch costs
as the Python API construction. -/
theorem sfh_python_yaml_equivalent :
    sfhYamlDt = sfhDt ∧
      sfhYamlTariff = sfhTariff ∧
      sfhYamlElecDemand = sfhElecDemand ∧
      sfhYamlHeatCarrier = sfhHeatCarrier ∧
      sfhYamlSpaceHeating = sfhSpaceHeating ∧
      sfhYamlHotWater = sfhHotWater ∧
      sfhYamlAirSource = sfhAirSource ∧
      sfhYamlHeatPump = sfhHeatPump ∧
      (∀ copSH copHW s, IsSFHYamlFeasible copSH copHW s ↔ IsSFHFeasible copSH copHW s) ∧
      (∀ cop20 cop30 cop55 s,
        IsSFHYamlCarrierFeasible cop20 cop30 cop55 s ↔
          IsSFHCarrierFeasible cop20 cop30 cop55 s) ∧
      (∀ copSH copHW : Fin 2 → ℝ,
        electricityCost sfhYamlTariff sfhYamlDt (sfhOptimalSchedule copSH copHW).pGrid =
          electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid) ∧
      (∀ copSH copHW : Fin 2 → ℝ, (∀ t, 1 ≤ copSH t ∧ 1 ≤ copHW t) →
        IsSFHYamlFeasible copSH copHW (sfhOptimalSchedule copSH copHW) ∧
          ∀ s : SFHSchedule, IsSFHYamlFeasible copSH copHW s →
            electricityCost sfhYamlTariff sfhYamlDt (sfhOptimalSchedule copSH copHW).pGrid ≤
              electricityCost sfhYamlTariff sfhYamlDt s.pGrid) ∧
      (∀ cop20 cop30 cop55 : Fin 2 → ℝ,
        (∀ t, 1 ≤ cop55 t ∧ cop55 t ≤ cop30 t ∧ cop30 t ≤ cop20 t) →
        IsSFHYamlCarrierFeasible cop20 cop30 cop55
          (sfhCarrierOptimalSchedule cop20 cop30 cop55) ∧
          ∀ s : SFHCarrierSchedule, IsSFHYamlCarrierFeasible cop20 cop30 cop55 s →
            electricityCost sfhYamlTariff sfhYamlDt
              (sfhCarrierOptimalSchedule cop20 cop30 cop55).pGrid ≤
              electricityCost sfhYamlTariff sfhYamlDt s.pGrid) := by
  have hdt : sfhYamlDt = sfhDt := by
    funext t
    fin_cases t <;> rfl
  have htar : sfhYamlTariff = sfhTariff := rfl
  have hel : sfhYamlElecDemand = sfhElecDemand := by
    funext t
    fin_cases t <;> rfl
  have hhc : sfhYamlHeatCarrier = sfhHeatCarrier := by
    ext k
    · fin_cases k <;> norm_num [sfhYamlHeatCarrier, sfhHeatCarrier]
    · rfl
  have hsh : sfhYamlSpaceHeating = sfhSpaceHeating := by
    ext t <;> rfl
  have hhw : sfhYamlHotWater = sfhHotWater := by
    ext t <;> rfl
  have has : sfhYamlAirSource = sfhAirSource := by
    ext t <;> rfl
  have hhp : sfhYamlHeatPump = sfhHeatPump := rfl
  have hequiv : ∀ copSH copHW s,
      IsSFHYamlFeasible copSH copHW s ↔ IsSFHFeasible copSH copHW s := by
    intro copSH copHW s
    rw [isSFHYamlFeasible_iff, isSFHFeasible_iff, hdt, hel, hsh, hhw, has]
  have hcequiv : ∀ cop20 cop30 cop55 s,
      IsSFHYamlCarrierFeasible cop20 cop30 cop55 s ↔
        IsSFHCarrierFeasible cop20 cop30 cop55 s := by
    intro cop20 cop30 cop55 s
    rw [isSFHYamlCarrierFeasible_def, isSFHCarrierFeasible_def,
      hdt, hel, hhc, hsh, hhw, has, hhp]
  refine ⟨hdt, htar, hel, hhc, hsh, hhw, has, hhp, hequiv, hcequiv, ?_, ?_, ?_⟩
  · intro copSH copHW
    rw [htar, hdt]
  · intro copSH copHW hcop
    refine ⟨(hequiv copSH copHW _).mpr (sfhOptimalSchedule_isSFHFeasible hcop), ?_⟩
    intro s hs
    rw [htar, hdt]
    exact sfhOptimalSchedule_le_cost hcop ((hequiv copSH copHW s).mp hs)
  · intro cop20 cop30 cop55 hcop
    refine ⟨(hcequiv cop20 cop30 cop55 _).mpr (sfhCarrierOptimalSchedule_isFeasible hcop), ?_⟩
    intro s hs
    rw [htar, hdt]
    exact (sfhCarrier_optimal_cost_exact hcop).2.1 s ((hcequiv cop20 cop30 cop55 s).mp hs)

/-- Because `sfhHotWater.returnTemp = 10` equals `sfhHeatCarrier.refTemp`, its return
flow carries zero sensible enthalpy relative to the carrier reference temperature. -/
theorem sfhHotWater_return_sensibleEnthalpy_zero (m : ℝ) :
    sensibleEnthalpy sfhHeatCarrier.refTemp sfhHotWater.returnTemp m = 0 :=
  sensibleEnthalpy_eq_zero_of_eq_ref (by norm_num [sfhHeatCarrier, sfhHotWater])

end Papers.arxiv_2211_14080
