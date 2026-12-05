module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Schönfeldt, Sunke Schlüters, and
   Keno Oltmanns, "MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems",
   arXiv:2211.14080, https://arxiv.org/abs/2211.14080. Original paper copyright (c) 2022 the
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
  `Papers.arxiv_2211_14080.sensibleEnthalpy`,
  `Papers.arxiv_2211_14080.sensibleEnthalpy_sub_return`,
  `Papers.arxiv_2211_14080.sensibleEnthalpy_eq_zero_of_eq_ref`.
- **Anergy sources & heat-pump conversion**: `Papers.arxiv_2211_14080.AnergySource`,
  `Papers.arxiv_2211_14080.AnergySource.IsExtractionFeasible`,
  `Papers.arxiv_2211_14080.HeatPumpConversion`,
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
  `Papers.arxiv_2211_14080.sfhAirSource`,
  `Papers.arxiv_2211_14080.sfhHeatCarrier_isWellOrdered`,
  `Papers.arxiv_2211_14080.sfhSpaceHeating_isCompatible`,
  `Papers.arxiv_2211_14080.sfhHotWater_isCompatible`,
  `Papers.arxiv_2211_14080.SFHSchedule`, `Papers.arxiv_2211_14080.IsSFHFeasible`,
  `Papers.arxiv_2211_14080.sfhMinElec`, `Papers.arxiv_2211_14080.sfhOptimalSchedule`,
  `Papers.arxiv_2211_14080.sfh_optimal_cost_exact`,
  `Papers.arxiv_2211_14080.sfh_nominal_cop_evaluation`,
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
    `sensibleEnthalpy`, `sensibleEnthalpy_sub_return`,
    `sensibleEnthalpy_eq_zero_of_eq_ref`.
  - Heat pumps & anergy sources with optional power and total-energy limits (lines 179–193):
    `AnergySource`, `AnergySource.IsExtractionFeasible`, `HeatPumpConversion`,
    `HeatPumpConversion.energy_balance`, `HeatPumpConversion.anergy_nonneg`,
    `HeatPumpConversion.pEl_eq_div`.
- Section 4 (`Example`, lines 434–642):
  - Concrete single-family home (`SFH`) model objects (lines 450–553): `sfhDt`, `sfhTariff`,
    `sfhElecDemand`, `sfhHeatCarrier`, `sfhSpaceHeating`, `sfhHotWater`, `sfhAirSource`,
    `sfhHeatCarrier_isWellOrdered`, `sfhSpaceHeating_isCompatible`,
    `sfhHotWater_isCompatible`, `sfhHotWater_return_sensibleEnthalpy_zero`.
  - Dispatch feasibility, optimal schedule, general positive-COP cost optimality, and
    evaluation at nominal `cop_0_35 = 3.8` (lines 474–567): `SFHSchedule`,
    `IsSFHFeasible`, `sfhMinElec`, `sfhOptimalSchedule`, `sfh_optimal_cost_exact`,
    `sfh_nominal_cop_evaluation`.
  - Equivalence between Python API and YAML specifications (lines 450–553, 573–618):
    `sfhYamlDt`, `sfhYamlTariff`, `sfhYamlElecDemand`, `sfhYamlHeatCarrier`,
    `sfhYamlSpaceHeating`, `sfhYamlHotWater`, `sfhYamlAirSource`, `IsSFHYamlFeasible`,
    `sfh_python_yaml_equivalent`.
-/

@[expose] public section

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
    hc.IsWellOrdered ↔ StrictMono hc.tempLevels ∧ ∀ k, hc.refTemp ≤ hc.tempLevels k :=
  Iff.rfl

@[simp, grind =] theorem HeatCarrier.isWellOrdered_iff {K : ℕ} {hc : HeatCarrier K} :
    hc.IsWellOrdered ↔ StrictMono hc.tempLevels ∧ ∀ k, hc.refTemp ≤ hc.tempLevels k :=
  Iff.rfl

/-- All temperatures available for heat-demand flow and return connections, consisting of
`refTemp` together with the explicit levels in `tempLevels`. -/
def HeatCarrier.effectiveLevels {K : ℕ} (hc : HeatCarrier K) : Set ℝ :=
  insert hc.refTemp (Set.range hc.tempLevels)

theorem HeatCarrier.effectiveLevels_def {K : ℕ} (hc : HeatCarrier K) :
    hc.effectiveLevels = insert hc.refTemp (Set.range hc.tempLevels) := rfl

@[simp, grind =] theorem HeatCarrier.mem_effectiveLevels_iff {K : ℕ} {hc : HeatCarrier K}
    {x : ℝ} : x ∈ hc.effectiveLevels ↔ x = hc.refTemp ∨ ∃ k, hc.tempLevels k = x := by
  simp [HeatCarrier.effectiveLevels]

/-- The reference temperature belongs to `effectiveLevels`. -/
theorem HeatCarrier.refTemp_mem_effectiveLevels {K : ℕ} (hc : HeatCarrier K) :
    hc.refTemp ∈ hc.effectiveLevels := by
  simp

/-- Every explicit discrete level belongs to `effectiveLevels`. -/
theorem HeatCarrier.tempLevel_mem_effectiveLevels {K : ℕ} (hc : HeatCarrier K) (k : Fin K) :
    hc.tempLevels k ∈ hc.effectiveLevels := by
  simp [HeatCarrier.mem_effectiveLevels_iff]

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
        ∀ t, 0 ≤ hd.power t := Iff.rfl

@[simp, grind =] theorem HeatDemand.isCompatibleWith_iff {T K : ℕ} {hd : HeatDemand T}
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
    sensibleEnthalpy refTemp temp massFlowCp = massFlowCp * (temp - refTemp) := rfl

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
        (∀ eTot, src.totalEnergyLimit = some eTot → ∑ t : Fin T, dt t * qAn t ≤ eTot) :=
  Iff.rfl

@[simp, grind =] theorem AnergySource.isExtractionFeasible_iff {T : ℕ}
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

@[simp, grind =] theorem heatPumpConversion_iff {pEl qHeat qAn cop : ℝ} :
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
    peakPower pGrid = Finset.univ.sup' Finset.univ_nonempty pGrid := rfl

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
        tariff.demandRate * peakPower pGrid := rfl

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
def sfhDt : Fin 2 → ℝ := ![1, 1]

/-- Electricity tariff for location `SFH`: `working_price = 35` ct/kWh, `demand_rate = 0`. -/
def sfhTariff : ElectricityTariff := ⟨35, 0⟩

/-- Electrical power demand (in kW) for location `SFH` over the two intervals. -/
def sfhElecDemand : Fin 2 → ℝ := ![7, 8.4]

/-- Heat carrier for location `SFH`: discrete levels `[20, 30, 55]` °C and reference
temperature `10` °C. -/
def sfhHeatCarrier : HeatCarrier 3 := ⟨![20, 30, 55], 10⟩

/-- Space-heating demand for location `SFH`: flow `30` °C, return `20` °C, power
`[13.37, 42]` kW. -/
def sfhSpaceHeating : HeatDemand 2 := ⟨30, 20, ![13.37, 42]⟩

/-- Domestic hot-water demand for location `SFH`: flow `55` °C, return `10` °C, power
`[0, 12]` kW. -/
def sfhHotWater : HeatDemand 2 := ⟨55, 10, ![0, 12]⟩

/-- Ambient-air anergy source for location `SFH`: air temperature `[3, 9]` °C with no
power or total-energy caps. -/
def sfhAirSource : AnergySource 2 := ⟨![3, 9], fun _ ↦ none, none⟩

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

/-- Dispatch decision variables across the two intervals for the `SFH` heat-pump system:
grid electrical import, heat-pump electrical inputs for space heating (`SH`) and hot water
(`HW`), thermal outputs, and anergy extractions. -/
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

/-- Dispatch feasibility of an `SFHSchedule` for arbitrary temperature-level COP time series
`copSH` and `copHW`: nonnegative grid import, electricity balance, thermal demand coverage,
heat-pump conversion laws, and anergy-source extraction feasibility. -/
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
        sfhAirSource.IsExtractionFeasible sfhDt (fun t ↦ s.qAnSH t + s.qAnHW t) :=
  Iff.rfl

@[simp, grind =] theorem isSFHFeasible_iff {copSH copHW : Fin 2 → ℝ} {s : SFHSchedule} :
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
    (sfhOptimalSchedule copSH copHW).pGrid = sfhMinElec copSH copHW := rfl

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

/-- Evaluation at the nominal heat-pump parameter `cop_0_35 = 3.8`: the canonical schedule
is feasible and cost-optimal, imports `15.4 + 67.37 / 3.8` kWh of electricity, and incurs
optimal cost `35 * (15.4 + 67.37 / 3.8) = 88123 / 76` ct. -/
theorem sfh_nominal_cop_evaluation :
    let cop : Fin 2 → ℝ := fun _ ↦ 3.8
    IsSFHFeasible cop cop (sfhOptimalSchedule cop cop) ∧
      (∀ s : SFHSchedule, IsSFHFeasible cop cop s →
        electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop cop).pGrid ≤
          electricityCost sfhTariff sfhDt s.pGrid) ∧
      ∑ t : Fin 2, sfhDt t * (sfhOptimalSchedule cop cop).pGrid t = 15.4 + 67.37 / 3.8 ∧
      electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop cop).pGrid =
        35 * (15.4 + 67.37 / 3.8) ∧
      electricityCost sfhTariff sfhDt (sfhOptimalSchedule cop cop).pGrid = 88123 / 76 := by
  intro cop
  have hcop : ∀ t, 1 ≤ cop t ∧ 1 ≤ cop t := fun _ ↦ ⟨by norm_num [cop], by norm_num [cop]⟩
  obtain ⟨hfeas, hmin, hcost⟩ := sfh_optimal_cost_exact hcop
  refine ⟨hfeas, hmin, ?_, ?_, ?_⟩
  · simp [sfhDt, sfhOptimalSchedule, sfhMinElec, Fin.sum_univ_two, cop]
    ring
  · rw [hcost]
    dsimp only [cop]
    ring
  · rw [hcost]
    dsimp only [cop]
    norm_num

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

/-- Dispatch feasibility defined directly from the YAML-parsed `SFH` problem objects. -/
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
        sfhYamlAirSource.IsExtractionFeasible sfhYamlDt (fun t ↦ s.qAnSH t + s.qAnHW t) :=
  Iff.rfl

@[simp, grind =] theorem isSFHYamlFeasible_iff {copSH copHW : Fin 2 → ℝ}
    {s : SFHSchedule} :
    IsSFHYamlFeasible copSH copHW s ↔
      (∀ t, 0 ≤ s.pGrid t) ∧
        (∀ t, sfhYamlElecDemand t + s.pElSH t + s.pElHW t ≤ s.pGrid t) ∧
        (∀ t, sfhYamlSpaceHeating.power t ≤ s.qSH t ∧ sfhYamlHotWater.power t ≤ s.qHW t) ∧
        (∀ t, HeatPumpConversion (s.pElSH t) (s.qSH t) (s.qAnSH t) (copSH t) ∧
          HeatPumpConversion (s.pElHW t) (s.qHW t) (s.qAnHW t) (copHW t)) ∧
        sfhYamlAirSource.IsExtractionFeasible sfhYamlDt (fun t ↦ s.qAnSH t + s.qAnHW t) :=
  Iff.rfl

/-- **Python–YAML equivalence**: the YAML configuration for the `SFH` example yields the exact
same time steps, tariff, electricity and heat demands, heat carrier levels, air source,
feasibility predicate, and optimal dispatch cost as the Python API construction. -/
theorem sfh_python_yaml_equivalent :
    sfhYamlDt = sfhDt ∧
      sfhYamlTariff = sfhTariff ∧
      sfhYamlElecDemand = sfhElecDemand ∧
      sfhYamlHeatCarrier = sfhHeatCarrier ∧
      sfhYamlSpaceHeating = sfhSpaceHeating ∧
      sfhYamlHotWater = sfhHotWater ∧
      sfhYamlAirSource = sfhAirSource ∧
      (∀ copSH copHW s, IsSFHYamlFeasible copSH copHW s ↔ IsSFHFeasible copSH copHW s) ∧
      (∀ copSH copHW : Fin 2 → ℝ,
        electricityCost sfhYamlTariff sfhYamlDt (sfhOptimalSchedule copSH copHW).pGrid =
          electricityCost sfhTariff sfhDt (sfhOptimalSchedule copSH copHW).pGrid) ∧
      (∀ copSH copHW : Fin 2 → ℝ, (∀ t, 1 ≤ copSH t ∧ 1 ≤ copHW t) →
        IsSFHYamlFeasible copSH copHW (sfhOptimalSchedule copSH copHW) ∧
          ∀ s : SFHSchedule, IsSFHYamlFeasible copSH copHW s →
            electricityCost sfhYamlTariff sfhYamlDt (sfhOptimalSchedule copSH copHW).pGrid ≤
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
  have hequiv : ∀ copSH copHW s,
      IsSFHYamlFeasible copSH copHW s ↔ IsSFHFeasible copSH copHW s := by
    intro copSH copHW s
    rw [isSFHYamlFeasible_iff, isSFHFeasible_iff, hdt, hel, hsh, hhw, has]
  refine ⟨hdt, htar, hel, hhc, hsh, hhw, has, hequiv, ?_, ?_⟩
  · intro copSH copHW
    rw [htar, hdt]
  · intro copSH copHW hcop
    refine ⟨(hequiv copSH copHW _).mpr (sfhOptimalSchedule_isSFHFeasible hcop), ?_⟩
    intro s hs
    rw [htar, hdt]
    exact sfhOptimalSchedule_le_cost hcop ((hequiv copSH copHW s).mp hs)

/-- Because `sfhHotWater.returnTemp = 10` equals `sfhHeatCarrier.refTemp`, its return
flow carries zero sensible enthalpy relative to the carrier reference temperature. -/
theorem sfhHotWater_return_sensibleEnthalpy_zero (m : ℝ) :
    sensibleEnthalpy sfhHeatCarrier.refTemp sfhHotWater.returnTemp m = 0 :=
  sensibleEnthalpy_eq_zero_of_eq_ref (by norm_num [sfhHeatCarrier, sfhHotWater])

end Papers.arxiv_2211_14080
