module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ogun Yurdakul, Farhad Billimoria,
   "Risk-Averse Self-Scheduling of Storage in Decentralized Markets", arXiv:2212.00209,
   https://arxiv.org/abs/2212.00209. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00209.RiskScheduling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparative Statics, Capacity Plateaus, Myopic Dispatch, and Case-Study Benchmarks for RASS

Formalization under standard Lean axioms of the comparative-statics laws, capacity-scaling versus
high-risk-aversion capacity-plateau regimes, horizon-uncertainty myopic charging preference
reversals, and global-optimizer theorems for the Victorian Big Battery and South Australian ESCRI
battery case studies of the Risk-Averse Self-Scheduling (`RASS`) problem (`arXiv:2212.00209`).

## Main declarations

- **Comparative statics in risk aversion `β` and confidence level `α`**:
  `scenarioCVaR_anti_beta`, `expectedProfit_anti_beta`, `rassOptVal_mono_beta`,
  `rassOptVal_mono_alpha`, `rassOptVal_zero_beta_indep_alpha`,
  `tendsto_reducedRASSObj_nhdsWithin_zero`, `tendsto_reducedRASSObj_nhdsWithin_one`.
- **Energy capacity comparative statics, risk-neutral scaling, and high-`β` plateaus**:
  `rassOptVal_antitone_eMax`, `expectedProfit_zero_beta_mono_eMax`,
  `le_scenarioCVaR_of_one_sub_le`, `capacity_plateau_of_tail_deterrence`,
  `capacity_plateau_of_high_beta`, `capacity_plateau_of_beta_gt_threshold`,
  `rassOptVal_twoPeriod_zero_beta_eq`, `expectedProfit_twoPeriod_zero_beta_eq`,
  `strict_expectedProfit_gain_twoPeriod_zero_beta`.
- **Horizon-uncertainty myopic charging preference reversal**:
  `singleCycleCharge`, `singleCycleDischarge`, `expectedProfit_singleCycle`,
  `scenarioCVaR_singleCycleCharge`, `reducedRASSObj_singleCycle`,
  `isStorageFeasible_singleCycle`, `myopic_charging_preference_reversal`.
- **Case Study I & II global-optimizer benchmarks**:
  `vicPreDispatch`, `vicForecastError`, `vicScenarioPrices`,
  `victorianBigBattery_myopic_dispatch_and_scarcity_shortfall`,
  `escriPreDispatch`, `escriForecastError`, `escriScenarioPrices`,
  `escriBattery_capacity_scaling_vs_plateau`.

## Source correspondence

Corresponds to `ms.tex`:

- `\label{sec3}` (`ms.tex:96`): monotone risk-mitigation and profit trade-off across `β ∈ [0, ∞)`
  and risk-neutral reduction at `β = 0` (`scenarioCVaR_anti_beta`, `expectedProfit_anti_beta`,
  `rassOptVal_mono_beta`, `rassOptVal_zero_beta_indep_alpha`).
- `\label{sec4}`, `\label{sec4a}` (`ms.tex:98–128`): Victorian Big Battery parameters, horizon
  uncertainty, near-term myopic charging at higher pre-dispatch prices, foregone trough charging,
  and peak scarcity-discharge shortfall (`myopic_charging_preference_reversal`,
  `victorianBigBattery_myopic_dispatch_and_scarcity_shortfall`).
- `\label{sec4b}` (`ms.tex:129–160`): South Australian ESCRI battery parameters, capacity scaling
  under risk neutrality versus profit plateau under high risk aversion (`rassOptVal_antitone_eMax`,
  `expectedProfit_zero_beta_mono_eMax`, `capacity_plateau_of_tail_deterrence`,
  `capacity_plateau_of_high_beta`, `rassOptVal_twoPeriod_zero_beta_eq`,
  `strict_expectedProfit_gain_twoPeriod_zero_beta`, `escriBattery_capacity_scaling_vs_plateau`),
  and sensitivity/limits in `α` (`rassOptVal_mono_alpha`, `tendsto_reducedRASSObj_nhdsWithin_zero`,
  `tendsto_reducedRASSObj_nhdsWithin_one`).
- `\label{sec5}` (`ms.tex:161–166`): synthesis of the four core analytical findings (myopic
  near-term arbitrage, lower expected profit under risk aversion, foregone peak scarcity dispatch,
  and capacity-expansion profit plateau at high risk aversion).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00209

/-! ### 1. Revealed-preference comparative statics in risk aversion `β` and confidence level `α` -/

section BetaAlphaComparativeStatics

/-- **Revealed-preference antitonicity of charging-cost CVaR in `β`**: for reduced-`RASS` optimal
schedules at `0 ≤ β₁ < β₂`, increasing the risk-aversion weight strictly reduces or preserves the
charging-cost `scenarioCVaR`. -/
theorem scenarioCVaR_anti_beta_reduced {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β₁ β₂ : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {pC₁ pD₁ u₁ e₁ pC₂ pD₂ u₂ e₂ : Fin K → ℝ}
    (hβ : β₁ < β₂)
    (hOpt₁ : IsReducedRASSOptimal S α β₁ pi lam pC₁ pD₁ u₁ e₁)
    (hOpt₂ : IsReducedRASSOptimal S α β₂ pi lam pC₂ pD₂ u₂ e₂) :
    scenarioCVaR α pi (scenarioChargingCost lam pC₂) ≤
      scenarioCVaR α pi (scenarioChargingCost lam pC₁) := by
  have h12 := hOpt₁.le hOpt₂.storageFeasible
  have h21 := hOpt₂.le hOpt₁.storageFeasible
  rw [reducedRASSObj_apply, reducedRASSObj_apply] at h12 h21
  have hProd : (β₂ - β₁) * (scenarioCVaR α pi (scenarioChargingCost lam pC₂) -
      scenarioCVaR α pi (scenarioChargingCost lam pC₁)) ≤ 0 := by
    linarith
  have hDiffPos : 0 < β₂ - β₁ := sub_pos.mpr hβ
  have hNonpos : scenarioCVaR α pi (scenarioChargingCost lam pC₂) -
      scenarioCVaR α pi (scenarioChargingCost lam pC₁) ≤ 0 :=
    nonpos_of_mul_nonpos_right hProd hDiffPos
  linarith

/-- **Revealed-preference antitonicity of charging-cost CVaR in `β` for `RASS` optima**: for
`0 ≤ β₁ < β₂`, any `RASS`-optimal schedule `x₂` at `β₂` incurs charging-cost `scenarioCVaR` at most
that of any `RASS`-optimal schedule `x₁` at `β₁`. -/
theorem scenarioCVaR_anti_beta {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β₁ β₂ : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {x₁ x₂ : RASSSchedule K Ω}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hOpt₁ : IsRASSOptimal S α β₁ pi lam x₁)
    (hOpt₂ : IsRASSOptimal S α β₂ pi lam x₂) :
    scenarioCVaR α pi (scenarioChargingCost lam x₂.pC) ≤
      scenarioCVaR α pi (scenarioChargingCost lam x₁.pC) :=
  scenarioCVaR_anti_beta_reduced hβ
    (hOpt₁.reducedOptimal hpi hα hβ₁)
    (hOpt₂.reducedOptimal hpi hα (hβ₁.trans hβ.le))

/-- **Revealed-preference antitonicity of expected profit in `β` for reduced `RASS` optima**: for
`0 ≤ β₁ < β₂`, increasing risk aversion from `β₁` to `β₂` cannot increase `expectedProfit`. -/
theorem expectedProfit_anti_beta_reduced {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β₁ β₂ : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    {pC₁ pD₁ u₁ e₁ pC₂ pD₂ u₂ e₂ : Fin K → ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hOpt₁ : IsReducedRASSOptimal S α β₁ pi lam pC₁ pD₁ u₁ e₁)
    (hOpt₂ : IsReducedRASSOptimal S α β₂ pi lam pC₂ pD₂ u₂ e₂) :
    expectedProfit pi lam pC₂ pD₂ ≤ expectedProfit pi lam pC₁ pD₁ := by
  have hCVaR := scenarioCVaR_anti_beta_reduced hβ hOpt₁ hOpt₂
  have h12 := hOpt₁.le hOpt₂.storageFeasible
  rw [reducedRASSObj_apply, reducedRASSObj_apply] at h12
  have hTerm : β₁ * scenarioCVaR α pi (scenarioChargingCost lam pC₂) ≤
      β₁ * scenarioCVaR α pi (scenarioChargingCost lam pC₁) :=
    mul_le_mul_of_nonneg_left hCVaR hβ₁
  linarith

/-- **Revealed-preference antitonicity of expected profit in `β`**: for `0 ≤ β₁ < β₂`, any
`RASS`-optimal schedule `x₂` at `β₂` achieves `expectedProfit` at most that of any `RASS`-optimal
schedule `x₁` at `β₁`. -/
theorem expectedProfit_anti_beta {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β₁ β₂ : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {x₁ x₂ : RASSSchedule K Ω}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ < β₂)
    (hOpt₁ : IsRASSOptimal S α β₁ pi lam x₁)
    (hOpt₂ : IsRASSOptimal S α β₂ pi lam x₂) :
    expectedProfit pi lam x₂.pC x₂.pD ≤ expectedProfit pi lam x₁.pC x₁.pD :=
  expectedProfit_anti_beta_reduced hβ₁ hβ
    (hOpt₁.reducedOptimal hpi hα hβ₁)
    (hOpt₂.reducedOptimal hpi hα (hβ₁.trans hβ.le))

/-- **Monotonicity of `rassOptVal` in `β` under nonnegative scenario prices**: for `0 ≤ β₁ ≤ β₂`
and `0 ≤ lam`, a higher risk-aversion weight yields a weakly larger (less negative) optimal `RASS`
objective value. -/
theorem rassOptVal_mono_beta {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β₁ β₂ : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    (hS : IsAdmissibleStorage S) (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) (hlam : 0 ≤ lam) :
    rassOptVal S α β₁ pi lam ≤ rassOptVal S α β₂ pi lam := by
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  obtain ⟨x₂, hOpt₂⟩ := exists_isRASSOptimal hS hpi hα hβ₂ lam
  rw [← hOpt₂.rassObj_eq_rassOptVal, hOpt₂.rassObj_eq_reducedRASSObj hpi hα hβ₂]
  refine (rassOptVal_le_reducedRASSObj_of_storageFeasible hS hpi hα hβ₁
    hOpt₂.storageFeasible).trans ?_
  rw [reducedRASSObj_apply, reducedRASSObj_apply]
  have hCVaRNonneg : 0 ≤ scenarioCVaR α pi (scenarioChargingCost lam x₂.pC) :=
    scenarioCVaR_chargingCost_nonneg hpi hα hlam hOpt₂.storageFeasible.pCharge_nonneg
  linarith [mul_le_mul_of_nonneg_right hβ hCVaRNonneg]

/-- **Monotonicity of `rassOptVal` in confidence level `α`**: for `α₁, α₂ ∈ (0, 1)` with `α₁ ≤ α₂`
and `0 ≤ β`, tightening the tail confidence level increases or preserves `rassOptVal`. -/
theorem rassOptVal_mono_alpha {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α₁ α₂ β : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    (hS : IsAdmissibleStorage S) (hpi : Optimization.IsProbWeights pi)
    (hα₁ : α₁ ∈ Set.Ioo 0 1) (hα₂ : α₂ ∈ Set.Ioo 0 1) (hα : α₁ ≤ α₂) (hβ : 0 ≤ β) :
    rassOptVal S α₁ β pi lam ≤ rassOptVal S α₂ β pi lam := by
  obtain ⟨x₂, hOpt₂⟩ := exists_isRASSOptimal hS hpi hα₂ hβ lam
  rw [← hOpt₂.rassObj_eq_rassOptVal, hOpt₂.rassObj_eq_reducedRASSObj hpi hα₂ hβ]
  refine (rassOptVal_le_reducedRASSObj_of_storageFeasible hS hpi hα₁ hβ
    hOpt₂.storageFeasible).trans ?_
  rw [reducedRASSObj_apply, reducedRASSObj_apply]
  have hMono := monotoneOn_scenarioCVaR hpi (scenarioChargingCost lam x₂.pC)
    ⟨hα₁.1.le, hα₁.2⟩ ⟨hα₂.1.le, hα₂.2⟩ hα
  linarith [mul_le_mul_of_nonneg_left hMono hβ]

/-- **Confidence-level invariance of `rassOptVal` at `β = 0`**: under risk neutrality (`β = 0`),
the optimal `RASS` value does not depend on the confidence level `α ∈ (0, 1)`. -/
theorem rassOptVal_zero_beta_indep_alpha {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α₁ α₂ : ℝ} {pi : Ω → ℝ} (hS : IsAdmissibleStorage S) (hpi : Optimization.IsProbWeights pi)
    (hα₁ : α₁ ∈ Set.Ioo 0 1) (hα₂ : α₂ ∈ Set.Ioo 0 1) (lam : Ω → Fin K → ℝ) :
    rassOptVal S α₁ 0 pi lam = rassOptVal S α₂ 0 pi lam := by
  rcases le_total α₁ α₂ with hle | hge
  · exact le_antisymm (rassOptVal_mono_alpha hS hpi hα₁ hα₂ hle le_rfl)
      (by
        obtain ⟨x₁, hOpt₁⟩ := exists_isRASSOptimal hS hpi hα₁ le_rfl lam
        rw [← hOpt₁.rassObj_eq_rassOptVal, hOpt₁.rassObj_eq_reducedRASSObj hpi hα₁ le_rfl]
        refine (rassOptVal_le_reducedRASSObj_of_storageFeasible hS hpi hα₂ le_rfl
          hOpt₁.storageFeasible).trans_eq ?_
        rw [reducedRASSObj_zero_beta, reducedRASSObj_zero_beta])
  · exact le_antisymm
      (by
        obtain ⟨x₂, hOpt₂⟩ := exists_isRASSOptimal hS hpi hα₂ le_rfl lam
        rw [← hOpt₂.rassObj_eq_rassOptVal, hOpt₂.rassObj_eq_reducedRASSObj hpi hα₂ le_rfl]
        refine (rassOptVal_le_reducedRASSObj_of_storageFeasible hS hpi hα₁ le_rfl
          hOpt₂.storageFeasible).trans_eq ?_
        rw [reducedRASSObj_zero_beta, reducedRASSObj_zero_beta])
      (rassOptVal_mono_alpha hS hpi hα₂ hα₁ hge le_rfl)

/-- **Risk-neutral confidence limit ($\alpha \to 0^+$) of `reducedRASSObj`**: as `α → 0⁺`,
`reducedRASSObj α β pi lam pC pD` converges to negated expected profit plus `β` times expected
charging cost. -/
theorem tendsto_reducedRASSObj_nhdsWithin_zero {K : ℕ} {Ω : Type*} [Fintype Ω] (β : ℝ)
    {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi) (lam : Ω → Fin K → ℝ)
    (pC pD : Fin K → ℝ) :
    Filter.Tendsto (fun α ↦ reducedRASSObj α β pi lam pC pD) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-expectedProfit pi lam pC pD +
        β * ∑ ω : Ω, pi ω * scenarioChargingCost lam pC ω)) := by
  simp only [reducedRASSObj_apply]
  exact tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_scenarioCVaR_chargingCost_nhdsWithin_zero hpi lam pC))

/-- **Worst-case confidence limit ($\alpha \to 1^-$) of `reducedRASSObj`**: when every scenario has
strictly positive probability, as `α → 1⁻`, `reducedRASSObj α β pi lam pC pD` converges to negated
expected profit plus `β` times the maximum scenario charging cost. -/
theorem tendsto_reducedRASSObj_nhdsWithin_one {K : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (β : ℝ) {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi) (hpos : ∀ ω : Ω, 0 < pi ω)
    (lam : Ω → Fin K → ℝ) (pC pD : Fin K → ℝ) :
    Filter.Tendsto (fun α ↦ reducedRASSObj α β pi lam pC pD) (nhdsWithin 1 (Set.Iio 1))
      (nhds (-expectedProfit pi lam pC pD +
        β * Finset.univ.sup' Finset.univ_nonempty (scenarioChargingCost lam pC))) := by
  simp only [reducedRASSObj_apply]
  exact tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_scenarioCVaR_chargingCost_nhdsWithin_one hpi hpos lam pC))

end BetaAlphaComparativeStatics

/-! ### 2. Energy capacity comparative statics, high-`β` plateaus, and 2-period scaling -/

section CapacityScalingAndPlateau

/-- **Antitonicity of `rassOptVal` in maximum storage capacity `eMax`**: enlarging `eMax` from
`eM₁` to `eM₂ ≥ eM₁` relaxes the energy-capacity constraint and weakly lowers `rassOptVal`. -/
theorem rassOptVal_antitone_eMax {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {eM₁ eM₂ α β : ℝ} {pi : Ω → ℝ} (hS₁ : IsAdmissibleStorage (S.withMaxEnergy eM₁))
    (heM : eM₁ ≤ eM₂) (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hβ : 0 ≤ β) (lam : Ω → Fin K → ℝ) :
    rassOptVal (S.withMaxEnergy eM₂) α β pi lam ≤
      rassOptVal (S.withMaxEnergy eM₁) α β pi lam := by
  have hS₂ : IsAdmissibleStorage (S.withMaxEnergy eM₂) := by
    simpa only [StorageParams.withMaxEnergy_withMaxEnergy] using
      hS₁.withMaxEnergy (hS₁.eInit_le_eMax.trans (by simpa using heM))
  obtain ⟨x₁, hOpt₁⟩ := exists_isRASSOptimal hS₁ hpi hα hβ lam
  rw [← hOpt₁.rassObj_eq_rassOptVal]
  have hFeas₂ : IsRASSFeasible (S.withMaxEnergy eM₂) lam x₁ := by
    simpa only [StorageParams.withMaxEnergy_withMaxEnergy] using
      hOpt₁.feasible.mono_eMax (by simpa using heM)
  exact rassOptVal_le_of_feasible hS₂ hpi hα hβ hFeas₂

/-- **Monotonicity of optimal risk-neutral expected profit in `eMax`**: at `β = 0`, enlarging
`eMax` from `eM₁` to `eM₂ ≥ eM₁` weakly increases optimal `expectedProfit`. -/
theorem expectedProfit_zero_beta_mono_eMax {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {eM₁ eM₂ α : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {x₁ x₂ : RASSSchedule K Ω}
    (hS₁ : IsAdmissibleStorage (S.withMaxEnergy eM₁)) (heM : eM₁ ≤ eM₂)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hOpt₁ : IsRASSOptimal (S.withMaxEnergy eM₁) α 0 pi lam x₁)
    (hOpt₂ : IsRASSOptimal (S.withMaxEnergy eM₂) α 0 pi lam x₂) :
    expectedProfit pi lam x₁.pC x₁.pD ≤ expectedProfit pi lam x₂.pC x₂.pD := by
  have hVal := rassOptVal_antitone_eMax hS₁ heM hpi hα le_rfl lam
  rw [← hOpt₂.rassObj_eq_rassOptVal, ← hOpt₁.rassObj_eq_rassOptVal,
    rassObj_zero_beta, rassObj_zero_beta] at hVal
  linarith

/-- **Single-scenario tail lower bound on `scenarioCVaR`**: any scenario `ω₀` whose probability
mass `pi ω₀` is at least the tail tolerance `1 - α` bounds `scenarioCVaR α pi L` from below by its
realized loss `L ω₀`. -/
theorem le_scenarioCVaR_of_one_sub_le {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ} {ω₀ : Ω}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hω₀ : 1 - α ≤ pi ω₀)
    (L : Ω → ℝ) :
    L ω₀ ≤ scenarioCVaR α pi L := by
  obtain ⟨t, ht⟩ := (isLeast_scenarioCVaR_range hpi hα L).1
  dsimp only at ht
  rw [← ht]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rcases le_or_gt (L ω₀) t with hle | hgt
  · have hSumNonneg : 0 ≤ ∑ ω : Ω, pi ω * max (L ω - t) 0 :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hpi.nonneg ω) (le_max_right _ _)
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr h1α.le) hSumNonneg))
  · have hSingle : pi ω₀ * (L ω₀ - t) ≤ ∑ ω : Ω, pi ω * max (L ω - t) 0 := by
      have hTerm : pi ω₀ * (L ω₀ - t) = pi ω₀ * max (L ω₀ - t) 0 := by
        rw [max_eq_left (sub_nonneg.mpr hgt.le)]
      rw [hTerm]
      exact Finset.single_le_sum
        (fun ω _ ↦ mul_nonneg (hpi.nonneg ω) (le_max_right (L ω - t) 0)) (Finset.mem_univ ω₀)
    have hProd : (1 - α) * (L ω₀ - t) ≤ ∑ ω : Ω, pi ω * max (L ω - t) 0 :=
      (mul_le_mul_of_nonneg_right hω₀ (sub_pos.mpr hgt).le).trans hSingle
    have hScaled := mul_le_mul_of_nonneg_left hProd (inv_nonneg.mpr h1α.le)
    rw [inv_mul_cancel_left₀ h1α.ne'] at hScaled
    linarith

private lemma eq_zero_of_sum_pos_mul_nonneg {K : ℕ} {w x : Fin K → ℝ}
    (hw : ∀ k : Fin K, 0 < w k) (hx : ∀ k : Fin K, 0 ≤ x k)
    (hSum : ∑ k : Fin K, w k * x k ≤ 0) :
    x = 0 := by
  have hSumZero : ∑ k : Fin K, w k * x k = 0 :=
    le_antisymm hSum (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k).le (hx k))
  have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_nonneg (hw k).le (hx k))).mp hSumZero
  ext k
  exact (mul_eq_zero.mp (hTermZero k (Finset.mem_univ k))).resolve_left (hw k).ne'

/-- **High-risk-aversion capacity plateau via tail deterrence**: when a storage resource starts at
minimum energy (`S.eInit = S.eMin`), `cMax ≥ 0` bounds all expected prices above, and a scenario
`ω₀` with `1 - α ≤ pi ω₀` satisfies `S.eta ^ 2 * cMax < expectedPrice pi lam k + β * lam ω₀ k` in
every period `k`, then for **every** capacity `eM ≥ S.eMin`, `rassOptVal = 0` and every `RASS`
optimizer remains completely idle (`pC = 0`, `pD = 0`, `expectedProfit = 0`). -/
theorem capacity_plateau_of_tail_deterrence {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β cMax : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} {ω₀ : Ω}
    (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hω₀ : 1 - α ≤ pi ω₀) (hcMax0 : 0 ≤ cMax)
    (hcMax : ∀ k : Fin K, expectedPrice pi lam k ≤ cMax)
    (hDeter : ∀ k : Fin K, S.eta ^ 2 * cMax < expectedPrice pi lam k + β * lam ω₀ k)
    {eM : ℝ} (heM : S.eMin ≤ eM) :
    rassOptVal (S.withMaxEnergy eM) α β pi lam = 0 ∧
      ∀ xStar : RASSSchedule K Ω,
        IsRASSOptimal (S.withMaxEnergy eM) α β pi lam xStar →
          xStar.pC = 0 ∧ xStar.pD = 0 ∧ expectedProfit pi lam xStar.pC xStar.pD = 0 := by
  have hSM : IsAdmissibleStorage (S.withMaxEnergy eM) :=
    hS.withMaxEnergy (hInit.trans_le heM)
  have hInitM : (S.withMaxEnergy eM).eInit = (S.withMaxEnergy eM).eMin := by
    simpa using hInit
  have hLower : ∀ pC pD u e : Fin K → ℝ,
      IsStorageFeasible (S.withMaxEnergy eM) pC pD u e →
        ∑ k : Fin K, (expectedPrice pi lam k + β * lam ω₀ k - S.eta ^ 2 * cMax) * pC k ≤
          reducedRASSObj α β pi lam pC pD := by
    intro pC pD u e hFeas
    have hDisBound : ∑ k : Fin K, expectedPrice pi lam k * pD k ≤
        S.eta ^ 2 * cMax * ∑ k : Fin K, pC k := by
      have h1 : ∑ k : Fin K, expectedPrice pi lam k * pD k ≤ cMax * ∑ k : Fin K, pD k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hcMax k) (hFeas.pDischarge_nonneg k)
      have h2 : ∑ k : Fin K, pD k ≤ S.eta ^ 2 * ∑ k : Fin K, pC k := by
        simpa using sum_pDischarge_le_eta_sq_mul_sum_pCharge hSM hInitM hFeas
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hcMax0).trans_eq (by ring))
    have hProfEq : expectedProfit pi lam pC pD =
        (∑ k : Fin K, expectedPrice pi lam k * pD k) -
          ∑ k : Fin K, expectedPrice pi lam k * pC k := by
      rw [expectedProfit_eq_sum_expectedPrice, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ mul_sub (expectedPrice pi lam k) (pD k) (pC k)
    have hTail : β * ∑ k : Fin K, lam ω₀ k * pC k ≤
        β * scenarioCVaR α pi (scenarioChargingCost lam pC) := by
      rw [← scenarioChargingCost_apply]
      exact mul_le_mul_of_nonneg_left
        (le_scenarioCVaR_of_one_sub_le hpi hα hω₀ (scenarioChargingCost lam pC)) hβ
    have hAlgebra : ∑ k : Fin K,
          (expectedPrice pi lam k + β * lam ω₀ k - S.eta ^ 2 * cMax) * pC k =
        -(S.eta ^ 2 * cMax * ∑ k : Fin K, pC k) +
          (∑ k : Fin K, expectedPrice pi lam k * pC k) +
          β * ∑ k : Fin K, lam ω₀ k * pC k := by
      calc
        ∑ k : Fin K, (expectedPrice pi lam k + β * lam ω₀ k - S.eta ^ 2 * cMax) * pC k
            = ∑ k : Fin K, (-(S.eta ^ 2 * cMax * pC k) +
                (expectedPrice pi lam k * pC k + β * (lam ω₀ k * pC k))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = -(∑ k : Fin K, S.eta ^ 2 * cMax * pC k) +
              ((∑ k : Fin K, expectedPrice pi lam k * pC k) +
                ∑ k : Fin K, β * (lam ω₀ k * pC k)) := by
              rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
        _ = -(S.eta ^ 2 * cMax * ∑ k : Fin K, pC k) +
              (∑ k : Fin K, expectedPrice pi lam k * pC k) +
              β * ∑ k : Fin K, lam ω₀ k * pC k := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              ring
    rw [reducedRASSObj_apply, hProfEq, hAlgebra]
    linarith
  have hWPos : ∀ k : Fin K, 0 < expectedPrice pi lam k + β * lam ω₀ k - S.eta ^ 2 * cMax :=
    fun k ↦ sub_pos.mpr (hDeter k)
  have hOptZero : rassOptVal (S.withMaxEnergy eM) α β pi lam = 0 := by
    refine le_antisymm (rassOptVal_nonpos hSM hpi hα hβ lam) ?_
    obtain ⟨xStar, hOpt⟩ := exists_isRASSOptimal hSM hpi hα hβ lam
    rw [← hOpt.rassObj_eq_rassOptVal, hOpt.rassObj_eq_reducedRASSObj hpi hα hβ]
    exact (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hWPos k).le (hOpt.storageFeasible.pCharge_nonneg k)).trans
      (hLower xStar.pC xStar.pD xStar.u xStar.e hOpt.storageFeasible)
  refine ⟨hOptZero, fun xStar hOpt ↦ ?_⟩
  have hRedZero : reducedRASSObj α β pi lam xStar.pC xStar.pD = 0 := by
    rw [← hOpt.rassObj_eq_reducedRASSObj hpi hα hβ, hOpt.rassObj_eq_rassOptVal, hOptZero]
  have hpCZero : xStar.pC = 0 :=
    eq_zero_of_sum_pos_mul_nonneg hWPos hOpt.storageFeasible.pCharge_nonneg
      ((hLower xStar.pC xStar.pD xStar.u xStar.e hOpt.storageFeasible).trans_eq hRedZero)
  have hpDZero : xStar.pD = 0 := by
    have hDisSum : ∑ k : Fin K, xStar.pD k ≤ 0 := by
      have hCons : ∑ k : Fin K, xStar.pD k ≤ S.eta ^ 2 * ∑ k : Fin K, xStar.pC k := by
        simpa using sum_pDischarge_le_eta_sq_mul_sum_pCharge hSM hInitM hOpt.storageFeasible
      simpa [hpCZero] using hCons
    exact eq_zero_of_sum_pos_mul_nonneg (fun _ ↦ one_pos) hOpt.storageFeasible.pDischarge_nonneg
      (by simpa only [one_mul] using hDisSum)
  refine ⟨hpCZero, hpDZero, ?_⟩
  rw [hpCZero, hpDZero, expectedProfit_zero_zero]

/-- **High-risk-aversion capacity plateau via expected charging cost**: when `S.eInit = S.eMin`,
`cMax ≥ 0` bounds all expected prices above, and
`S.eta ^ 2 * cMax < (1 + β) * expectedPrice pi lam k` holds in every period `k`, then for **every**
capacity `eM ≥ S.eMin`, `rassOptVal = 0` and every `RASS` optimizer has `pC = 0`, `pD = 0`, and
`expectedProfit = 0`. -/
theorem capacity_plateau_of_high_beta {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β cMax : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hcMax0 : 0 ≤ cMax) (hcMax : ∀ k : Fin K, expectedPrice pi lam k ≤ cMax)
    (hHigh : ∀ k : Fin K, S.eta ^ 2 * cMax < (1 + β) * expectedPrice pi lam k)
    {eM : ℝ} (heM : S.eMin ≤ eM) :
    rassOptVal (S.withMaxEnergy eM) α β pi lam = 0 ∧
      ∀ xStar : RASSSchedule K Ω,
        IsRASSOptimal (S.withMaxEnergy eM) α β pi lam xStar →
          xStar.pC = 0 ∧ xStar.pD = 0 ∧ expectedProfit pi lam xStar.pC xStar.pD = 0 := by
  have hSM : IsAdmissibleStorage (S.withMaxEnergy eM) :=
    hS.withMaxEnergy (hInit.trans_le heM)
  have hInitM : (S.withMaxEnergy eM).eInit = (S.withMaxEnergy eM).eMin := by
    simpa using hInit
  have hLower : ∀ pC pD u e : Fin K → ℝ,
      IsStorageFeasible (S.withMaxEnergy eM) pC pD u e →
        ∑ k : Fin K, ((1 + β) * expectedPrice pi lam k - S.eta ^ 2 * cMax) * pC k ≤
          reducedRASSObj α β pi lam pC pD := by
    intro pC pD u e hFeas
    have hDisBound : ∑ k : Fin K, expectedPrice pi lam k * pD k ≤
        S.eta ^ 2 * cMax * ∑ k : Fin K, pC k := by
      have h1 : ∑ k : Fin K, expectedPrice pi lam k * pD k ≤ cMax * ∑ k : Fin K, pD k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hcMax k) (hFeas.pDischarge_nonneg k)
      have h2 : ∑ k : Fin K, pD k ≤ S.eta ^ 2 * ∑ k : Fin K, pC k := by
        simpa using sum_pDischarge_le_eta_sq_mul_sum_pCharge hSM hInitM hFeas
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hcMax0).trans_eq (by ring))
    have hProfEq : expectedProfit pi lam pC pD =
        (∑ k : Fin K, expectedPrice pi lam k * pD k) -
          ∑ k : Fin K, expectedPrice pi lam k * pC k := by
      rw [expectedProfit_eq_sum_expectedPrice, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ mul_sub (expectedPrice pi lam k) (pD k) (pC k)
    have hExpCVaR : β * ∑ k : Fin K, expectedPrice pi lam k * pC k ≤
        β * scenarioCVaR α pi (scenarioChargingCost lam pC) := by
      have hSumEq : ∑ k : Fin K, expectedPrice pi lam k * pC k =
          ∑ ω : Ω, pi ω * scenarioChargingCost lam pC ω := by
        rw [sum_mul_expectedPrice]
        simp only [scenarioChargingCost_apply]
      rw [hSumEq]
      exact mul_le_mul_of_nonneg_left
        (expected_le_scenarioCVaR hpi ⟨hα.1.le, hα.2⟩ (scenarioChargingCost lam pC)) hβ
    have hAlgebra : ∑ k : Fin K,
          ((1 + β) * expectedPrice pi lam k - S.eta ^ 2 * cMax) * pC k =
        -(S.eta ^ 2 * cMax * ∑ k : Fin K, pC k) +
          (∑ k : Fin K, expectedPrice pi lam k * pC k) +
          β * ∑ k : Fin K, expectedPrice pi lam k * pC k := by
      calc
        ∑ k : Fin K, ((1 + β) * expectedPrice pi lam k - S.eta ^ 2 * cMax) * pC k
            = ∑ k : Fin K, (-(S.eta ^ 2 * cMax * pC k) +
                (expectedPrice pi lam k * pC k + β * (expectedPrice pi lam k * pC k))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
        _ = -(∑ k : Fin K, S.eta ^ 2 * cMax * pC k) +
              ((∑ k : Fin K, expectedPrice pi lam k * pC k) +
                ∑ k : Fin K, β * (expectedPrice pi lam k * pC k)) := by
              rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
        _ = -(S.eta ^ 2 * cMax * ∑ k : Fin K, pC k) +
              (∑ k : Fin K, expectedPrice pi lam k * pC k) +
              β * ∑ k : Fin K, expectedPrice pi lam k * pC k := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              ring
    rw [reducedRASSObj_apply, hProfEq, hAlgebra]
    linarith
  have hWPos : ∀ k : Fin K, 0 < (1 + β) * expectedPrice pi lam k - S.eta ^ 2 * cMax :=
    fun k ↦ sub_pos.mpr (hHigh k)
  have hOptZero : rassOptVal (S.withMaxEnergy eM) α β pi lam = 0 := by
    refine le_antisymm (rassOptVal_nonpos hSM hpi hα hβ lam) ?_
    obtain ⟨xStar, hOpt⟩ := exists_isRASSOptimal hSM hpi hα hβ lam
    rw [← hOpt.rassObj_eq_rassOptVal, hOpt.rassObj_eq_reducedRASSObj hpi hα hβ]
    exact (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hWPos k).le (hOpt.storageFeasible.pCharge_nonneg k)).trans
      (hLower xStar.pC xStar.pD xStar.u xStar.e hOpt.storageFeasible)
  refine ⟨hOptZero, fun xStar hOpt ↦ ?_⟩
  have hRedZero : reducedRASSObj α β pi lam xStar.pC xStar.pD = 0 := by
    rw [← hOpt.rassObj_eq_reducedRASSObj hpi hα hβ, hOpt.rassObj_eq_rassOptVal, hOptZero]
  have hpCZero : xStar.pC = 0 :=
    eq_zero_of_sum_pos_mul_nonneg hWPos hOpt.storageFeasible.pCharge_nonneg
      ((hLower xStar.pC xStar.pD xStar.u xStar.e hOpt.storageFeasible).trans_eq hRedZero)
  have hpDZero : xStar.pD = 0 := by
    have hDisSum : ∑ k : Fin K, xStar.pD k ≤ 0 := by
      have hCons : ∑ k : Fin K, xStar.pD k ≤ S.eta ^ 2 * ∑ k : Fin K, xStar.pC k := by
        simpa using sum_pDischarge_le_eta_sq_mul_sum_pCharge hSM hInitM hOpt.storageFeasible
      simpa [hpCZero] using hCons
    exact eq_zero_of_sum_pos_mul_nonneg (fun _ ↦ one_pos) hOpt.storageFeasible.pDischarge_nonneg
      (by simpa only [one_mul] using hDisSum)
  refine ⟨hpCZero, hpDZero, ?_⟩
  rw [hpCZero, hpDZero, expectedProfit_zero_zero]

/-- Explicit threshold form of `capacity_plateau_of_high_beta`: whenever expected prices lie in
`[cMin, cMax]` with `0 < cMin`, every risk-aversion weight `β ≥ 0` exceeding
`(S.eta ^ 2 * cMax - cMin) / cMin` induces the universal capacity plateau across all `eM ≥ S.eMin`.
-/
theorem capacity_plateau_of_beta_gt_threshold {K : ℕ} {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α β cMin cMax : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ}
    (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hβ : 0 ≤ β)
    (hcMinPos : 0 < cMin) (hcMax0 : 0 ≤ cMax)
    (hcMin : ∀ k : Fin K, cMin ≤ expectedPrice pi lam k)
    (hcMax : ∀ k : Fin K, expectedPrice pi lam k ≤ cMax)
    (hβGt : (S.eta ^ 2 * cMax - cMin) / cMin < β) {eM : ℝ} (heM : S.eMin ≤ eM) :
    rassOptVal (S.withMaxEnergy eM) α β pi lam = 0 ∧
      ∀ xStar : RASSSchedule K Ω,
        IsRASSOptimal (S.withMaxEnergy eM) α β pi lam xStar →
          xStar.pC = 0 ∧ xStar.pD = 0 ∧ expectedProfit pi lam xStar.pC xStar.pD = 0 := by
  refine capacity_plateau_of_high_beta hS hInit hpi hα hβ hcMax0 hcMax (fun k ↦ ?_) heM
  have hMul : S.eta ^ 2 * cMax - cMin < β * cMin := (div_lt_iff₀ hcMinPos).mp hβGt
  have h1β : 0 < 1 + β := by linarith
  have hLe : (1 + β) * cMin ≤ (1 + β) * expectedPrice pi lam k :=
    mul_le_mul_of_nonneg_left (hcMin k) h1β.le
  linarith

/-- **Exact two-period risk-neutral capacity scaling of `rassOptVal`**: on `Fin 2` starting at
`S.eInit = S.eMin` with `0 ≤ expectedPrice pi lam 0` and positive round-trip arbitrage spread
`expectedPrice pi lam 0 < S.eta ^ 2 * expectedPrice pi lam 1`, for every energy capacity `eM` in
the capacity-limited regime, `rassOptVal (S.withMaxEnergy eM) α 0 pi lam` scales linearly with
`eM - S.eMin`. -/
theorem rassOptVal_twoPeriod_zero_beta_eq {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α eM : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin 2 → ℝ}
    (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hc0 : 0 ≤ expectedPrice pi lam 0)
    (hSpread : expectedPrice pi lam 0 < S.eta ^ 2 * expectedPrice pi lam 1)
    (heMin : S.eMin ≤ eM)
    (heCh : eM - S.eMin ≤ S.eta * S.pChargeMax * (S.kappa / 60))
    (heDis : S.eta * (eM - S.eMin) ≤ S.pDischargeMax * (S.kappa / 60)) :
    rassOptVal (S.withMaxEnergy eM) α 0 pi lam =
      -(S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) *
        (60 / (S.eta * S.kappa) * (eM - S.eMin)) := by
  have hSM : IsAdmissibleStorage (S.withMaxEnergy eM) :=
    hS.withMaxEnergy (hInit.trans_le heMin)
  have hInitM : (S.withMaxEnergy eM).eInit = (S.withMaxEnergy eM).eMin := by
    simpa using hInit
  let pStar : ℝ := 60 / (S.eta * S.kappa) * (eM - S.eMin)
  have hEtaPos := hS.eta_pos
  have hKapPos := hS.kappa_pos
  have hEtaNe := hS.eta_ne_zero
  have hKapNe := hS.kappa_ne_zero
  have hSpanNonneg : 0 ≤ eM - S.eMin := sub_nonneg.mpr heMin
  have hpStarNonneg : 0 ≤ pStar := by positivity
  have hpStarLeMax : pStar ≤ S.pChargeMax := by
    have hFac : 0 < 60 / (S.eta * S.kappa) := by positivity
    have hMul := mul_le_mul_of_nonneg_left heCh hFac.le
    have hCancel : 60 / (S.eta * S.kappa) * (S.eta * S.pChargeMax * (S.kappa / 60)) =
        S.pChargeMax := by
      field_simp
    linarith
  have hpDisLeMax : S.eta ^ 2 * pStar ≤ S.pDischargeMax := by
    have hFac : 0 < 60 / S.kappa := by positivity
    have hMul := mul_le_mul_of_nonneg_left heDis hFac.le
    have hLHS : 60 / S.kappa * (S.eta * (eM - S.eMin)) = S.eta ^ 2 * pStar := by
      dsimp [pStar]
      field_simp
    have hRHS : 60 / S.kappa * (S.pDischargeMax * (S.kappa / 60)) = S.pDischargeMax := by
      field_simp
    linarith
  refine le_antisymm ?_ ?_
  · let pCW : Fin 2 → ℝ := ![pStar, 0]
    let pDW : Fin 2 → ℝ := ![0, S.eta ^ 2 * pStar]
    let uW : Fin 2 → ℝ := ![0, 1]
    let eW : Fin 2 → ℝ := ![eM, S.eMin]
    have hFeasW : IsStorageFeasible (S.withMaxEnergy eM) pCW pDW uW eW := by
      rw [isStorageFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isPowerLimitFeasible_iff]
        intro k
        fin_cases k
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, StorageParams.withMaxEnergy_pDischargeMax,
            StorageParams.withMaxEnergy_pChargeMax, pCW, pDW, uW]
          exact ⟨by linarith, by linarith⟩
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            StorageParams.withMaxEnergy_pDischargeMax, StorageParams.withMaxEnergy_pChargeMax,
            pCW, pDW, uW]
          exact ⟨by linarith, by linarith⟩
      · rw [isBinaryPowerNonneg_iff, PaperLib.UnitCommitment.isBinaryVec_iff]
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · fin_cases k <;> simp [uW]
        · fin_cases k
          · simpa [pCW] using hpStarNonneg
          · simp [pCW]
        · fin_cases k
          · simp [pDW]
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, pDW]
            positivity
      · rw [isInitialEnergyBalance_iff]
        intro k hk
        have hk0 : k = 0 := Fin.ext hk
        subst hk0
        simp only [Matrix.cons_val_zero, StorageParams.withMaxEnergy_eInit,
          StorageParams.withMaxEnergy_eta, StorageParams.withMaxEnergy_kappa, hInit, pCW, pDW, eW,
          pStar]
        field_simp
        ring
      · rw [isStepEnergyBalance_iff]
        intro k hk
        fin_cases k
        · simp at hk
        · simp only [Fin.mk_one, Nat.sub_self, Fin.zero_eta, Matrix.cons_val_one,
            Matrix.cons_val_zero, StorageParams.withMaxEnergy_eta,
            StorageParams.withMaxEnergy_kappa, pCW, pDW, eW, pStar]
          field_simp
          ring
      · rw [isEnergyBounded_iff]
        intro k
        fin_cases k
        · simp [eW, heMin]
        · simp [eW, heMin]
    refine (rassOptVal_le_reducedRASSObj_of_storageFeasible hSM hpi hα le_rfl hFeasW).trans_eq ?_
    rw [reducedRASSObj_zero_beta, expectedProfit_eq_sum_expectedPrice, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pCW, pDW]
    ring
  · obtain ⟨xStar, hOpt⟩ := exists_isRASSOptimal hSM hpi hα le_rfl lam
    rw [← hOpt.rassObj_eq_rassOptVal, rassObj_zero_beta, expectedProfit_eq_sum_expectedPrice,
      Fin.sum_univ_two]
    have hc1Pos : 0 < expectedPrice pi lam 1 :=
      pos_of_mul_pos_right (hc0.trans_lt hSpread) (sq_nonneg S.eta)
    have hSwing : xStar.pC 0 ≤ pStar := by
      simpa [pStar] using pCharge_le_capacity_swing hSM hOpt.storageFeasible 0
    have hCons : xStar.pD 0 + xStar.pD 1 ≤ S.eta ^ 2 * (xStar.pC 0 + xStar.pC 1) := by
      simpa [Fin.sum_univ_two] using
        sum_pDischarge_le_eta_sq_mul_sum_pCharge hSM hInitM hOpt.storageFeasible
    have hEtaSqLe : S.eta ^ 2 ≤ 1 := hS.eta_sq_le_one
    have hc1Ge : S.eta ^ 2 * expectedPrice pi lam 1 ≤ expectedPrice pi lam 1 := by
      nlinarith
    have hDiff0 : 0 ≤ (S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) *
        (pStar - xStar.pC 0) :=
      mul_nonneg (sub_nonneg.mpr hSpread.le) (sub_nonneg.mpr hSwing)
    have hDiff1 : 0 ≤ expectedPrice pi lam 1 *
        (S.eta ^ 2 * (xStar.pC 0 + xStar.pC 1) - (xStar.pD 0 + xStar.pD 1)) :=
      mul_nonneg hc1Pos.le (sub_nonneg.mpr hCons)
    have hDiff2 : 0 ≤ (expectedPrice pi lam 1 - expectedPrice pi lam 0) * xStar.pD 0 :=
      mul_nonneg (by linarith) (hOpt.storageFeasible.pDischarge_nonneg 0)
    have hDiff3 : 0 ≤ expectedPrice pi lam 1 * (1 - S.eta ^ 2) * xStar.pC 1 :=
      mul_nonneg (mul_nonneg hc1Pos.le (sub_nonneg.mpr hEtaSqLe))
        (hOpt.storageFeasible.pCharge_nonneg 1)
    have hIdent : (S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) * pStar -
        (expectedPrice pi lam 0 * (xStar.pD 0 - xStar.pC 0) +
          expectedPrice pi lam 1 * (xStar.pD 1 - xStar.pC 1)) =
        (S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) * (pStar - xStar.pC 0) +
          expectedPrice pi lam 1 *
            (S.eta ^ 2 * (xStar.pC 0 + xStar.pC 1) - (xStar.pD 0 + xStar.pD 1)) +
          (expectedPrice pi lam 1 - expectedPrice pi lam 0) * xStar.pD 0 +
          expectedPrice pi lam 1 * (1 - S.eta ^ 2) * xStar.pC 1 := by
      ring
    linarith

/-- Closed-form optimal risk-neutral expected profit on `Fin 2` in the capacity-limited regime. -/
theorem expectedProfit_twoPeriod_zero_beta_eq {Ω : Type*} [Fintype Ω] {S : StorageParams}
    {α eM : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin 2 → ℝ} {xStar : RASSSchedule 2 Ω}
    (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hc0 : 0 ≤ expectedPrice pi lam 0)
    (hSpread : expectedPrice pi lam 0 < S.eta ^ 2 * expectedPrice pi lam 1)
    (heMin : S.eMin ≤ eM)
    (heCh : eM - S.eMin ≤ S.eta * S.pChargeMax * (S.kappa / 60))
    (heDis : S.eta * (eM - S.eMin) ≤ S.pDischargeMax * (S.kappa / 60))
    (hOpt : IsRASSOptimal (S.withMaxEnergy eM) α 0 pi lam xStar) :
    expectedProfit pi lam xStar.pC xStar.pD =
      (S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) *
        (60 / (S.eta * S.kappa) * (eM - S.eMin)) := by
  have hVal := hOpt.rassObj_eq_rassOptVal.trans
    (rassOptVal_twoPeriod_zero_beta_eq hS hInit hpi hα hc0 hSpread heMin heCh heDis)
  rw [rassObj_zero_beta] at hVal
  linarith

/-- **Strict expected-profit growth with energy capacity under risk neutrality (`β = 0`)**: on
`Fin 2` with positive round-trip arbitrage spread `expectedPrice pi lam 0 < S.eta ^ 2 *
expectedPrice pi lam 1`, strictly increasing `eMax` from `eM₁` to `eM₂` within the capacity-limited
regime strictly increases the expected profit of every `RASS` optimizer. -/
theorem strict_expectedProfit_gain_twoPeriod_zero_beta {Ω : Type*} [Fintype Ω]
    {S : StorageParams} {α eM₁ eM₂ : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin 2 → ℝ}
    {x₁ x₂ : RASSSchedule 2 Ω}
    (hS : IsAdmissibleStorage S) (hInit : S.eInit = S.eMin)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hc0 : 0 ≤ expectedPrice pi lam 0)
    (hSpread : expectedPrice pi lam 0 < S.eta ^ 2 * expectedPrice pi lam 1)
    (heMin₁ : S.eMin ≤ eM₁) (heLt : eM₁ < eM₂)
    (heCh₂ : eM₂ - S.eMin ≤ S.eta * S.pChargeMax * (S.kappa / 60))
    (heDis₂ : S.eta * (eM₂ - S.eMin) ≤ S.pDischargeMax * (S.kappa / 60))
    (hOpt₁ : IsRASSOptimal (S.withMaxEnergy eM₁) α 0 pi lam x₁)
    (hOpt₂ : IsRASSOptimal (S.withMaxEnergy eM₂) α 0 pi lam x₂) :
    expectedProfit pi lam x₁.pC x₁.pD < expectedProfit pi lam x₂.pC x₂.pD := by
  have hEtaPos := hS.eta_pos
  have hKapPos := hS.kappa_pos
  have heCh₁ : eM₁ - S.eMin ≤ S.eta * S.pChargeMax * (S.kappa / 60) := by linarith
  have heDis₁ : S.eta * (eM₁ - S.eMin) ≤ S.pDischargeMax * (S.kappa / 60) := by
    nlinarith
  rw [expectedProfit_twoPeriod_zero_beta_eq hS hInit hpi hα hc0 hSpread heMin₁ heCh₁ heDis₁
      hOpt₁,
    expectedProfit_twoPeriod_zero_beta_eq hS hInit hpi hα hc0 hSpread (heMin₁.trans heLt.le)
      heCh₂ heDis₂ hOpt₂]
  have hSlopePos : 0 < (S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) *
      (60 / (S.eta * S.kappa)) :=
    mul_pos (sub_pos.mpr hSpread) (by positivity)
  have hDiff : 0 < (S.eta ^ 2 * expectedPrice pi lam 1 - expectedPrice pi lam 0) *
      (60 / (S.eta * S.kappa)) * (eM₂ - eM₁) :=
    mul_pos hSlopePos (sub_pos.mpr heLt)
  linarith

end CapacityScalingAndPlateau

/-! ### 3. Horizon-uncertainty myopic charging preference reversal -/

section MyopicChargingPreferenceReversal

/-- Single-period charging candidate vector on `Fin K` charging power `p` at period `kCh` and `0`
in all other periods. -/
def singleCycleCharge (K : ℕ) (kCh : Fin K) (p : ℝ) (k : Fin K) : ℝ :=
  if k = kCh then p else 0

/-- Function-level definitional equality for `singleCycleCharge`. -/
lemma singleCycleCharge_def (K : ℕ) (kCh : Fin K) (p : ℝ) :
    singleCycleCharge K kCh p = fun k ↦ if k = kCh then p else 0 := by
  rfl

/-- Pointwise evaluation of `singleCycleCharge`. -/
@[simp, grind =]
lemma singleCycleCharge_apply (K : ℕ) (kCh : Fin K) (p : ℝ) (k : Fin K) :
    singleCycleCharge K kCh p k = if k = kCh then p else 0 := by
  rfl

/-- Single-period discharging candidate vector on `Fin K` discharging round-trip efficiency-adjusted
power `eta ^ 2 * p` at period `kDis` and `0` in all other periods. -/
def singleCycleDischarge (K : ℕ) (kDis : Fin K) (eta p : ℝ) (k : Fin K) : ℝ :=
  if k = kDis then eta ^ 2 * p else 0

/-- Function-level definitional equality for `singleCycleDischarge`. -/
lemma singleCycleDischarge_def (K : ℕ) (kDis : Fin K) (eta p : ℝ) :
    singleCycleDischarge K kDis eta p = fun k ↦ if k = kDis then eta ^ 2 * p else 0 := by
  rfl

/-- Pointwise evaluation of `singleCycleDischarge`. -/
@[simp, grind =]
lemma singleCycleDischarge_apply (K : ℕ) (kDis : Fin K) (eta p : ℝ) (k : Fin K) :
    singleCycleDischarge K kDis eta p k = if k = kDis then eta ^ 2 * p else 0 := by
  rfl

/-- Expected market profit of a single-cycle dispatch charging `p` at `kCh` and discharging
`eta ^ 2 * p` at `kPeak` (`kCh ≠ kPeak`). -/
theorem expectedProfit_singleCycle {K : ℕ} {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ)
    (lam : Ω → Fin K → ℝ) {kCh kPeak : Fin K} (hne : kCh ≠ kPeak) (eta p : ℝ) :
    expectedProfit pi lam (singleCycleCharge K kCh p) (singleCycleDischarge K kPeak eta p) =
      (eta ^ 2 * expectedPrice pi lam kPeak - expectedPrice pi lam kCh) * p := by
  rw [expectedProfit_eq_sum_expectedPrice]
  have hSplit : ∀ k : Fin K,
      expectedPrice pi lam k *
        (singleCycleDischarge K kPeak eta p k - singleCycleCharge K kCh p k) =
        (if k = kPeak then expectedPrice pi lam kPeak * (eta ^ 2 * p) else 0) -
          (if k = kCh then expectedPrice pi lam kCh * p else 0) := by
    intro k
    simp only [singleCycleDischarge_apply, singleCycleCharge_apply]
    by_cases h1 : k = kPeak
    · subst h1
      simp [hne.symm]
    · by_cases h2 : k = kCh
      · subst h2
        simp [h1]
      · simp [h1, h2]
  simp only [hSplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Scenario charging-cost `scenarioCVaR` of `singleCycleCharge K kCh p` for `0 ≤ p` factors out `p`
by positive homogeneity. -/
theorem scenarioCVaR_singleCycleCharge {K : ℕ} {Ω : Type*} [Fintype Ω] {α p : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hp : 0 ≤ p)
    (lam : Ω → Fin K → ℝ) (kCh : Fin K) :
    scenarioCVaR α pi (scenarioChargingCost lam (singleCycleCharge K kCh p)) =
      p * scenarioCVaR α pi (fun ω ↦ lam ω kCh) := by
  have hCost : scenarioChargingCost lam (singleCycleCharge K kCh p) =
      p • (fun ω ↦ lam ω kCh) := by
    ext ω
    rw [scenarioChargingCost_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_eq_single kCh]
    · simp [mul_comm]
    · intro k _ hk
      simp [hk]
    · intro hMem
      exact absurd (Finset.mem_univ kCh) hMem
  rw [hCost, scenarioCVaR_smul_of_nonneg hpi hα hp]

/-- Closed-form `reducedRASSObj` of a single-cycle dispatch charging `p ≥ 0` at `kCh` and
discharging `eta ^ 2 * p` at `kPeak` (`kCh ≠ kPeak`). -/
theorem reducedRASSObj_singleCycle {K : ℕ} {Ω : Type*} [Fintype Ω] {α β p : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hp : 0 ≤ p)
    (lam : Ω → Fin K → ℝ) {kCh kPeak : Fin K} (hne : kCh ≠ kPeak) (eta : ℝ) :
    reducedRASSObj α β pi lam (singleCycleCharge K kCh p) (singleCycleDischarge K kPeak eta p) =
      (-(eta ^ 2 * expectedPrice pi lam kPeak - expectedPrice pi lam kCh) +
        β * scenarioCVaR α pi (fun ω ↦ lam ω kCh)) * p := by
  rw [reducedRASSObj_apply, expectedProfit_singleCycle pi lam hne eta p,
    scenarioCVaR_singleCycleCharge hpi hα hp lam kCh]
  ring

/-- Physical storage feasibility of a single-cycle dispatch charging `p` at `kCh < kPeak` and
discharging `S.eta ^ 2 * p` at `kPeak` starting from `S.eInit`. -/
theorem isStorageFeasible_singleCycle {K : ℕ} {S : StorageParams} {kCh kPeak : Fin K} {p : ℝ}
    (hS : IsAdmissibleStorage S) (hlt : kCh < kPeak) (hp0 : 0 ≤ p) (hpC : p ≤ S.pChargeMax)
    (hpD : S.eta ^ 2 * p ≤ S.pDischargeMax)
    (heMax : S.eInit + S.eta * p * (S.kappa / 60) ≤ S.eMax) :
    IsStorageFeasible S (singleCycleCharge K kCh p) (singleCycleDischarge K kPeak S.eta p)
      (fun k ↦ if k = kPeak then 1 else 0)
      (energyTrajectory S (singleCycleCharge K kCh p) (singleCycleDischarge K kPeak S.eta p)) := by
  have hne : kCh ≠ kPeak := hlt.ne
  have hEtaPos := hS.eta_pos
  have hEtaNe := hS.eta_ne_zero
  rw [isStorageFeasible_iff]
  refine ⟨?_, ?_, isInitialEnergyBalance_energyTrajectory _ _ _,
    isStepEnergyBalance_energyTrajectory _ _ _, ?_⟩
  · rw [isPowerLimitFeasible_iff]
    intro k
    simp only [singleCycleDischarge_apply, singleCycleCharge_apply]
    by_cases hkP : k = kPeak
    · subst hkP
      simp only [↓reduceIte, hne.symm, mul_one, sub_self, mul_zero]
      exact ⟨by linarith, le_rfl⟩
    · simp only [hkP, ↓reduceIte, mul_zero, sub_zero, mul_one]
      by_cases hkC : k = kCh
      · subst hkC
        simp only [↓reduceIte]
        exact ⟨le_rfl, by linarith⟩
      · simp only [hkC, ↓reduceIte]
        exact ⟨le_rfl, by linarith [hS.pChargeMax_nonneg]⟩
  · rw [isBinaryPowerNonneg_iff, PaperLib.UnitCommitment.isBinaryVec_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · split_ifs <;> simp
    · simp only [singleCycleCharge_apply]
      split_ifs <;> linarith
    · simp only [singleCycleDischarge_apply]
      split_ifs
      · positivity
      · exact le_rfl
  · rw [isEnergyBounded_iff]
    intro k
    rw [energyTrajectory_apply]
    have hDeltaCh : stepEnergyDelta S p 0 = S.eta * p * (S.kappa / 60) := by
      rw [stepEnergyDelta_def]
      ring
    have hDeltaDis : stepEnergyDelta S 0 (S.eta ^ 2 * p) = -(S.eta * p * (S.kappa / 60)) := by
      rw [stepEnergyDelta_def]
      field_simp
      ring
    have hDeltaIdle : ∀ j : Fin K, j ≠ kCh → j ≠ kPeak →
        stepEnergyDelta S (singleCycleCharge K kCh p j)
          (singleCycleDischarge K kPeak S.eta p j) = 0 := by
      intro j hjC hjP
      simp [singleCycleCharge_apply, singleCycleDischarge_apply, hjC, hjP]
    have hIncNonneg : 0 ≤ S.eta * p * (S.kappa / 60) := by
      have hKap := hS.kappa_pos
      positivity
    by_cases hk1 : k < kCh
    · have hZeroSum : ∑ j ∈ Finset.univ.filter (· ≤ k),
          stepEnergyDelta S (singleCycleCharge K kCh p j)
            (singleCycleDischarge K kPeak S.eta p j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ hDeltaIdle j ?_ ?_
        · exact ((Finset.mem_filter.mp hj).2.trans_lt hk1).ne
        · exact (((Finset.mem_filter.mp hj).2.trans_lt hk1).trans hlt).ne
      rw [hZeroSum, add_zero]
      exact ⟨hS.eMin_le_eInit, hS.eInit_le_eMax⟩
    · have hkChLe : kCh ≤ k := not_lt.mp hk1
      by_cases hk2 : k < kPeak
      · have hOneSum : ∑ j ∈ Finset.univ.filter (· ≤ k),
            stepEnergyDelta S (singleCycleCharge K kCh p j)
              (singleCycleDischarge K kPeak S.eta p j) = S.eta * p * (S.kappa / 60) := by
          rw [Finset.sum_eq_single kCh]
          · simp [hne, hDeltaCh]
          · intro j hj hjNe
            exact hDeltaIdle j hjNe (((Finset.mem_filter.mp hj).2.trans_lt hk2).ne)
          · intro hNotMem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ kCh, hkChLe⟩) hNotMem
        rw [hOneSum]
        exact ⟨by linarith [hS.eMin_le_eInit], heMax⟩
      · have hkPeakLe : kPeak ≤ k := not_lt.mp hk2
        have hTwoSum : ∑ j ∈ Finset.univ.filter (· ≤ k),
            stepEnergyDelta S (singleCycleCharge K kCh p j)
              (singleCycleDischarge K kPeak S.eta p j) = 0 := by
          have hSub : ({kCh, kPeak} : Finset (Fin K)) ⊆ Finset.univ.filter (· ≤ k) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkChLe⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkPeakLe⟩
          rw [← Finset.sum_subset hSub]
          · rw [Finset.sum_pair hne]
            simp [hne, hne.symm, hDeltaCh, hDeltaDis]
          · intro j _ hjNot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjNot
            exact hDeltaIdle j hjNot.1 hjNot.2
        rw [hTwoSum, add_zero]
        exact ⟨hS.eMin_le_eInit, hS.eInit_le_eMax⟩

/-- **Horizon-uncertainty myopic charging preference reversal**: suppose period `kLate` has a
strictly lower expected price than an earlier period `kEarly`
(`expectedPrice pi lam kLate < expectedPrice pi lam kEarly`), while `kLate` carries strictly larger
tail price risk (`scenarioCVaR α pi (lam · kEarly) < scenarioCVaR α pi (lam · kLate)`). Then for
any positive charging power `0 < p` discharged at `kPeak` (`kEarly ≠ kPeak`, `kLate ≠ kPeak`):
1. Under risk neutrality (`β = 0`), charging at the lower-mean later period `kLate` achieves
   strictly higher `expectedProfit` and strictly lower `reducedRASSObj` than charging at `kEarly`;
2. For every risk-aversion weight `β` above the mean-to-CVaR trade-off threshold, charging at the
   higher-mean near-term period `kEarly` achieves **strictly lower** `reducedRASSObj` than charging
   at `kLate`. -/
theorem myopic_charging_preference_reversal {K : ℕ} {Ω : Type*} [Fintype Ω]
    {kEarly kLate kPeak : Fin K} {α p : ℝ} {pi : Ω → ℝ} {lam : Ω → Fin K → ℝ} (eta : ℝ)
    (hEarlyPeak : kEarly ≠ kPeak) (hLatePeak : kLate ≠ kPeak)
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hp : 0 < p)
    (hMean : expectedPrice pi lam kLate < expectedPrice pi lam kEarly)
    (hRisk : scenarioCVaR α pi (fun ω ↦ lam ω kEarly) <
      scenarioCVaR α pi (fun ω ↦ lam ω kLate)) :
    (expectedProfit pi lam (singleCycleCharge K kEarly p)
        (singleCycleDischarge K kPeak eta p) <
      expectedProfit pi lam (singleCycleCharge K kLate p)
        (singleCycleDischarge K kPeak eta p) ∧
      reducedRASSObj α 0 pi lam (singleCycleCharge K kLate p)
        (singleCycleDischarge K kPeak eta p) <
      reducedRASSObj α 0 pi lam (singleCycleCharge K kEarly p)
        (singleCycleDischarge K kPeak eta p)) ∧
    ∀ β : ℝ,
      (expectedPrice pi lam kEarly - expectedPrice pi lam kLate) /
        (scenarioCVaR α pi (fun ω ↦ lam ω kLate) -
          scenarioCVaR α pi (fun ω ↦ lam ω kEarly)) < β →
        reducedRASSObj α β pi lam (singleCycleCharge K kEarly p)
          (singleCycleDischarge K kPeak eta p) <
        reducedRASSObj α β pi lam (singleCycleCharge K kLate p)
          (singleCycleDischarge K kPeak eta p) := by
  refine ⟨⟨?_, ?_⟩, fun β hβ ↦ ?_⟩
  · rw [expectedProfit_singleCycle pi lam hEarlyPeak eta p,
      expectedProfit_singleCycle pi lam hLatePeak eta p]
    have hDiff : 0 < (expectedPrice pi lam kEarly - expectedPrice pi lam kLate) * p :=
      mul_pos (sub_pos.mpr hMean) hp
    linarith
  · rw [reducedRASSObj_zero_beta, reducedRASSObj_zero_beta,
      expectedProfit_singleCycle pi lam hEarlyPeak eta p,
      expectedProfit_singleCycle pi lam hLatePeak eta p]
    have hDiff : 0 < (expectedPrice pi lam kEarly - expectedPrice pi lam kLate) * p :=
      mul_pos (sub_pos.mpr hMean) hp
    linarith
  · rw [reducedRASSObj_singleCycle hpi hα hp.le lam hEarlyPeak eta,
      reducedRASSObj_singleCycle hpi hα hp.le lam hLatePeak eta]
    have hRiskPos : 0 < scenarioCVaR α pi (fun ω ↦ lam ω kLate) -
        scenarioCVaR α pi (fun ω ↦ lam ω kEarly) :=
      sub_pos.mpr hRisk
    have hRate : expectedPrice pi lam kEarly - expectedPrice pi lam kLate <
        β * (scenarioCVaR α pi (fun ω ↦ lam ω kLate) -
          scenarioCVaR α pi (fun ω ↦ lam ω kEarly)) :=
      (div_lt_iff₀ hRiskPos).mp hβ
    have hProd : 0 < (β * (scenarioCVaR α pi (fun ω ↦ lam ω kLate) -
          scenarioCVaR α pi (fun ω ↦ lam ω kEarly)) -
        (expectedPrice pi lam kEarly - expectedPrice pi lam kLate)) * p :=
      mul_pos (sub_pos.mpr hRate) hp
    linarith

end MyopicChargingPreferenceReversal

/-! ### 4. Concrete Case Study I & Case Study II global-optimizer benchmarks -/

section CaseStudyBenchmarks

private lemma zero_mean_spike_error :
    ∑ ω : Fin 20, Optimization.uniformWeights (Fin 20) ω *
      (if ω = (0 : Fin 20) then (760 : ℝ) else -40) = 0 := by
  have hCompl : (Finset.univ.erase (0 : Fin 20)).card = 19 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 20))]
  have hRest : ∑ ω ∈ Finset.univ.erase (0 : Fin 20),
      Optimization.uniformWeights (Fin 20) ω * (if ω = 0 then (760 : ℝ) else -40) =
      ∑ _ω ∈ Finset.univ.erase (0 : Fin 20), (20 : ℝ)⁻¹ * (-40) := by
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    simp [Optimization.uniformWeights_apply, Finset.ne_of_mem_erase hω]
  rw [hRest, Finset.sum_const, hCompl, nsmul_eq_mul]
  simp [Optimization.uniformWeights_apply]
  norm_num

/-- Representative four-period Victorian pre-dispatch price profile `![100, 60, 60, 300]`
(A$/MWh): moderate initial price (`100`), mid-horizon price troughs (`60`, `60`), and scarcity peak
(`300`). -/
def vicPreDispatch : Fin 4 → ℝ :=
  ![100, 60, 60, 300]

/-- Definitional equality for `vicPreDispatch`. -/
lemma vicPreDispatch_def :
    vicPreDispatch = ![100, 60, 60, 300] := by
  rfl

/-- Pointwise evaluation of `vicPreDispatch`. -/
@[simp, grind =]
lemma vicPreDispatch_apply (k : Fin 4) :
    vicPreDispatch k = (![100, 60, 60, 300] : Fin 4 → ℝ) k := by
  rfl

/-- Twenty-scenario zero-mean Victorian forecast-error profile on `Fin 20 × Fin 4`: accurate
near-term forecast at period `0` and horizon tail spike (`+760` in scenario `0`, `-40` in the
remaining `19` scenarios) during the mid-horizon troughs `k = 1, 2`. -/
def vicForecastError (ω : Fin 20) (k : Fin 4) : ℝ :=
  if k = 1 ∨ k = 2 then (if ω = 0 then 760 else -40) else 0

/-- Function-level definitional equality for `vicForecastError`. -/
lemma vicForecastError_def :
    vicForecastError =
      fun (ω : Fin 20) (k : Fin 4) ↦
        if k = 1 ∨ k = 2 then (if ω = 0 then 760 else -40) else 0 := by
  rfl

/-- Pointwise evaluation of `vicForecastError`. -/
@[simp, grind =]
lemma vicForecastError_apply (ω : Fin 20) (k : Fin 4) :
    vicForecastError ω k =
      if k = 1 ∨ k = 2 then (if ω = 0 then 760 else -40) else 0 := by
  rfl

/-- Scenario energy prices `λ^ω_k = λ̄_k + ε^ω_k` for the Victorian Big Battery benchmark. -/
def vicScenarioPrices (ω : Fin 20) (k : Fin 4) : ℝ :=
  scenarioPrice vicPreDispatch vicForecastError ω k

/-- Function-level definitional equality for `vicScenarioPrices`. -/
lemma vicScenarioPrices_def :
    vicScenarioPrices = scenarioPrice vicPreDispatch vicForecastError := by
  rfl

/-- Pointwise evaluation of `vicScenarioPrices`. -/
@[simp, grind =]
lemma vicScenarioPrices_apply (ω : Fin 20) (k : Fin 4) :
    vicScenarioPrices ω k = vicPreDispatch k + vicForecastError ω k :=
  scenarioPrice_apply vicPreDispatch vicForecastError ω k

/-- **Case Study I global-optimizer theorem (Victorian Big Battery myopic dispatch and scarcity
shortfall)**: on `victorianBigBattery 0` at confidence level `α = 95 / 100` under `20` equiprobable
scenarios `vicScenarioPrices`:
1. Scenario prices are nonnegative (`0 ≤ vicScenarioPrices`), forecast errors have zero mean in
   every period, and `expectedPrice` coincides with `vicPreDispatch`;
2. Every risk-neutral (`β = 0`) `RASS` optimizer `x₀` waits until the price troughs (`x₀.pC 0 = 0`,
   `x₀.pC 1 + x₀.pC 2 = 120000 / 289`), discharges at the full `300` MW limit during the scarcity
   peak (`x₀.pD 3 = 300`), and earns `expectedProfit = 18810000 / 289`;
3. Every risk-averse (`β = 4 / 10`) `RASS` optimizer `x₁` charges at the full `300` MW limit right
   at period `0` (`x₁.pC 0 = 300`), stores zero energy during the troughs (`x₁.pC 1 = 0 ∧
   x₁.pC 2 = 0`), discharges only `867 / 4` MW during the scarcity peak (`x₁.pD 3 = 867 / 4 < 300`,
   an `83.25` MW scarcity shortfall), and earns strictly lower expected profit `35025`. -/
theorem victorianBigBattery_myopic_dispatch_and_scarcity_shortfall :
    let pi := Optimization.uniformWeights (Fin 20)
    (0 ≤ vicScenarioPrices ∧
      (∀ k : Fin 4, ∑ ω : Fin 20, pi ω * vicForecastError ω k = 0) ∧
      expectedPrice pi vicScenarioPrices = vicPreDispatch) ∧
    (∀ x₀ : RASSSchedule 4 (Fin 20),
      IsRASSOptimal (victorianBigBattery 0) (95 / 100) 0 pi vicScenarioPrices x₀ →
        x₀.pC 0 = 0 ∧
        x₀.pC 1 + x₀.pC 2 = 120000 / 289 ∧
        x₀.pD 3 = 300 ∧
        expectedProfit pi vicScenarioPrices x₀.pC x₀.pD = 18810000 / 289) ∧
    (∀ x₁ : RASSSchedule 4 (Fin 20),
      IsRASSOptimal (victorianBigBattery 0) (95 / 100) (4 / 10) pi vicScenarioPrices x₁ →
        x₁.pC 0 = 300 ∧
        (x₁.pC 1 = 0 ∧ x₁.pC 2 = 0) ∧
        x₁.pD 3 = 867 / 4 ∧
        expectedProfit pi vicScenarioPrices x₁.pC x₁.pD = 35025) := by
  intro pi
  have hS : IsAdmissibleStorage (victorianBigBattery 0) :=
    isAdmissibleStorage_victorianBigBattery le_rfl (by norm_num)
  have hpi : Optimization.IsProbWeights pi :=
    Optimization.isProbWeights_uniformWeights (Fin 20)
  have hα : (95 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hNonneg : 0 ≤ vicScenarioPrices := by
    intro ω k
    rw [Pi.zero_apply, vicScenarioPrices_apply, vicPreDispatch_apply, vicForecastError_apply]
    fin_cases k <;> by_cases hω : ω = 0 <;> simp [hω] <;> norm_num
  have hMean : ∀ k : Fin 4, ∑ ω : Fin 20, pi ω * vicForecastError ω k = 0 := by
    intro k
    fin_cases k
    · simp [vicForecastError_apply]
    · simpa [pi, vicForecastError_apply] using zero_mean_spike_error
    · simpa [pi, vicForecastError_apply] using zero_mean_spike_error
    · simp [vicForecastError_apply]
  have hExpPrice : expectedPrice pi vicScenarioPrices = vicPreDispatch := by
    rw [vicScenarioPrices_def]
    exact expectedPrice_scenarioPrice_of_zero_mean hpi vicPreDispatch vicForecastError hMean
  have hProfFormula : ∀ pC pD : Fin 4 → ℝ,
      expectedProfit pi vicScenarioPrices pC pD =
        100 * (pD 0 - pC 0) + 60 * (pD 1 - pC 1) + 60 * (pD 2 - pC 2) + 300 * (pD 3 - pC 3) := by
    intro pC pD
    rw [expectedProfit_eq_sum_expectedPrice, hExpPrice, Fin.sum_univ_four]
    simp only [vicPreDispatch_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hFeasBounds : ∀ pC pD u e : Fin 4 → ℝ,
      IsStorageFeasible (victorianBigBattery 0) pC pD u e →
        0 ≤ pC 0 ∧ pC 0 ≤ 300 ∧ 0 ≤ pC 1 ∧ 0 ≤ pC 2 ∧ 0 ≤ pC 3 ∧
        0 ≤ pD 0 ∧ 0 ≤ pD 1 ∧ 0 ≤ pD 2 ∧ 0 ≤ pD 3 ∧ pD 3 ≤ 300 ∧
        pD 0 ≤ (289 / 400) * pC 0 ∧
        pD 0 + pD 1 + pD 2 + pD 3 ≤ (289 / 400) * (pC 0 + pC 1 + pC 2 + pC 3) := by
    intro pC pD u e hF
    have hBal0 := hF.initialBalance.eq_at_zero 0 rfl
    have hE0Min := hF.eMin_le 0
    simp only [victorianBigBattery_eInit, victorianBigBattery_eta, victorianBigBattery_kappa,
      victorianBigBattery_eMin] at hBal0 hE0Min
    have hpD0Le : pD 0 ≤ (289 / 400) * pC 0 := by linarith
    have hCons := sum_pDischarge_le_eta_sq_mul_sum_pCharge hS (by simp) hF
    rw [Fin.sum_univ_four, Fin.sum_univ_four, victorianBigBattery_eta] at hCons
    refine ⟨hF.pCharge_nonneg 0,
      by simpa using hF.pCharge_le_max hS.pChargeMax_nonneg 0,
      hF.pCharge_nonneg 1, hF.pCharge_nonneg 2, hF.pCharge_nonneg 3,
      hF.pDischarge_nonneg 0, hF.pDischarge_nonneg 1, hF.pDischarge_nonneg 2,
      hF.pDischarge_nonneg 3,
      by simpa using hF.pDischarge_le_max hS.pDischargeMax_nonneg 3,
      hpD0Le, by linarith⟩
  refine ⟨⟨hNonneg, hMean, hExpPrice⟩, ?_, ?_⟩
  · intro x₀ hOpt₀
    let pC0W : Fin 4 → ℝ := ![0, 60000 / 289, 60000 / 289, 0]
    let pD0W : Fin 4 → ℝ := ![0, 0, 0, 300]
    let u0W : Fin 4 → ℝ := ![0, 0, 0, 1]
    let e0W : Fin 4 → ℝ := ![0, 1500 / 17, 3000 / 17, 0]
    have hFeas0W : IsStorageFeasible (victorianBigBattery 0) pC0W pD0W u0W e0W := by
      rw [isStorageFeasible_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [isPowerLimitFeasible_iff]
        intro k
        fin_cases k <;> simp [pC0W, pD0W, u0W] <;> norm_num
      · rw [isBinaryPowerNonneg_iff, PaperLib.UnitCommitment.isBinaryVec_iff]
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · fin_cases k <;> simp [u0W]
        · fin_cases k <;> simp [pC0W] <;> norm_num
        · fin_cases k <;> simp [pD0W]
      · rw [isInitialEnergyBalance_iff]
        intro k hk
        have hk0 : k = 0 := Fin.ext hk
        subst hk0
        simp [pC0W, pD0W, e0W]
      · rw [isStepEnergyBalance_iff]
        intro k hk
        fin_cases k
        · simp at hk
        · simp [pC0W, pD0W, e0W]; norm_num
        · simp [pC0W, pD0W, e0W]; norm_num
        · simp [pC0W, pD0W, e0W]; norm_num
      · rw [isEnergyBounded_iff]
        intro k
        fin_cases k <;> simp [e0W] <;> norm_num
    have hMax₀ := (isRASSOptimal_zero_beta_iff_max_expectedProfit.mp hOpt₀).2
      pC0W pD0W u0W e0W hFeas0W
    have hProfW : expectedProfit pi vicScenarioPrices pC0W pD0W = 18810000 / 289 := by
      rw [hProfFormula]
      simp only [pC0W, pD0W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    rw [hProfW] at hMax₀
    obtain ⟨hc0, _, hc1, hc2, hc3, hd0, hd1, hd2, _, hd3Max, hd0Le, hCons⟩ :=
      hFeasBounds x₀.pC x₀.pD x₀.u x₀.e hOpt₀.storageFeasible
    have hProfX := hProfFormula x₀.pC x₀.pD
    have hDecomp : 18810000 / 289 - expectedProfit pi vicScenarioPrices x₀.pC x₀.pD =
        (62700 / 289) * (300 - x₀.pD 3) +
          (24000 / 289) *
            ((289 / 400) * (x₀.pC 0 + x₀.pC 1 + x₀.pC 2 + x₀.pC 3) -
              (x₀.pD 0 + x₀.pD 1 + x₀.pD 2 + x₀.pD 3)) +
          (6000 / 289) * ((289 / 400) * x₀.pC 0 - x₀.pD 0) +
          25 * x₀.pC 0 + 240 * x₀.pC 3 +
          (1100 / 289) * x₀.pD 0 + (6660 / 289) * (x₀.pD 1 + x₀.pD 2) := by
      rw [hProfX]
      ring
    have hTerm1 : 0 ≤ (62700 / 289) * (300 - x₀.pD 3) := by linarith
    have hTerm2 : 0 ≤ (24000 / 289) *
        ((289 / 400) * (x₀.pC 0 + x₀.pC 1 + x₀.pC 2 + x₀.pC 3) -
          (x₀.pD 0 + x₀.pD 1 + x₀.pD 2 + x₀.pD 3)) := by linarith
    have hTerm3 : 0 ≤ (6000 / 289) * ((289 / 400) * x₀.pC 0 - x₀.pD 0) := by linarith
    have hTerm5 : 0 ≤ (1100 / 289) * x₀.pD 0 := by linarith
    have hTerm6 : 0 ≤ (6660 / 289) * (x₀.pD 1 + x₀.pD 2) := by linarith
    have hpC0Eq : x₀.pC 0 = 0 := by linarith
    have hpC3Eq : x₀.pC 3 = 0 := by linarith
    have hpD0Eq : x₀.pD 0 = 0 := by linarith
    have hpD12Eq : x₀.pD 1 + x₀.pD 2 = 0 := by linarith
    have hpD3Eq : x₀.pD 3 = 300 := by linarith
    have hConsTight : (289 / 400) * (x₀.pC 0 + x₀.pC 1 + x₀.pC 2 + x₀.pC 3) =
        x₀.pD 0 + x₀.pD 1 + x₀.pD 2 + x₀.pD 3 := by linarith
    have hpC12Eq : x₀.pC 1 + x₀.pC 2 = 120000 / 289 := by linarith
    have hProfEq : expectedProfit pi vicScenarioPrices x₀.pC x₀.pD = 18810000 / 289 := by
      linarith
    exact ⟨hpC0Eq, hpC12Eq, hpD3Eq, hProfEq⟩
  · intro x₁ hOpt₁
    have hβ : (0 : ℝ) ≤ 4 / 10 := by norm_num
    let pC1W : Fin 4 → ℝ := singleCycleCharge 4 0 300
    let pD1W : Fin 4 → ℝ := singleCycleDischarge 4 3 (victorianBigBattery 0).eta 300
    have hFeas1W := isStorageFeasible_singleCycle (kCh := (0 : Fin 4)) (kPeak := (3 : Fin 4))
      (p := 300) hS (by decide) (by norm_num) (by simp) (by simp; norm_num) (by simp; norm_num)
    have hRedOpt₁ := hOpt₁.reducedOptimal hpi hα hβ
    have hCmp := hRedOpt₁.le hFeas1W
    have hPrice0Const : (fun ω : Fin 20 ↦ vicScenarioPrices ω 0) = fun _ ↦ 100 := by
      ext ω
      simp [vicScenarioPrices_apply, vicPreDispatch_apply, vicForecastError_apply]
    have hRed1W : reducedRASSObj (95 / 100) (4 / 10) pi vicScenarioPrices pC1W pD1W =
        -23025 := by
      rw [reducedRASSObj_singleCycle hpi hα (by norm_num) vicScenarioPrices (by decide)
          (victorianBigBattery 0).eta,
        hExpPrice, hPrice0Const, scenarioCVaR_const hpi hα 100, victorianBigBattery_eta]
      simp only [vicPreDispatch_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num
    rw [hRed1W] at hCmp
    have hω0 : 1 - (95 / 100 : ℝ) ≤ pi 0 := by
      simp [pi, Optimization.uniformWeights_apply]
      norm_num
    have hTailBound : 100 * x₁.pC 0 + 820 * (x₁.pC 1 + x₁.pC 2) + 300 * x₁.pC 3 ≤
        scenarioCVaR (95 / 100) pi (scenarioChargingCost vicScenarioPrices x₁.pC) := by
      have hScen0 : scenarioChargingCost vicScenarioPrices x₁.pC 0 =
          100 * x₁.pC 0 + 820 * (x₁.pC 1 + x₁.pC 2) + 300 * x₁.pC 3 := by
        rw [scenarioChargingCost_apply, Fin.sum_univ_four]
        simp only [vicScenarioPrices_apply, vicPreDispatch_apply, vicForecastError_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
        norm_num
        ring
      rw [← hScen0]
      exact le_scenarioCVaR_of_one_sub_le hpi hα hω0
        (scenarioChargingCost vicScenarioPrices x₁.pC)
    obtain ⟨_, hc0Max, hc1, hc2, hc3, hd0, hd1, hd2, _, _, _, hCons⟩ :=
      hFeasBounds x₁.pC x₁.pD x₁.u x₁.e hOpt₁.storageFeasible
    have hRedX := reducedRASSObj_apply (95 / 100) (4 / 10) pi vicScenarioPrices x₁.pC x₁.pD
    rw [hProfFormula] at hRedX
    have hLowerDecomp : reducedRASSObj (95 / 100) (4 / 10) pi vicScenarioPrices x₁.pC x₁.pD -
        (-23025) =
        (4 / 10) * (scenarioCVaR (95 / 100) pi (scenarioChargingCost vicScenarioPrices x₁.pC) -
          (100 * x₁.pC 0 + 820 * (x₁.pC 1 + x₁.pC 2) + 300 * x₁.pC 3)) +
        (307 / 4) * (300 - x₁.pC 0) +
        300 * ((289 / 400) * (x₁.pC 0 + x₁.pC 1 + x₁.pC 2 + x₁.pC 3) -
          (x₁.pD 0 + x₁.pD 1 + x₁.pD 2 + x₁.pD 3)) +
        (685 / 4) * (x₁.pC 1 + x₁.pC 2) + (813 / 4) * x₁.pC 3 +
        200 * x₁.pD 0 + 240 * (x₁.pD 1 + x₁.pD 2) := by
      rw [hRedX]
      ring
    have hGap0 : 0 ≤ (4 / 10) *
        (scenarioCVaR (95 / 100) pi (scenarioChargingCost vicScenarioPrices x₁.pC) -
          (100 * x₁.pC 0 + 820 * (x₁.pC 1 + x₁.pC 2) + 300 * x₁.pC 3)) := by linarith
    have hGap1 : 0 ≤ (307 / 4) * (300 - x₁.pC 0) := by linarith
    have hGap2 : 0 ≤ 300 * ((289 / 400) * (x₁.pC 0 + x₁.pC 1 + x₁.pC 2 + x₁.pC 3) -
        (x₁.pD 0 + x₁.pD 1 + x₁.pD 2 + x₁.pD 3)) := by linarith
    have hGap3 : 0 ≤ (685 / 4) * (x₁.pC 1 + x₁.pC 2) := by linarith
    have hGap4 : 0 ≤ (813 / 4) * x₁.pC 3 := by linarith
    have hpC0Eq : x₁.pC 0 = 300 := by linarith
    have hpC1Eq : x₁.pC 1 = 0 := by linarith
    have hpC2Eq : x₁.pC 2 = 0 := by linarith
    have hpC3Eq : x₁.pC 3 = 0 := by linarith
    have hpD0Eq : x₁.pD 0 = 0 := by linarith
    have hpD1Eq : x₁.pD 1 = 0 := by linarith
    have hpD2Eq : x₁.pD 2 = 0 := by linarith
    have hConsTight : (289 / 400) * (x₁.pC 0 + x₁.pC 1 + x₁.pC 2 + x₁.pC 3) =
        x₁.pD 0 + x₁.pD 1 + x₁.pD 2 + x₁.pD 3 := by linarith
    have hpD3Eq : x₁.pD 3 = 867 / 4 := by linarith
    have hProfEq : expectedProfit pi vicScenarioPrices x₁.pC x₁.pD = 35025 := by
      rw [hProfFormula, hpC0Eq, hpC1Eq, hpC2Eq, hpC3Eq, hpD0Eq, hpD1Eq, hpD2Eq, hpD3Eq]
      norm_num
    exact ⟨hpC0Eq, ⟨hpC1Eq, hpC2Eq⟩, hpD3Eq, hProfEq⟩

/-- Representative two-period South Australian ESCRI pre-dispatch price profile `![100, 200]`
(A$/MWh). -/
def escriPreDispatch : Fin 2 → ℝ :=
  ![100, 200]

/-- Definitional equality for `escriPreDispatch`. -/
lemma escriPreDispatch_def :
    escriPreDispatch = ![100, 200] := by
  rfl

/-- Pointwise evaluation of `escriPreDispatch`. -/
@[simp, grind =]
lemma escriPreDispatch_apply (k : Fin 2) :
    escriPreDispatch k = (![100, 200] : Fin 2 → ℝ) k := by
  rfl

/-- Twenty-scenario zero-mean ESCRI forecast-error profile on `Fin 20 × Fin 2` with tail charging
price spike (`+760` in scenario `0`, `-40` in the remaining `19` scenarios) at `k = 0`. -/
def escriForecastError (ω : Fin 20) (k : Fin 2) : ℝ :=
  if k = 0 then (if ω = 0 then 760 else -40) else 0

/-- Function-level definitional equality for `escriForecastError`. -/
lemma escriForecastError_def :
    escriForecastError =
      fun (ω : Fin 20) (k : Fin 2) ↦
        if k = 0 then (if ω = 0 then 760 else -40) else 0 := by
  rfl

/-- Pointwise evaluation of `escriForecastError`. -/
@[simp, grind =]
lemma escriForecastError_apply (ω : Fin 20) (k : Fin 2) :
    escriForecastError ω k =
      if k = 0 then (if ω = 0 then 760 else -40) else 0 := by
  rfl

/-- Scenario energy prices `λ^ω_k = λ̄_k + ε^ω_k` for the ESCRI South Australia benchmark. -/
def escriScenarioPrices (ω : Fin 20) (k : Fin 2) : ℝ :=
  scenarioPrice escriPreDispatch escriForecastError ω k

/-- Function-level definitional equality for `escriScenarioPrices`. -/
lemma escriScenarioPrices_def :
    escriScenarioPrices = scenarioPrice escriPreDispatch escriForecastError := by
  rfl

/-- Pointwise evaluation of `escriScenarioPrices`. -/
@[simp, grind =]
lemma escriScenarioPrices_apply (ω : Fin 20) (k : Fin 2) :
    escriScenarioPrices ω k = escriPreDispatch k + escriForecastError ω k :=
  scenarioPrice_apply escriPreDispatch escriForecastError ω k

/-- **Case Study II global-optimizer theorem (ESCRI capacity scaling under risk neutrality vs
complete capacity plateau under high risk aversion)**: on `escriBattery 0` at confidence level
`α = 95 / 100` under `20` equiprobable scenarios `escriScenarioPrices`:
1. Scenario prices are nonnegative (`0 ≤ escriScenarioPrices`) and forecast errors have zero mean
   in every period;
2. At `β = 0` (risk-neutral), for any capacities `0 ≤ eM₁ < eM₂ ≤ 51 / 4` (covering the `4`, `8`,
   and `12` MWh steps of Case Study II), every `RASS` optimizer on `(escriBattery 0).withMaxEnergy
   eM₂` achieves strictly higher `expectedProfit` than every `RASS` optimizer on
   `(escriBattery 0).withMaxEnergy eM₁`;
3. At `β = 1 / 2` (high risk aversion), for **every** capacity `eM ≥ 0` (covering all `4, 8, 12,
   16, 20, 24` MWh in Case Study II), `rassOptVal = 0` and every `RASS` optimizer remains completely
   idle (`pC = 0`, `pD = 0`, `expectedProfit = 0`). -/
theorem escriBattery_capacity_scaling_vs_plateau :
    let pi := Optimization.uniformWeights (Fin 20)
    (0 ≤ escriScenarioPrices ∧
      ∀ k : Fin 2, ∑ ω : Fin 20, pi ω * escriForecastError ω k = 0) ∧
    (∀ {eM₁ eM₂ : ℝ} {x₁ x₂ : RASSSchedule 2 (Fin 20)},
      0 ≤ eM₁ → eM₁ < eM₂ → eM₂ ≤ 51 / 4 →
      IsRASSOptimal ((escriBattery 0).withMaxEnergy eM₁) (95 / 100) 0 pi escriScenarioPrices x₁ →
      IsRASSOptimal ((escriBattery 0).withMaxEnergy eM₂) (95 / 100) 0 pi escriScenarioPrices x₂ →
        expectedProfit pi escriScenarioPrices x₁.pC x₁.pD <
          expectedProfit pi escriScenarioPrices x₂.pC x₂.pD) ∧
    (∀ {eM : ℝ}, 0 ≤ eM →
      rassOptVal ((escriBattery 0).withMaxEnergy eM) (95 / 100) (1 / 2) pi
        escriScenarioPrices = 0 ∧
      ∀ xStar : RASSSchedule 2 (Fin 20),
        IsRASSOptimal ((escriBattery 0).withMaxEnergy eM) (95 / 100) (1 / 2) pi
          escriScenarioPrices xStar →
          xStar.pC = 0 ∧ xStar.pD = 0 ∧
            expectedProfit pi escriScenarioPrices xStar.pC xStar.pD = 0) := by
  intro pi
  have hS : IsAdmissibleStorage (escriBattery 0) :=
    isAdmissibleStorage_escriBattery le_rfl (by norm_num)
  have hpi : Optimization.IsProbWeights pi :=
    Optimization.isProbWeights_uniformWeights (Fin 20)
  have hα : (95 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hNonneg : 0 ≤ escriScenarioPrices := by
    intro ω k
    rw [Pi.zero_apply, escriScenarioPrices_apply, escriPreDispatch_apply, escriForecastError_apply]
    fin_cases k <;> by_cases hω : ω = 0 <;> simp [hω] <;> norm_num
  have hMean : ∀ k : Fin 2, ∑ ω : Fin 20, pi ω * escriForecastError ω k = 0 := by
    intro k
    fin_cases k
    · simpa [pi, escriForecastError_apply] using zero_mean_spike_error
    · simp [escriForecastError_apply]
  have hExpPrice : expectedPrice pi escriScenarioPrices = escriPreDispatch := by
    rw [escriScenarioPrices_def]
    exact expectedPrice_scenarioPrice_of_zero_mean hpi escriPreDispatch escriForecastError hMean
  refine ⟨⟨hNonneg, hMean⟩, ?_, ?_⟩
  · intro eM₁ eM₂ x₁ x₂ heM₁ heLt heM₂ hOpt₁ hOpt₂
    refine strict_expectedProfit_gain_twoPeriod_zero_beta hS (by simp) hpi hα ?_ ?_
      (by simpa using heM₁) heLt ?_ ?_ hOpt₁ hOpt₂
    · rw [hExpPrice]
      norm_num
    · rw [hExpPrice, escriBattery_eta]
      norm_num
    · simp only [escriBattery_eMin, escriBattery_eta, escriBattery_pChargeMax, escriBattery_kappa]
      linarith
    · simp only [escriBattery_eMin, escriBattery_eta, escriBattery_pDischargeMax,
        escriBattery_kappa]
      linarith
  · intro eM heM
    refine capacity_plateau_of_high_beta (cMax := 200) hS (by simp) hpi hα (by norm_num)
      (by norm_num) ?_ ?_ (by simpa using heM)
    · intro k
      rw [hExpPrice]
      fin_cases k <;> simp [escriPreDispatch_apply]
      norm_num
    · intro k
      rw [hExpPrice, escriBattery_eta]
      fin_cases k <;> simp [escriPreDispatch_apply] <;> norm_num

end CaseStudyBenchmarks

end Papers.arxiv_2212_00209
