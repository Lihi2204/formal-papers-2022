module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Azoulay, Nico Carballal, "Lithium-Ion
   Battery Charging Schedule Optimization to Balance Battery Usage and Degradation",
   arXiv:2205.15440 (v1), https://arxiv.org/abs/2205.15440. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2205_15440.BatteryDegradation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Model, Multi-Objective Scalarization, Pareto Frontier, and Analytical Theorems

Formalization of the nominal and asymmetric-efficiency energy cost models, weighted bi-objective
scalarization, Pareto frontier efficiency and trade-off monotonicity, constant-price analytical
baseline properties, and varied-price arbitrage threshold from Azoulay and Carballal
(*Lithium-Ion Battery Charging Schedule Optimization to Balance Battery Usage and Degradation*,
`arXiv:2205.15440`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Nominal & asymmetric market cost**: `nominalCost`, `nominalCost_const`,
  `nominalCost_eq_zero_of_sum_eq_zero`, `nominalCost_roundTrip_two_eq_zero`, `defaultEfficiency`,
  `stepMarketPower`, `stepMarketPower_eq_affine_max`, `le_stepMarketPower`, `lt_stepMarketPower`,
  `convexOn_stepMarketPower`, `marketCost`, `nominalCost_le_marketCost`,
  `nominalCost_lt_marketCost`, `convexOn_marketCost`, `marketCost_const_eq`,
  `marketCost_const_of_sum_eq_zero`, `marketCost_roundTrip_pos`.
- **Scalarization & Pareto frontier**: `batteryObjVec`, `multiObjective`,
  `multiObjective_eq_weightedObj`, `continuous_multiObjective`,
  `exists_isMinOn_multiObjective_feasibleScheduleSet`,
  `isEfficient_batteryObjVec_of_isMinOn_multiObjective`,
  `isWeaklyEfficient_batteryObjVec_of_isMinOn_multiObjective`,
  `isEfficient_batteryObjVec_of_unique_isMinOn_multiObjective`, `degradation_le_of_isMinOn_lt`,
  `marketCost_le_of_isMinOn_lt`, `pareto_tradeoff_of_isMinOn_lt`.
- **Degradation-only (`w_C = 0`) & constant-price baseline**: `isMinOn_multiObjective_zero_weight`,
  `isMinOn_multiObjective_zero_weight_iff`, `isEfficient_zero_schedule_of_strictMonoOn`,
  `exists_better_schedule_of_exists_pos`, `exists_nonpos_dominating_schedule`,
  `no_charging_optimal_of_const_price_monotone`, `no_charging_optimal_of_const_price`.
- **Cost-only (`w_C = 1`) & varied-price arbitrage**: `marketCost_const_ge_neg_discharge`,
  `marketCost_const_eq_neg_discharge_iff`, `singleStepFullDischarge`, `uniformFullDischarge`,
  `isMinOn_multiObjective_one_const_iff`, `sonyUS18650V3_multiple_global_optima_twelve`,
  `chargeAtThenDischarge`, `arbitrage_neg_marketCost_iff`,
  `totalDegradation_chargeAtThenDischarge`, `sonyUS18650V3_varied_price_arbitrage_witness`.

## Source correspondence

- `Write_Up.tex`, Section "Approach":
  `batteryObjVec`, `multiObjective`, `multiObjective_eq_weightedObj`,
  `exists_isMinOn_multiObjective_feasibleScheduleSet`, `pareto_tradeoff_of_isMinOn_lt`.
- Subsection "Cost Model": `nominalCost`, `defaultEfficiency`, `stepMarketPower`, `marketCost`.
- Subsections "Baseline", "Varied Prices", & Section "Discussion":
  `isMinOn_multiObjective_zero_weight_iff`, `no_charging_optimal_of_const_price`,
  `marketCost_const_eq_neg_discharge_iff`, `sonyUS18650V3_multiple_global_optima_twelve`,
  `chargeAtThenDischarge`, `arbitrage_neg_marketCost_iff`,
  `sonyUS18650V3_varied_price_arbitrage_witness`.

## Formalization Notes

- In Subsection "Cost Model" (`Write_Up.tex` line 186), the cost formula is displayed as
  `C = \sum_t P_t^b \lambda_t` directly in battery power `P_t^b`, while the subsequent paragraph
  introduces the asymmetric grid-battery conversion factor `\eta = 0.95` via
  `P_t^{b,\mathrm{ch}} = \eta P_t^{m,\mathrm{ch}}` and
  `P_t^{b,\mathrm{dis}} \eta = P_t^{m,\mathrm{dis}}` without rewriting the sum in terms of
  `P_t^m`. Evaluated literally on `P_t^b` (`nominalCost`), any round-trip schedule returning to
  the initial SOC under constant prices has zero cost (`nominalCost_eq_zero_of_sum_eq_zero`,
  witnessed by `nominalCost_roundTrip_two_eq_zero`), whereas evaluating the sum on the signed
  market power `P_t^m` (`marketCost`) yields the strictly positive round-trip loss described in
  Sections "Results" and "Discussion" (`marketCost_roundTrip_pos`).
-/

namespace Papers.arxiv_2205_15440

public section

open scoped BigOperators

private lemma sum_eq_add_two_of_zero {T : ℕ} {t₁ t₂ : Fin T} (hne : t₁ ≠ t₂)
    (f : Fin T → ℝ) (hf : ∀ t, t ≠ t₁ → t ≠ t₂ → f t = 0) :
    ∑ t : Fin T, f t = f t₁ + f t₂ := by
  have hs1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ t₁)
  have hs2 := Finset.add_sum_erase (Finset.univ.erase t₁) f
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
  have h0 : ∑ t ∈ (Finset.univ.erase t₁).erase t₂, f t = 0 := Finset.sum_eq_zero fun t ht =>
    hf t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Finset.mem_erase.mp ht).1
  linarith

/-! ### 1. Nominal Battery-Power Cost Model -/

section NominalCost

/-- Nominal direct battery-power cost `∑ t, P t * prices t`. -/
noncomputable def nominalCost {T : ℕ} (prices P : Fin T → ℝ) : ℝ := ∑ t : Fin T, P t * prices t

lemma nominalCost_def {T : ℕ} (prices P : Fin T → ℝ) :
    nominalCost prices P = ∑ t : Fin T, P t * prices t := by rfl

@[simp, grind =] lemma nominalCost_zero_schedule {T : ℕ} (prices : Fin T → ℝ) :
    nominalCost prices (0 : Fin T → ℝ) = 0 := by simp [nominalCost_def]
@[simp, grind =] lemma nominalCost_zero_prices {T : ℕ} (P : Fin T → ℝ) :
    nominalCost (0 : Fin T → ℝ) P = 0 := by simp [nominalCost_def]

/-- Under constant price `pConst`, nominal battery-power cost reduces to `pConst * ∑ t, P t`. -/
theorem nominalCost_const {T : ℕ} (pConst : ℝ) (P : Fin T → ℝ) :
    nominalCost (fun _ => pConst) P = pConst * ∑ t : Fin T, P t := by
  simp only [nominalCost_def, ← Finset.sum_mul]; ring

/-- Any net-zero power schedule incurs zero nominal battery-power cost under constant prices. -/
theorem nominalCost_eq_zero_of_sum_eq_zero {T : ℕ} (pConst : ℝ) {P : Fin T → ℝ}
    (hsum : ∑ t : Fin T, P t = 0) :
    nominalCost (fun _ => pConst) P = 0 := by rw [nominalCost_const, hsum, mul_zero]

/-- Physical feasible two-step round-trip counterexample showing that the literal battery-power
sum `nominalCost` vanishes on `![1, -1]` under any constant price. -/
theorem nominalCost_roundTrip_two_eq_zero (pConst : ℝ) :
    IsScheduleFeasible sonyUS18650V3Params 50 (![1, -1] : Fin 2 → ℝ) ∧
      (![1, -1] : Fin 2 → ℝ) ≠ 0 ∧ ∑ t : Fin 2, (![1, -1] : Fin 2 → ℝ) t = 0 ∧
      nominalCost (fun _ => pConst) (![1, -1] : Fin 2 → ℝ) = 0 := by
  have hfeas : IsScheduleFeasible sonyUS18650V3Params 50 (![1, -1] : Fin 2 → ℝ) := by
    rw [isScheduleFeasible_iff, isPowerFeasible_iff, isSocFeasible_iff]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · fin_cases t <;> norm_num [sonyUS18650V3Params_pMax]
    · fin_cases t
      · dsimp only; rw [socTrajectory_succ,
          show Fin.castSucc ⟨0, by decide⟩ = (0 : Fin 3) from rfl, socTrajectory_zero, socStep_def]
        norm_num
      · dsimp only; rw [socTrajectory_succ,
          show Fin.castSucc ⟨1, by decide⟩ = Fin.succ ⟨0, by decide⟩ from rfl,
          socTrajectory_succ, show Fin.castSucc ⟨0, by decide⟩ = (0 : Fin 3) from rfl,
          socTrajectory_zero, socStep_def, socStep_def]
        norm_num
  have hne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h => by
    have h0 := congrFun h 0; norm_num at h0
  have hsum : ∑ t : Fin 2, (![1, -1] : Fin 2 → ℝ) t = 0 := by simp [Fin.sum_univ_two]
  exact ⟨hfeas, hne, hsum, nominalCost_eq_zero_of_sum_eq_zero pConst hsum⟩

/-- Continuity of `P ↦ nominalCost prices P`. -/
theorem continuous_nominalCost {T : ℕ} (prices : Fin T → ℝ) : Continuous (nominalCost prices) := by
  change Continuous fun P : Fin T → ℝ => nominalCost prices P; simp_rw [nominalCost_def]
  exact continuous_finsetSum _ fun t _ => (continuous_apply t).mul continuous_const

end NominalCost

/-! ### 2. Asymmetric Market-Battery Conversion Efficiency and Cost -/

section MarketCost

/-- Default conversion efficiency parameter `η = 0.95` used in the cost model. -/
noncomputable def defaultEfficiency : ℝ := 95 / 100

@[grind =] lemma defaultEfficiency_def : defaultEfficiency = 95 / 100 := by rfl
lemma defaultEfficiency_pos : 0 < defaultEfficiency := by rw [defaultEfficiency_def]; norm_num
lemma defaultEfficiency_lt_one : defaultEfficiency < 1 := by rw [defaultEfficiency_def]; norm_num
lemma defaultEfficiency_mem_Ioo : defaultEfficiency ∈ Set.Ioo 0 1 :=
  ⟨defaultEfficiency_pos, defaultEfficiency_lt_one⟩

/-- Signed market power `P_t^m` corresponding to battery power `p = P_t^b` under conversion
efficiency `η`: `p / η` when charging (`p ≥ 0`) and `η * p` when discharging (`p < 0`). -/
noncomputable def stepMarketPower (η p : ℝ) : ℝ := if 0 ≤ p then p / η else η * p

lemma stepMarketPower_def (η p : ℝ) :
    stepMarketPower η p = if 0 ≤ p then p / η else η * p := by rfl
lemma stepMarketPower_of_nonneg (η : ℝ) {p : ℝ} (hp : 0 ≤ p) : stepMarketPower η p = p / η := by
  rw [stepMarketPower_def]; split_ifs; rfl
lemma stepMarketPower_of_neg (η : ℝ) {p : ℝ} (hp : p < 0) : stepMarketPower η p = η * p := by
  rw [stepMarketPower_def]; split_ifs with h
  · exact absurd h hp.not_ge
  · rfl
@[simp, grind =] lemma stepMarketPower_zero (η : ℝ) : stepMarketPower η 0 = 0 := by
  simp [stepMarketPower_def]
@[simp, grind =] lemma stepMarketPower_one (p : ℝ) : stepMarketPower 1 p = p := by
  rw [stepMarketPower_def]; split_ifs <;> ring

/-- Exact affine-plus-hinge decomposition `stepMarketPower η p = η * p + (1 / η - η) * max p 0`,
valid unconditionally for all `η, p : ℝ`. -/
theorem stepMarketPower_eq_affine_max (η p : ℝ) :
    stepMarketPower η p = η * p + (1 / η - η) * max p 0 := by
  rw [stepMarketPower_def]; split_ifs with hp
  · rw [max_eq_left hp]; ring
  · rw [max_eq_right (le_of_not_ge hp)]; ring

lemma stepMarketPower_nonneg_iff {η : ℝ} (hη : 0 < η) (p : ℝ) :
    0 ≤ stepMarketPower η p ↔ 0 ≤ p := by
  rw [stepMarketPower_def]; split_ifs with hp
  · exact ⟨fun _ => hp, fun _ => div_nonneg hp hη.le⟩
  · exact ⟨fun h => absurd ((mul_nonneg_iff_of_pos_left hη).mp h) hp, fun h => absurd h hp⟩

/-- For `0 < η ≤ 1`, signed market power is always at least battery power: `p ≤ P^m(p)`. -/
theorem le_stepMarketPower {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (p : ℝ) :
    p ≤ stepMarketPower η p := by
  rw [stepMarketPower_def]; split_ifs with hp
  · exact le_div_self hp hη0 hη1
  · have := mul_le_mul_of_nonneg_right hη1 (neg_pos.mpr (lt_of_not_ge hp)).le; linarith

/-- For `0 < η < 1` and `p ≠ 0`, signed market power strictly exceeds battery power. -/
theorem lt_stepMarketPower {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {p : ℝ} (hp : p ≠ 0) :
    p < stepMarketPower η p := by
  rw [stepMarketPower_def]; split_ifs with h0
  · exact (lt_div_iff₀ hη0).mpr (by nlinarith [lt_of_le_of_ne h0 hp.symm])
  · have := mul_lt_mul_of_pos_right hη1 (neg_pos.mpr (lt_of_not_ge h0)); linarith

/-- For `0 < η`, `stepMarketPower η` is strictly increasing on `ℝ`. -/
theorem strictMono_stepMarketPower {η : ℝ} (hη : 0 < η) : StrictMono (stepMarketPower η) := by
  intro a b hab; rw [stepMarketPower_def, stepMarketPower_def]; split_ifs with ha hb hb
  · exact div_lt_div_of_pos_right hab hη
  · exfalso; linarith
  · linarith [mul_neg_of_pos_of_neg hη (lt_of_not_ge ha), div_nonneg hb hη.le]
  · exact mul_lt_mul_of_pos_left hab hη

/-- For `0 < η`, `stepMarketPower η` is monotone on `ℝ`. -/
theorem monotone_stepMarketPower {η : ℝ} (hη : 0 < η) : Monotone (stepMarketPower η) :=
  (strictMono_stepMarketPower hη).monotone

/-- For `0 < η ≤ 1`, `stepMarketPower η` is convex on `ℝ`. -/
theorem convexOn_stepMarketPower {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ConvexOn ℝ Set.univ (stepMarketPower η) := by
  rw [show stepMarketPower η = fun p => η * p + (1 / η - η) * max p 0 from
    funext (stepMarketPower_eq_affine_max η)]
  have hlin : ConvexOn ℝ Set.univ (fun p : ℝ => η * p) := ⟨convex_univ, fun x _ y _ a b _ _ _ => by
    simp only [smul_eq_mul]; linarith [show η * (a * x + b * y) = a * (η * x) + b * (η * y) by
      ring]⟩
  exact hlin.add (((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).smul
    (sub_nonneg.mpr ((le_div_iff₀ hη0).mpr (by nlinarith))))

/-- Continuity of `p ↦ stepMarketPower η p` for every `η : ℝ`. -/
theorem continuous_stepMarketPower (η : ℝ) : Continuous (stepMarketPower η) := by
  rw [show stepMarketPower η = fun p => η * p + (1 / η - η) * max p 0 from
    funext (stepMarketPower_eq_affine_max η)]
  exact (continuous_const.mul continuous_id).add
    (continuous_const.mul (continuous_id.max continuous_const))

/-- Asymmetric market-efficiency cost `∑ t, stepMarketPower η (P t) * prices t`. -/
noncomputable def marketCost (η : ℝ) {T : ℕ} (prices P : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, stepMarketPower η (P t) * prices t

lemma marketCost_def (η : ℝ) {T : ℕ} (prices P : Fin T → ℝ) :
    marketCost η prices P = ∑ t : Fin T, stepMarketPower η (P t) * prices t := by rfl
@[simp, grind =] lemma marketCost_one {T : ℕ} (prices P : Fin T → ℝ) :
    marketCost 1 prices P = nominalCost prices P := by simp [marketCost_def, nominalCost_def]
@[simp, grind =] lemma marketCost_zero_schedule (η : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    marketCost η prices (0 : Fin T → ℝ) = 0 := by simp [marketCost_def]
@[simp, grind =] lemma marketCost_zero_prices (η : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    marketCost η (0 : Fin T → ℝ) P = 0 := by simp [marketCost_def]

/-- For `0 < η ≤ 1` and nonnegative prices, `nominalCost prices P ≤ marketCost η prices P`. -/
theorem nominalCost_le_marketCost {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {T : ℕ}
    {prices : Fin T → ℝ} (hprices : ∀ t, 0 ≤ prices t) (P : Fin T → ℝ) :
    nominalCost prices P ≤ marketCost η prices P := by
  rw [nominalCost_def, marketCost_def]
  exact Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_right (le_stepMarketPower hη0 hη1 (P t)) (hprices t)

/-- For `0 < η < 1`, strictly positive prices, and any nonzero schedule `P ≠ 0`,
`nominalCost prices P < marketCost η prices P`. -/
theorem nominalCost_lt_marketCost {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {T : ℕ}
    {prices : Fin T → ℝ} (hprices : ∀ t, 0 < prices t) {P : Fin T → ℝ} (hP : P ≠ 0) :
    nominalCost prices P < marketCost η prices P := by
  have hex : ∃ t₀ : Fin T, P t₀ ≠ 0 := by by_contra h; push Not at h; exact hP (funext h)
  obtain ⟨t₀, ht₀⟩ := hex; rw [nominalCost_def, marketCost_def]
  exact Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_right
    (le_stepMarketPower hη0 hη1.le (P t)) (hprices t).le) ⟨t₀, Finset.mem_univ t₀,
    mul_lt_mul_of_pos_right (lt_stepMarketPower hη0 hη1 ht₀) (hprices t₀)⟩

/-- For `0 < η ≤ 1` and nonnegative prices, `P ↦ marketCost η prices P` is convex on `Fin T → ℝ`. -/
theorem convexOn_marketCost {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {T : ℕ}
    {prices : Fin T → ℝ} (hprices : ∀ t, 0 ≤ prices t) :
    ConvexOn ℝ Set.univ (marketCost η prices) := by
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab => ?_⟩
  simp only [marketCost_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  calc ∑ t : Fin T, stepMarketPower η (a * P t + b * Q t) * prices t
    _ ≤ ∑ t : Fin T, (a * stepMarketPower η (P t) + b * stepMarketPower η (Q t)) * prices t :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (by
          simpa only [smul_eq_mul] using (convexOn_stepMarketPower hη0 hη1).2
            (Set.mem_univ (P t)) (Set.mem_univ (Q t)) ha hb hab) (hprices t)
    _ = a * ∑ t : Fin T, stepMarketPower η (P t) * prices t +
          b * ∑ t : Fin T, stepMarketPower η (Q t) * prices t := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- Continuity of `P ↦ marketCost η prices P` for arbitrary `η` and `prices`. -/
theorem continuous_marketCost (η : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    Continuous (marketCost η prices) := by
  change Continuous fun P : Fin T → ℝ => marketCost η prices P; simp_rw [marketCost_def]
  exact continuous_finsetSum _ fun t _ =>
    ((continuous_stepMarketPower η).comp (continuous_apply t)).mul continuous_const

/-- Exact constant-price decomposition of `marketCost`:
`pConst * (η * ∑ t, P t + (1 / η - η) * ∑ t, max (P t) 0)`. -/
theorem marketCost_const_eq (η pConst : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    marketCost η (fun _ => pConst) P =
      pConst * (η * ∑ t : Fin T, P t + (1 / η - η) * ∑ t : Fin T, max (P t) 0) := by
  simp only [marketCost_def, stepMarketPower_eq_affine_max, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.mul_sum]; ring

/-- Constant-price round-trip market cost formula when `∑ t, P t = 0`:
`pConst * (1 / η - η) * ∑ t, max (P t) 0`. -/
theorem marketCost_const_of_sum_eq_zero (η pConst : ℝ) {T : ℕ} {P : Fin T → ℝ}
    (hsum : ∑ t : Fin T, P t = 0) :
    marketCost η (fun _ => pConst) P = pConst * (1 / η - η) * ∑ t : Fin T, max (P t) 0 := by
  rw [marketCost_const_eq, hsum, mul_zero, zero_add]; ring

/-- Any nonzero net-zero round-trip schedule (`∑ t, P t = 0`, `P ≠ 0`) incurs strictly positive
market cost under constant positive prices and `0 < η < 1`. -/
theorem marketCost_roundTrip_pos {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp : 0 < pConst)
    {T : ℕ} {P : Fin T → ℝ} (hsum : ∑ t : Fin T, P t = 0) (hP : P ≠ 0) :
    0 < marketCost η (fun _ => pConst) P := by
  rw [marketCost_const_of_sum_eq_zero η pConst hsum]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin T, 0 < P t₀ := by
    by_contra h; push Not at h
    exact hP (funext fun t => (Finset.sum_eq_zero_iff_of_nonpos fun s _ => h s).mp hsum t
      (Finset.mem_univ t))
  have hmax_pos : 0 < ∑ t : Fin T, max (P t) 0 := Finset.sum_pos' (fun t _ => le_max_right (P t) 0)
    ⟨t₀, Finset.mem_univ t₀, by rw [max_eq_left ht₀.le]; exact ht₀⟩
  exact mul_pos (mul_pos hp (sub_pos.mpr ((lt_div_iff₀ hη0).mpr (by nlinarith)))) hmax_pos

/-- Under `0 < η ≤ 1` and `0 ≤ pConst`, any schedule with `0 ≤ ∑ t, P t` has nonnegative
market cost. -/
theorem marketCost_const_nonneg_of_sum_nonneg {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hp : 0 ≤ pConst) {T : ℕ} {P : Fin T → ℝ} (hsum : 0 ≤ ∑ t : Fin T, P t) :
    0 ≤ marketCost η (fun _ => pConst) P := by
  rw [marketCost_const_eq]
  exact mul_nonneg hp (add_nonneg (mul_nonneg hη0.le hsum)
    (mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ hη0).mpr (by nlinarith)))
      (Finset.sum_nonneg fun t _ => le_max_right (P t) 0)))

/-- Under `0 < η < 1` and `0 < pConst`, any nonzero schedule with `0 ≤ ∑ t, P t` has strictly
positive market cost. -/
theorem marketCost_const_pos_of_sum_nonneg {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hp : 0 < pConst) {T : ℕ} {P : Fin T → ℝ} (hsum : 0 ≤ ∑ t : Fin T, P t) (hP : P ≠ 0) :
    0 < marketCost η (fun _ => pConst) P := by
  rw [marketCost_const_eq]
  rcases eq_or_lt_of_le hsum with heq | hlt
  · rw [← heq, mul_zero, zero_add]
    have hround := marketCost_roundTrip_pos hη0 hη1 hp heq.symm hP
    rw [marketCost_const_of_sum_eq_zero _ _ heq.symm] at hround; simpa [mul_assoc] using hround
  · exact mul_pos hp (add_pos_of_pos_of_nonneg (mul_pos hη0 hlt)
      (mul_nonneg (sub_pos.mpr ((lt_div_iff₀ hη0).mpr (by nlinarith))).le
        (Finset.sum_nonneg fun t _ => le_max_right (P t) 0)))

end MarketCost

/-! ### 3. Bi-Objective Function, Scalarization, Existence, and Pareto Frontier -/

section ScalarizationAndPareto

/-- Two-criteria objective vector `(marketCost η prices P, totalDegradation bp δ1C soc0 P)`. -/
noncomputable def batteryObjVec (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ) {T : ℕ}
    (prices : Fin T → ℝ) (P : Fin T → ℝ) : Fin 2 → ℝ :=
  ![marketCost η prices P, totalDegradation bp δ1C soc0 P]

lemma batteryObjVec_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ) {T : ℕ}
    (prices P : Fin T → ℝ) : batteryObjVec bp δ1C soc0 η prices P =
      ![marketCost η prices P, totalDegradation bp δ1C soc0 P] := by rfl
@[simp, grind =] lemma batteryObjVec_zero (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    {T : ℕ} (prices P : Fin T → ℝ) :
    batteryObjVec bp δ1C soc0 η prices P 0 = marketCost η prices P := by rfl
@[simp, grind =] lemma batteryObjVec_one (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    {T : ℕ} (prices P : Fin T → ℝ) :
    batteryObjVec bp δ1C soc0 η prices P 1 = totalDegradation bp δ1C soc0 P := by rfl
lemma batteryObjVec_one_eta (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ) {T : ℕ}
    (prices P : Fin T → ℝ) : batteryObjVec bp δ1C soc0 1 prices P =
      ![nominalCost prices P, totalDegradation bp δ1C soc0 P] := by simp [batteryObjVec_def bp]
@[simp, grind =] lemma batteryObjVec_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    batteryObjVec bp δ1C soc0 η prices (0 : Fin T → ℝ) = 0 := by ext i; fin_cases i <;> simp

/-- Weighted scalarized objective `f(P) = wC * C + (1 - wC) * D`. -/
noncomputable def multiObjective (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ) {T : ℕ}
    (prices : Fin T → ℝ) (P : Fin T → ℝ) : ℝ :=
  wC * marketCost η prices P + (1 - wC) * totalDegradation bp δ1C soc0 P

lemma multiObjective_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ) {T : ℕ}
    (prices P : Fin T → ℝ) : multiObjective bp δ1C soc0 η wC prices P =
      wC * marketCost η prices P + (1 - wC) * totalDegradation bp δ1C soc0 P := by rfl
@[simp, grind =] lemma multiObjective_zero_weight (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    {T : ℕ} (prices P : Fin T → ℝ) : multiObjective bp δ1C soc0 η 0 prices P =
      totalDegradation bp δ1C soc0 P := by simp [multiObjective_def]
@[simp, grind =] lemma multiObjective_one_weight (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    {T : ℕ} (prices P : Fin T → ℝ) :
    multiObjective bp δ1C soc0 η 1 prices P = marketCost η prices P := by simp [multiObjective_def]
@[simp, grind =] lemma multiObjective_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    multiObjective bp δ1C soc0 η wC prices (0 : Fin T → ℝ) = 0 := by simp [multiObjective_def]

/-- Expresses `multiObjective` via `Multiobjective.weightedObj` on `batteryObjVec`. -/
theorem multiObjective_eq_weightedObj (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ) {T : ℕ}
    (prices P : Fin T → ℝ) : multiObjective bp δ1C soc0 η wC prices P =
      Multiobjective.weightedObj ![wC, 1 - wC] (batteryObjVec bp δ1C soc0 η prices) P := by
  rw [multiObjective_def bp, Multiobjective.weightedObj_fin_two]; simp

/-- Continuity of `P ↦ multiObjective bp δ1C soc0 η wC prices P` when `δ1C` is continuous. -/
theorem continuous_multiObjective (bp : BatteryParams) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C)
    (soc0 η wC : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    Continuous (multiObjective bp δ1C soc0 η wC prices) := by
  change Continuous fun P : Fin T → ℝ => multiObjective bp δ1C soc0 η wC prices P
  simp_rw [multiObjective_def]
  exact (continuous_const.mul (continuous_marketCost η prices)).add
    (continuous_const.mul (continuous_totalDegradation bp hδ soc0 T))

/-- Existence of a global feasible minimizer of `multiObjective` for continuous `δ1C`. -/
theorem exists_isMinOn_multiObjective_feasibleScheduleSet {bp : BatteryParams} (hp : 0 ≤ bp.pMax)
    {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    (η wC : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    ∃ P ∈ feasibleScheduleSet bp soc0 T,
      IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) P :=
  (isCompact_feasibleScheduleSet bp soc0 T).exists_isMinOn
    (feasibleScheduleSet_nonempty hp hsoc0 T)
    (continuous_multiObjective bp hδ soc0 η wC prices).continuousOn

/-- Any feasible minimizer with interior weight `wC ∈ (0, 1)` is strictly Pareto efficient. -/
theorem isEfficient_batteryObjVec_of_isMinOn_multiObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) {wC : ℝ} (hw : wC ∈ Set.Ioo 0 1) {T : ℕ} (prices : Fin T → ℝ)
    {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) P) :
    Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
      (batteryObjVec bp δ1C soc0 η prices) P :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![wC, 1 - wC]) hP
    (fun i => by fin_cases i <;> [exact hw.1; exact sub_pos.mpr hw.2])
    fun Q hQ => by simp_rw [← multiObjective_eq_weightedObj bp]; exact hmin hQ

/-- Any feasible minimizer with weight `wC ∈ [0, 1]` is weakly Pareto efficient. -/
theorem isWeaklyEfficient_batteryObjVec_of_isMinOn_multiObjective (bp : BatteryParams)
    (δ1C : ℝ → ℝ) (soc0 η : ℝ) {wC : ℝ} (hw : wC ∈ Set.Icc 0 1) {T : ℕ} (prices : Fin T → ℝ)
    {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) P) :
    Multiobjective.IsWeaklyEfficient (feasibleScheduleSet bp soc0 T)
      (batteryObjVec bp δ1C soc0 η prices) P :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj (w := ![wC, 1 - wC]) hP
    (fun i => by fin_cases i <;> [exact hw.1; exact sub_nonneg.mpr hw.2])
    ((eq_or_lt_of_le hw.1).elim (fun h => ⟨1, by rw [← h]; norm_num⟩) fun h => ⟨0, h⟩)
    fun Q hQ => by simp_rw [← multiObjective_eq_weightedObj]; exact hmin hQ

/-- Any unique feasible minimizer with `wC ∈ [0, 1]` is strictly Pareto efficient. -/
theorem isEfficient_batteryObjVec_of_unique_isMinOn_multiObjective (bp : BatteryParams)
    (δ1C : ℝ → ℝ) (soc0 η : ℝ) {wC : ℝ} (hw : wC ∈ Set.Icc 0 1) {T : ℕ} (prices : Fin T → ℝ)
    {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) P)
    (huniq : ∀ Q ∈ feasibleScheduleSet bp soc0 T,
      IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) Q → Q = P) :
    Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
      (batteryObjVec bp δ1C soc0 η prices) P :=
  Multiobjective.isEfficient_of_unique_isMinOn_weightedObj (w := ![wC, 1 - wC]) hP
    (fun i => by fin_cases i <;> [exact hw.1; exact sub_nonneg.mpr hw.2])
    (fun Q hQ => by simp_rw [← multiObjective_eq_weightedObj bp]; exact hmin hQ)
    fun Q hQ hminQ => huniq Q hQ fun R hR => by
      have h := (isMinOn_iff.mp hminQ) R hR
      rw [← multiObjective_eq_weightedObj, ← multiObjective_eq_weightedObj] at h; exact h

/-- Along a Pareto scalarization sweep with `0 ≤ w₁ < w₂`, optimal battery degradation is
nondecreasing: `totalDegradation P₁ ≤ totalDegradation P₂`. -/
theorem degradation_le_of_isMinOn_lt (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ) {T : ℕ}
    (prices : Fin T → ℝ) {S : Set (Fin T → ℝ)} {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hwlt : w₁ < w₂)
    {P₁ P₂ : Fin T → ℝ} (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S)
    (hmin₁ : IsMinOn (multiObjective bp δ1C soc0 η w₁ prices) S P₁)
    (hmin₂ : IsMinOn (multiObjective bp δ1C soc0 η w₂ prices) S P₂) :
    totalDegradation bp δ1C soc0 P₁ ≤ totalDegradation bp δ1C soc0 P₂ := by
  have h1 := (isMinOn_iff.mp hmin₁) P₂ hP₂; have h2 := (isMinOn_iff.mp hmin₂) P₁ hP₁
  rw [multiObjective_def, multiObjective_def] at h1 h2
  have hw₂ : 0 < w₂ := hw₁.trans_lt hwlt
  have hcomb : 0 ≤ (w₂ - w₁) *
      (totalDegradation bp δ1C soc0 P₂ - totalDegradation bp δ1C soc0 P₁) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hw₂.le, mul_le_mul_of_nonneg_left h2 hw₁]
  linarith [nonneg_of_mul_nonneg_right hcomb (sub_pos.mpr hwlt)]

/-- Along a Pareto scalarization sweep with `w₁ < w₂ ≤ 1`, optimal market cost is
nonincreasing: `marketCost P₂ ≤ marketCost P₁`. -/
theorem marketCost_le_of_isMinOn_lt (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ) {T : ℕ}
    (prices : Fin T → ℝ) {S : Set (Fin T → ℝ)} {w₁ w₂ : ℝ} (hwlt : w₁ < w₂) (hw₂ : w₂ ≤ 1)
    {P₁ P₂ : Fin T → ℝ} (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S)
    (hmin₁ : IsMinOn (multiObjective bp δ1C soc0 η w₁ prices) S P₁)
    (hmin₂ : IsMinOn (multiObjective bp δ1C soc0 η w₂ prices) S P₂) :
    marketCost η prices P₂ ≤ marketCost η prices P₁ := by
  have h1 := (isMinOn_iff.mp hmin₁) P₂ hP₂; have h2 := (isMinOn_iff.mp hmin₂) P₁ hP₁
  rw [multiObjective_def bp, multiObjective_def bp] at h1 h2
  have h1w₂ : 0 ≤ 1 - w₂ := sub_nonneg.mpr hw₂
  have h1w₁ : 0 ≤ 1 - w₁ := sub_nonneg.mpr (hwlt.le.trans hw₂)
  have hcomb : 0 ≤ (w₂ - w₁) * (marketCost η prices P₁ - marketCost η prices P₂) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 h1w₂, mul_le_mul_of_nonneg_left h2 h1w₁]
  linarith [nonneg_of_mul_nonneg_right hcomb (sub_pos.mpr hwlt)]

/-- Pareto sweep trade-off monotonicity on `[0, 1]`: increasing cost weight `w₁ < w₂` yields
lower or equal cost and higher or equal degradation. -/
theorem pareto_tradeoff_of_isMinOn_lt (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ) {T : ℕ}
    (prices : Fin T → ℝ) {S : Set (Fin T → ℝ)} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hwlt : w₁ < w₂) (hw₂ : w₂ ≤ 1)
    {P₁ P₂ : Fin T → ℝ} (hP₁ : P₁ ∈ S) (hP₂ : P₂ ∈ S)
    (hmin₁ : IsMinOn (multiObjective bp δ1C soc0 η w₁ prices) S P₁)
    (hmin₂ : IsMinOn (multiObjective bp δ1C soc0 η w₂ prices) S P₂) :
    marketCost η prices P₂ ≤ marketCost η prices P₁ ∧
      totalDegradation bp δ1C soc0 P₁ ≤ totalDegradation bp δ1C soc0 P₂ :=
  ⟨marketCost_le_of_isMinOn_lt bp δ1C soc0 η prices hwlt hw₂ hP₁ hP₂ hmin₁ hmin₂,
   degradation_le_of_isMinOn_lt bp δ1C soc0 η prices hw₁ hwlt hP₁ hP₂ hmin₁ hmin₂⟩

end ScalarizationAndPareto

/-! ### 4. Degradation-Only Extreme (`w_C = 0`) -/

section DegradationOnly

/-- At `wC = 0`, the idle zero-power schedule globally minimizes `multiObjective` over
`feasibleScheduleSet` for arbitrary price forecasts `prices`. -/
theorem isMinOn_multiObjective_zero_weight (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    {T : ℕ} (prices : Fin T → ℝ) :
    IsMinOn (multiObjective bp δ1C soc0 η 0 prices) (feasibleScheduleSet bp soc0 T) 0 := by
  intro Q _
  change multiObjective bp δ1C soc0 η 0 prices 0 ≤ multiObjective bp δ1C soc0 η 0 prices Q
  rw [multiObjective_zero_schedule, multiObjective_zero_weight]
  exact totalDegradation_nonneg bp δ1C soc0 Q

/-- At `wC = 0` under physical battery parameters, `0 ≤ soc0 ≤ 100`, and strictly monotone
`δ1C` on `[0, 100]`, the zero schedule is the unique feasible minimizer for every price forecast. -/
theorem isMinOn_multiObjective_zero_weight_iff {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η : ℝ) {T : ℕ} (prices : Fin T → ℝ)
    {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    IsMinOn (multiObjective bp δ1C soc0 η 0 prices) (feasibleScheduleSet bp soc0 T) P ↔
      P = 0 := by
  constructor
  · intro hmin
    have hle := (isMinOn_iff.mp hmin) 0
      ((mem_feasibleScheduleSet_iff bp soc0 T 0).mpr
        (isScheduleFeasible_zero hbp.pMax_pos.le hsoc0 T))
    rw [multiObjective_zero_schedule, multiObjective_zero_weight] at hle
    exact (totalDegradation_eq_zero_iff_of_feasible hbp hδ hsoc0
      ((mem_feasibleScheduleSet_iff bp soc0 T P).mp hP)).mp
      (le_antisymm hle (totalDegradation_nonneg bp δ1C soc0 P))
  · rintro rfl; exact isMinOn_multiObjective_zero_weight bp δ1C soc0 η prices

/-- At `wC = 0` under `StrictMonoOn δ1C (Set.Icc 0 100)`, the idle schedule `0` is strictly
Pareto efficient for every price forecast `prices`. -/
theorem isEfficient_zero_schedule_of_strictMonoOn {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
      (batteryObjVec bp δ1C soc0 η prices) 0 :=
  isEfficient_batteryObjVec_of_unique_isMinOn_multiObjective bp δ1C soc0 η
    ⟨le_rfl, zero_le_one⟩ prices
    ((mem_feasibleScheduleSet_iff bp soc0 T 0).mpr
      (isScheduleFeasible_zero hbp.pMax_pos.le hsoc0 T))
    (isMinOn_multiObjective_zero_weight bp δ1C soc0 η prices)
    fun _ hQ hminQ => (isMinOn_multiObjective_zero_weight_iff hbp hδ hsoc0 η prices hQ).mp hminQ

end DegradationOnly

/-! ### 5. Constant-Price No-Charging Theorem for All `w_C ∈ [0, 1]` -/

section ConstantPriceNoCharging

private lemma exists_last_pos {T : ℕ} {P : Fin T → ℝ} (hex : ∃ t : Fin T, 0 < P t) :
    ∃ tPos : Fin T, 0 < P tPos ∧ ∀ s : Fin T, tPos < s → P s ≤ 0 := by
  let S : Finset (Fin T) := Finset.univ.filter fun t => 0 < P t
  have hS : S.Nonempty := let ⟨t, ht⟩ := hex; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun s hs => ?_⟩
  by_contra hlt
  exact (Finset.le_max' S s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, lt_of_not_ge hlt⟩)).not_gt hs

private lemma exists_first_neg_after {T : ℕ} {P : Fin T → ℝ} {tPos : Fin T}
    (hex : ∃ s : Fin T, tPos < s ∧ P s < 0) :
    ∃ tNeg : Fin T, tPos < tNeg ∧ P tNeg < 0 ∧ ∀ r : Fin T, tPos < r → r < tNeg → 0 ≤ P r := by
  let S : Finset (Fin T) := Finset.univ.filter fun s => tPos < s ∧ P s < 0
  have hS : S.Nonempty :=
    let ⟨s, hs1, hs2⟩ := hex; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1, hs2⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.1,
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.2, fun r hr1 hr2 => ?_⟩
  by_contra hneg
  exact (Finset.min'_le S r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, lt_of_not_ge hneg⟩)).not_gt hr2

private lemma socTrajectory_eq_of_eq_before {bp : BatteryParams} {soc0 : ℝ} {T : ℕ}
    {P Q : Fin T → ℝ} {k : Fin (T + 1)} (heq : ∀ j : Fin T, (j : ℕ) < (k : ℕ) → Q j = P j) :
    socTrajectory bp soc0 Q k = socTrajectory bp soc0 P k := by
  simp only [socTrajectory_eq_add_sum_filter]
  exact congrArg (fun s => soc0 + s * bp.deltaT / (bp.vNom * bp.iOneC))
    (Finset.sum_congr rfl fun j hj => heq j (Finset.mem_filter.mp hj).2)

private lemma socTrajectory_const_on_zero_tail {bp : BatteryParams} {soc0 : ℝ} {T : ℕ}
    {P : Fin T → ℝ} {tPos : Fin T} {k : Fin (T + 1)} (hk : (tPos : ℕ) < (k : ℕ))
    (hzero : ∀ j : Fin T, tPos ≤ j → P j = 0) :
    socTrajectory bp soc0 P k = socTrajectory bp soc0 P tPos.castSucc := by
  simp only [socTrajectory_eq_add_sum_filter]
  refine congrArg (fun s => soc0 + s * bp.deltaT / (bp.vNom * bp.iOneC)) ?_
  have hsub : Finset.univ.filter (fun j : Fin T => (j : ℕ) < (tPos.castSucc : ℕ)) ⊆
      Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)) := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj ⊢
    exact hj.trans hk
  symm; refine Finset.sum_subset hsub fun j _ hnot => hzero j (Fin.le_def.mpr (by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, not_lt] using hnot))

private lemma stepDeg1C_mono_subinterval {bp : BatteryParams} {δ1C : ℝ → ℝ}
    (hδ : MonotoneOn δ1C (Set.Icc 0 100)) {soc0 : ℝ} {T : ℕ} {P Q : Fin T → ℝ} {t : Fin T}
    (hPp : socTrajectory bp soc0 P t.castSucc ∈ Set.Icc 0 100)
    (hPs : socTrajectory bp soc0 P t.succ ∈ Set.Icc 0 100)
    (hQp : socTrajectory bp soc0 Q t.castSucc ∈ Set.Icc 0 100)
    (hQs : socTrajectory bp soc0 Q t.succ ∈ Set.Icc 0 100)
    (hlo : min (socTrajectory bp soc0 P t.castSucc) (socTrajectory bp soc0 P t.succ) ≤
      min (socTrajectory bp soc0 Q t.castSucc) (socTrajectory bp soc0 Q t.succ))
    (hhi : max (socTrajectory bp soc0 Q t.castSucc) (socTrajectory bp soc0 Q t.succ) ≤
      max (socTrajectory bp soc0 P t.castSucc) (socTrajectory bp soc0 P t.succ)) :
    stepDeg1C bp δ1C soc0 Q t ≤ stepDeg1C bp δ1C soc0 P t := by
  rw [stepDeg1C_def, stepDeg1C_def]
  have hsub (a b : ℝ) (ha : a ∈ Set.Icc 0 100) (hb : b ∈ Set.Icc 0 100) :
      |δ1C a - δ1C b| = δ1C (max a b) - δ1C (min a b) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr (hδ ha hb hab))]; ring
    · rw [max_eq_left hba, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr (hδ hb ha hba))]
  rw [hsub _ _ hQs hQp, hsub _ _ hPs hPp]
  exact sub_le_sub
    (hδ ⟨le_max_of_le_left hQs.1, max_le hQs.2 hQp.2⟩
      ⟨le_max_of_le_left hPs.1, max_le hPs.2 hPp.2⟩ (by simpa only [max_comm] using hhi))
    (hδ ⟨le_min hPs.1 hPp.1, min_le_of_left_le hPs.2⟩
      ⟨le_min hQs.1 hQp.1, min_le_of_left_le hQs.2⟩ (by simpa only [min_comm] using hlo))

private lemma stepDegradation_pos_of_ne_zero {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {T : ℕ} {P : Fin T → ℝ}
    (hP : IsSocFeasible bp soc0 P) {t : Fin T} (ht : P t ≠ 0) :
    0 < stepDegradation bp δ1C soc0 P t :=
  lt_of_le_of_ne (stepDegradation_nonneg bp δ1C soc0 P t) (Ne.symm (by
    rw [ne_eq, stepDegradation_eq_zero_iff hbp hδ
      (socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP t.castSucc)
      (socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP t.succ)]
    exact ht))

private lemma dropLastPosStep {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {δ1C : ℝ → ℝ} {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η pConst : ℝ)
    {T : ℕ} {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    {tPos : Fin T} (htPos : 0 < P tPos) (htail : ∀ s : Fin T, tPos < s → P s = 0) :
    let Q := Function.update P tPos 0
    Q ∈ feasibleScheduleSet bp soc0 T ∧
      marketCost η (fun _ => pConst) Q =
        marketCost η (fun _ => pConst) P - (P tPos / η) * pConst ∧
      totalDegradation bp δ1C soc0 Q ≤ totalDegradation bp δ1C soc0 P ∧
      (Finset.univ.filter fun t => Q t ≠ 0).card <
        (Finset.univ.filter fun t => P t ≠ 0).card ∧
      (StrictMonoOn δ1C (Set.Icc 0 100) →
        totalDegradation bp δ1C soc0 Q < totalDegradation bp δ1C soc0 P) := by
  intro Q
  have hP' := (mem_feasibleScheduleSet bp soc0 T P).mp hP
  have hP1 := (isPowerFeasible_iff bp P).mp hP'.1
  have hP2 := (isSocFeasible_iff bp soc0 P).mp hP'.2
  have hQfeas : Q ∈ feasibleScheduleSet bp soc0 T := by
    rw [mem_feasibleScheduleSet, isPowerFeasible_iff, isSocFeasible_iff]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · by_cases ht : t = tPos <;> simp [Q, ht, hbp.pMax_pos.le, hP1 t]
    · by_cases hk : (t.succ : ℕ) ≤ (tPos : ℕ)
      · rw [socTrajectory_eq_of_eq_before (P := P) (Q := Q) (k := t.succ) fun j hj => by
          simp [Q, (Fin.lt_def.mpr (hj.trans_le hk)).ne]]; exact hP2 t
      · have hzeroQ : ∀ j : Fin T, tPos ≤ j → Q j = 0 := fun j hj =>
          (eq_or_lt_of_le hj).elim (fun e => by simp [Q, e]) fun h => by simp [Q, h.ne', htail j h]
        rw [socTrajectory_const_on_zero_tail (lt_of_not_ge hk) hzeroQ,
          socTrajectory_eq_of_eq_before (P := P) (Q := Q) (k := tPos.castSucc) fun j hj => by
            simp [Q, (Fin.lt_def.mpr hj).ne]]
        exact socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 tPos.castSucc
  have hcost : marketCost η (fun _ => pConst) Q =
      marketCost η (fun _ => pConst) P - (P tPos / η) * pConst := by
    rw [marketCost_def, marketCost_def]
    have hdiff := Finset.sum_eq_single tPos (f := fun t => stepMarketPower η (Q t) * pConst -
      stepMarketPower η (P t) * pConst) (fun t _ hne => by simp [Q, hne])
      fun h => absurd (Finset.mem_univ tPos) h
    rw [Finset.sum_sub_distrib] at hdiff
    simp only [Q, Function.update_self, stepMarketPower_zero, zero_mul, zero_sub,
      stepMarketPower_of_nonneg η htPos.le] at hdiff; linarith
  have hdeg_step : ∀ t : Fin T,
      stepDegradation bp δ1C soc0 Q t ≤ stepDegradation bp δ1C soc0 P t := fun t => by
    rcases lt_trichotomy t tPos with hlt | rfl | hgt
    · simp [stepDegradation_eq_mul, stepDeg1C_def,
        socTrajectory_eq_of_eq_before (bp := bp) (soc0 := soc0) (P := P) (Q := Q) (k := t.castSucc)
          (fun j hj => by simp [Q, ((Fin.lt_def.mpr hj).trans hlt).ne]),
        socTrajectory_eq_of_eq_before (bp := bp) (soc0 := soc0) (P := P) (Q := Q) (k := t.succ)
          (fun j hj => by simp [Q, ((Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)).trans_lt hlt).ne]),
        Q, hlt.ne]
    · rw [stepDegradation_eq_mul]; simp only [Q, Function.update_self, currentRate_zero,
        psiScaling_zero, mul_zero]; exact stepDegradation_nonneg bp δ1C soc0 P t
    · simp [stepDegradation_eq_mul, Q, hgt.ne', htail t hgt]
  have hcard : (Finset.univ.filter fun t => Q t ≠ 0).card <
      (Finset.univ.filter fun t => P t ≠ 0).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht => ?_, fun heq => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      by_cases heq : t = tPos
      · subst heq; simp [Q] at ht
      · simpa [Q, heq] using ht
    · have hm : tPos ∈ Finset.univ.filter fun t => Q t ≠ 0 := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ tPos, htPos.ne'⟩
      simp [Q] at hm
  have hstrict : StrictMonoOn δ1C (Set.Icc 0 100) →
      totalDegradation bp δ1C soc0 Q < totalDegradation bp δ1C soc0 P := fun hsm => by
    rw [totalDegradation_def, totalDegradation_def]
    refine Finset.sum_lt_sum (fun t _ => hdeg_step t) ⟨tPos, Finset.mem_univ tPos, ?_⟩
    rw [show stepDegradation bp δ1C soc0 Q tPos = 0 by rw [stepDegradation_eq_mul]; simp [Q]]
    exact stepDegradation_pos_of_ne_zero hbp hsm hsoc0 hP'.2 htPos.ne'
  refine ⟨hQfeas, hcost, ?_, hcard, hstrict⟩
  rw [totalDegradation_def, totalDegradation_def]
  exact Finset.sum_le_sum fun t _ => hdeg_step t

private lemma cancelPosNegPair {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {δ1C : ℝ → ℝ} (hδ : MonotoneOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η pConst : ℝ)
    {T : ℕ} {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    {tPos tNeg : Fin T} (hlt : tPos < tNeg) (htPos : 0 < P tPos) (htNeg : P tNeg < 0)
    (hmid : ∀ r : Fin T, tPos < r → r < tNeg → P r = 0) :
    let m := min (P tPos) (-P tNeg)
    let Q := fun t : Fin T =>
      if t = tPos then P tPos - m else if t = tNeg then P tNeg + m else P t
    Q ∈ feasibleScheduleSet bp soc0 T ∧
      marketCost η (fun _ => pConst) Q =
        marketCost η (fun _ => pConst) P - pConst * m * (1 / η - η) ∧
      totalDegradation bp δ1C soc0 Q ≤ totalDegradation bp δ1C soc0 P ∧
      (Finset.univ.filter fun t => Q t ≠ 0).card <
        (Finset.univ.filter fun t => P t ≠ 0).card ∧
      (StrictMonoOn δ1C (Set.Icc 0 100) →
        totalDegradation bp δ1C soc0 Q < totalDegradation bp δ1C soc0 P) := by
  intro m Q
  have hm_pos : 0 < m := lt_min htPos (neg_pos.mpr htNeg)
  have hm_le_pos : m ≤ P tPos := min_le_left _ _
  have hm_le_neg : m ≤ -P tNeg := min_le_right _ _
  have hQpos_nn : 0 ≤ Q tPos := by simp only [Q, ↓reduceIte]; linarith
  have hQneg_np : Q tNeg ≤ 0 := by simp only [Q, hlt.ne', ↓reduceIte]; linarith
  have hQ_decomp : ∀ t : Fin T,
      Q t = P t - (if t = tPos then m else 0) + (if t = tNeg then m else 0) := fun t => by
    by_cases h1 : t = tPos
    · subst h1; simp [Q, hlt.ne]
    · by_cases h2 : t = tNeg
      · subst h2; simp [Q, h1]
      · simp [Q, h1, h2]
  have hsoc_shift : ∀ k : Fin (T + 1), socTrajectory bp soc0 Q k = socTrajectory bp soc0 P k -
      (if (tPos : ℕ) < (k : ℕ) then m * bp.deltaT / (bp.vNom * bp.iOneC) else 0) +
      (if (tNeg : ℕ) < (k : ℕ) then m * bp.deltaT / (bp.vNom * bp.iOneC) else 0) := fun k => by
    simp only [socTrajectory_eq_add_sum_filter]
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), Q j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)), P j) -
          (if (tPos : ℕ) < (k : ℕ) then m else 0) + (if (tNeg : ℕ) < (k : ℕ) then m else 0) := by
      simp_rw [hQ_decomp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hsum]; split_ifs <;> ring
  have hPmid_const : ∀ k : Fin (T + 1), (tPos : ℕ) < (k : ℕ) → (k : ℕ) ≤ (tNeg : ℕ) →
      socTrajectory bp soc0 P k = socTrajectory bp soc0 P tPos.succ := fun k hk1 hk2 => by
    simp only [socTrajectory_eq_add_sum_filter]
    refine congrArg (fun s => soc0 + s * bp.deltaT / (bp.vNom * bp.iOneC)) ?_
    have hsub : Finset.univ.filter (fun j : Fin T => (j : ℕ) < (tPos.succ : ℕ)) ⊆
        Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj ⊢; omega
    symm; refine Finset.sum_subset hsub fun j hj hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, not_lt] at hj hnot
    exact hmid j (Fin.lt_def.mpr hnot) (Fin.lt_def.mpr (hj.trans_le hk2))
  have hQ_before : ∀ k : Fin (T + 1), (k : ℕ) ≤ (tPos : ℕ) →
      socTrajectory bp soc0 Q k = socTrajectory bp soc0 P k := fun k hk => by
    rw [hsoc_shift]; simp only [hk.not_gt, (hk.trans (Fin.lt_def.mp hlt).le).not_gt, ↓reduceIte]
    ring
  have hQ_after : ∀ k : Fin (T + 1), (tNeg : ℕ) < (k : ℕ) →
      socTrajectory bp soc0 Q k = socTrajectory bp soc0 P k := fun k hk => by
    rw [hsoc_shift]; simp only [(Fin.lt_def.mp hlt).trans hk, hk, ↓reduceIte]; ring
  have hQ_mid : ∀ k : Fin (T + 1), (tPos : ℕ) < (k : ℕ) → (k : ℕ) ≤ (tNeg : ℕ) →
      socTrajectory bp soc0 P tPos.castSucc ≤ socTrajectory bp soc0 Q k ∧
        socTrajectory bp soc0 Q k ≤ socTrajectory bp soc0 P tPos.succ := fun k hk1 hk2 => by
    rw [hsoc_shift]; simp only [hk1, hk2.not_gt, ↓reduceIte, add_zero]
    rw [hPmid_const k hk1 hk2, socTrajectory_succ, socStep_def, ← BatteryParams.nominalPower_def]
    have h1 := div_nonneg (mul_nonneg (sub_nonneg.mpr hm_le_pos) hbp.deltaT_pos.le)
      hbp.nominalPower_pos.le
    have h2 := div_nonneg (mul_nonneg hm_pos.le hbp.deltaT_pos.le) hbp.nominalPower_pos.le
    exact ⟨by linarith [(show (P tPos - m) * bp.deltaT / bp.nominalPower =
      P tPos * bp.deltaT / bp.nominalPower - m * bp.deltaT / bp.nominalPower by ring)], by linarith⟩
  have hP' := (mem_feasibleScheduleSet bp soc0 T P).mp hP
  have hP1 := (isPowerFeasible_iff bp P).mp hP'.1
  have hQ_soc_mem : ∀ k : Fin (T + 1), socTrajectory bp soc0 Q k ∈ Set.Icc 0 100 := fun k => by
    rcases le_or_gt (k : ℕ) (tPos : ℕ) with hk1 | hk1
    · rw [hQ_before k hk1]; exact socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 k
    · rcases le_or_gt (k : ℕ) (tNeg : ℕ) with hk2 | hk2
      · obtain ⟨hlo, hhi⟩ := hQ_mid k hk1 hk2
        exact ⟨(socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 tPos.castSucc).1.trans hlo,
          hhi.trans (socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 tPos.succ).2⟩
      · rw [hQ_after k hk2]; exact socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 k
  have hQfeas : Q ∈ feasibleScheduleSet bp soc0 T := by
    rw [mem_feasibleScheduleSet, isPowerFeasible_iff, isSocFeasible_iff]
    refine ⟨fun t => ?_, fun t => hQ_soc_mem t.succ⟩
    by_cases h1 : t = tPos
    · subst h1; simp only [Q, ↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr hm_le_pos)]; linarith [hP1 t, abs_of_pos htPos]
    · by_cases h2 : t = tNeg
      · subst h2; simp only [Q, h1, ↓reduceIte]
        rw [abs_of_nonpos (by linarith)]; linarith [hP1 t, abs_of_neg htNeg]
      · simp only [Q, h1, h2, ↓reduceIte]; exact hP1 t
  have hcost : marketCost η (fun _ => pConst) Q =
      marketCost η (fun _ => pConst) P - pConst * m * (1 / η - η) := by
    rw [marketCost_def, marketCost_def]
    have hdiff := sum_eq_add_two_of_zero hlt.ne (fun t => stepMarketPower η (Q t) * pConst -
      stepMarketPower η (P t) * pConst) fun t h1 h2 => by simp [Q, h1, h2]
    rw [Finset.sum_sub_distrib] at hdiff
    have hmpQneg : stepMarketPower η (Q tNeg) = η * (P tNeg + m) := (eq_or_lt_of_le hQneg_np).elim
      (fun h0 => by rw [h0, stepMarketPower_zero,
        show P tNeg + m = 0 by simpa [Q, hlt.ne'] using h0, mul_zero])
      fun hlt0 => by rw [stepMarketPower_of_neg η hlt0]; simp [Q, hlt.ne']
    rw [stepMarketPower_of_nonneg η hQpos_nn, stepMarketPower_of_nonneg η htPos.le, hmpQneg,
      stepMarketPower_of_neg η htNeg] at hdiff; simp only [Q, ↓reduceIte] at hdiff
    linarith [show (P tPos - m) / η * pConst - P tPos / η * pConst +
      (η * (P tNeg + m) * pConst - η * P tNeg * pConst) = -(pConst * m * (1 / η - η)) by ring]
  have hdeg_step : ∀ t : Fin T,
      stepDegradation bp δ1C soc0 Q t ≤ stepDegradation bp δ1C soc0 P t := fun t => by
    have hPp := socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 t.castSucc
    have hPs := socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP'.2 t.succ
    have hQp := hQ_soc_mem t.castSucc; have hQs := hQ_soc_mem t.succ
    rcases lt_trichotomy t tPos with ht1 | ht1 | ht1
    · simp [stepDegradation_eq_mul, stepDeg1C_def, hQ_before t.castSucc (Fin.lt_def.mp ht1).le,
        hQ_before t.succ (Nat.succ_le_of_lt (Fin.lt_def.mp ht1)), Q, ht1.ne, (ht1.trans hlt).ne]
    · rw [ht1] at hPp hPs hQp hQs ⊢
      have hc := hQ_before tPos.castSucc le_rfl
      have hms := hQ_mid tPos.succ (by simp) (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      have hPinc : socTrajectory bp soc0 P tPos.castSucc ≤ socTrajectory bp soc0 P tPos.succ := by
        rw [socTrajectory_succ, socStep_def, ← BatteryParams.nominalPower_def]
        linarith [div_nonneg (mul_nonneg htPos.le hbp.deltaT_pos.le) hbp.nominalPower_pos.le]
      have hdeg1c := stepDeg1C_mono_subinterval hδ hPp hPs hQp hQs
        (by rw [hc, min_eq_left hPinc, min_eq_left (hc ▸ hms.1)])
        (by rw [max_eq_right hPinc, max_eq_right (hc ▸ hms.1)]; exact hms.2)
      have hpsi : psiScaling (currentRate bp (Q tPos)) ≤ psiScaling (currentRate bp (P tPos)) := by
        rw [currentRate_def, currentRate_def, ← BatteryParams.nominalPower_def]
        refine monotone_psiScaling (div_le_div_of_nonneg_right ?_ hbp.nominalPower_pos.le)
        simp only [Q, ↓reduceIte]
        rw [abs_of_nonneg (sub_nonneg.mpr hm_le_pos), abs_of_pos htPos]; linarith
      rw [stepDegradation_eq_mul, stepDegradation_eq_mul]
      exact mul_le_mul hdeg1c hpsi (psiScaling_nonneg _) (stepDeg1C_nonneg _ _ _ _ _)
    · rcases lt_trichotomy t tNeg with ht2 | ht2 | ht2
      · simp [stepDegradation_eq_mul, Q, ht1.ne', ht2.ne, hmid t ht1 ht2]
      · rw [ht2] at hPp hPs hQp hQs ⊢
        have hs := hQ_after tNeg.succ (by simp)
        have hmp := hQ_mid tNeg.castSucc (Fin.lt_def.mp hlt) (by simp)
        have hPcast := hPmid_const tNeg.castSucc (Fin.lt_def.mp hlt) (by simp)
        have hPdec : socTrajectory bp soc0 P tNeg.succ ≤ socTrajectory bp soc0 P tNeg.castSucc := by
          rw [socTrajectory_succ, socStep_def, ← BatteryParams.nominalPower_def]
          linarith [div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg htNeg.le hbp.deltaT_pos.le) hbp.nominalPower_pos.le]
        have hQdec : socTrajectory bp soc0 Q tNeg.succ ≤ socTrajectory bp soc0 Q tNeg.castSucc := by
          rw [socTrajectory_succ, socStep_def, ← BatteryParams.nominalPower_def]
          linarith [div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hQneg_np hbp.deltaT_pos.le) hbp.nominalPower_pos.le]
        rw [hs] at hQdec
        have hdeg1c := stepDeg1C_mono_subinterval hδ hPp hPs hQp hQs
          (by rw [hs, min_eq_right hPdec, min_eq_right hQdec])
          (by rw [hs, max_eq_left hPdec, max_eq_left hQdec, hPcast]; exact hmp.2)
        have hpsi :
            psiScaling (currentRate bp (Q tNeg)) ≤ psiScaling (currentRate bp (P tNeg)) := by
          rw [currentRate_def, currentRate_def, ← BatteryParams.nominalPower_def]
          refine monotone_psiScaling (div_le_div_of_nonneg_right ?_ hbp.nominalPower_pos.le)
          simp only [Q, hlt.ne', ↓reduceIte]
          rw [abs_of_nonpos (by linarith), abs_of_neg htNeg]; linarith
        rw [stepDegradation_eq_mul, stepDegradation_eq_mul]
        exact mul_le_mul hdeg1c hpsi (psiScaling_nonneg _) (stepDeg1C_nonneg _ _ _ _ _)
      · simp [stepDegradation_eq_mul, stepDeg1C_def, hQ_after t.castSucc (Fin.lt_def.mp ht2),
          hQ_after t.succ ((Fin.lt_def.mp ht2).trans (Nat.lt_succ_self _)), Q,
          (hlt.trans ht2).ne', ht2.ne']
  have hzero_min : (Q tPos = 0 ∧ P tPos ≠ 0) ∨ (Q tNeg = 0 ∧ P tNeg ≠ 0) := by
    rcases min_cases (P tPos) (-P tNeg) with ⟨hm1, _⟩ | ⟨hm2, _⟩
    · exact Or.inl ⟨by simp only [Q, ↓reduceIte, show m = P tPos from hm1, sub_self], htPos.ne'⟩
    · exact Or.inr
        ⟨by simp only [Q, hlt.ne', ↓reduceIte, show m = -P tNeg from hm2, add_neg_cancel], htNeg.ne⟩
  have hcard : (Finset.univ.filter fun t => Q t ≠ 0).card <
      (Finset.univ.filter fun t => P t ≠ 0).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht => ?_, fun heq => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      by_cases h1 : t = tPos
      · subst h1; exact htPos.ne'
      · by_cases h2 : t = tNeg
        · subst h2; exact htNeg.ne
        · simp only [Q, h1, h2, ↓reduceIte] at ht; exact ht
    · rcases hzero_min with ⟨hz, hpz⟩ | ⟨hz, hpz⟩
      · have hm : tPos ∈ Finset.univ.filter fun t => Q t ≠ 0 := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ tPos, hpz⟩
        exact (Finset.mem_filter.mp hm).2 hz
      · have hm : tNeg ∈ Finset.univ.filter fun t => Q t ≠ 0 := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ tNeg, hpz⟩
        exact (Finset.mem_filter.mp hm).2 hz
  have hstrict : StrictMonoOn δ1C (Set.Icc 0 100) →
      totalDegradation bp δ1C soc0 Q < totalDegradation bp δ1C soc0 P := fun hsm => by
    rw [totalDegradation_def, totalDegradation_def]
    refine Finset.sum_lt_sum (fun t _ => hdeg_step t) ?_
    rcases hzero_min with ⟨hz, hpz⟩ | ⟨hz, hpz⟩
    · exact ⟨tPos, Finset.mem_univ tPos, by
        rw [stepDegradation_eq_mul, hz, currentRate_zero, psiScaling_zero, mul_zero]
        exact stepDegradation_pos_of_ne_zero hbp hsm hsoc0 hP'.2 hpz⟩
    · exact ⟨tNeg, Finset.mem_univ tNeg, by
        rw [stepDegradation_eq_mul, hz, currentRate_zero, psiScaling_zero, mul_zero]
        exact stepDegradation_pos_of_ne_zero hbp hsm hsoc0 hP'.2 hpz⟩
  refine ⟨hQfeas, hcost, ?_, hcard, hstrict⟩
  rw [totalDegradation_def, totalDegradation_def]; exact Finset.sum_le_sum fun t _ => hdeg_step t

/-- Any feasible schedule `P` that charges (`0 < P t`) at some time step admits a feasible
schedule `Q` with fewer nonzero steps that does not increase constant-price market cost or
total degradation, and strictly lowers them under `0 < η < 1`, `0 < pConst`, and
`StrictMonoOn δ1C (Set.Icc 0 100)`. -/
theorem exists_better_schedule_of_exists_pos {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : MonotoneOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hp : 0 ≤ pConst) {T : ℕ} {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hex : ∃ t : Fin T, 0 < P t) :
    ∃ Q ∈ feasibleScheduleSet bp soc0 T,
      marketCost η (fun _ => pConst) Q ≤ marketCost η (fun _ => pConst) P ∧
      totalDegradation bp δ1C soc0 Q ≤ totalDegradation bp δ1C soc0 P ∧
      (Finset.univ.filter fun t => Q t ≠ 0).card < (Finset.univ.filter fun t => P t ≠ 0).card ∧
      (η < 1 → 0 < pConst →
        marketCost η (fun _ => pConst) Q < marketCost η (fun _ => pConst) P) ∧
      (StrictMonoOn δ1C (Set.Icc 0 100) →
        totalDegradation bp δ1C soc0 Q < totalDegradation bp δ1C soc0 P) := by
  obtain ⟨tPos, htPos, hlast⟩ := exists_last_pos hex
  by_cases hneg : ∃ s : Fin T, tPos < s ∧ P s < 0
  · obtain ⟨tNeg, hlt, htNeg, hge⟩ := exists_first_neg_after hneg
    obtain ⟨hQfeas, hcost, hdeg, hcard, hstrictD⟩ := cancelPosNegPair hbp hδ hsoc0 η pConst hP hlt
      htPos htNeg fun r hr1 hr2 => le_antisymm (hlast r hr1) (hge r hr1 hr2)
    have hm_pos := lt_min htPos (neg_pos.mpr htNeg)
    refine ⟨_, hQfeas, ?_, hdeg, hcard, ?_, hstrictD⟩
    · rw [hcost]; linarith [mul_nonneg (mul_nonneg hp hm_pos.le)
        (sub_nonneg.mpr ((le_div_iff₀ hη0).mpr (by nlinarith : η * η ≤ 1)))]
    · intro hηlt hppos; rw [hcost]
      linarith [mul_pos (mul_pos hppos hm_pos)
        (sub_pos.mpr ((lt_div_iff₀ hη0).mpr (by nlinarith : η * η < 1)))]
  · obtain ⟨hQfeas, hcost, hdeg, hcard, hstrictD⟩ := dropLastPosStep hbp hsoc0 η pConst hP htPos
      fun s hs => le_antisymm (hlast s hs) (not_lt.mp fun hlt => hneg ⟨s, hs, hlt⟩)
    refine ⟨_, hQfeas, ?_, hdeg, hcard, ?_, hstrictD⟩
    · rw [hcost]; linarith [mul_nonneg (div_nonneg htPos.le hη0.le) hp]
    · intro _ hppos; rw [hcost]; linarith [mul_pos (div_pos htPos hη0) hppos]

/-- Every feasible schedule `P` is weakly dominated in both constant-price market cost and
total degradation by a feasible non-charging schedule `Q ≤ 0`, with strict dominance in both
criteria whenever `P` charges at some step (`0 < η < 1`, `0 < pConst`, `StrictMonoOn δ1C`). -/
theorem exists_nonpos_dominating_schedule {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : MonotoneOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hp : 0 ≤ pConst) {T : ℕ} (P : Fin T → ℝ) (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    ∃ Q ∈ feasibleScheduleSet bp soc0 T,
      (∀ t : Fin T, Q t ≤ 0) ∧
      marketCost η (fun _ => pConst) Q ≤ marketCost η (fun _ => pConst) P ∧
      totalDegradation bp δ1C soc0 Q ≤ totalDegradation bp δ1C soc0 P ∧
      (η < 1 → 0 < pConst → (∃ t, 0 < P t) →
        marketCost η (fun _ => pConst) Q < marketCost η (fun _ => pConst) P) ∧
      (StrictMonoOn δ1C (Set.Icc 0 100) → (∃ t, 0 < P t) →
        totalDegradation bp δ1C soc0 Q < totalDegradation bp δ1C soc0 P) := by
  induction hn : (Finset.univ.filter fun t => P t ≠ 0).card using Nat.strong_induction_on
    generalizing P with
  | ind n ih =>
    by_cases hex : ∃ t : Fin T, 0 < P t
    · obtain ⟨Q₁, hQ₁, hC₁, hD₁, hcard₁, hC₁s, hD₁s⟩ :=
        exists_better_schedule_of_exists_pos hbp hδ hsoc0 hη0 hη1 hp hP hex
      rw [hn] at hcard₁
      obtain ⟨Q, hQ, hnonpos, hCQ, hDQ, _, _⟩ := ih _ hcard₁ Q₁ hQ₁ rfl
      exact ⟨Q, hQ, hnonpos, hCQ.trans hC₁, hDQ.trans hD₁,
        fun hηlt hppos _ => lt_of_le_of_lt hCQ (hC₁s hηlt hppos),
        fun hstrict _ => lt_of_le_of_lt hDQ (hD₁s hstrict)⟩
    · push Not at hex
      exact ⟨P, hP, hex, le_rfl, le_rfl, fun _ _ h => absurd h (by push Not; exact hex),
        fun _ h => absurd h (by push Not; exact hex)⟩

/-- Constant-price no-charging theorem under monotone `δ1C` and positive cost weight `wC ∈ (0, 1]`:
under constant positive prices and `0 < η < 1`, no optimal feasible schedule ever charges. -/
theorem no_charging_optimal_of_const_price_monotone {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : MonotoneOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η pConst wC : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hp : 0 < pConst) (hw0 : 0 < wC) (hw1 : wC ≤ 1) {T : ℕ} {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (multiObjective bp δ1C soc0 η wC (fun _ => pConst))
      (feasibleScheduleSet bp soc0 T) P) :
    ∀ t : Fin T, P t ≤ 0 := by
  by_contra hex; push Not at hex
  obtain ⟨Q, hQ, _, _, hDQ, hCQs, _⟩ :=
    exists_nonpos_dominating_schedule hbp hδ hsoc0 hη0 hη1.le hp.le P hP
  have hobj : multiObjective bp δ1C soc0 η wC (fun _ => pConst) Q <
      multiObjective bp δ1C soc0 η wC (fun _ => pConst) P := by
    rw [multiObjective_def, multiObjective_def]
    linarith [mul_lt_mul_of_pos_left (hCQs hη1 hp hex) hw0,
      mul_le_mul_of_nonneg_left hDQ (sub_nonneg.mpr hw1)]
  exact hobj.not_ge ((isMinOn_iff.mp hmin) Q hQ)

/-- Constant-price no-charging theorem for ALL weights `wC ∈ [0, 1]`: under `0 < η < 1`,
constant positive prices, and strictly monotone `δ1C` on `[0, 100]`, every optimal feasible
schedule satisfies `P t ≤ 0` for every time step `t`. -/
theorem no_charging_optimal_of_const_price {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η pConst wC : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hp : 0 < pConst) (hw : wC ∈ Set.Icc 0 1) {T : ℕ} {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (multiObjective bp δ1C soc0 η wC (fun _ => pConst))
      (feasibleScheduleSet bp soc0 T) P) :
    ∀ t : Fin T, P t ≤ 0 := by
  rcases eq_or_lt_of_le hw.1 with rfl | hwpos
  · have hP0 := (isMinOn_multiObjective_zero_weight_iff hbp hδ hsoc0 η _ hP).mp hmin
    intro t; simp [hP0]
  · exact no_charging_optimal_of_const_price_monotone hbp hδ.monotoneOn hsoc0 hη0 hη1 hp
      hwpos hw.2 hP hmin

end ConstantPriceNoCharging

/-! ### 6. Cost-Only Extreme (`w_C = 1`) and Non-Uniqueness of Global Optima -/

section CostOnlyAndNonUniqueness

/-- Under physical battery parameters and SOC feasibility (`0 ≤ soc0 ≤ 100`), the net power sum
over the horizon is bounded below by `-(soc0 * bp.nominalPower / bp.deltaT)`. -/
theorem neg_energy_le_sum_of_isSocFeasible {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {T : ℕ}
    {P : Fin T → ℝ} (hP : IsSocFeasible bp soc0 P) :
    -(soc0 * bp.nominalPower / bp.deltaT) ≤ ∑ t : Fin T, P t := by
  have hlast := (socTrajectory_mem_Icc_of_isSocFeasible hsoc0 hP (Fin.last T)).1
  rw [socTrajectory_last, ← BatteryParams.nominalPower_def] at hlast
  have h1 : -soc0 ≤ (∑ t : Fin T, P t) * bp.deltaT / bp.nominalPower := by linarith
  have h2 := (div_le_div_iff₀ zero_lt_one hbp.nominalPower_pos).mp (by simpa using h1)
  rw [← neg_div, div_le_iff₀ hbp.deltaT_pos]; linarith

/-- Terminal SOC vanishes at the end of horizon `T` if and only if the net power sum equals
`-(soc0 * bp.nominalPower / bp.deltaT)`. -/
theorem socTrajectory_last_eq_zero_iff {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    socTrajectory bp soc0 P (Fin.last T) = 0 ↔
      ∑ t : Fin T, P t = -(soc0 * bp.nominalPower / bp.deltaT) := by
  rw [socTrajectory_last, ← BatteryParams.nominalPower_def]
  have hdt := hbp.deltaT_pos.ne'; have hnp := hbp.nominalPower_ne_zero
  constructor
  · intro h
    have h2 := (div_eq_iff hnp).mp (by linarith : (∑ t : Fin T, P t) * bp.deltaT / bp.nominalPower =
      -soc0)
    rw [← neg_div, eq_div_iff hdt]; linarith
  · intro h; rw [h]; field_simp; ring

/-- General lower bound on constant-price market cost over feasible schedules:
`-(η * pConst * (soc0 * bp.nominalPower / bp.deltaT)) ≤ marketCost η (fun _ => pConst) P`. -/
theorem marketCost_const_ge_neg_discharge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hp : 0 ≤ pConst) {T : ℕ} {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    -(η * pConst * (soc0 * bp.nominalPower / bp.deltaT)) ≤
      marketCost η (fun _ => pConst) P := by
  rw [mem_feasibleScheduleSet] at hP
  have hsum := neg_energy_le_sum_of_isSocFeasible hbp hsoc0 hP.2; rw [marketCost_const_eq]
  have hcoeff : 0 ≤ 1 / η - η := sub_nonneg.mpr ((le_div_iff₀ hη0).mpr (by nlinarith))
  have hmax : 0 ≤ (1 / η - η) * ∑ t : Fin T, max (P t) 0 :=
    mul_nonneg hcoeff (Finset.sum_nonneg fun t _ => le_max_right (P t) 0)
  nlinarith [mul_le_mul_of_nonneg_left (show -(η * (soc0 * bp.nominalPower / bp.deltaT)) ≤
    η * ∑ t : Fin T, P t + (1 / η - η) * ∑ t : Fin T, max (P t) 0 by nlinarith) hp]

/-- Characterization of achieving the constant-price complete-discharge market cost lower bound
under `0 < η < 1` and `0 < pConst`: a feasible schedule attains the bound if and only if it never
charges (`∀ t, P t ≤ 0`) and ends at `SOC_T = 0`. -/
theorem marketCost_const_eq_neg_discharge_iff {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp : 0 < pConst) {T : ℕ} {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    marketCost η (fun _ => pConst) P =
        -(η * pConst * (soc0 * bp.nominalPower / bp.deltaT)) ↔
      (∀ t : Fin T, P t ≤ 0) ∧ socTrajectory bp soc0 P (Fin.last T) = 0 := by
  rw [mem_feasibleScheduleSet] at hP; constructor
  · intro heq; rw [marketCost_const_eq] at heq
    have hsum_ge := neg_energy_le_sum_of_isSocFeasible hbp hsoc0 hP.2
    have hA_nn : 0 ≤ η * (∑ t : Fin T, P t + soc0 * bp.nominalPower / bp.deltaT) :=
      mul_nonneg hη0.le (by linarith)
    have hcoeff : 0 < 1 / η - η := sub_pos.mpr ((lt_div_iff₀ hη0).mpr (by nlinarith))
    have hB_nn : 0 ≤ (1 / η - η) * ∑ t : Fin T, max (P t) 0 :=
      mul_nonneg hcoeff.le (Finset.sum_nonneg fun t _ => le_max_right (P t) 0)
    have hsum_eq0 : η * (∑ t : Fin T, P t + soc0 * bp.nominalPower / bp.deltaT) +
        (1 / η - η) * ∑ t : Fin T, max (P t) 0 = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hp.ne'
    have hsum_eq : ∑ t : Fin T, P t = -(soc0 * bp.nominalPower / bp.deltaT) := by
      linarith [(mul_eq_zero.mp (by linarith :
        η * (∑ t : Fin T, P t + soc0 * bp.nominalPower / bp.deltaT) = 0)).resolve_left hη0.ne']
    have hmax0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => le_max_right (P t) 0).mp
      ((mul_eq_zero.mp (by linarith :
        (1 / η - η) * ∑ t : Fin T, max (P t) 0 = 0)).resolve_left hcoeff.ne')
    exact ⟨fun t => max_eq_right_iff.mp (hmax0 t (Finset.mem_univ t)),
      (socTrajectory_last_eq_zero_iff hbp soc0 P).mpr hsum_eq⟩
  · rintro ⟨hnonpos, hlast⟩
    rw [marketCost_const_eq, (socTrajectory_last_eq_zero_iff hbp soc0 P).mp hlast,
      Finset.sum_eq_zero fun t _ => max_eq_right (hnonpos t)]; ring
/-- Single-step full-discharge schedule discharging all initial SOC at step `0`. -/
noncomputable def singleStepFullDischarge (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) : Fin T → ℝ :=
  fun t => if (t : ℕ) = 0 then -(soc0 * bp.nominalPower / bp.deltaT) else 0
lemma singleStepFullDischarge_def (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) (t : Fin T) :
    singleStepFullDischarge bp soc0 T t =
      if (t : ℕ) = 0 then -(soc0 * bp.nominalPower / bp.deltaT) else 0 := by rfl
lemma singleStepFullDischarge_nonpos {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0) (T : ℕ) (t : Fin T) :
    singleStepFullDischarge bp soc0 T t ≤ 0 := by
  rw [singleStepFullDischarge_def]; split_ifs
  · exact neg_nonpos.mpr (div_nonneg (mul_nonneg hsoc0 hbp.nominalPower_pos.le) hbp.deltaT_pos.le)
  · exact le_rfl
/-- Feasibility of `singleStepFullDischarge` whenever `0 ≤ soc0 ≤ 100` and `soc0*V*I/ΔT ≤ pMax`. -/
theorem isScheduleFeasible_singleStepFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    (hcap : soc0 * bp.nominalPower / bp.deltaT ≤ bp.pMax) (T : ℕ) :
    singleStepFullDischarge bp soc0 T ∈ feasibleScheduleSet bp soc0 T := by
  rw [mem_feasibleScheduleSet, isPowerFeasible_iff, isSocFeasible_iff]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [singleStepFullDischarge_def]; split_ifs
    · rwa [abs_neg, abs_of_nonneg
        (div_nonneg (mul_nonneg hsoc0.1 hbp.nominalPower_pos.le) hbp.deltaT_pos.le)]
    · simpa using hbp.pMax_pos.le
  · let t0 : Fin T := ⟨0, Nat.zero_lt_of_lt t.isLt⟩
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (t.succ : ℕ)),
        singleStepFullDischarge bp soc0 T j = -(soc0 * bp.nominalPower / bp.deltaT) := by
      rw [Finset.sum_eq_single t0 (fun j _ hj => by
        simp [singleStepFullDischarge_def, show (j : ℕ) ≠ 0 from fun h0 => hj (Fin.ext h0)])
        fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t0, Nat.zero_lt_succ _⟩) h]
      simp [singleStepFullDischarge_def, t0]
    have hdt := hbp.deltaT_pos.ne'; have hnp := hbp.nominalPower_ne_zero
    rw [show socTrajectory bp soc0 (singleStepFullDischarge bp soc0 T) t.succ = 0 by
      rw [socTrajectory_eq_add_sum_filter, hsum, ← BatteryParams.nominalPower_def]
      field_simp; ring]; norm_num
/-- Terminal SOC under `singleStepFullDischarge` equals `0` for positive horizon `0 < T`. -/
theorem socTrajectory_last_singleStepFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) (soc0 : ℝ) {T : ℕ} (hT : 0 < T) :
    socTrajectory bp soc0 (singleStepFullDischarge bp soc0 T) (Fin.last T) = 0 := by
  let t0 : Fin T := ⟨0, hT⟩
  have hsum : ∑ t : Fin T, singleStepFullDischarge bp soc0 T t =
      -(soc0 * bp.nominalPower / bp.deltaT) := by
    rw [Finset.sum_eq_single t0 (fun t _ ht => by
      simp [singleStepFullDischarge_def, show (t : ℕ) ≠ 0 from fun h0 => ht (Fin.ext h0)])
      fun h => absurd (Finset.mem_univ t0) h]; simp [singleStepFullDischarge_def, t0]
  exact (socTrajectory_last_eq_zero_iff hbp soc0 _).mpr hsum
/-- Market cost of `singleStepFullDischarge` under constant price `pConst`. -/
theorem marketCost_singleStepFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0) (η pConst : ℝ) {T : ℕ}
    (hT : 0 < T) :
    marketCost η (fun _ => pConst) (singleStepFullDischarge bp soc0 T) =
      -(η * pConst * (soc0 * bp.nominalPower / bp.deltaT)) := by
  rw [marketCost_const_eq, (socTrajectory_last_eq_zero_iff hbp soc0 _).mp
    (socTrajectory_last_singleStepFullDischarge hbp soc0 hT),
    Finset.sum_eq_zero fun t _ => max_eq_right (singleStepFullDischarge_nonpos hbp hsoc0 T t)]; ring
/-- `singleStepFullDischarge` minimizes `multiObjective` at `wC = 1` under constant `pConst ≥ 0`. -/
theorem isMinOn_multiObjective_one_singleStepFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hp : 0 ≤ pConst) {T : ℕ} (hT : 0 < T) :
    IsMinOn (multiObjective bp δ1C soc0 η 1 (fun _ => pConst))
      (feasibleScheduleSet bp soc0 T) (singleStepFullDischarge bp soc0 T) := fun Q hQ => by
  change multiObjective bp δ1C soc0 η 1 (fun _ => pConst) (singleStepFullDischarge bp soc0 T) ≤
    multiObjective bp δ1C soc0 η 1 (fun _ => pConst) Q
  rw [multiObjective_one_weight, multiObjective_one_weight,
    marketCost_singleStepFullDischarge hbp hsoc0.1 η pConst hT]
  exact marketCost_const_ge_neg_discharge hbp hsoc0 hη0 hη1 hp hQ
/-- Uniform full-discharge schedule discharging `(1 / T)` of the initial SOC per step. -/
noncomputable def uniformFullDischarge (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) : Fin T → ℝ :=
  fun _ => -(soc0 * bp.nominalPower / bp.deltaT) / T
lemma uniformFullDischarge_def (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) (t : Fin T) :
    uniformFullDischarge bp soc0 T t = -(soc0 * bp.nominalPower / bp.deltaT) / T := by rfl
lemma uniformFullDischarge_nonpos {bp : BatteryParams} (hbp : IsPhysicalBatteryParams bp)
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0) (T : ℕ) (t : Fin T) :
    uniformFullDischarge bp soc0 T t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (div_nonneg (mul_nonneg hsoc0 hbp.nominalPower_pos.le) hbp.deltaT_pos.le)) (Nat.cast_nonneg T)

/-- Feasibility of `uniformFullDischarge` when `0 ≤ soc0 ≤ 100` and total energy fits `T*pMax`. -/
theorem isScheduleFeasible_uniformFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    (T : ℕ) (hcap : soc0 * bp.nominalPower / bp.deltaT ≤ (T : ℝ) * bp.pMax) :
    uniformFullDischarge bp soc0 T ∈ feasibleScheduleSet bp soc0 T := by
  rw [mem_feasibleScheduleSet, isPowerFeasible_iff, isSocFeasible_iff]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.zero_lt_of_lt t.isLt)
    have hnn := div_nonneg (mul_nonneg hsoc0.1 hbp.nominalPower_pos.le) hbp.deltaT_pos.le
    rw [uniformFullDischarge_def, neg_div, abs_neg, abs_of_nonneg (div_nonneg hnn hTpos.le)]
    exact (div_le_iff₀ hTpos).mpr (by linarith)
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.zero_lt_of_lt t.isLt)
    have hcard : (Finset.univ.filter (fun j : Fin T => (j : ℕ) < (t.succ : ℕ))).card =
        (t : ℕ) + 1 := by
      have hbij : Finset.univ.filter (fun j : Fin T => (j : ℕ) < (t.succ : ℕ)) =
          (Finset.range ((t : ℕ) + 1)).attachFin fun m hm =>
            lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_of_lt t.isLt) := by ext j; simp
      rw [hbij, Finset.card_attachFin, Finset.card_range]
    have hdt := hbp.deltaT_pos.ne'; have hnp := hbp.nominalPower_ne_zero; have hTn := hTpos.ne'
    have hsoc : socTrajectory bp soc0 (uniformFullDischarge bp soc0 T) t.succ =
        soc0 * (1 - (((t : ℕ) + 1 : ℕ) : ℝ) / T) := by
      rw [socTrajectory_eq_add_sum_filter, ← BatteryParams.nominalPower_def]
      simp only [uniformFullDischarge_def, Finset.sum_const, hcard, nsmul_eq_mul]; field_simp; ring
    rw [hsoc]
    have hle1 : (((t : ℕ) + 1 : ℕ) : ℝ) / T ≤ 1 :=
      (div_le_one hTpos).mpr (by exact_mod_cast Nat.succ_le_of_lt t.isLt)
    have hge0 : 0 ≤ (((t : ℕ) + 1 : ℕ) : ℝ) / T := div_nonneg (Nat.cast_nonneg _) hTpos.le
    exact ⟨mul_nonneg hsoc0.1 (sub_nonneg.mpr hle1), (mul_le_mul_of_nonneg_left
      (show 1 - (((t : ℕ) + 1 : ℕ) : ℝ) / T ≤ 1 by linarith) hsoc0.1).trans
      (by linarith [hsoc0.2])⟩

/-- Terminal SOC under `uniformFullDischarge` equals `0` for positive horizon `0 < T`. -/
theorem socTrajectory_last_uniformFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) (soc0 : ℝ) {T : ℕ} (hT : 0 < T) :
    socTrajectory bp soc0 (uniformFullDischarge bp soc0 T) (Fin.last T) = 0 := by
  have hsum : ∑ t : Fin T, uniformFullDischarge bp soc0 T t =
      -(soc0 * bp.nominalPower / bp.deltaT) := by
    have hTn : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    simp only [uniformFullDischarge_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp
  exact (socTrajectory_last_eq_zero_iff hbp soc0 _).mpr hsum

/-- Market cost of `uniformFullDischarge` under constant price `pConst`. -/
theorem marketCost_uniformFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0) (η pConst : ℝ) {T : ℕ}
    (hT : 0 < T) :
    marketCost η (fun _ => pConst) (uniformFullDischarge bp soc0 T) =
      -(η * pConst * (soc0 * bp.nominalPower / bp.deltaT)) := by
  rw [marketCost_const_eq, (socTrajectory_last_eq_zero_iff hbp soc0 _).mp
    (socTrajectory_last_uniformFullDischarge hbp soc0 hT),
    Finset.sum_eq_zero fun t _ => max_eq_right (uniformFullDischarge_nonpos hbp hsoc0 T t)]; ring

/-- `uniformFullDischarge` minimizes `multiObjective` at `wC = 1` under constant `pConst ≥ 0`. -/
theorem isMinOn_multiObjective_one_uniformFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    {T : ℕ} (hT : 0 < T) {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hp : 0 ≤ pConst) :
    IsMinOn (multiObjective bp δ1C soc0 η 1 (fun _ => pConst))
      (feasibleScheduleSet bp soc0 T) (uniformFullDischarge bp soc0 T) := fun Q hQ => by
  change multiObjective bp δ1C soc0 η 1 (fun _ => pConst) (uniformFullDischarge bp soc0 T) ≤
    multiObjective bp δ1C soc0 η 1 (fun _ => pConst) Q
  rw [multiObjective_one_weight, multiObjective_one_weight,
    marketCost_uniformFullDischarge hbp hsoc0.1 η pConst hT]
  exact marketCost_const_ge_neg_discharge hbp hsoc0 hη0 hη1 hp hQ

/-- For `2 ≤ T` and `0 < soc0`, `singleStepFullDischarge` and `uniformFullDischarge` are
distinct power schedules. -/
theorem singleStepFullDischarge_ne_uniformFullDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 < soc0) {T : ℕ} (hT : 2 ≤ T) :
    singleStepFullDischarge bp soc0 T ≠ uniformFullDischarge bp soc0 T := by
  intro h; have h0 := congrFun h ⟨0, by omega⟩
  simp only [singleStepFullDischarge_def, uniformFullDischarge_def, ↓reduceIte] at h0
  have he_pos := div_pos (mul_pos hsoc0 hbp.nominalPower_pos) hbp.deltaT_pos
  have hTgt : (1 : ℝ) < T := by exact_mod_cast hT
  have hdiv : -(soc0 * bp.nominalPower / bp.deltaT) <
      -(soc0 * bp.nominalPower / bp.deltaT) / T := by rw [lt_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- Full characterization of `wC = 1` global optima under constant positive prices and `0 < η < 1`
when total discharge capacity suffices (`soc0 * bp.nominalPower / bp.deltaT ≤ T * bp.pMax`): a
feasible schedule is optimal if and only if it never charges and ends at `SOC_T = 0`. -/
theorem isMinOn_multiObjective_one_const_iff {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) (δ1C : ℝ → ℝ) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    {T : ℕ} (hT : 0 < T) (hcap : soc0 * bp.nominalPower / bp.deltaT ≤ (T : ℝ) * bp.pMax)
    {η pConst : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hp : 0 < pConst) {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    IsMinOn (multiObjective bp δ1C soc0 η 1 (fun _ => pConst))
        (feasibleScheduleSet bp soc0 T) P ↔
      (∀ t : Fin T, P t ≤ 0) ∧ socTrajectory bp soc0 P (Fin.last T) = 0 := by
  rw [← marketCost_const_eq_neg_discharge_iff hbp hsoc0 hη0 hη1 hp hP]
  constructor
  · intro hmin
    have hle := (isMinOn_iff.mp hmin) _ (isScheduleFeasible_uniformFullDischarge hbp hsoc0 T hcap)
    rw [multiObjective_one_weight, multiObjective_one_weight,
      marketCost_uniformFullDischarge hbp hsoc0.1 η pConst hT] at hle
    exact le_antisymm hle (marketCost_const_ge_neg_discharge hbp hsoc0 hη0 hη1.le hp.le hP)
  · intro heq Q hQ
    change multiObjective bp δ1C soc0 η 1 (fun _ => pConst) P ≤
      multiObjective bp δ1C soc0 η 1 (fun _ => pConst) Q
    rw [multiObjective_one_weight, multiObjective_one_weight, heq]
    exact marketCost_const_ge_neg_discharge hbp hsoc0 hη0 hη1.le hp.le hQ

/-- Concrete 12-hour Sony US18650V3 witness demonstrating non-uniqueness of global optima at
`wC = 1` under constant positive prices and `defaultEfficiency`: both single-step full discharge and
uniform `1/12` discharge are feasible, distinct, and attain the same optimal cost. -/
theorem sonyUS18650V3_multiple_global_optima_twelve (δ1C : ℝ → ℝ) {pConst : ℝ} (hp : 0 < pConst) :
    let bp := sonyUS18650V3Params
    let soc0 : ℝ := 1 / 2
    let P1 := singleStepFullDischarge bp soc0 12
    let P12 := uniformFullDischarge bp soc0 12
    P1 ∈ feasibleScheduleSet bp soc0 12 ∧ P12 ∈ feasibleScheduleSet bp soc0 12 ∧ P1 ≠ P12 ∧
      IsMinOn (multiObjective bp δ1C soc0 defaultEfficiency 1 (fun _ => pConst))
        (feasibleScheduleSet bp soc0 12) P1 ∧
      IsMinOn (multiObjective bp δ1C soc0 defaultEfficiency 1 (fun _ => pConst))
        (feasibleScheduleSet bp soc0 12) P12 ∧
      multiObjective bp δ1C soc0 defaultEfficiency 1 (fun _ => pConst) P1 =
        -(defaultEfficiency * pConst * (soc0 * bp.nominalPower)) ∧
      multiObjective bp δ1C soc0 defaultEfficiency 1 (fun _ => pConst) P12 =
        -(defaultEfficiency * pConst * (soc0 * bp.nominalPower)) := by
  intro bp soc0 P1 P12
  have hbp := isPhysicalBatteryParams_sonyUS18650V3Params
  have hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100 := by norm_num [soc0]
  have hcap1 : soc0 * bp.nominalPower / bp.deltaT ≤ bp.pMax := by
    simp only [bp, soc0, sonyUS18650V3Params_nominalPower, sonyUS18650V3Params_deltaT,
      sonyUS18650V3Params_pMax]; norm_num
  have hcap12 : soc0 * bp.nominalPower / bp.deltaT ≤ (12 : ℝ) * bp.pMax := by
    linarith [show bp.pMax ≤ (12 : ℝ) * bp.pMax by norm_num [bp, sonyUS18650V3Params_pMax]]
  have hc1 : multiObjective bp δ1C soc0 defaultEfficiency 1 (fun _ => pConst) P1 =
      -(defaultEfficiency * pConst * (soc0 * bp.nominalPower)) := by
    rw [multiObjective_one_weight, marketCost_singleStepFullDischarge hbp hsoc0.1 _ pConst
      (by decide)]; simp [bp]
  have hc12 : multiObjective bp δ1C soc0 defaultEfficiency 1 (fun _ => pConst) P12 =
      -(defaultEfficiency * pConst * (soc0 * bp.nominalPower)) := by
    rw [multiObjective_one_weight, marketCost_uniformFullDischarge hbp hsoc0.1 _ pConst
      (by decide)]; simp [bp]
  exact ⟨isScheduleFeasible_singleStepFullDischarge hbp hsoc0 hcap1 12,
    isScheduleFeasible_uniformFullDischarge hbp hsoc0 12 hcap12,
    singleStepFullDischarge_ne_uniformFullDischarge hbp (by norm_num [soc0]) (T := 12) (by decide),
    isMinOn_multiObjective_one_singleStepFullDischarge hbp hsoc0
      defaultEfficiency_pos defaultEfficiency_lt_one.le hp.le (T := 12) (by decide),
    isMinOn_multiObjective_one_uniformFullDischarge hbp hsoc0 (T := 12) (by decide)
      defaultEfficiency_pos defaultEfficiency_lt_one.le hp.le, hc1, hc12⟩

end CostOnlyAndNonUniqueness

/-! ### 7. Varied-Price Arbitrage Threshold and Witness -/

section VariedPriceArbitrage

/-- Two-step charge-then-discharge arbitrage cycle: buy/charge `q` at time `tBuy` and
sell/discharge `-q` at time `tSell` (`0` elsewhere). -/
noncomputable def chargeAtThenDischarge {T : ℕ} (tBuy tSell : Fin T) (q : ℝ) : Fin T → ℝ :=
  fun t => (if t = tBuy then q else 0) + (if t = tSell then -q else 0)
lemma chargeAtThenDischarge_def {T : ℕ} (tBuy tSell : Fin T) (q : ℝ) (t : Fin T) :
    chargeAtThenDischarge tBuy tSell q t =
      (if t = tBuy then q else 0) + (if t = tSell then -q else 0) := by rfl
lemma chargeAtThenDischarge_buy {T : ℕ} {tBuy tSell : Fin T} (hne : tBuy ≠ tSell) (q : ℝ) :
    chargeAtThenDischarge tBuy tSell q tBuy = q := by simp [chargeAtThenDischarge_def, hne]
lemma chargeAtThenDischarge_sell {T : ℕ} {tBuy tSell : Fin T} (hne : tBuy ≠ tSell) (q : ℝ) :
    chargeAtThenDischarge tBuy tSell q tSell = -q := by
  simp [chargeAtThenDischarge_def, hne.symm]
lemma chargeAtThenDischarge_of_ne {T : ℕ} {tBuy tSell t : Fin T} (h1 : t ≠ tBuy) (h2 : t ≠ tSell)
    (q : ℝ) : chargeAtThenDischarge tBuy tSell q t = 0 := by
  simp [chargeAtThenDischarge_def, h1, h2]
/-- Net energy balance of any charge-then-discharge cycle is zero. -/
theorem sum_chargeAtThenDischarge {T : ℕ} (tBuy tSell : Fin T) (q : ℝ) :
    ∑ t : Fin T, chargeAtThenDischarge tBuy tSell q t = 0 := by
  simp [chargeAtThenDischarge_def, Finset.sum_add_distrib]
/-- Closed-form SOC trajectory of `chargeAtThenDischarge tBuy tSell q` when `tBuy < tSell`: it
stays at `soc0 + q * ΔT / (V_nom * I_{1C})` on `(tBuy, tSell]` and equals `soc0` elsewhere. -/
theorem socTrajectory_chargeAtThenDischarge (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    {tBuy tSell : Fin T} (hlt : tBuy < tSell) (q : ℝ) (k : Fin (T + 1)) :
    socTrajectory bp soc0 (chargeAtThenDischarge tBuy tSell q) k =
      if (tBuy : ℕ) < (k : ℕ) ∧ (k : ℕ) ≤ (tSell : ℕ) then
        soc0 + q * bp.deltaT / bp.nominalPower else soc0 := by
  rw [socTrajectory_eq_add_sum_filter bp, ← BatteryParams.nominalPower_def]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < (k : ℕ)),
      chargeAtThenDischarge tBuy tSell q j =
      if (tBuy : ℕ) < (k : ℕ) ∧ (k : ℕ) ≤ (tSell : ℕ) then q else 0 := by
    simp only [chargeAtThenDischarge_def, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_n : (tBuy : ℕ) < (tSell : ℕ) := hlt
    split_ifs <;> first | omega | ring
  rw [hsum]; split_ifs <;> ring

/-- Feasibility of `chargeAtThenDischarge tBuy tSell q` when `tBuy < tSell`, `0 ≤ q ≤ bp.pMax`,
`0 ≤ soc0`, and `soc0 + q * bp.deltaT / bp.nominalPower ≤ 100`. -/
theorem isScheduleFeasible_chargeAtThenDischarge {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0) {T : ℕ}
    {tBuy tSell : Fin T} (hlt : tBuy < tSell) {q : ℝ} (hq0 : 0 ≤ q) (hqmax : q ≤ bp.pMax)
    (hsoc100 : soc0 + q * bp.deltaT / bp.nominalPower ≤ 100) :
    chargeAtThenDischarge tBuy tSell q ∈ feasibleScheduleSet bp soc0 T := by
  rw [mem_feasibleScheduleSet, isPowerFeasible_iff, isSocFeasible_iff]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · by_cases h1 : t = tBuy
    · subst h1; rwa [chargeAtThenDischarge_buy hlt.ne q, abs_of_nonneg hq0]
    · by_cases h2 : t = tSell
      · subst h2; rwa [chargeAtThenDischarge_sell hlt.ne q, abs_neg, abs_of_nonneg hq0]
      · rw [chargeAtThenDischarge_of_ne h1 h2 q, abs_zero]; exact hbp.pMax_pos.le
  · rw [socTrajectory_chargeAtThenDischarge bp soc0 hlt q t.succ]
    have hinc := div_nonneg (mul_nonneg hq0 hbp.deltaT_pos.le) hbp.nominalPower_pos.le
    split_ifs
    · exact ⟨by linarith, hsoc100⟩
    · exact ⟨hsoc0, by linarith⟩

/-- Exact market cost of a charge-then-discharge cycle `chargeAtThenDischarge tBuy tSell q` for
`tBuy ≠ tSell` and `0 ≤ q`: `q * (prices tBuy / η - η * prices tSell)`. -/
theorem marketCost_chargeAtThenDischarge (η : ℝ) {T : ℕ} (prices : Fin T → ℝ)
    {tBuy tSell : Fin T} (hne : tBuy ≠ tSell) {q : ℝ} (hq : 0 ≤ q) :
    marketCost η prices (chargeAtThenDischarge tBuy tSell q) =
      q * (prices tBuy / η - η * prices tSell) := by
  rw [marketCost_def, sum_eq_add_two_of_zero hne _ fun t h1 h2 => by
    rw [chargeAtThenDischarge_of_ne h1 h2 q, stepMarketPower_zero, zero_mul]]
  rw [chargeAtThenDischarge_buy hne q, chargeAtThenDischarge_sell hne q,
    stepMarketPower_of_nonneg η hq]
  have hneg : stepMarketPower η (-q) = η * (-q) := (eq_or_lt_of_le hq).elim
    (fun h => by rw [← h, neg_zero, stepMarketPower_zero, mul_zero])
    fun h => stepMarketPower_of_neg η (neg_lt_zero.mpr h)
  rw [hneg]; ring
/-- Exact arbitrage profitability threshold: for `0 < η`, `0 < q`, and `tBuy ≠ tSell`,
`chargeAtThenDischarge tBuy tSell q` yields strictly negative market cost (net revenue) if and
only if `prices tBuy < η ^ 2 * prices tSell`. -/
theorem arbitrage_neg_marketCost_iff {η : ℝ} (hη : 0 < η) {T : ℕ} (prices : Fin T → ℝ)
    {tBuy tSell : Fin T} (hne : tBuy ≠ tSell) {q : ℝ} (hq : 0 < q) :
    marketCost η prices (chargeAtThenDischarge tBuy tSell q) < 0 ↔
      prices tBuy < η ^ 2 * prices tSell := by
  rw [marketCost_chargeAtThenDischarge η prices hne hq.le]
  have h1 : q * (prices tBuy / η - η * prices tSell) < 0 ↔
      prices tBuy / η - η * prices tSell < 0 :=
    ⟨fun h => by by_contra hge; exact h.not_ge (mul_nonneg hq.le (le_of_not_gt hge)),
      fun h => mul_neg_of_pos_of_neg hq h⟩
  rw [h1, sub_lt_zero, div_lt_iff₀ hη]; ring_nf

/-- Exact closed-form total degradation of a charge-then-discharge cycle when `tBuy < tSell`. -/
theorem totalDegradation_chargeAtThenDischarge (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ)
    {T : ℕ} {tBuy tSell : Fin T} (hlt : tBuy < tSell) (q : ℝ) :
    totalDegradation bp δ1C soc0 (chargeAtThenDischarge tBuy tSell q) =
      2 * (|δ1C (soc0 + q * bp.deltaT / bp.nominalPower) - δ1C soc0| *
        psiScaling (currentRate bp q)) := by
  rw [totalDegradation_def, sum_eq_add_two_of_zero hlt.ne _ fun t h1 h2 => by
    rw [stepDegradation_eq_mul, chargeAtThenDischarge_of_ne h1 h2 q, currentRate_zero,
      psiScaling_zero, mul_zero]]
  have hlt_n : (tBuy : ℕ) < (tSell : ℕ) := hlt
  have hbpv : socTrajectory bp soc0 (chargeAtThenDischarge tBuy tSell q) tBuy.castSucc = soc0 := by
    rw [socTrajectory_chargeAtThenDischarge bp soc0 hlt q]; simp
  have hbs : socTrajectory bp soc0 (chargeAtThenDischarge tBuy tSell q) tBuy.succ =
      soc0 + q * bp.deltaT / bp.nominalPower := by
    rw [socTrajectory_chargeAtThenDischarge bp soc0 hlt q]; simp [hlt_n]
  have hsp : socTrajectory bp soc0 (chargeAtThenDischarge tBuy tSell q) tSell.castSucc =
      soc0 + q * bp.deltaT / bp.nominalPower := by
    rw [socTrajectory_chargeAtThenDischarge bp soc0 hlt q]; simp [hlt_n]
  have hss : socTrajectory bp soc0 (chargeAtThenDischarge tBuy tSell q) tSell.succ = soc0 := by
    rw [socTrajectory_chargeAtThenDischarge bp soc0 hlt q]
    simp only [Fin.val_succ, show ¬ ((tBuy : ℕ) < (tSell : ℕ) + 1 ∧ (tSell : ℕ) + 1 ≤ (tSell : ℕ))
      by omega, ↓reduceIte]
  rw [stepDegradation_eq_mul, stepDegradation_eq_mul, stepDeg1C_def, stepDeg1C_def,
    hbpv, hbs, hsp, hss, chargeAtThenDischarge_buy hlt.ne q,
    chargeAtThenDischarge_sell hlt.ne q, currentRate_neg, abs_sub_comm]; ring

/-- When the weighted arbitrage gain `wC * q * (η * prices tSell - prices tBuy / η)` strictly
exceeds the weighted degradation `(1 - wC) * D`, the arbitrage cycle attains a strictly negative
`multiObjective` value, strictly beating the idle schedule `0`. -/
theorem multiObjective_chargeAtThenDischarge_lt_zero (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T : ℕ} (prices : Fin T → ℝ) {tBuy tSell : Fin T} (hne : tBuy ≠ tSell)
    {q : ℝ} (hq : 0 ≤ q)
    (hgain : (1 - wC) * totalDegradation bp δ1C soc0 (chargeAtThenDischarge tBuy tSell q) <
      wC * q * (η * prices tSell - prices tBuy / η)) :
    multiObjective bp δ1C soc0 η wC prices (chargeAtThenDischarge tBuy tSell q) < 0 := by
  rw [multiObjective_def bp, marketCost_chargeAtThenDischarge η prices hne hq]; linarith

/-- Under `hgain` and feasibility of `chargeAtThenDischarge tBuy tSell q`, the idle schedule `0`
is not optimal. -/
theorem not_isMinOn_zero_of_chargeAtThenDischarge (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T : ℕ} (prices : Fin T → ℝ) {tBuy tSell : Fin T} (hne : tBuy ≠ tSell)
    {q : ℝ} (hq : 0 ≤ q)
    (hfeas : chargeAtThenDischarge tBuy tSell q ∈ feasibleScheduleSet bp soc0 T)
    (hgain : (1 - wC) * totalDegradation bp δ1C soc0 (chargeAtThenDischarge tBuy tSell q) <
      wC * q * (η * prices tSell - prices tBuy / η)) :
    ¬ IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) 0 := by
  intro hmin; have hle := (isMinOn_iff.mp hmin) _ hfeas; rw [multiObjective_zero_schedule] at hle
  exact (multiObjective_chargeAtThenDischarge_lt_zero bp δ1C soc0 η wC prices hne hq hgain).not_ge
    hle

/-- Concrete varied-price arbitrage witness on `sonyUS18650V3Params` with `defaultEfficiency`
(`η = 0.95`), `benchmarkCumDeg1C`, equal weighting `wC = 1 / 2`, and `prices = ![1, 2]`:
`chargeAtThenDischarge 0 1 5` is feasible, satisfies `prices 0 < η^2 * prices 1`, achieves
strictly negative `multiObjective`, and strictly beats the idle schedule `0`. -/
theorem sonyUS18650V3_varied_price_arbitrage_witness :
    let bp := sonyUS18650V3Params
    let prices : Fin 2 → ℝ := ![1, 2]
    let P := chargeAtThenDischarge (0 : Fin 2) 1 5
    P ∈ feasibleScheduleSet bp 0 2 ∧ prices 0 < defaultEfficiency ^ 2 * prices 1 ∧
      multiObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2) prices P < 0 ∧
      ¬ IsMinOn (multiObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2) prices)
          (feasibleScheduleSet bp 0 2) 0 := by
  intro bp prices P
  have hbp := isPhysicalBatteryParams_sonyUS18650V3Params; have hlt : (0 : Fin 2) < 1 := by decide
  have hfeas : P ∈ feasibleScheduleSet bp 0 2 :=
    isScheduleFeasible_chargeAtThenDischarge hbp le_rfl hlt (by norm_num) (by norm_num [bp]) (by
      simp only [sonyUS18650V3Params_deltaT, sonyUS18650V3Params_nominalPower]; norm_num)
  have harb : prices 0 < defaultEfficiency ^ 2 * prices 1 := by
    simp only [prices, Matrix.cons_val_zero, Matrix.cons_val_one, defaultEfficiency_def]; norm_num
  have hdeg : totalDegradation bp benchmarkCumDeg1C 0 P < 1 / 50 := by
    rw [totalDegradation_chargeAtThenDischarge bp benchmarkCumDeg1C 0 hlt 5]
    have hx : (0 + 5 * bp.deltaT / bp.nominalPower) / 100 = 10 / 1591 := by
      simp only [bp, sonyUS18650V3Params_deltaT, sonyUS18650V3Params_nominalPower]; norm_num
    have hexp : benchmarkCumDeg1C (0 + 5 * bp.deltaT / bp.nominalPower) -
        benchmarkCumDeg1C 0 ≤ 10 / 1581 := by
      rw [benchmarkCumDeg1C_zero, sub_zero, benchmarkCumDeg1C_def, hx]
      have hneg : 1 - (10 : ℝ) / 1591 ≤ Real.exp (-(10 / 1591)) := by
        linarith [Real.add_one_le_exp (-(10 / 1591 : ℝ))]
      have hpos : (0 : ℝ) < 1 - 10 / 1591 := by norm_num
      have hinv : Real.exp (10 / 1591) ≤ (1 - (10 : ℝ) / 1591)⁻¹ := by
        rw [show Real.exp (10 / 1591) = (Real.exp (-(10 / 1591 : ℝ)))⁻¹ by
          rw [Real.exp_neg, inv_inv]]; gcongr
      linarith [show (1 - (10 : ℝ) / 1591)⁻¹ - 1 = 10 / 1581 by norm_num]
    have hnn : 0 ≤ benchmarkCumDeg1C (0 + 5 * bp.deltaT / bp.nominalPower) - benchmarkCumDeg1C 0 :=
      sub_nonneg.mpr (strictMono_benchmarkCumDeg1C.monotone (by
        linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hbp.deltaT_pos.le)
          hbp.nominalPower_pos.le]))
    have hpsi : psiScaling (currentRate bp 5) ≤ 1 := by
      have hlt1 : currentRate bp 5 < 1 := by
        simpa [currentRate_def, bp, BatteryParams.nominalPower_def] using
          sonyUS18650V3Params_maxCurrentRate_lt_one
      exact (psiScaling_eq_of_mem_Icc (currentRate_nonneg hbp 5) hlt1.le).symm ▸ hlt1.le
    rw [abs_of_nonneg hnn]
    calc 2 * ((benchmarkCumDeg1C (0 + 5 * bp.deltaT / bp.nominalPower) - benchmarkCumDeg1C 0) *
          psiScaling (currentRate bp 5))
      _ ≤ 2 * ((10 / 1581) * 1) := by gcongr; exact psiScaling_nonneg _
      _ < 1 / 50 := by norm_num
  have hgain : (1 - (1 / 2 : ℝ)) * totalDegradation bp benchmarkCumDeg1C 0 P <
      (1 / 2 : ℝ) * 5 * (defaultEfficiency * prices 1 - prices 0 / defaultEfficiency) := by
    rw [show (1 / 2 : ℝ) * 5 * (defaultEfficiency * prices 1 - prices 0 / defaultEfficiency) =
      161 / 76 by simp only [prices, Matrix.cons_val_zero, Matrix.cons_val_one,
        defaultEfficiency_def]; norm_num]; linarith
  exact ⟨hfeas, harb,
    multiObjective_chargeAtThenDischarge_lt_zero bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
      prices hlt.ne (by norm_num) hgain,
    not_isMinOn_zero_of_chargeAtThenDischarge bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
      prices hlt.ne (by norm_num) hfeas hgain⟩
end VariedPriceArbitrage
end
end Papers.arxiv_2205_15440
