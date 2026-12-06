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

public import Papers.arxiv_2205_15440.BatteryDegradation
public import Papers.arxiv_2205_15440.CostAndScalarization
public import Papers.arxiv_2205_15440.GaussianProcessForecast
public import Papers.arxiv_2205_15440.PenaltyOptimization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact

/-!
# End-to-End Battery Schedule Synthesis under GP Forecasts and Quadratic Penalties

This module synthesizes the battery degradation model (`BatteryDegradation`), asymmetric cost and
Pareto scalarization (`CostAndScalarization`), locally periodic Gaussian process (GP) price
forecasting (`GaussianProcessForecast`), and quadratic penalty convergence (`PenaltyOptimization`)
from Azoulay and Carballal (*Lithium-Ion Battery Charging Schedule Optimization to Balance
Battery Usage and Degradation*, `arXiv:2205.15440`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Consumer battery objectives**: `avgBatteryObjective`, `selectedSampleBatteryObjective`,
  `riskAverseBatteryObjective`, `continuous_avgBatteryObjective`,
  `continuous_selectedSampleBatteryObjective`, `continuous_riskAverseBatteryObjective`,
  `exists_isMinOn_avgBatteryObjective`, `exists_isMinOn_selectedSampleBatteryObjective`,
  `exists_isMinOn_selectedSampleBatteryObjective_twentyFour_ten`,
  `isEfficient_of_isMinOn_selectedSampleBatteryObjective`,
  `exists_isMinOn_riskAverseBatteryObjective`,
  `exists_isMinOn_riskAverseBatteryObjective_twentyFour_ten`,
  `isMinOn_avgBatteryObjective_zero_weight_iff`,
  `isMinOn_riskAverseBatteryObjective_zero_weight_iff`,
  `riskAverseBatteryObjective_eq_worstCase`, `selectedSampleBatteryObjective_minimax_le`,
  `convexOn_riskAverseBatteryObjective_one`.
- **Penalized multi-objective Courant & Pareto convergence**: `penalizedMultiObjective`,
  `penalizedMultiObjective_coercive_bound`, `bddBelow_penalizedMultiObjective`,
  `exists_isMinOn_penalizedMultiObjective_univ`,
  `courant_penalizedMultiObjective_clusterPt_isMinOn`,
  `exists_clusterPt_courant_penalizedMultiObjective_isMinOn`,
  `courant_penalizedMultiObjective_pareto_efficient`,
  `exists_courant_penalizedMultiObjective_pareto_efficient`.
- **End-to-end non-vacuity witness**: `sonyUS18650V3_full_pipeline_witness`.

## Source correspondence

- `Write_Up.tex`, Subsections "Consumer Modelling",
  "Optimization Methods", "Varied Prices", and "Predicted Prices": `avgBatteryObjective`,
  `selectedSampleBatteryObjective`, `exists_isMinOn_selectedSampleBatteryObjective_twentyFour_ten`,
  `isEfficient_of_isMinOn_selectedSampleBatteryObjective`, `riskAverseBatteryObjective`,
  `exists_isMinOn_riskAverseBatteryObjective_twentyFour_ten`, `penalizedMultiObjective`,
  `courant_penalizedMultiObjective_pareto_efficient`, and `sonyUS18650V3_full_pipeline_witness`.

## Formalization Notes

- `Write_Up.tex` (line 255) describes the risk-averse consumer as taking `n_s` samples and
  optimizing over the worst case; lines 259, 344, 349, and 400 clarify that the paper's
  experiments pre-select a single worst-case sample trajectory before optimizing (formalized by
  `selectedSampleBatteryObjective`, whose interior-weight minimizers are strictly Pareto
  efficient on that trajectory as in Figure 14), whereas `riskAverseBatteryObjective` formalizes
  the joint minimax objective `max_s f(P; samples s)` over all `n_s` samples (`max_s min_P ≤
  min_P max_s` via `selectedSampleBatteryObjective_minimax_le`).
-/

namespace Papers.arxiv_2205_15440

public section

open Filter Set Topology
open scoped BigOperators

/-! ### 1. Average and Risk-Averse Battery Objectives under GP Price Forecasts -/

section ConsumerBatteryObjectives

/-- Average-consumer multi-objective evaluated at the GP predicted price mean vector. -/
noncomputable def avgBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ)
    (P : Fin T → ℝ) : ℝ :=
  avgConsumerObjective (multiObjective bp δ1C soc0 η wC)
    (gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs) P

/-- Definitional expansion of `avgBatteryObjective`. -/
lemma avgBatteryObjective_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) (P : Fin T → ℝ) :
    avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs P =
      avgConsumerObjective (multiObjective bp δ1C soc0 η wC)
        (gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs) P := by rfl

/-- Expresses `avgBatteryObjective` directly as `multiObjective` at the GP price mean. -/
lemma avgBatteryObjective_eq_multiObjective (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) (P : Fin T → ℝ) :
    avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs P =
      multiObjective bp δ1C soc0 η wC
        (gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs) P := by
  rw [avgBatteryObjective_def bp δ1C soc0 η wC priorMean kp, avgConsumerObjective_def]

/-- At `wC = 0`, `avgBatteryObjective` collapses identically to `totalDegradation`. -/
@[simp, grind =]
theorem avgBatteryObjective_zero_weight (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) (P : Fin T → ℝ) :
    avgBatteryObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs P =
      totalDegradation bp δ1C soc0 P := by
  rw [avgBatteryObjective_eq_multiObjective bp δ1C soc0 η 0 priorMean kp,
    multiObjective_zero_weight]

/-- At `wC = 1`, `avgBatteryObjective` collapses identically to `marketCost` at the GP price
mean. -/
@[simp, grind =]
theorem avgBatteryObjective_one_weight (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η : ℝ)
    (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) (P : Fin T → ℝ) :
    avgBatteryObjective bp δ1C soc0 η 1 priorMean kp hTrain hTest eObs P =
      marketCost η
        (gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs) P := by
  rw [avgBatteryObjective_eq_multiObjective bp δ1C soc0 η 1 priorMean kp,
    multiObjective_one_weight]

/-- At the idle schedule `0`, `avgBatteryObjective` vanishes for all parameters and forecasts. -/
@[simp, grind =]
theorem avgBatteryObjective_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) :
    avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs 0 = 0 := by
  rw [avgBatteryObjective_eq_multiObjective bp δ1C soc0 η wC priorMean kp,
    multiObjective_zero_schedule]

/-- Pre-selected worst-case sample battery multi-objective evaluating `multiObjective` at a chosen
sample trajectory `samples sStar` (matching `Write_Up.tex` lines 259, 344, 349, 400). -/
noncomputable def selectedSampleBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ)
    (sStar : Fin (ns + 1)) (P : Fin T → ℝ) : ℝ :=
  selectedSampleObjective (multiObjective bp δ1C soc0 η wC) samples sStar P

/-- Definitional expansion of `selectedSampleBatteryObjective`. -/
lemma selectedSampleBatteryObjective_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (sStar : Fin (ns + 1)) (P : Fin T → ℝ) :
    selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar P =
      selectedSampleObjective (multiObjective bp δ1C soc0 η wC) samples sStar P := by rfl

/-- Expresses `selectedSampleBatteryObjective` directly as `multiObjective` on `samples sStar`. -/
lemma selectedSampleBatteryObjective_eq_multiObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ)
    (sStar : Fin (ns + 1)) (P : Fin T → ℝ) :
    selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar P =
      multiObjective bp δ1C soc0 η wC (samples sStar) P := by
  rw [selectedSampleBatteryObjective_def bp, selectedSampleObjective_def]

/-- Continuity of `P ↦ selectedSampleBatteryObjective ... P` whenever `δ1C` is continuous. -/
theorem continuous_selectedSampleBatteryObjective (bp : BatteryParams) {δ1C : ℝ → ℝ}
    (hδ : Continuous δ1C) (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ)
    (sStar : Fin (ns + 1)) :
    Continuous (selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar) := by
  have heq : selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar =
      multiObjective bp δ1C soc0 η wC (samples sStar) :=
    funext (selectedSampleBatteryObjective_eq_multiObjective bp δ1C soc0 η wC samples sStar)
  rw [heq]
  exact continuous_multiObjective bp hδ soc0 η wC (samples sStar)

/-- Existence of a global feasible minimizer for a pre-selected worst-case sample
`samples sStar`. -/
theorem exists_isMinOn_selectedSampleBatteryObjective {bp : BatteryParams} (hp : 0 ≤ bp.pMax)
    {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    (η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (sStar : Fin (ns + 1)) :
    ∃ P ∈ feasibleScheduleSet bp soc0 T,
      IsMinOn (selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar)
        (feasibleScheduleSet bp soc0 T) P := by
  have heq : selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar =
      multiObjective bp δ1C soc0 η wC (samples sStar) :=
    funext (selectedSampleBatteryObjective_eq_multiObjective bp δ1C soc0 η wC samples sStar)
  rw [heq]
  exact exists_isMinOn_multiObjective_feasibleScheduleSet hp hδ hsoc0 η wC (samples sStar)

/-- Existence of a global feasible minimizer over a `24`-hour horizon for a pre-selected sample
among `10` GP price forecast samples (`ns = 9`). -/
theorem exists_isMinOn_selectedSampleBatteryObjective_twentyFour_ten {bp : BatteryParams}
    (hp : 0 ≤ bp.pMax) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η wC : ℝ) (samples : Fin 10 → Fin 24 → ℝ)
    (sStar : Fin 10) :
    ∃ P ∈ feasibleScheduleSet bp soc0 24,
      IsMinOn (selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar)
        (feasibleScheduleSet bp soc0 24) P :=
  exists_isMinOn_selectedSampleBatteryObjective hp hδ hsoc0 η wC samples sStar

/-- Any feasible minimizer of `selectedSampleBatteryObjective` with interior weight `wC ∈ (0, 1)`
is strictly Pareto efficient for `batteryObjVec` under the selected price sample `samples sStar`. -/
theorem isEfficient_of_isMinOn_selectedSampleBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) {wC : ℝ} (hw : wC ∈ Set.Ioo 0 1) {T ns : ℕ}
    (samples : Fin (ns + 1) → Fin T → ℝ) (sStar : Fin (ns + 1)) {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar)
      (feasibleScheduleSet bp soc0 T) P) :
    Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
      (batteryObjVec bp δ1C soc0 η (samples sStar)) P := by
  have heq : selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar =
      multiObjective bp δ1C soc0 η wC (samples sStar) :=
    funext (selectedSampleBatteryObjective_eq_multiObjective bp δ1C soc0 η wC samples sStar)
  rw [heq] at hmin
  exact isEfficient_batteryObjVec_of_isMinOn_multiObjective bp δ1C soc0 η hw (samples sStar) hP hmin

/-- Risk-averse minimax consumer multi-objective maximizing `multiObjective` over `ns + 1` price
samples. -/
noncomputable def riskAverseBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) : ℝ :=
  riskAverseObjective (multiObjective bp δ1C soc0 η wC) samples P

/-- Definitional expansion of `riskAverseBatteryObjective`. -/
lemma riskAverseBatteryObjective_def (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) :
    riskAverseBatteryObjective bp δ1C soc0 η wC samples P =
      riskAverseObjective (multiObjective bp δ1C soc0 η wC) samples P := by rfl

/-- Every sampled scenario objective is bounded above by `riskAverseBatteryObjective`. -/
theorem le_riskAverseBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 η wC : ℝ)
    {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) (s : Fin (ns + 1)) :
    multiObjective bp δ1C soc0 η wC (samples s) P ≤
      riskAverseBatteryObjective bp δ1C soc0 η wC samples P := by
  rw [riskAverseBatteryObjective_def]
  exact le_riskAverseObjective (multiObjective bp δ1C soc0 η wC) samples P s

/-- Pre-selected single-sample battery objective is bounded above by minimax
`riskAverseBatteryObjective`. -/
theorem selectedSampleBatteryObjective_le_riskAverseBatteryObjective (bp : BatteryParams)
    (δ1C : ℝ → ℝ) (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ)
    (sStar : Fin (ns + 1)) (P : Fin T → ℝ) :
    selectedSampleBatteryObjective bp δ1C soc0 η wC samples sStar P ≤
      riskAverseBatteryObjective bp δ1C soc0 η wC samples P := by
  rw [selectedSampleBatteryObjective_eq_multiObjective]
  exact le_riskAverseBatteryObjective bp δ1C soc0 η wC samples P sStar

/-- Weak minimax inequality relating pre-selected single-sample optimization (`max_s min_P`) to
joint minimax optimization (`min_P max_s`) over any feasible set `S`. -/
theorem selectedSampleBatteryObjective_minimax_le (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) {S : Set (Fin T → ℝ)}
    {P_s : Fin (ns + 1) → Fin T → ℝ} {P_mm : Fin T → ℝ} (hP_mm : P_mm ∈ S)
    (hmin_s : ∀ s : Fin (ns + 1),
      IsMinOn (selectedSampleBatteryObjective bp δ1C soc0 η wC samples s) S (P_s s)) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun s => selectedSampleBatteryObjective bp δ1C soc0 η wC samples s (P_s s)) ≤
      riskAverseBatteryObjective bp δ1C soc0 η wC samples P_mm := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun s _ => ?_
  calc selectedSampleBatteryObjective bp δ1C soc0 η wC samples s (P_s s)
      ≤ selectedSampleBatteryObjective bp δ1C soc0 η wC samples s P_mm := hmin_s s hP_mm
    _ ≤ riskAverseBatteryObjective bp δ1C soc0 η wC samples P_mm :=
        selectedSampleBatteryObjective_le_riskAverseBatteryObjective
          bp δ1C soc0 η wC samples s P_mm

/-- Worst-case scenario bridge: `riskAverseBatteryObjective` equals `multiObjective` evaluated at
the sample selected by `worstCaseSampleIdx`. -/
theorem riskAverseBatteryObjective_eq_worstCase (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) :
    riskAverseBatteryObjective bp δ1C soc0 η wC samples P =
      multiObjective bp δ1C soc0 η wC
        (samples (worstCaseSampleIdx (multiObjective bp δ1C soc0 η wC) samples P)) P := by
  rw [riskAverseBatteryObjective_def bp, worstCaseSampleIdx_spec]

/-- At `wC = 0`, `riskAverseBatteryObjective` collapses identically to `totalDegradation` for every
price forecast ensemble `samples`. -/
@[simp, grind =]
theorem riskAverseBatteryObjective_zero_weight (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) (P : Fin T → ℝ) :
    riskAverseBatteryObjective bp δ1C soc0 η 0 samples P =
      totalDegradation bp δ1C soc0 P := by
  rw [riskAverseBatteryObjective_eq_worstCase bp, multiObjective_zero_weight]

/-- At the idle schedule `0`, `riskAverseBatteryObjective` vanishes for all parameters and
samples. -/
@[simp, grind =]
theorem riskAverseBatteryObjective_zero_schedule (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) :
    riskAverseBatteryObjective bp δ1C soc0 η wC samples 0 = 0 := by
  rw [riskAverseBatteryObjective_eq_worstCase bp, multiObjective_zero_schedule]

/-- When the GP predicted price mean appears among `samples`, `avgBatteryObjective` is bounded above
by `riskAverseBatteryObjective`. -/
theorem avgBatteryObjective_le_riskAverseBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC : ℝ) (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T ns : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ)
    (samples : Fin (ns + 1) → Fin T → ℝ)
    (hmem : ∃ s, samples s =
      gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs)
    (P : Fin T → ℝ) :
    avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs P ≤
      riskAverseBatteryObjective bp δ1C soc0 η wC samples P := by
  rw [avgBatteryObjective_def bp δ1C soc0 η wC priorMean kp, riskAverseBatteryObjective_def]
  exact avgConsumerObjective_le_riskAverseObjective (multiObjective bp δ1C soc0 η wC) _
    samples hmem P

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    (S : Finset ι) (hS : S.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x => S.sup' hS (fun i => f i x)) := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a s)
      have hfs : Continuous (fun x => s.sup' hs (fun i => f i x)) :=
        ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      have heq :
          (fun x => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun i => f i x)) =
            fun x => max (f a x) (s.sup' hs (fun i => f i x)) := by
        ext x
        exact Finset.sup'_cons (H := hs) (f := fun i => f i x)
      rw [heq]
      exact hfa.max hfs

/-- Continuity of `P ↦ avgBatteryObjective ... P` whenever `δ1C` is continuous. -/
theorem continuous_avgBatteryObjective (bp : BatteryParams) {δ1C : ℝ → ℝ}
    (hδ : Continuous δ1C) (soc0 η wC : ℝ) (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams)
    {m T : ℕ} (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) :
    Continuous (avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs) := by
  change Continuous fun P : Fin T → ℝ =>
    avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs P
  simp_rw [avgBatteryObjective_eq_multiObjective]
  exact continuous_multiObjective bp hδ soc0 η wC _

/-- Continuity of `P ↦ riskAverseBatteryObjective ... P` whenever `δ1C` is continuous. -/
theorem continuous_riskAverseBatteryObjective (bp : BatteryParams) {δ1C : ℝ → ℝ}
    (hδ : Continuous δ1C) (soc0 η wC : ℝ) {T ns : ℕ}
    (samples : Fin (ns + 1) → Fin T → ℝ) :
    Continuous (riskAverseBatteryObjective bp δ1C soc0 η wC samples) := by
  change Continuous fun P : Fin T → ℝ =>
    riskAverseBatteryObjective bp δ1C soc0 η wC samples P
  simp_rw [riskAverseBatteryObjective_def, riskAverseObjective_def]
  exact continuous_finset_sup' Finset.univ Finset.univ_nonempty _ fun s _ =>
    continuous_multiObjective bp hδ soc0 η wC (samples s)

/-- Existence of a global feasible minimizer for `avgBatteryObjective` under GP forecasts. -/
theorem exists_isMinOn_avgBatteryObjective {bp : BatteryParams} (hp : 0 ≤ bp.pMax)
    {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    (η wC : ℝ) (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) :
    ∃ P ∈ feasibleScheduleSet bp soc0 T,
      IsMinOn (avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs)
        (feasibleScheduleSet bp soc0 T) P :=
  (isCompact_feasibleScheduleSet bp soc0 T).exists_isMinOn
    (feasibleScheduleSet_nonempty hp hsoc0 T)
    (continuous_avgBatteryObjective bp hδ soc0 η wC priorMean kp hTrain hTest eObs).continuousOn

/-- Existence of a global feasible minimizer for `riskAverseBatteryObjective` over `ns + 1`
price forecast samples. -/
theorem exists_isMinOn_riskAverseBatteryObjective {bp : BatteryParams} (hp : 0 ≤ bp.pMax)
    {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100)
    (η wC : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) :
    ∃ P ∈ feasibleScheduleSet bp soc0 T,
      IsMinOn (riskAverseBatteryObjective bp δ1C soc0 η wC samples)
        (feasibleScheduleSet bp soc0 T) P :=
  (isCompact_feasibleScheduleSet bp soc0 T).exists_isMinOn
    (feasibleScheduleSet_nonempty hp hsoc0 T)
    (continuous_riskAverseBatteryObjective bp hδ soc0 η wC samples).continuousOn

/-- Existence of a global feasible risk-averse minimizer over a `24`-hour trading horizon with `10`
price forecast samples (`ns = 9`). -/
theorem exists_isMinOn_riskAverseBatteryObjective_twentyFour_ten {bp : BatteryParams}
    (hp : 0 ≤ bp.pMax) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η wC : ℝ) (samples : Fin 10 → Fin 24 → ℝ) :
    ∃ P ∈ feasibleScheduleSet bp soc0 24,
      IsMinOn (riskAverseBatteryObjective bp δ1C soc0 η wC samples)
        (feasibleScheduleSet bp soc0 24) P :=
  exists_isMinOn_riskAverseBatteryObjective hp hδ hsoc0 η wC samples

/-- Any feasible minimizer of `avgBatteryObjective` with interior weight `wC ∈ (0, 1)` is strictly
Pareto efficient under the GP predicted price vector. -/
theorem isEfficient_of_isMinOn_avgBatteryObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) {wC : ℝ} (hw : wC ∈ Set.Ioo 0 1) (priorMean : ℝ → ℝ)
    (kp : LocallyPeriodicParams) {m T : ℕ} (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ)
    (eObs : Fin m → ℝ) {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (avgBatteryObjective bp δ1C soc0 η wC priorMean kp hTrain hTest eObs)
      (feasibleScheduleSet bp soc0 T) P) :
    Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
      (batteryObjVec bp δ1C soc0 η
        (gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs)) P := by
  apply isEfficient_batteryObjVec_of_isMinOn_multiObjective bp δ1C soc0 η hw _ hP
  intro Q hQ
  simpa [avgBatteryObjective_eq_multiObjective bp δ1C soc0 η wC priorMean kp] using hmin hQ

/-- At `wC = 0`, the idle schedule `0` globally minimizes `avgBatteryObjective` on
`feasibleScheduleSet` regardless of the GP price forecast. -/
theorem isMinOn_avgBatteryObjective_zero_weight (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) (priorMean : ℝ → ℝ) (kp : LocallyPeriodicParams) {m T : ℕ}
    (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ) (eObs : Fin m → ℝ) :
    IsMinOn (avgBatteryObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs)
      (feasibleScheduleSet bp soc0 T) 0 := by
  intro Q _
  change avgBatteryObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs 0 ≤
    avgBatteryObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs Q
  rw [avgBatteryObjective_zero_schedule, avgBatteryObjective_zero_weight]
  exact totalDegradation_nonneg bp δ1C soc0 Q

/-- At `wC = 0` under physical battery parameters, `0 ≤ soc0 ≤ 100`, and strictly monotone `δ1C`
on `[0, 100]`, the idle schedule `0` is the unique feasible minimizer of `avgBatteryObjective`. -/
theorem isMinOn_avgBatteryObjective_zero_weight_iff {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η : ℝ) (priorMean : ℝ → ℝ)
    (kp : LocallyPeriodicParams) {m T : ℕ} (hTrain : Fin m → ℝ) (hTest : Fin T → ℝ)
    (eObs : Fin m → ℝ) {P : Fin T → ℝ} (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    IsMinOn (avgBatteryObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs)
        (feasibleScheduleSet bp soc0 T) P ↔
      P = 0 := by
  have heq :
      avgBatteryObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs =
        multiObjective bp δ1C soc0 η 0
          (gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs) := by
    ext Q
    exact avgBatteryObjective_eq_multiObjective bp δ1C soc0 η 0 priorMean kp hTrain hTest eObs Q
  rw [heq]
  exact isMinOn_multiObjective_zero_weight_iff hbp hδ hsoc0 η _ hP

/-- At `wC = 0`, the idle schedule `0` globally minimizes `riskAverseBatteryObjective` on
`feasibleScheduleSet` regardless of the sampled price forecasts. -/
theorem isMinOn_riskAverseBatteryObjective_zero_weight (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η : ℝ) {T ns : ℕ} (samples : Fin (ns + 1) → Fin T → ℝ) :
    IsMinOn (riskAverseBatteryObjective bp δ1C soc0 η 0 samples)
      (feasibleScheduleSet bp soc0 T) 0 := by
  intro Q _
  change riskAverseBatteryObjective bp δ1C soc0 η 0 samples 0 ≤
    riskAverseBatteryObjective bp δ1C soc0 η 0 samples Q
  rw [riskAverseBatteryObjective_zero_schedule, riskAverseBatteryObjective_zero_weight]
  exact totalDegradation_nonneg bp δ1C soc0 Q

/-- At `wC = 0` under physical battery parameters, `0 ≤ soc0 ≤ 100`, and strictly monotone `δ1C`
on `[0, 100]`, the idle schedule `0` is the unique feasible minimizer of
`riskAverseBatteryObjective`. -/
theorem isMinOn_riskAverseBatteryObjective_zero_weight_iff {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} (hδ : StrictMonoOn δ1C (Set.Icc 0 100))
    {soc0 : ℝ} (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η : ℝ) {T ns : ℕ}
    (samples : Fin (ns + 1) → Fin T → ℝ) {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    IsMinOn (riskAverseBatteryObjective bp δ1C soc0 η 0 samples)
        (feasibleScheduleSet bp soc0 T) P ↔
      P = 0 := by
  constructor
  · intro hmin
    have hle := (isMinOn_iff.mp hmin) 0
      ((mem_feasibleScheduleSet_iff bp soc0 T 0).mpr
        (isScheduleFeasible_zero hbp.pMax_pos.le hsoc0 T))
    rw [riskAverseBatteryObjective_zero_schedule, riskAverseBatteryObjective_zero_weight] at hle
    exact (totalDegradation_eq_zero_iff_of_feasible hbp hδ hsoc0
      ((mem_feasibleScheduleSet_iff bp soc0 T P).mp hP)).mp
      (le_antisymm hle (totalDegradation_nonneg bp δ1C soc0 P))
  · rintro rfl
    exact isMinOn_riskAverseBatteryObjective_zero_weight bp δ1C soc0 η samples

/-- When `wC = 1`, `0 < η ≤ 1`, and all sampled prices are nonnegative, `riskAverseBatteryObjective`
is globally convex on `Fin T → ℝ`. -/
theorem convexOn_univ_riskAverseBatteryObjective_one (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 : ℝ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {T ns : ℕ}
    {samples : Fin (ns + 1) → Fin T → ℝ} (hnonneg : ∀ s t, 0 ≤ samples s t) :
    ConvexOn ℝ Set.univ (riskAverseBatteryObjective bp δ1C soc0 η 1 samples) := by
  change ConvexOn ℝ Set.univ fun P : Fin T → ℝ =>
    riskAverseBatteryObjective bp δ1C soc0 η 1 samples P
  simp_rw [riskAverseBatteryObjective_def]
  refine convexOn_riskAverseObjective convex_univ fun s => ?_
  have hconv := convexOn_marketCost hη0 hη1 (hnonneg s)
  simpa only [multiObjective_one_weight] using hconv

/-- When `wC = 1`, `0 < η ≤ 1`, and all sampled prices are nonnegative, `riskAverseBatteryObjective`
is convex on `feasibleScheduleSet bp soc0 T`. -/
theorem convexOn_riskAverseBatteryObjective_one (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {T ns : ℕ} {samples : Fin (ns + 1) → Fin T → ℝ}
    (hnonneg : ∀ s t, 0 ≤ samples s t) :
    ConvexOn ℝ (feasibleScheduleSet bp soc0 T)
      (riskAverseBatteryObjective bp δ1C soc0 η 1 samples) :=
  (convexOn_univ_riskAverseBatteryObjective_one bp δ1C soc0 hη0 hη1 hnonneg).subset
    (Set.subset_univ _) (convex_feasibleScheduleSet bp soc0 T)

end ConsumerBatteryObjectives

/-! ### 2. Penalized Multi-Objective Convergence and Pareto Efficiency -/

section PenalizedMultiObjective

/-- Unconstrained penalized multi-objective `f(P) + ρ * p_q(P)`. -/
noncomputable def penalizedMultiObjective (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC ρ : ℝ) {T : ℕ} (prices P : Fin T → ℝ) : ℝ :=
  penalizedObjective (multiObjective bp δ1C soc0 η wC prices) bp soc0 ρ P

/-- Definitional expansion of `penalizedMultiObjective`. -/
lemma penalizedMultiObjective_def (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC ρ : ℝ) {T : ℕ} (prices P : Fin T → ℝ) :
    penalizedMultiObjective bp δ1C soc0 η wC ρ prices P =
      penalizedObjective (multiObjective bp δ1C soc0 η wC prices) bp soc0 ρ P := by rfl

/-- Explicit additive expansion `multiObjective + ρ * quadPenalty`. -/
lemma penalizedMultiObjective_eq (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC ρ : ℝ) {T : ℕ} (prices P : Fin T → ℝ) :
    penalizedMultiObjective bp δ1C soc0 η wC ρ prices P =
      multiObjective bp δ1C soc0 η wC prices P + ρ * quadPenalty bp soc0 P := by
  rw [penalizedMultiObjective_def bp, penalizedObjective_def]

/-- On `feasibleScheduleSet`, `penalizedMultiObjective` equals `multiObjective`. -/
@[simp]
theorem penalizedMultiObjective_eq_of_mem_feasibleScheduleSet (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 η wC ρ : ℝ) {T : ℕ} (prices : Fin T → ℝ) {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    penalizedMultiObjective bp δ1C soc0 η wC ρ prices P =
      multiObjective bp δ1C soc0 η wC prices P := by
  rw [penalizedMultiObjective_def]
  exact penalizedObjective_eq_of_mem_feasibleScheduleSet _ bp soc0 ρ hP

/-- Continuity of `P ↦ penalizedMultiObjective ... P` whenever `δ1C` is continuous. -/
theorem continuous_penalizedMultiObjective (bp : BatteryParams) {δ1C : ℝ → ℝ}
    (hδ : Continuous δ1C) (soc0 η wC ρ : ℝ) {T : ℕ} (prices : Fin T → ℝ) :
    Continuous (penalizedMultiObjective bp δ1C soc0 η wC ρ prices) := by
  change Continuous fun P : Fin T → ℝ =>
    penalizedMultiObjective bp δ1C soc0 η wC ρ prices P
  simp_rw [penalizedMultiObjective_eq]
  exact (continuous_multiObjective bp hδ soc0 η wC prices).add
    (continuous_const.mul (continuous_quadPenalty bp soc0 T))

private lemma abs_stepMarketPower_le {η : ℝ} (hη : 0 < η) (p : ℝ) :
    |stepMarketPower η p| ≤ max (1 / η) η * |p| := by
  rw [stepMarketPower_def]
  split_ifs
  · rw [abs_div, abs_of_pos hη, div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg p)
  · rw [abs_mul, abs_of_pos hη]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg p)

private lemma stepQuadPenalty_ge_max_sq (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    max (|P t| - bp.pMax) 0 ^ 2 ≤ stepQuadPenalty bp soc0 P t := by
  rw [stepQuadPenalty_def]
  have h1 : 0 ≤ max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ min (socTrajectory bp soc0 P t.succ) 0 ^ 2 := sq_nonneg _
  linarith

private lemma half_quad_complete_sq {ρ c u : ℝ} (hρ : 0 < ρ) :
    -(c ^ 2 / (2 * ρ)) ≤ (ρ / 2) * u ^ 2 - c * u := by
  have hsq : 0 ≤ (ρ * u - c) ^ 2 / (2 * ρ) := div_nonneg (sq_nonneg _) (by linarith)
  have hid : (ρ * u - c) ^ 2 / (2 * ρ) = (ρ / 2) * u ^ 2 - c * u + c ^ 2 / (2 * ρ) := by
    field_simp [hρ.ne']
    ring
  linarith

/-- Global quadratic coercivity lower bound for `penalizedMultiObjective` on all of `Fin T → ℝ`
whenever `0 < η`, `wC ≤ 1`, and `0 < ρ`. -/
theorem penalizedMultiObjective_coercive_bound (bp : BatteryParams) (δ1C : ℝ → ℝ)
    (soc0 : ℝ) {η wC ρ : ℝ} (hη : 0 < η) (hw1 : wC ≤ 1) (hρ : 0 < ρ) {T : ℕ}
    (prices P : Fin T → ℝ) :
    (ρ / 2) * (∑ t : Fin T, max (|P t| - bp.pMax) 0 ^ 2) -
        ∑ t : Fin T,
          ((|wC| * max (1 / η) η * |prices t|) ^ 2 / (2 * ρ) +
            (|wC| * max (1 / η) η * |prices t|) * bp.pMax) ≤
      penalizedMultiObjective bp δ1C soc0 η wC ρ prices P := by
  rw [penalizedMultiObjective_eq, multiObjective_def, marketCost_def, quadPenalty_def]
  have hdeg : 0 ≤ (1 - wC) * totalDegradation bp δ1C soc0 P :=
    mul_nonneg (sub_nonneg.mpr hw1) (totalDegradation_nonneg bp δ1C soc0 P)
  have hstep : ∀ t : Fin T,
      (ρ / 2) * max (|P t| - bp.pMax) 0 ^ 2 -
          ((|wC| * max (1 / η) η * |prices t|) ^ 2 / (2 * ρ) +
            (|wC| * max (1 / η) η * |prices t|) * bp.pMax) ≤
        wC * (stepMarketPower η (P t) * prices t) + ρ * stepQuadPenalty bp soc0 P t := by
    intro t
    let c : ℝ := |wC| * max (1 / η) η * |prices t|
    let u : ℝ := max (|P t| - bp.pMax) 0
    have hc_nn : 0 ≤ c := by positivity
    have habs_term : |wC * (stepMarketPower η (P t) * prices t)| ≤ c * |P t| := by
      rw [abs_mul, abs_mul]
      calc |wC| * (|stepMarketPower η (P t)| * |prices t|)
        _ ≤ |wC| * ((max (1 / η) η * |P t|) * |prices t|) := by
          gcongr
          exact abs_stepMarketPower_le hη (P t)
        _ = c * |P t| := by simp [c]; ring
    have hcost_lo : -(c * |P t|) ≤ wC * (stepMarketPower η (P t) * prices t) := by
      linarith [neg_abs_le (wC * (stepMarketPower η (P t) * prices t))]
    have hPt_le : |P t| ≤ bp.pMax + u := by
      have hsub : |P t| - bp.pMax ≤ u := le_max_left _ _
      linarith
    have hc_lin : -(c * (bp.pMax + u)) ≤ -(c * |P t|) := by
      linarith [mul_le_mul_of_nonneg_left hPt_le hc_nn]
    have hq_lo : ρ * u ^ 2 ≤ ρ * stepQuadPenalty bp soc0 P t :=
      mul_le_mul_of_nonneg_left (stepQuadPenalty_ge_max_sq bp soc0 P t) hρ.le
    have hcsq := half_quad_complete_sq (u := u) (c := c) hρ
    have hsplit : ρ * u ^ 2 = (ρ / 2) * u ^ 2 + (ρ / 2) * u ^ 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hstep t
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hsum_eq :
      ∑ i : Fin T, (wC * (stepMarketPower η (P i) * prices i) + ρ * stepQuadPenalty bp soc0 P i) =
        wC * ∑ t : Fin T, stepMarketPower η (P t) * prices t +
          ρ * ∑ t : Fin T, stepQuadPenalty bp soc0 P t := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_eq] at hsum
  linarith

/-- Global lower-boundedness of `penalizedMultiObjective` on `Fin T → ℝ` when `0 < η`, `wC ≤ 1`,
and `0 < ρ`. -/
theorem bddBelow_penalizedMultiObjective (bp : BatteryParams) (δ1C : ℝ → ℝ) (soc0 : ℝ)
    {η wC ρ : ℝ} (hη : 0 < η) (hw1 : wC ≤ 1) (hρ : 0 < ρ) {T : ℕ} (prices : Fin T → ℝ) :
    BddBelow (Set.range (penalizedMultiObjective bp δ1C soc0 η wC ρ prices)) := by
  let C : ℝ := ∑ t : Fin T,
    ((|wC| * max (1 / η) η * |prices t|) ^ 2 / (2 * ρ) +
      (|wC| * max (1 / η) η * |prices t|) * bp.pMax)
  refine ⟨-C, ?_⟩
  rintro _ ⟨P, rfl⟩
  have hbound := penalizedMultiObjective_coercive_bound bp δ1C soc0 hη hw1 hρ prices P
  have hquad_nn : 0 ≤ (ρ / 2) * ∑ t : Fin T, max (|P t| - bp.pMax) 0 ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun t _ => sq_nonneg _)
  change (ρ / 2) * ∑ t : Fin T, max (|P t| - bp.pMax) 0 ^ 2 - C ≤
    penalizedMultiObjective bp δ1C soc0 η wC ρ prices P at hbound
  linarith

/-- Existence of an unconstrained global minimizer of `penalizedMultiObjective` on all of
`Fin T → ℝ` for every `ρ > 0` (when `Continuous δ1C`, `0 < η`, and `wC ≤ 1`). -/
theorem exists_isMinOn_penalizedMultiObjective_univ (bp : BatteryParams) {δ1C : ℝ → ℝ}
    (hδ : Continuous δ1C) (soc0 : ℝ) {η wC ρ : ℝ} (hη : 0 < η) (hw1 : wC ≤ 1) (hρ : 0 < ρ)
    {T : ℕ} (prices : Fin T → ℝ) :
    ∃ P : Fin T → ℝ, IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC ρ prices) Set.univ P := by
  let g := penalizedMultiObjective bp δ1C soc0 η wC ρ prices
  let B : ℝ := g 0
  let C : ℝ := ∑ t : Fin T,
    ((|wC| * max (1 / η) η * |prices t|) ^ 2 / (2 * ρ) +
      (|wC| * max (1 / η) η * |prices t|) * bp.pMax)
  let R : ℝ := max (bp.pMax + Real.sqrt (max ((B + C) / (ρ / 2)) 0)) 0
  let K : Set (Fin T → ℝ) := {P : Fin T → ℝ | g P ≤ B}
  have hK_ne : K.Nonempty := ⟨0, Set.mem_ofPred.mpr le_rfl⟩
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_penalizedMultiObjective bp hδ soc0 η wC ρ prices) continuous_const
  have hbox : IsCompact (Set.univ.pi fun _ : Fin T => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hK_compact : IsCompact K := by
    refine hbox.of_isClosed_subset hK_closed ?_
    intro P hP t _
    have hbound := penalizedMultiObjective_coercive_bound bp δ1C soc0 hη hw1 hρ prices P
    have hsingle : max (|P t| - bp.pMax) 0 ^ 2 ≤ ∑ s : Fin T, max (|P s| - bp.pMax) 0 ^ 2 :=
      Finset.single_le_sum (f := fun s : Fin T => max (|P s| - bp.pMax) 0 ^ 2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ t)
    have hρ2 : 0 < ρ / 2 := by linarith
    have hsq_le : max (|P t| - bp.pMax) 0 ^ 2 ≤ (B + C) / (ρ / 2) := by
      rw [le_div_iff₀ hρ2]
      have hPB : g P ≤ B := hP
      have hmul : (ρ / 2) * max (|P t| - bp.pMax) 0 ^ 2 ≤
          (ρ / 2) * ∑ s : Fin T, max (|P s| - bp.pMax) 0 ^ 2 :=
        mul_le_mul_of_nonneg_left hsingle hρ2.le
      change (ρ / 2) * ∑ s : Fin T, max (|P s| - bp.pMax) 0 ^ 2 - C ≤ g P at hbound
      linarith
    have hu_le : max (|P t| - bp.pMax) 0 ≤ Real.sqrt (max ((B + C) / (ρ / 2)) 0) := by
      calc max (|P t| - bp.pMax) 0
        _ = Real.sqrt (max (|P t| - bp.pMax) 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt (max ((B + C) / (ρ / 2)) 0) :=
          Real.sqrt_le_sqrt (hsq_le.trans (le_max_left _ _))
    have hsub : |P t| - bp.pMax ≤ max (|P t| - bp.pMax) 0 := le_max_left _ _
    have hR : bp.pMax + Real.sqrt (max ((B + C) / (ρ / 2)) 0) ≤ R := le_max_left _ 0
    have habs : |P t| ≤ R := by linarith
    exact abs_le.mp habs
  obtain ⟨P0, hP0_K, hP0_min⟩ := hK_compact.exists_isMinOn hK_ne
    (continuous_penalizedMultiObjective bp hδ soc0 η wC ρ prices).continuousOn
  refine ⟨P0, fun Q _ => ?_⟩
  by_cases hQ : Q ∈ K
  · exact hP0_min hQ
  · have hP0_le : g P0 ≤ B := hP0_K
    have hB_lt : B < g Q := lt_of_not_ge hQ
    exact hP0_le.trans hB_lt.le

private lemma exists_pos_lower_bound {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k)
    (hρ_top : Tendsto ρ atTop atTop) :
    ∃ r0 > 0, ∀ k, r0 ≤ ρ k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hρ_top.eventually_ge_atTop (ρ 0))
  let S : Finset ℕ := Finset.range (N + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨S.inf' hS ρ, ?_, ?_⟩
  · rw [gt_iff_lt, Finset.lt_inf'_iff hS]
    intro j _
    exact hρ_pos j
  · intro k
    rcases le_or_gt k N with hk | hk
    · exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    · exact (Finset.inf'_le ρ (Finset.mem_range.mpr (Nat.succ_pos N))).trans (hN k hk.le)

/-- Courant quadratic penalty convergence for `penalizedMultiObjective` on `Set.univ`: every
cluster point `P*` of unconstrained penalized minimizers as `ρ_k → ∞` is feasible and globally
minimizes `multiObjective` over `feasibleScheduleSet bp soc0 T`. -/
theorem courant_penalizedMultiObjective_clusterPt_isMinOn {bp : BatteryParams}
    (hp : 0 ≤ bp.pMax) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) (η wC : ℝ)
    {T : ℕ} (prices : Fin T → ℝ) {ρ : ℕ → ℝ} (hρ_top : Tendsto ρ atTop atTop)
    {P_seq : ℕ → Fin T → ℝ}
    (hP_min : ∀ k,
      IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices) Set.univ (P_seq k))
    {Pstar : Fin T → ℝ} (hclust : MapClusterPt Pstar atTop P_seq) :
    Pstar ∈ feasibleScheduleSet bp soc0 T ∧
      IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) Pstar ∧
      Tendsto (fun k => quadPenalty bp soc0 (P_seq k)) atTop (𝓝 0) ∧
      Tendsto (fun k => penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices (P_seq k))
        atTop (𝓝 (multiObjective bp δ1C soc0 η wC prices Pstar)) := by
  have hfeas_univ : (feasibleScheduleSet bp soc0 T ∩ Set.univ).Nonempty := by
    simpa using feasibleScheduleSet_nonempty hp hsoc0 T
  obtain ⟨⟨hPstar_feas, _⟩, hPstar_min, hq_tend, hpen_tend⟩ :=
    courant_penalty_clusterPt_isMinOn (continuous_multiObjective bp hδ soc0 η wC prices)
      isClosed_univ hfeas_univ hρ_top (fun _ => Set.mem_univ _) hP_min hclust
  exact ⟨hPstar_feas, fun Q hQ => hPstar_min ⟨hQ, Set.mem_univ Q⟩, hq_tend, hpen_tend⟩

/-- Automatic existence of a feasible cluster point `P*` of unconstrained penalized minimizers
on `Set.univ` as `ρ_k → ∞`, minimizing `multiObjective` on `feasibleScheduleSet bp soc0 T`. -/
theorem exists_clusterPt_courant_penalizedMultiObjective_isMinOn {bp : BatteryParams}
    (hp : 0 ≤ bp.pMax) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η wC : ℝ} (hη : 0 < η) (hw1 : wC ≤ 1)
    {T : ℕ} (prices : Fin T → ℝ) {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k)
    (hρ_top : Tendsto ρ atTop atTop) {P_seq : ℕ → Fin T → ℝ}
    (hP_min : ∀ k,
      IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices) Set.univ (P_seq k)) :
    ∃ Pstar ∈ feasibleScheduleSet bp soc0 T,
      MapClusterPt Pstar atTop P_seq ∧
      IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) Pstar ∧
      Tendsto (fun k => quadPenalty bp soc0 (P_seq k)) atTop (𝓝 0) ∧
      Tendsto (fun k => penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices (P_seq k))
        atTop (𝓝 (multiObjective bp δ1C soc0 η wC prices Pstar)) := by
  obtain ⟨r0, hr0_pos, hr0⟩ := exists_pos_lower_bound hρ_pos hρ_top
  let f := multiObjective bp δ1C soc0 η wC prices
  let fTilde : (Fin T → ℝ) → ℝ := penalizedMultiObjective bp δ1C soc0 η wC (r0 / 2) prices
  let ρTilde : ℕ → ℝ := fun k => ρ k - r0 / 2
  have hfTilde_cont : Continuous fTilde :=
    continuous_penalizedMultiObjective bp hδ soc0 η wC (r0 / 2) prices
  have hfTilde_bdd : BddBelow (Set.range fTilde) :=
    bddBelow_penalizedMultiObjective bp δ1C soc0 hη hw1 (by linarith) prices
  have hρTilde_pos : ∀ k, 0 < ρTilde k := fun k => by
    have hk := hr0 k
    dsimp only [ρTilde]
    linarith
  have hρTilde_top : Tendsto ρTilde atTop atTop := by
    simpa [ρTilde, sub_eq_add_neg] using hρ_top.atTop_add tendsto_const_nhds
  have hpen_eq : ∀ k P,
      penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices P =
        penalizedObjective fTilde bp soc0 (ρTilde k) P := fun k P => by
    simp only [fTilde, penalizedMultiObjective_eq, penalizedObjective_def, ρTilde]
    ring
  have hP_min_tilde : ∀ k, IsMinOn (penalizedObjective fTilde bp soc0 (ρTilde k)) Set.univ
      (P_seq k) := fun k Q hQ => by
    change penalizedObjective fTilde bp soc0 (ρTilde k) (P_seq k) ≤
      penalizedObjective fTilde bp soc0 (ρTilde k) Q
    rw [← hpen_eq k (P_seq k), ← hpen_eq k Q]
    exact hP_min k hQ
  obtain ⟨Pstar, hPstar_feas, hclust, hPstar_min, hq_tend, hpen_tend⟩ :=
    exists_clusterPt_courant_penalty_isMinOn hfTilde_cont hfTilde_bdd
      (feasibleScheduleSet_nonempty hp hsoc0 T) hρTilde_pos hρTilde_top hP_min_tilde
  have hPstar_min_f : IsMinOn f (feasibleScheduleSet bp soc0 T) Pstar := fun Q hQ => by
    have hle := hPstar_min hQ
    simpa [fTilde, penalizedMultiObjective_eq_of_mem_feasibleScheduleSet _ _ _ _ _ _ _ hPstar_feas,
      penalizedMultiObjective_eq_of_mem_feasibleScheduleSet _ _ _ _ _ _ _ hQ] using hle
  have hpen_tend' :
      Tendsto (fun k => penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices (P_seq k))
        atTop (𝓝 (f Pstar)) := by
    have heq_f : fTilde Pstar = f Pstar :=
      penalizedMultiObjective_eq_of_mem_feasibleScheduleSet _ _ _ _ _ _ _ hPstar_feas
    have heq_seq :
        (fun k => penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices (P_seq k)) =
          fun k => penalizedObjective fTilde bp soc0 (ρTilde k) (P_seq k) :=
      funext fun k => hpen_eq k (P_seq k)
    rwa [heq_seq, ← heq_f]
  exact ⟨Pstar, hPstar_feas, hclust, hPstar_min_f, hq_tend, hpen_tend'⟩

/-- Flagship Courant-to-Pareto convergence theorem on `Set.univ`: for `wC ∈ (0, 1)`, any sequence
of unconstrained global minimizers `P_seq` of `penalizedMultiObjective ... (ρ k)` as `ρ k → ∞`
admits a cluster point, and every cluster point `P*` is feasible (`quadPenalty = 0`), globally
minimizes `multiObjective`, and is strictly Pareto efficient for `batteryObjVec`. -/
theorem courant_penalizedMultiObjective_pareto_efficient {bp : BatteryParams}
    (hp : 0 ≤ bp.pMax) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η wC : ℝ} (hη : 0 < η) (hw : wC ∈ Set.Ioo 0 1)
    {T : ℕ} (prices : Fin T → ℝ) {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k)
    (hρ_top : Tendsto ρ atTop atTop) {P_seq : ℕ → Fin T → ℝ}
    (hP_min : ∀ k,
      IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices) Set.univ (P_seq k)) :
    (∃ Pstar, MapClusterPt Pstar atTop P_seq) ∧
      ∀ Pstar, MapClusterPt Pstar atTop P_seq →
        IsScheduleFeasible bp soc0 Pstar ∧
        quadPenalty bp soc0 Pstar = 0 ∧
        IsMinOn (multiObjective bp δ1C soc0 η wC prices)
          (feasibleScheduleSet bp soc0 T) Pstar ∧
        Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
          (batteryObjVec bp δ1C soc0 η prices) Pstar ∧
        Tendsto (fun k => quadPenalty bp soc0 (P_seq k)) atTop (𝓝 0) ∧
        Tendsto (fun k => penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices (P_seq k))
          atTop (𝓝 (multiObjective bp δ1C soc0 η wC prices Pstar)) := by
  refine ⟨?_, fun Pstar hclust => ?_⟩
  · obtain ⟨Pstar, -, hclust, -, -, -⟩ :=
      exists_clusterPt_courant_penalizedMultiObjective_isMinOn hp hδ hsoc0 hη hw.2.le prices
        hρ_pos hρ_top hP_min
    exact ⟨Pstar, hclust⟩
  · obtain ⟨hfeas, hmin, hq_tend, hpen_tend⟩ :=
      courant_penalizedMultiObjective_clusterPt_isMinOn hp hδ hsoc0 η wC prices
        hρ_top hP_min hclust
    have hfeas' := (mem_feasibleScheduleSet_iff bp soc0 T Pstar).mp hfeas
    refine ⟨hfeas', (quadPenalty_eq_zero_iff bp soc0 Pstar).mpr hfeas', hmin, ?_, hq_tend,
      hpen_tend⟩
    exact isEfficient_batteryObjVec_of_isMinOn_multiObjective bp δ1C soc0 η hw prices hfeas hmin

/-- Unconditional existence of an unconstrained penalized minimizer sequence `P_seq` and a
feasible, strictly Pareto-efficient Courant cluster point `P*` as `ρ k → ∞`. -/
theorem exists_courant_penalizedMultiObjective_pareto_efficient {bp : BatteryParams}
    (hp : 0 ≤ bp.pMax) {δ1C : ℝ → ℝ} (hδ : Continuous δ1C) {soc0 : ℝ}
    (hsoc0 : 0 ≤ soc0 ∧ soc0 ≤ 100) {η wC : ℝ} (hη : 0 < η) (hw : wC ∈ Set.Ioo 0 1)
    {T : ℕ} (prices : Fin T → ℝ) {ρ : ℕ → ℝ} (hρ_pos : ∀ k, 0 < ρ k)
    (hρ_top : Tendsto ρ atTop atTop) :
    ∃ (P_seq : ℕ → Fin T → ℝ) (Pstar : Fin T → ℝ),
      (∀ k, IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices) Set.univ (P_seq k)) ∧
      MapClusterPt Pstar atTop P_seq ∧
      IsScheduleFeasible bp soc0 Pstar ∧
      quadPenalty bp soc0 Pstar = 0 ∧
      IsMinOn (multiObjective bp δ1C soc0 η wC prices) (feasibleScheduleSet bp soc0 T) Pstar ∧
      Multiobjective.IsEfficient (feasibleScheduleSet bp soc0 T)
        (batteryObjVec bp δ1C soc0 η prices) Pstar := by
  classical
  have hex : ∀ k, ∃ P : Fin T → ℝ,
      IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices) Set.univ P := fun k =>
    exists_isMinOn_penalizedMultiObjective_univ bp hδ soc0 hη hw.2.le (hρ_pos k) prices
  let P_seq : ℕ → Fin T → ℝ := fun k => Classical.choose (hex k)
  have hP_min : ∀ k,
      IsMinOn (penalizedMultiObjective bp δ1C soc0 η wC (ρ k) prices) Set.univ (P_seq k) :=
    fun k => Classical.choose_spec (hex k)
  obtain ⟨⟨Pstar, hclust⟩, hconv⟩ :=
    courant_penalizedMultiObjective_pareto_efficient hp hδ hsoc0 hη hw prices hρ_pos hρ_top hP_min
  obtain ⟨hfeas, hq0, hmin, heff, -, -⟩ := hconv Pstar hclust
  exact ⟨P_seq, Pstar, hP_min, hclust, hfeas, hq0, hmin, heff⟩

end PenalizedMultiObjective

/-! ### 3. Joint End-to-End Intended-Domain Non-Vacuity Witness -/

section FullPipelineWitness

/-- Joint end-to-end non-vacuity witness instantiating `sonyUS18650V3Params`, `benchmarkCumDeg1C`,
`defaultEfficiency`, `paperKernelParams`, `periodicRealPriorMean`, GP posterior mean/covariance,
feasible arbitrage under the GP forecast (`chargeAtThenDischarge 0 1 5`), and Courant-to-Pareto
convergence on `Fin 2 → ℝ`. -/
theorem sonyUS18650V3_full_pipeline_witness :
    let bp := sonyUS18650V3Params
    let kp := paperKernelParams
    let hTrain : Fin 2 → ℝ := ![0, 24]
    let hTest : Fin 2 → ℝ := ![0, 24]
    let eObs : Fin 2 → ℝ := ![40000, 80000]
    let priorMean : ℝ → ℝ := periodicRealPriorMean ![0, 24] eObs
    let μPrice : Fin 2 → ℝ :=
      gpPricePosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs
    let P_arb : Fin 2 → ℝ := chargeAtThenDischarge (0 : Fin 2) 1 5
    IsPhysicalBatteryParams bp ∧ IsPhysicalKernelParams kp ∧
      (kernelGramMatrix kp hTrain).PosDef ∧
      (gpPosteriorCov (locallyPeriodicKernel kp) hTrain hTest).PosSemidef ∧
      μPrice 0 = 1 / 2 ∧ μPrice 1 = 1 ∧
      μPrice 0 < defaultEfficiency ^ 2 * μPrice 1 ∧
      P_arb ∈ feasibleScheduleSet bp 0 2 ∧
      quadPenalty bp 0 P_arb = 0 ∧
      avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
        priorMean kp hTrain hTest eObs P_arb < 0 ∧
      avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
        priorMean kp hTrain hTest eObs 0 = 0 ∧
      ¬ IsMinOn
          (avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
            priorMean kp hTrain hTest eObs)
          (feasibleScheduleSet bp 0 2) 0 ∧
      (∀ (ρ : ℕ → ℝ), (∀ k, 0 < ρ k) → Tendsto ρ atTop atTop →
        (∀ k, ∃ Pρ, IsMinOn (penalizedMultiObjective bp benchmarkCumDeg1C 0 defaultEfficiency
          (1 / 2) (ρ k) μPrice) Set.univ Pρ) ∧
        ∀ (P_seq : ℕ → Fin 2 → ℝ),
          (∀ k, IsMinOn (penalizedMultiObjective bp benchmarkCumDeg1C 0 defaultEfficiency
            (1 / 2) (ρ k) μPrice) Set.univ (P_seq k)) →
          (∃ Pstar, MapClusterPt Pstar atTop P_seq) ∧
          ∀ Pstar, MapClusterPt Pstar atTop P_seq →
            IsScheduleFeasible bp 0 Pstar ∧
            quadPenalty bp 0 Pstar = 0 ∧
            IsMinOn
              (avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
                priorMean kp hTrain hTest eObs)
              (feasibleScheduleSet bp 0 2) Pstar ∧
            Multiobjective.IsEfficient (feasibleScheduleSet bp 0 2)
              (batteryObjVec bp benchmarkCumDeg1C 0 defaultEfficiency μPrice) Pstar) := by
  intro bp kp hTrain hTest eObs priorMean μPrice P_arb
  have hbp : IsPhysicalBatteryParams bp := isPhysicalBatteryParams_sonyUS18650V3Params
  have hkp : IsPhysicalKernelParams kp := isPhysicalKernelParams_paperKernelParams
  have hTrainPos : (kernelGramMatrix kp hTrain).PosDef :=
    posDef_kernelGramMatrix_paperKernelParams_zero_twentyFour
  have hCovPSD : (gpPosteriorCov (locallyPeriodicKernel kp) hTrain hTest).PosSemidef :=
    posSemidef_gpPosteriorCov_locallyPeriodic kp hTrainPos hTest
  have hμ0_e : gpPosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs 0 =
      40000 := by
    have hTrainCov : (covMat (locallyPeriodicKernel kp) hTrain hTrain).PosDef :=
      (covMat_locallyPeriodicKernel_eq kp hTrain).symm ▸ hTrainPos
    have hint := gpPosteriorMean_eq_obs_of_mem_train priorMean hTrainCov hTest eObs
      (i := 0) (j := 0) rfl
    simpa [eObs] using hint
  have hμ1_e : gpPosteriorMean priorMean (locallyPeriodicKernel kp) hTrain hTest eObs 1 =
      80000 := by
    have hTrainCov : (covMat (locallyPeriodicKernel kp) hTrain hTrain).PosDef :=
      (covMat_locallyPeriodicKernel_eq kp hTrain).symm ▸ hTrainPos
    have hint := gpPosteriorMean_eq_obs_of_mem_train priorMean hTrainCov hTest eObs
      (i := 1) (j := 1) rfl
    simpa [eObs] using hint
  have hμ0 : μPrice 0 = 1 / 2 := by
    simp only [μPrice, gpPricePosteriorMean_apply, hμ0_e, energyToPrice_def]
    norm_num
  have hμ1 : μPrice 1 = 1 := by
    simp only [μPrice, gpPricePosteriorMean_apply, hμ1_e, energyToPrice_def]
    norm_num
  have harb : μPrice 0 < defaultEfficiency ^ 2 * μPrice 1 := by
    rw [hμ0, hμ1, defaultEfficiency_def]
    norm_num
  have hlt : (0 : Fin 2) < 1 := by decide
  have hfeas : P_arb ∈ feasibleScheduleSet bp 0 2 :=
    isScheduleFeasible_chargeAtThenDischarge hbp le_rfl hlt (by norm_num) (by norm_num [bp]) (by
      simp only [bp, sonyUS18650V3Params_deltaT, sonyUS18650V3Params_nominalPower]
      norm_num)
  have hq_arb : quadPenalty bp 0 P_arb = 0 :=
    (quadPenalty_eq_zero_iff bp 0 P_arb).mpr ((mem_feasibleScheduleSet_iff bp 0 2 P_arb).mp hfeas)
  have hdeg : totalDegradation bp benchmarkCumDeg1C 0 P_arb < 1 / 50 := by
    rw [totalDegradation_chargeAtThenDischarge bp benchmarkCumDeg1C 0 hlt 5]
    have hx : (0 + 5 * bp.deltaT / bp.nominalPower) / 100 = 10 / 1591 := by
      simp only [bp, sonyUS18650V3Params_deltaT, sonyUS18650V3Params_nominalPower]
      norm_num
    have hexp : benchmarkCumDeg1C (0 + 5 * bp.deltaT / bp.nominalPower) -
        benchmarkCumDeg1C 0 ≤ 10 / 1581 := by
      rw [benchmarkCumDeg1C_zero, sub_zero, benchmarkCumDeg1C_def, hx]
      have hneg : 1 - (10 : ℝ) / 1591 ≤ Real.exp (-(10 / 1591)) := by
        linarith [Real.add_one_le_exp (-(10 / 1591 : ℝ))]
      have hpos : (0 : ℝ) < 1 - 10 / 1591 := by norm_num
      have hinv : Real.exp (10 / 1591) ≤ (1 - (10 : ℝ) / 1591)⁻¹ := by
        rw [show Real.exp (10 / 1591) = (Real.exp (-(10 / 1591 : ℝ)))⁻¹ by
          rw [Real.exp_neg, inv_inv]]
        gcongr
      linarith [show (1 - (10 : ℝ) / 1591)⁻¹ - 1 = 10 / 1581 by norm_num]
    have hnn : 0 ≤ benchmarkCumDeg1C (0 + 5 * bp.deltaT / bp.nominalPower) -
        benchmarkCumDeg1C 0 := sub_nonneg.mpr (strictMono_benchmarkCumDeg1C.monotone (by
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
      _ ≤ 2 * ((10 / 1581) * 1) := by
          gcongr
          exact psiScaling_nonneg _
      _ < 1 / 50 := by norm_num
  have hgain : (1 - (1 / 2 : ℝ)) * totalDegradation bp benchmarkCumDeg1C 0 P_arb <
      (1 / 2 : ℝ) * 5 * (defaultEfficiency * μPrice 1 - μPrice 0 / defaultEfficiency) := by
    rw [hμ0, hμ1, defaultEfficiency_def]
    norm_num at hdeg ⊢
    linarith
  have hobj_lt : avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
      priorMean kp hTrain hTest eObs P_arb < 0 := by
    rw [avgBatteryObjective_eq_multiObjective]
    exact multiObjective_chargeAtThenDischarge_lt_zero bp benchmarkCumDeg1C 0 defaultEfficiency
      (1 / 2) μPrice hlt.ne (by norm_num) hgain
  have hobj_zero : avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
      priorMean kp hTrain hTest eObs 0 = 0 :=
    avgBatteryObjective_zero_schedule bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
      priorMean kp hTrain hTest eObs
  have hnot_min : ¬ IsMinOn
      (avgBatteryObjective bp benchmarkCumDeg1C 0 defaultEfficiency (1 / 2)
        priorMean kp hTrain hTest eObs)
      (feasibleScheduleSet bp 0 2) 0 := by
    intro hmin
    have hle := hmin hfeas
    rw [hobj_zero] at hle
    exact hobj_lt.not_ge hle
  refine ⟨hbp, hkp, hTrainPos, hCovPSD, hμ0, hμ1, harb, hfeas, hq_arb, hobj_lt, hobj_zero,
    hnot_min, fun ρ hρ_pos hρ_top => ?_⟩
  have hsoc0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 100 := by norm_num
  have hw_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨fun k => exists_isMinOn_penalizedMultiObjective_univ bp continuous_benchmarkCumDeg1C 0
    defaultEfficiency_pos (by norm_num) (hρ_pos k) μPrice, fun P_seq hP_min => ?_⟩
  obtain ⟨hex_clust, hconv⟩ := courant_penalizedMultiObjective_pareto_efficient hbp.pMax_pos.le
    continuous_benchmarkCumDeg1C hsoc0 defaultEfficiency_pos hw_Ioo μPrice hρ_pos hρ_top hP_min
  refine ⟨hex_clust, fun Pstar hclust => ?_⟩
  obtain ⟨hPstar_feas, hPstar_q, hPstar_min, hPstar_eff, -, -⟩ := hconv Pstar hclust
  refine ⟨hPstar_feas, hPstar_q, ?_, hPstar_eff⟩
  intro Q hQ
  simpa [avgBatteryObjective_eq_multiObjective] using hPstar_min hQ

end FullPipelineWitness

end

end Papers.arxiv_2205_15440
