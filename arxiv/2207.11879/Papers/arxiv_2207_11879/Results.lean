module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tasnim Ibn Faiz, Chrysafis Vogiatzis, Md.
   Noor-E-Alam, "A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for
   Post-Disaster Humanitarian Logistics Operations", arXiv:2207.11879,
   https://arxiv.org/abs/2207.11879. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2207_11879.Algorithm
public import Papers.arxiv_2207_11879.MainProblem
public import Papers.arxiv_2207_11879.Network
public import Papers.arxiv_2207_11879.Pricing
public import Papers.arxiv_2207_11879.ScenarioGeneration

import Mathlib.Tactic.Linarith

/-!
# Case Study Parameters, Joint Non-Vacuity Witness, and Experimental Results

Formalization of Section 4 (`\label{sec:results}`, Data generation, Table 1, and Sensitivity
analysis) and joint intended-domain non-vacuity verification for Faiz, Vogiatzis, and Noor-E-Alam,
*A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for Post-Disaster
Humanitarian Logistics Operations* (`arXiv:2207.11879v1`).

## Main declarations

- **Puerto Rico Case Study Parameters & Disaster Levels (`Section 4.1`, `Section 4.3`)**:
  - `Papers.arxiv_2207_11879.puertoRicoZipCount`: `173` total Puerto Rico zip codes (line 935).
  - `Papers.arxiv_2207_11879.benchmarkTruckCount`,
    `Papers.arxiv_2207_11879.benchmarkDronesPerTruck`,
    `Papers.arxiv_2207_11879.benchmarkMaxLoad`,
    `Papers.arxiv_2207_11879.benchmarkDroneRangeMiles`,
    `Papers.arxiv_2207_11879.benchmarkSpeedMph`,
    `Papers.arxiv_2207_11879.benchmarkDelayCost`,
    `Papers.arxiv_2207_11879.benchmarkUnreachedCost`: benchmark fleet
    `(m^t = 4, m^d ∈ {6, 9, 10, 14})` for `|C| ∈ {60, 80, 100, 120}`, `L_{max} = 25`,
    `W^d = 35` miles, speed `60` mph, `F^T = 1`, and `F^R = 10000`.
  - `Papers.arxiv_2207_11879.DisasterLevel`, `Papers.arxiv_2207_11879.puertoRicoRegionCount`,
    `Papers.arxiv_2207_11879.disasterDeviationFraction`: maximum demand deviation fraction
    over the 10 east-to-west longitudinal regions (`Level 1`: `0.5` uniform; `Level 2`:
    `0.9 - 0.1 * a`; `Level 3`: `0.1 * a`; lines 1000--1001).
  - `Papers.arxiv_2207_11879.disasterDeviationFraction_mem_Icc`,
    `Papers.arxiv_2207_11879.disasterDeviationFraction_level2_antitone`,
    `Papers.arxiv_2207_11879.disasterDeviationFraction_level3_monotone`,
    `Papers.arxiv_2207_11879.disasterDeviationFraction_level2_add_level3`: structural
    identities for the sensitivity analysis disaster profiles.
  - `Papers.arxiv_2207_11879.Table1Row`, `Papers.arxiv_2207_11879.table1Rows`: Table 1 numerical
    experiment records (`|C| ∈ {60, 80, 100, 120}`, `Γ ∈ {30%, 50%, 70%}`, CPU time, scenario
    count, total cost, unfulfilled demand %, and delay).
  - `Papers.arxiv_2207_11879.table1_row0_scenariosMean_not_mean_of_five_ints`: formal verification
    that fractional scenario-count averages in Table 1 (`4.33`) are incompatible with 5 runs.
- **Section 4.1--4.3 Monotonicity & Regional Budget Saturation Theorems**:
  - `Papers.arxiv_2207_11879.IsFeasibleMain.mono_maxDronesPerTruck`: increasing drones per truck
    `m^d` enlarges the R-RMP feasible region (`Section 4.3.1`).
  - `Papers.arxiv_2207_11879.IsFeasiblePricing.mono_droneRange`: increasing drone range `W^d`
    enlarges the pricing feasible region (`Section 4.3.2`).
  - `Papers.arxiv_2207_11879.uncertaintySet_eq_of_regionBudgets_saturate`: when `∑_a Γ_a ≤ Γ`, the
    uncertainty set is saturated by regional budgets (`Section 4.2`, explaining why `Γ = 50%`
    and `Γ = 70%` exhibit closely matched costs).
- **Non-Degenerate Intended-Domain Joint Satisfiability Witness**:
  - `Papers.arxiv_2207_11879.benchmarkInstance`,
    `Papers.arxiv_2207_11879.benchmarkInstance_valid`:
    explicit non-degenerate 2-satellite, 3-community, 2-region R-2EVRP-UAV instance (`S = Fin 2`,
    `C = Fin 3`, `A = Fin 2`, positive traversal times, `W^d = 12`, `L_{max} = 10`, `Γ = 2`,
    `Γ_a = 1`).
  - `Papers.arxiv_2207_11879.benchmarkPricing0`, `Papers.arxiv_2207_11879.benchmarkPricing1`,
    `Papers.arxiv_2207_11879.isFeasiblePricing_benchmarkPricing0`,
    `Papers.arxiv_2207_11879.isFeasiblePricing_benchmarkPricing1`,
    `Papers.arxiv_2207_11879.benchmarkRoutes`:
    explicit feasible drone routes verified against `IsFeasiblePricing`.
  - `Papers.arxiv_2207_11879.benchmarkMainSolution`,
    `Papers.arxiv_2207_11879.isFeasibleMain_and_robust_benchmarkMainSolution`: full joint witness
    using truck circuit `0 → s₀ → s₁ → 0`, dispatching two drones from distinct satellites
    (`J = 0`), jointly satisfying `IsFeasibleMain` over the full uncertainty set, exact
    worst-case recourse (`bilevelRecourseOpt = 40`), and `fullRobustObj = 64`.

## Source correspondence

Corresponds to `Paper.tex`, Section 4 (`\label{sec:results}`,
lines 928--1042, Table `\label{tab:results}`).

## Formalization Notes

Documents the Section 4.1/4.2 inconsistency between `5` runs reported in the text/caption
(lines 945, 952, 959) and fractional averages ending in `.17`, `.33`, `.67`, `.83` (multiples of
`1/6`) in Table `\label{tab:results}`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2207_11879

section ResultsAndWitness

/-! ### Section 4.1 & 4.3: Puerto Rico Case Study Parameters and Disaster Levels -/

/-- Total number of Puerto Rico zip codes from which affected communities `C` are sampled
(Section 4.1, line 935). -/
def puertoRicoZipCount : ℕ := 173

/-- Benchmark truck count `m^t = 4` (Section 4.1, line 937). -/
def benchmarkTruckCount : ℕ := 4
/-- Benchmark maximum drone load capacity `L_{max} = 25` units (Section 4.1, line 937). -/
def benchmarkMaxLoad : ℝ := 25
/-- Benchmark drone flying range `W^d = 35` miles (at `60` mph = `35` minutes; line 937). -/
def benchmarkDroneRangeMiles : ℝ := 35
/-- Benchmark deterministic vehicle speed `60` mph (Section 4.1, line 937). -/
def benchmarkSpeedMph : ℝ := 60
/-- Benchmark community delivery delay penalty `F^T = 1` ($/min; Section 4.1, line 939). -/
def benchmarkDelayCost : ℝ := 1
/-- Benchmark penalty `F^R = 10000` ($/community) for failing to reach a community (line 939). -/
def benchmarkUnreachedCost : ℝ := 10000

/-- Number of drones per truck `m^d` paired with community count `|C| ∈ {60, 80, 100, 120}`
(Section 4.1, line 937). -/
def benchmarkDronesPerTruck : ℕ → ℕ
  | 60 => 6
  | 80 => 9
  | 100 => 10
  | 120 => 14
  | _ => 0

/-- Disaster impact levels in the Section 4.3 sensitivity analysis (line 1000). -/
inductive DisasterLevel
  | level1
  | level2
  | level3
  deriving DecidableEq, Repr

/-- Number of longitudinal geographical subregions of Puerto Rico (`|A| = 10`, lines 941, 1000). -/
def puertoRicoRegionCount : ℕ := 10

/-- Maximum demand deviation fraction `\hat{Q}_c / \overline{Q}_c` for longitudinal region
`r : Fin 10` (indexed `0` = eastern-most to `9` = western-most) under each `DisasterLevel`
(Section 4.3, line 1000):
- `level1`: uniform `0.5` (`50%`),
- `level2`: `0.9 - 0.1 * r` (`90%` in east down to `0%` in west),
- `level3`: `0.1 * r` (`0%` in east up to `90%` in west). -/
def disasterDeviationFraction (lvl : DisasterLevel) (r : Fin 10) : ℝ :=
  match lvl with
  | .level1 => 0.5
  | .level2 => 0.9 - 0.1 * (r.val : ℝ)
  | .level3 => 0.1 * (r.val : ℝ)

/-- Every `disasterDeviationFraction` lies in `[0, 1]`. -/
theorem disasterDeviationFraction_mem_Icc (lvl : DisasterLevel) (r : Fin 10) :
    0 ≤ disasterDeviationFraction lvl r ∧ disasterDeviationFraction lvl r ≤ 1 := by
  have hr : (r.val : ℝ) ≤ 9 := by exact_mod_cast Nat.le_pred_of_lt r.isLt
  have hr0 : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
  cases lvl <;> simp only [disasterDeviationFraction] <;> constructor <;> linarith

/-- Under `DisasterLevel.level2` and `DisasterLevel.level3`, the eastern and western deviation
profiles sum to `0.9` in every longitudinal region. -/
theorem disasterDeviationFraction_level2_add_level3 (r : Fin 10) :
    disasterDeviationFraction .level2 r + disasterDeviationFraction .level3 r = 0.9 := by
  simp [disasterDeviationFraction]

/-- Under `DisasterLevel.level2`, the maximum deviation fraction decreases east-to-west. -/
theorem disasterDeviationFraction_level2_antitone {r₁ r₂ : Fin 10} (h : r₁ ≤ r₂) :
    disasterDeviationFraction .level2 r₂ ≤ disasterDeviationFraction .level2 r₁ := by
  have hval : (r₁.val : ℝ) ≤ (r₂.val : ℝ) := Nat.cast_le.mpr h
  simp only [disasterDeviationFraction]
  linarith

/-- Under `DisasterLevel.level3`, the maximum deviation fraction increases east-to-west. -/
theorem disasterDeviationFraction_level3_monotone {r₁ r₂ : Fin 10} (h : r₁ ≤ r₂) :
    disasterDeviationFraction .level3 r₁ ≤ disasterDeviationFraction .level3 r₂ := by
  have hval : (r₁.val : ℝ) ≤ (r₂.val : ℝ) := Nat.cast_le.mpr h
  simp only [disasterDeviationFraction]
  linarith

/-! ### Section 4.2: Table 1 Numerical Experiment Summary -/

/-- One row of Table 1 (`\label{tab:results}`, lines 960--980) recording instance size `|C|`,
global uncertainty budget `Γ` (%), and mean `(μ)` / standard deviation `(σ)` across 5 metrics. -/
structure Table1Row where
  /-- Number of affected communities `|C|`. -/
  commCount : ℕ
  /-- Global uncertainty budget `Γ` as a percentage of `|C|`. -/
  budgetPct : ℕ
  /-- Mean CPU runtime in seconds. -/
  cpuMean : ℝ
  /-- Standard deviation of CPU runtime in seconds. -/
  cpuStd : ℝ
  /-- Mean number of generated C&CG scenarios. -/
  scenariosMean : ℝ
  /-- Standard deviation of generated C&CG scenarios. -/
  scenariosStd : ℝ
  /-- Mean total objective cost ($). -/
  costMean : ℝ
  /-- Standard deviation of total objective cost ($). -/
  costStd : ℝ
  /-- Mean percentage of unfulfilled demand. -/
  unfulfilledPctMean : ℝ
  /-- Standard deviation of percentage of unfulfilled demand. -/
  unfulfilledPctStd : ℝ
  /-- Mean delay to reach a community (minutes). -/
  delayMean : ℝ
  /-- Standard deviation of delay to reach a community (minutes). -/
  delayStd : ℝ

/-- Complete 12-row dataset of Table 1 (`\label{tab:results}`, lines 965--979). -/
def table1Rows : List Table1Row :=
  [ ⟨60, 30, 1131.67, 786.37, 4.33, 0.47, 11112.17, 6355.38, 5.15, 5.42, 63.33, 8.87⟩,
    ⟨60, 50, 784.33, 515.94, 3.50, 0.50, 8919.17, 3538.31, 3.65, 3.38, 57.75, 11.50⟩,
    ⟨60, 70, 526.50, 325.08, 3.17, 0.37, 8467.50, 5226.64, 3.30, 4.36, 60.04, 13.93⟩,
    ⟨80, 30, 2504.83, 789.42, 4.17, 0.37, 11571.50, 2545.54, 4.61, 2.01, 71.56, 7.58⟩,
    ⟨80, 50, 1024.17, 320.07, 3.00, 0.00, 9226.17, 2982.80, 2.56, 2.53, 72.58, 8.17⟩,
    ⟨80, 70, 1141.00, 320.88, 3.17, 0.37, 9232.00, 2412.41, 2.59, 1.89, 73.55, 9.03⟩,
    ⟨100, 30, 4050.00, 1643.08, 4.33, 0.47, 12252.00, 1320.08, 3.12, 0.75, 100.04, 11.69⟩,
    ⟨100, 50, 1812.33, 581.74, 3.00, 0.00, 9649.67, 1739.32, 1.42, 0.91, 92.08, 9.98⟩,
    ⟨100, 70, 1773.67, 531.38, 3.17, 0.37, 9490.00, 1838.55, 1.38, 0.98, 90.88, 8.61⟩,
    ⟨120, 30, 5417.33, 1580.40, 4.17, 0.69, 16341.50, 954.90, 3.46, 1.45, 131.52, 34.06⟩,
    ⟨120, 50, 3712.33, 1362.32, 3.17, 0.37, 11204.83, 1934.51, 1.33, 0.98, 120.13, 19.60⟩,
    ⟨120, 70, 3907.83, 1615.97, 3.33, 0.75, 11561.67, 2780.54, 1.43, 1.18, 120.74, 29.48⟩ ]

/-- Erratum check on Section 4.2 (`\label{tab:results}`, lines 945, 952, 959):
the text and caption state `5` random experiments per `(∣C∣, Γ)` pair, yet entries such as
`4.33` (`= 26/6`), `4.17` (`= 25/6`), `3.17` (`= 19/6`) have fractional parts incompatible with
any arithmetic mean of 5 integer scenario counts (`k / 5` ends in `.00, .20, .40, .60, .80`). -/
theorem table1_row0_scenariosMean_not_mean_of_five_ints (s : ℕ) :
    |(s : ℝ) / 5 - 4.33| ≥ 0.07 := by
  have h : (s : ℝ) ≤ 21 ∨ 22 ≤ (s : ℝ) := by
    rcases le_or_gt s 21 with hs | hs
    · exact Or.inl (Nat.cast_le.mpr hs)
    · exact Or.inr (Nat.cast_le.mpr hs)
  rcases h with h21 | h22
  · have hdiv : (s : ℝ) / 5 ≤ 21 / 5 := by linarith
    have h1 : 0.13 ≤ 4.33 - (s : ℝ) / 5 := by linarith
    rw [abs_sub_comm]
    exact le_trans (by norm_num) (h1.trans (le_abs_self _))
  · have hdiv : (22 : ℝ) / 5 ≤ (s : ℝ) / 5 := by linarith
    have h2 : 0.07 ≤ (s : ℝ) / 5 - 4.33 := by linarith
    exact h2.trans (le_abs_self _)

/-! ### Non-Degenerate Intended-Domain Joint Satisfiability Witness -/

/-- Concrete non-degenerate 2-satellite (`Fin 2`), 3-community (`Fin 3`), 2-region (`Fin 2`)
R-2EVRP-UAV instance with nontrivial truck network, disjoint satellite reachability sets
(`C_0 = {0, 1}`, `C_1 = {2}`), nontrivial capacities (`L_{max} = 10`, `W^d = 12`), and regional
uncertainty budgets (`Γ = 2`, `Γ_a = 1`). -/
def benchmarkInstance : Instance (Fin 2) (Fin 3) (Fin 2) where
  truckArcs :=
    {(depotNode, satNode 0), (satNode 0, satNode 1), (satNode 1, depotNode)}
  truckTime u v :=
    if u = depotNode ∧ v = satNode 0 then 2
    else if u = satNode 0 ∧ v = satNode 1 then 3
    else if u = satNode 1 ∧ v = depotNode then 2
    else 1
  reachComm s := match s with
    | 0 => {0, 1}
    | 1 => {2}
  droneArcs s := match s with
    | 0 =>
      {(satNode 0, commNode 0), (commNode 0, commNode 1), (commNode 1, satNode 0)}
    | 1 =>
      {(satNode 1, commNode 2), (commNode 2, satNode 1)}
  droneTime u v :=
    if u = satNode 0 ∧ v = commNode 0 then 2
    else if u = commNode 0 ∧ v = commNode 1 then 2
    else if u = commNode 1 ∧ v = satNode 0 then 3
    else if u = satNode 1 ∧ v = commNode 2 then 2
    else if u = commNode 2 ∧ v = satNode 1 then 2
    else 1
  maxTrucks := 2
  maxDronesPerTruck := 2
  droneRange := 12
  maxLoad := 10
  bigM := 100
  delayCost _ := 1
  unreachedCost _ := 10000
  shortageCost _ := 10
  nominalDemand c := match c with
    | 0 => 4
    | 1 => 3
    | 2 => 5
  devDemand _ := 2
  regionComm a := match a with
    | 0 => {0, 1}
    | 1 => {2}
  globalBudget := 2
  regionBudget _ := 1

/-- `benchmarkInstance` satisfies all standing structural and parameter assumptions:
nonnegative parameters, satellite covering `C = C_0 ∪ C_1`, and disjoint geographical region
partition `C = C^0 ⊔ C^1`. -/
theorem benchmarkInstance_valid :
    benchmarkInstance.HasNonnegParams ∧
    benchmarkInstance.IsCoveringSatellites ∧
    benchmarkInstance.IsRegionPartition := by
  refine ⟨⟨?_, ?_, by norm_num [benchmarkInstance], by norm_num [benchmarkInstance],
    by norm_num [benchmarkInstance], by norm_num [benchmarkInstance],
    by norm_num [benchmarkInstance], fun _ ↦ by norm_num [benchmarkInstance],
    fun _ ↦ by norm_num [benchmarkInstance], fun _ ↦ by norm_num [benchmarkInstance], ?_,
    fun _ ↦ by norm_num [benchmarkInstance], by norm_num [benchmarkInstance],
    fun _ ↦ by norm_num [benchmarkInstance]⟩, ?_, ?_⟩
  · intro u v; dsimp [benchmarkInstance]; split_ifs <;> norm_num
  · intro u v; dsimp [benchmarkInstance]; split_ifs <;> norm_num
  · intro c; fin_cases c <;> norm_num [benchmarkInstance]
  · intro c; fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · refine ⟨fun c ↦ ?_, fun a₁ a₂ hne ↦ ?_⟩
    · fin_cases c
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
    · fin_cases a₁ <;> fin_cases a₂
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne

/-- Concrete feasible pricing solution at satellite `0` visiting communities `0 → 1 → 0`
in duration `7 ≤ 12` and delivering `(4, 3)` units (total `7 ≤ 10`). -/
def benchmarkPricing0 : PricingSolution (Fin 2) (Fin 3) (Fin 3 → ℝ) where
  v u w :=
    if (u = satNode 0 ∧ w = commNode 0) ∨
       (u = commNode 0 ∧ w = commNode 1) ∨
       (u = commNode 1 ∧ w = satNode 0) then 1 else 0
  t u :=
    if u = commNode 0 then 2
    else if u = commNode 1 then 4
    else 0
  q _ u w :=
    if u = satNode 0 ∧ w = commNode 0 then 7
    else if u = commNode 0 ∧ w = commNode 1 then 3
    else 0
  p _ c := match c with
    | 0 => 4
    | 1 => 3
    | 2 => 0

/-- Concrete feasible pricing solution at satellite `1` visiting community `2 → 1`
in duration `4 ≤ 12` and delivering `5` units (`5 ≤ 10`). -/
def benchmarkPricing1 : PricingSolution (Fin 2) (Fin 3) (Fin 3 → ℝ) where
  v u w :=
    if (u = satNode 1 ∧ w = commNode 2) ∨ (u = commNode 2 ∧ w = satNode 1) then 1 else 0
  t u := if u = commNode 2 then 2 else 0
  q _ u w := if u = satNode 1 ∧ w = commNode 2 then 5 else 0
  p _ c := match c with
    | 2 => 5
    | _ => 0

private lemma benchmarkDroneArcs0_eq :
    activeDroneArcs benchmarkInstance 0 (benchmarkInstance.reachComm 0) =
      {(satNode 0, commNode 0), (commNode 0, commNode 1), (commNode 1, satNode 0)} := by
  ext e
  rw [mem_activeDroneArcs_iff]
  simp only [benchmarkInstance, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro (rfl | rfl | rfl) <;> refine ⟨?_, ?_⟩
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨0, by decide, rfl⟩
    | exact Or.inr ⟨1, by decide, rfl⟩

private lemma benchmarkDroneArcs1_eq :
    activeDroneArcs benchmarkInstance 1 (benchmarkInstance.reachComm 1) =
      {(satNode 1, commNode 2), (commNode 2, satNode 1)} := by
  ext e
  rw [mem_activeDroneArcs_iff]
  simp only [benchmarkInstance, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
  rintro (rfl | rfl) <;> refine ⟨?_, ?_⟩
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨2, by decide, rfl⟩

private lemma benchmark_filt_in_comm0 :
    (Finset.univ.filter fun i : NetworkNode (Fin 2) (Fin 3) ↦
      (i, commNode 0) ∈ ({(satNode 0, commNode 0), (commNode 0, commNode 1),
        (commNode 1, satNode 0)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {satNode 0} := by
  ext i
  rcases i with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_out_comm0 :
    (Finset.univ.filter fun k : NetworkNode (Fin 2) (Fin 3) ↦
      (commNode 0, k) ∈ ({(satNode 0, commNode 0), (commNode 0, commNode 1),
        (commNode 1, satNode 0)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {commNode 1} := by
  ext k
  rcases k with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_in_comm1 :
    (Finset.univ.filter fun i : NetworkNode (Fin 2) (Fin 3) ↦
      (i, commNode 1) ∈ ({(satNode 0, commNode 0), (commNode 0, commNode 1),
        (commNode 1, satNode 0)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {commNode 0} := by
  ext i
  rcases i with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_out_comm1 :
    (Finset.univ.filter fun k : NetworkNode (Fin 2) (Fin 3) ↦
      (commNode 1, k) ∈ ({(satNode 0, commNode 0), (commNode 0, commNode 1),
        (commNode 1, satNode 0)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {satNode 0} := by
  ext k
  rcases k with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_out_sat0 :
    (Finset.univ.filter fun k : NetworkNode (Fin 2) (Fin 3) ↦
      (satNode 0, k) ∈ ({(satNode 0, commNode 0), (commNode 0, commNode 1),
        (commNode 1, satNode 0)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {commNode 0} := by
  ext k
  rcases k with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_in_comm2 :
    (Finset.univ.filter fun i : NetworkNode (Fin 2) (Fin 3) ↦
      (i, commNode 2) ∈ ({(satNode 1, commNode 2), (commNode 2, satNode 1)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {satNode 1} := by
  ext i
  rcases i with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_out_comm2 :
    (Finset.univ.filter fun k : NetworkNode (Fin 2) (Fin 3) ↦
      (commNode 2, k) ∈ ({(satNode 1, commNode 2), (commNode 2, satNode 1)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {satNode 1} := by
  ext k
  rcases k with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

private lemma benchmark_filt_out_sat1 :
    (Finset.univ.filter fun k : NetworkNode (Fin 2) (Fin 3) ↦
      (satNode 1, k) ∈ ({(satNode 1, commNode 2), (commNode 2, satNode 1)} :
        Finset (NetworkNode (Fin 2) (Fin 3) × NetworkNode (Fin 2) (Fin 3)))) = {commNode 2} := by
  ext k
  rcases k with u | s | c
  · cases u; simp
  · fin_cases s <;> simp
  · fin_cases c <;> simp

/-- Feasibility of `benchmarkPricing0` in the Section 3.3 pricing subproblem at satellite `0`. -/
theorem isFeasiblePricing_benchmarkPricing0 (scens : Finset (Fin 3 → ℝ)) :
    IsFeasiblePricing benchmarkInstance scens 0 (benchmarkInstance.reachComm 0)
      benchmarkPricing0 := by
  have hArcs := benchmarkDroneArcs0_eq
  have hDur : pricingDuration benchmarkInstance
      (activeDroneArcs benchmarkInstance 0 (benchmarkInstance.reachComm 0))
        benchmarkPricing0 = 7 := by
    rw [pricingDuration_def, hArcs]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [benchmarkPricing0, benchmarkInstance]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDur]; norm_num [benchmarkInstance]
  · rw [pricingOutDeg_def, hArcs, benchmark_filt_out_sat0, Finset.sum_singleton]
    simp [benchmarkPricing0]
  · intro c hc
    have h01 : c = 0 ∨ c = 1 := by
      fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    rcases h01 with rfl | rfl
    · rw [pricingInDeg_def, hArcs, benchmark_filt_in_comm0, Finset.sum_singleton]
      simp [benchmarkPricing0]
    · rw [pricingInDeg_def, hArcs, benchmark_filt_in_comm1, Finset.sum_singleton]
      simp [benchmarkPricing0]
  · intro c hc
    have h01 : c = 0 ∨ c = 1 := by
      fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    rcases h01 with rfl | rfl
    · rw [pricingInDeg_def, pricingOutDeg_def, hArcs, benchmark_filt_in_comm0,
        benchmark_filt_out_comm0, Finset.sum_singleton, Finset.sum_singleton]
      simp [benchmarkPricing0]
    · rw [pricingInDeg_def, pricingOutDeg_def, hArcs, benchmark_filt_in_comm1,
        benchmark_filt_out_comm1, Finset.sum_singleton, Finset.sum_singleton]
      simp [benchmarkPricing0]
  · intro e he hNeSat
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp [benchmarkPricing0, benchmarkInstance]
    · dsimp [benchmarkPricing0, benchmarkInstance]; norm_num
    · exact absurd rfl hNeSat
  · intro ω _ e he
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp [benchmarkPricing0, benchmarkInstance] <;> norm_num
  · intro ω _ c hc
    have h01 : c = 0 ∨ c = 1 := by
      fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    rcases h01 with rfl | rfl
    · rw [hArcs, benchmark_filt_in_comm0, benchmark_filt_out_comm0,
        Finset.sum_singleton, Finset.sum_singleton]
      simp [benchmarkPricing0]
      norm_num
    · rw [hArcs, benchmark_filt_in_comm1, benchmark_filt_out_comm1,
        Finset.sum_singleton, Finset.sum_singleton]
      simp [benchmarkPricing0]
  · intro ω _
    rw [show benchmarkInstance.reachComm 0 = ({0, 1} : Finset (Fin 3)) from rfl,
      Finset.sum_pair (by decide)]
    norm_num [benchmarkPricing0, benchmarkInstance]
  · intro e he
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [benchmarkPricing0]
  · intro e he
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have h1 : ¬ (e.1 = satNode 0 ∧ e.2 = commNode 0) := fun ⟨a, b⟩ ↦ he.1 (Prod.ext a b)
    have h2 : ¬ (e.1 = commNode 0 ∧ e.2 = commNode 1) := fun ⟨a, b⟩ ↦ he.2.1 (Prod.ext a b)
    have h3 : ¬ (e.1 = commNode 1 ∧ e.2 = satNode 0) := fun ⟨a, b⟩ ↦ he.2.2 (Prod.ext a b)
    simp [benchmarkPricing0, h1, h2, h3]
  · simp [benchmarkPricing0]
  · intro j; dsimp [benchmarkPricing0]; split_ifs <;> norm_num
  · intro ω e; dsimp [benchmarkPricing0]; split_ifs <;> norm_num
  · intro ω c; fin_cases c <;> norm_num [benchmarkPricing0]
  · intro ω c hc
    fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    rfl

/-- Feasibility of `benchmarkPricing1` in the Section 3.3 pricing subproblem at satellite `1`. -/
theorem isFeasiblePricing_benchmarkPricing1 (scens : Finset (Fin 3 → ℝ)) :
    IsFeasiblePricing benchmarkInstance scens 1 (benchmarkInstance.reachComm 1)
      benchmarkPricing1 := by
  have hArcs := benchmarkDroneArcs1_eq
  have hDur : pricingDuration benchmarkInstance
      (activeDroneArcs benchmarkInstance 1 (benchmarkInstance.reachComm 1))
        benchmarkPricing1 = 4 := by
    rw [pricingDuration_def, hArcs, Finset.sum_pair (by decide)]
    simp [benchmarkPricing1, benchmarkInstance]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDur]; norm_num [benchmarkInstance]
  · rw [pricingOutDeg_def, hArcs, benchmark_filt_out_sat1, Finset.sum_singleton]
    simp [benchmarkPricing1]
  · intro c hc
    have hc2 : c = 2 := by fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    subst hc2
    rw [pricingInDeg_def, hArcs, benchmark_filt_in_comm2, Finset.sum_singleton]
    simp [benchmarkPricing1]
  · intro c hc
    have hc2 : c = 2 := by fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    subst hc2
    rw [pricingInDeg_def, pricingOutDeg_def, hArcs, benchmark_filt_in_comm2,
      benchmark_filt_out_comm2, Finset.sum_singleton, Finset.sum_singleton]
    simp [benchmarkPricing1]
  · intro e he hNeSat
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [benchmarkPricing1, benchmarkInstance]
    · exact absurd rfl hNeSat
  · intro ω _ e he
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp [benchmarkPricing1, benchmarkInstance]; norm_num
    · simp [benchmarkPricing1, benchmarkInstance]
  · intro ω _ c hc
    have hc2 : c = 2 := by fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    subst hc2
    rw [hArcs, benchmark_filt_in_comm2, benchmark_filt_out_comm2,
      Finset.sum_singleton, Finset.sum_singleton]
    simp [benchmarkPricing1]
  · intro ω _
    rw [show benchmarkInstance.reachComm 1 = ({2} : Finset (Fin 3)) from rfl,
      Finset.sum_singleton]
    norm_num [benchmarkPricing1, benchmarkInstance]
  · intro e he
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [benchmarkPricing1]
  · intro e he
    rw [hArcs] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    have h1 : ¬ (e.1 = satNode 1 ∧ e.2 = commNode 2) := fun ⟨a, b⟩ ↦ he.1 (Prod.ext a b)
    have h2 : ¬ (e.1 = commNode 2 ∧ e.2 = satNode 1) := fun ⟨a, b⟩ ↦ he.2 (Prod.ext a b)
    simp [benchmarkPricing1, h1, h2]
  · simp [benchmarkPricing1]
  · intro j; dsimp [benchmarkPricing1]; split_ifs <;> norm_num
  · intro ω e; dsimp [benchmarkPricing1]; split_ifs <;> norm_num
  · intro ω c; fin_cases c <;> norm_num [benchmarkPricing1]
  · intro ω c hc
    fin_cases c <;> simp [benchmarkInstance] at hc ⊢
    · rfl
    · rfl

/-- Canonical drone routes extracted from `benchmarkPricing0` and `benchmarkPricing1`. -/
noncomputable def benchmarkRoutes : Fin 2 → Unit → DroneRoute (Fin 3) (Fin 3 → ℝ)
  | 0, _ => benchmarkPricing0.toDroneRoute benchmarkInstance 0 (benchmarkInstance.reachComm 0)
  | 1, _ => benchmarkPricing1.toDroneRoute benchmarkInstance 1 (benchmarkInstance.reachComm 1)

private lemma benchmark_visitInd0 (c : Fin 3) :
    (benchmarkRoutes 0 ()).visitInd c = match c with | 0 => 1 | 1 => 1 | 2 => 0 := by
  have h0 := (isFeasiblePricing_benchmarkPricing0 ∅).toDroneRoute_visitInd c
  change (benchmarkRoutes 0 ()).visitInd c = _
  rw [show benchmarkRoutes 0 () =
      benchmarkPricing0.toDroneRoute benchmarkInstance 0 (benchmarkInstance.reachComm 0) from rfl,
    h0]
  fin_cases c <;> dsimp
  · have hc0 : (0 : Fin 3) ∈ benchmarkInstance.reachComm 0 := by decide
    simp only [hc0, ↓reduceIte, pricingInDeg_def, benchmarkDroneArcs0_eq, benchmark_filt_in_comm0,
      Finset.sum_singleton, benchmarkPricing0]
    norm_num
  · have hc1 : (1 : Fin 3) ∈ benchmarkInstance.reachComm 0 := by decide
    simp only [hc1, ↓reduceIte, pricingInDeg_def, benchmarkDroneArcs0_eq, benchmark_filt_in_comm1,
      Finset.sum_singleton, benchmarkPricing0]
    norm_num
  · have hc2 : (2 : Fin 3) ∉ benchmarkInstance.reachComm 0 := by decide
    simp only [hc2, ↓reduceIte]

private lemma benchmark_visitInd1 (c : Fin 3) :
    (benchmarkRoutes 1 ()).visitInd c = match c with | 0 => 0 | 1 => 0 | 2 => 1 := by
  have h1 := (isFeasiblePricing_benchmarkPricing1 ∅).toDroneRoute_visitInd c
  change (benchmarkRoutes 1 ()).visitInd c = _
  rw [show benchmarkRoutes 1 () =
      benchmarkPricing1.toDroneRoute benchmarkInstance 1 (benchmarkInstance.reachComm 1) from rfl,
    h1]
  fin_cases c <;> dsimp
  · have hc0 : (0 : Fin 3) ∉ benchmarkInstance.reachComm 1 := by decide
    simp only [hc0, ↓reduceIte]
  · have hc1 : (1 : Fin 3) ∉ benchmarkInstance.reachComm 1 := by decide
    simp only [hc1, ↓reduceIte]
  · have hc2 : (2 : Fin 3) ∈ benchmarkInstance.reachComm 1 := by decide
    simp only [hc2, ↓reduceIte, pricingInDeg_def, benchmarkDroneArcs1_eq, benchmark_filt_in_comm2,
      Finset.sum_singleton, benchmarkPricing1]
    norm_num

/-- Concrete R-RMP solution on `benchmarkInstance` using truck tour `0 → s₀ → s₁ → 0`,
satellite times `(T_{s₀} = 2, Δ_{s₀} = 7, T_{s₁} = 12, Δ_{s₁} = 4)`, and extracted drone
routes `benchmarkRoutes` from `benchmarkPricing0` and `benchmarkPricing1`, serving all three
communities (`J = 0`). -/
def benchmarkMainSolution :
    MainProblemSolution (Fin 2) (Fin 3) (Fin 3 → ℝ) (fun _ ↦ Unit) (fun _ ↦ Unit) where
  x u w :=
    if (u = depotNode ∧ w = satNode 0) ∨
       (u = satNode 0 ∧ w = satNode 1) ∨
       (u = satNode 1 ∧ w = depotNode) then 1 else 0
  z _ _ _ := 1
  J _ := 0
  T u :=
    if u = satNode 0 then 2
    else if u = satNode 1 then 12
    else 0
  delta u :=
    if u = satNode 0 then 7
    else if u = satNode 1 then 4
    else 0
  Td s c := match s, c with
    | 0, 0 => 4
    | 0, 1 => 6
    | 1, 2 => 14
    | _, _ => 0
  R Q c := max (Q c - (match c with | 0 => 4 | 1 => 3 | 2 => 5)) 0
  Y := 40

/-- Full joint intended-domain satisfiability theorem: `benchmarkMainSolution` with routes
extracted from `isFeasiblePricing_benchmarkPricing0` and `isFeasiblePricing_benchmarkPricing1`
is MIP-feasible (`IsFeasibleMain`) on `benchmarkInstance` over the complete worst-case scenario set
`demandOfBinary benchmarkInstance '' {y | IsBudgetFeasible benchmarkInstance y}`, and its
worst-case second-stage recourse matches `bilevelRecourseOpt` (`= 40`) via
`scenarioGen_exact_reformulation`. -/
theorem isFeasibleMain_and_robust_benchmarkMainSolution :
    let allScens : Finset (Fin 3 → ℝ) := (finite_uncertaintySet benchmarkInstance).toFinset
    IsFeasibleMain benchmarkInstance allScens (fun Q c ↦ Q c) benchmarkRoutes
        benchmarkMainSolution ∧
      bilevelRecourseOpt benchmarkInstance (benchmarkInstance.nominalDemand) = 40 ∧
      fullRobustObj benchmarkInstance benchmarkMainSolution
        benchmarkInstance.nominalDemand = 64 := by
  intro allScens
  have hFiltDepotOut : (Finset.univ.filter fun j : NetworkNode (Fin 2) (Fin 3) ↦
      (depotNode, j) ∈ benchmarkInstance.truckArcs) = {satNode 0} := by
    ext j; rcases j with u | s | c
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c <;> simp [benchmarkInstance]
  have hFiltSat0Out : (Finset.univ.filter fun j : NetworkNode (Fin 2) (Fin 3) ↦
      (satNode 0, j) ∈ benchmarkInstance.truckArcs) = {satNode 1} := by
    ext j; rcases j with u | s | c
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c <;> simp [benchmarkInstance]
  have hFiltSat0In : (Finset.univ.filter fun i : NetworkNode (Fin 2) (Fin 3) ↦
      (i, satNode 0) ∈ benchmarkInstance.truckArcs) = {depotNode} := by
    ext i; rcases i with u | s | c
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c <;> simp [benchmarkInstance]
  have hFiltSat1Out : (Finset.univ.filter fun j : NetworkNode (Fin 2) (Fin 3) ↦
      (satNode 1, j) ∈ benchmarkInstance.truckArcs) = {depotNode} := by
    ext j; rcases j with u | s | c
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c <;> simp [benchmarkInstance]
  have hFiltSat1In : (Finset.univ.filter fun i : NetworkNode (Fin 2) (Fin 3) ↦
      (i, satNode 1) ∈ benchmarkInstance.truckArcs) = {satNode 0} := by
    ext i; rcases i with u | s | c
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c <;> simp [benchmarkInstance]
  have hFiltCommOut : ∀ c : Fin 3, (Finset.univ.filter fun j : NetworkNode (Fin 2) (Fin 3) ↦
      (commNode c, j) ∈ benchmarkInstance.truckArcs) = ∅ := by
    intro c; ext j; rcases j with u | s | c'
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c' <;> simp [benchmarkInstance]
  have hFiltCommIn : ∀ c : Fin 3, (Finset.univ.filter fun i : NetworkNode (Fin 2) (Fin 3) ↦
      (i, commNode c) ∈ benchmarkInstance.truckArcs) = ∅ := by
    intro c; ext i; rcases i with u | s | c'
    · cases u; simp [benchmarkInstance]
    · fin_cases s <;> simp [benchmarkInstance]
    · fin_cases c' <;> simp [benchmarkInstance]
  have hMainDeliv : ∀ (Q : Fin 3 → ℝ) (c : Fin 3),
      mainDelivered benchmarkRoutes benchmarkMainSolution Q c =
        benchmarkInstance.nominalDemand c := by
    intro Q c
    rw [mainDelivered_def, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Finset.sum_singleton, benchmarkMainSolution, one_mul]
    fin_cases c <;>
      simp [benchmarkRoutes, benchmarkPricing0, benchmarkPricing1, benchmarkInstance]
  have hRecBound : ∀ Q ∈ allScens,
      ∑ c : Fin 3, benchmarkInstance.shortageCost c * benchmarkMainSolution.R Q c ≤ 40 := by
    intro Q hQ
    rw [Set.Finite.mem_toFinset, mem_uncertaintySet_iff] at hQ
    rcases hQ with ⟨y, hy, rfl⟩
    have hyBin := hy.1
    have hySum : y 0 + y 1 + y 2 ≤ 2 := by
      simpa [benchmarkInstance, Fin.sum_univ_three] using hy.2.1
    rw [Fin.sum_univ_three]
    have hy0nn : 0 ≤ y 0 := (hyBin 0).nonneg
    have hy1nn : 0 ≤ y 1 := (hyBin 1).nonneg
    have hy2nn : 0 ≤ y 2 := (hyBin 2).nonneg
    have hTerm : ∀ (c : Fin 3),
        max (demandOfBinary benchmarkInstance y c -
          (match c with | 0 => (4 : ℝ) | 1 => 3 | 2 => 5)) 0 = 2 * y c := by
      intro c
      fin_cases c
      · dsimp
        simp only [benchmarkInstance]
        rw [show (4 : ℝ) + y 0 * 2 - 4 = 2 * y 0 by ring, max_eq_left (by linarith)]
      · dsimp
        simp only [benchmarkInstance]
        rw [show (3 : ℝ) + y 1 * 2 - 3 = 2 * y 1 by ring, max_eq_left (by linarith)]
      · dsimp
        simp only [benchmarkInstance]
        rw [show (5 : ℝ) + y 2 * 2 - 5 = 2 * y 2 by ring, max_eq_left (by linarith)]
    have ht0 := hTerm 0
    have ht1 := hTerm 1
    have ht2 := hTerm 2
    simp only [benchmarkMainSolution, benchmarkInstance] at ht0 ht1 ht2 ⊢
    rw [ht0, ht1, ht2]
    linarith
  have hFeas : IsFeasibleMain benchmarkInstance allScens (fun Q c ↦ Q c) benchmarkRoutes
      benchmarkMainSolution := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · rw [hFiltDepotOut, Finset.sum_singleton]
      simp [benchmarkMainSolution, benchmarkInstance]
    · intro i hi
      rcases i with u | s | c
      · cases u; exact absurd rfl hi
      · fin_cases s
        · change (∑ j with (satNode 0, j) ∈ benchmarkInstance.truckArcs,
              benchmarkMainSolution.x (satNode 0) j) -
            (∑ j with (j, satNode 0) ∈ benchmarkInstance.truckArcs,
              benchmarkMainSolution.x j (satNode 0)) = 0
          rw [hFiltSat0Out, hFiltSat0In, Finset.sum_singleton, Finset.sum_singleton]
          simp [benchmarkMainSolution]
        · change (∑ j with (satNode 1, j) ∈ benchmarkInstance.truckArcs,
              benchmarkMainSolution.x (satNode 1) j) -
            (∑ j with (j, satNode 1) ∈ benchmarkInstance.truckArcs,
              benchmarkMainSolution.x j (satNode 1)) = 0
          rw [hFiltSat1Out, hFiltSat1In, Finset.sum_singleton, Finset.sum_singleton]
          simp [benchmarkMainSolution]
      · change (∑ j with (commNode c, j) ∈ benchmarkInstance.truckArcs,
            benchmarkMainSolution.x (commNode c) j) -
          (∑ j with (j, commNode c) ∈ benchmarkInstance.truckArcs,
            benchmarkMainSolution.x j (commNode c)) = 0
        rw [hFiltCommOut c, hFiltCommIn c]
        norm_num
    · intro e he hNeDepot
      simp only [benchmarkInstance, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · dsimp [benchmarkMainSolution, benchmarkInstance]; norm_num
      · dsimp [benchmarkMainSolution, benchmarkInstance]; norm_num
      · exact absurd rfl hNeDepot
    · intro s; fin_cases s
      · change (∑ l : Unit, ∑ p : Unit, benchmarkMainSolution.z 0 l p) -
            benchmarkInstance.maxDronesPerTruck *
              (∑ i with (i, satNode 0) ∈ benchmarkInstance.truckArcs,
                benchmarkMainSolution.x i (satNode 0)) ≤ 0
        rw [hFiltSat0In, Finset.sum_singleton]
        simp [benchmarkMainSolution, benchmarkInstance]
      · change (∑ l : Unit, ∑ p : Unit, benchmarkMainSolution.z 1 l p) -
            benchmarkInstance.maxDronesPerTruck *
              (∑ i with (i, satNode 1) ∈ benchmarkInstance.truckArcs,
                benchmarkMainSolution.x i (satNode 1)) ≤ 0
        rw [hFiltSat1In, Finset.sum_singleton]
        simp [benchmarkMainSolution, benchmarkInstance]
    · intro s l; fin_cases s
      · change (∑ p : Unit, benchmarkMainSolution.z 0 l p) -
            (∑ i with (i, satNode 0) ∈ benchmarkInstance.truckArcs,
              benchmarkMainSolution.x i (satNode 0)) ≤ 0
        rw [hFiltSat0In, Finset.sum_singleton]
        simp [benchmarkMainSolution]
      · change (∑ p : Unit, benchmarkMainSolution.z 1 l p) -
            (∑ i with (i, satNode 1) ∈ benchmarkInstance.truckArcs,
              benchmarkMainSolution.x i (satNode 1)) ≤ 0
        rw [hFiltSat1In, Finset.sum_singleton]
        simp [benchmarkMainSolution]
    · intro s l; fin_cases s
      · dsimp
        simp only [Finset.univ_unique, Finset.sum_singleton, benchmarkMainSolution, mul_one]
        rw [show (benchmarkRoutes 0 ()).duration = 7 by
          simp only [benchmarkRoutes, PricingSolution.toDroneRoute_duration, pricingDuration_def,
            benchmarkDroneArcs0_eq]
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          simp [benchmarkPricing0, benchmarkInstance]
          norm_num]
        norm_num [benchmarkMainSolution]
      · dsimp
        simp only [Finset.univ_unique, Finset.sum_singleton, benchmarkMainSolution, mul_one]
        rw [show (benchmarkRoutes 1 ()).duration = 4 by
          simp only [benchmarkRoutes, PricingSolution.toDroneRoute_duration, pricingDuration_def,
            benchmarkDroneArcs1_eq]
          rw [Finset.sum_insert (by simp), Finset.sum_singleton]
          simp [benchmarkPricing1, benchmarkInstance]
          norm_num]
        norm_num [benchmarkMainSolution]
    · intro c
      rw [Fin.sum_univ_two]
      simp only [Finset.univ_unique, Finset.sum_singleton, benchmarkMainSolution, mul_one, add_zero]
      rw [benchmark_visitInd0 c, benchmark_visitInd1 c]
      fin_cases c <;> norm_num
    · intro s c hc
      fin_cases s <;> fin_cases c <;> simp [benchmarkInstance] at hc ⊢
      · simp only [mul_one, benchmarkMainSolution,
          show (benchmarkRoutes 0 ()).visitTime 0 = 2 from rfl,
          show (benchmarkRoutes 0 ()).visitInd 0 = 1 from benchmark_visitInd0 0]
        norm_num
      · simp only [mul_one, benchmarkMainSolution,
          show (benchmarkRoutes 0 ()).visitTime 1 = 4 from rfl,
          show (benchmarkRoutes 0 ()).visitInd 1 = 1 from benchmark_visitInd0 1]
        norm_num
      · simp only [mul_one, benchmarkMainSolution,
          show (benchmarkRoutes 1 ()).visitTime 2 = 2 from rfl,
          show (benchmarkRoutes 1 ()).visitInd 2 = 1 from benchmark_visitInd1 2]
        norm_num
    · exact hRecBound
    · intro Q _ c
      rw [hMainDeliv Q c]
      fin_cases c
      · dsimp [benchmarkMainSolution, benchmarkInstance]
        linarith [le_max_left (Q 0 - 4) 0]
      · dsimp [benchmarkMainSolution, benchmarkInstance]
        linarith [le_max_left (Q 1 - 3) 0]
      · dsimp [benchmarkMainSolution, benchmarkInstance]
        linarith [le_max_left (Q 2 - 5) 0]
    · simp [benchmarkMainSolution]
    · simp [benchmarkMainSolution]
    · intro i; dsimp [benchmarkMainSolution]; split_ifs <;> norm_num
    · intro i; dsimp [benchmarkMainSolution]; split_ifs <;> norm_num
    · intro s c; fin_cases s <;> fin_cases c <;> norm_num [benchmarkMainSolution]
    · intro Q c; exact le_max_right _ _
    · norm_num [benchmarkMainSolution]
    · intro _ _; exact isBinary_ite _
    · intro _ _ _; exact isBinary_one
    · intro _; exact isBinary_zero
  have hBilevel : bilevelRecourseOpt benchmarkInstance benchmarkInstance.nominalDemand = 40 := by
    let yStar : Fin 3 → ℝ := fun c ↦ if c = 0 ∨ c = 2 then 1 else 0
    have hyStar : IsBudgetFeasible benchmarkInstance yStar := by
      refine ⟨fun c ↦ isBinary_ite _, ?_, ?_⟩
      · rw [Fin.sum_univ_three]
        simp [yStar, benchmarkInstance]
        norm_num
      · intro a; fin_cases a
        · dsimp [benchmarkInstance]
          rw [Finset.sum_pair (by decide)]
          simp [yStar]
        · dsimp [benchmarkInstance]
          rw [Finset.sum_singleton]
          simp [yStar]
    have hStarVal :
        innerRecourseValue benchmarkInstance.shortageCost
          (demandOfBinary benchmarkInstance yStar) benchmarkInstance.nominalDemand = 40 := by
      rw [innerRecourseValue_def, Fin.sum_univ_three]
      simp [demandOfBinary_apply, benchmarkInstance, yStar]
      norm_num
    have hLe40 : bilevelRecourseOpt benchmarkInstance benchmarkInstance.nominalDemand ≤ 40 := by
      rw [bilevelRecourseOpt_def]
      refine csSup_le ⟨40, yStar, hyStar, hStarVal⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy0nn : 0 ≤ y 0 := (hy.1 0).nonneg
      have hy1nn : 0 ≤ y 1 := (hy.1 1).nonneg
      have hy2nn : 0 ≤ y 2 := (hy.1 2).nonneg
      have hySum : y 0 + y 1 + y 2 ≤ 2 := by
        simpa [benchmarkInstance, Fin.sum_univ_three] using hy.2.1
      dsimp only
      rw [innerRecourseValue_def, Fin.sum_univ_three]
      simp only [demandOfBinary_apply, benchmarkInstance]
      rw [show (4 : ℝ) + y 0 * 2 - 4 = 2 * y 0 by ring, max_eq_left (by linarith),
        show (3 : ℝ) + y 1 * 2 - 3 = 2 * y 1 by ring, max_eq_left (by linarith),
        show (5 : ℝ) + y 2 * 2 - 5 = 2 * y 2 by ring, max_eq_left (by linarith)]
      linarith
    have hGe40 : 40 ≤ bilevelRecourseOpt benchmarkInstance benchmarkInstance.nominalDemand := by
      rw [← hStarVal]
      exact innerRecourseValue_le_bilevelRecourseOpt hyStar
    exact le_antisymm hLe40 hGe40
  have hFirst : firstStageObj benchmarkInstance benchmarkMainSolution = 24 := by
    rw [firstStageObj_def, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [benchmarkMainSolution, benchmarkInstance]
    norm_num
  have hFull :
      fullRobustObj benchmarkInstance benchmarkMainSolution
        benchmarkInstance.nominalDemand = 64 := by
    rw [fullRobustObj_def, hFirst, hBilevel]
    norm_num
  exact ⟨hFeas, hBilevel, hFull⟩

/-! ### Section 4.1--4.3 Monotonicity & Regional Budget Saturation Theorems -/

/-- Enlarging drone fleet per truck `m^d` preserves MIP feasibility (`IsFeasibleMain`) of every
R-RMP solution (Section 4.3.1). -/
theorem IsFeasibleMain.mono_maxDronesPerTruck {S C A Ω : Type*}
    [Fintype S] [Fintype C] [Fintype A] [DecidableEq S] [DecidableEq C]
    {D : S → Type*} [∀ s, Fintype (D s)] {P : S → Type*} [∀ s, Fintype (P s)]
    {inst₁ inst₂ : Instance S C A}
    (hEqRest : inst₂ = { inst₁ with maxDronesPerTruck := inst₂.maxDronesPerTruck })
    (hMd : inst₁.maxDronesPerTruck ≤ inst₂.maxDronesPerTruck)
    {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {sol : MainProblemSolution S C Ω D P}
    (hFeas : IsFeasibleMain inst₁ scenarios demand routes sol) :
    IsFeasibleMain inst₂ scenarios demand routes sol := by
  rw [hEqRest]
  rcases hFeas with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hbin⟩
  refine ⟨⟨h1, h2, h3, ?_, h5, h6, h7, h8, h9, h10, h11⟩, hbin⟩
  intro s
  have hTruckNonneg :
      0 ≤ ∑ i : NetworkNode S C with (i, satNode s) ∈ inst₁.truckArcs, sol.x i (satNode s) :=
    Finset.sum_nonneg fun i hi ↦
      (hbin.1 (i, satNode s) (Finset.mem_filter.mp hi).2).nonneg
  have hMul := mul_le_mul_of_nonneg_right hMd hTruckNonneg
  linarith [h4 s]

/-- Enlarging drone flying range `W^d` preserves pricing feasibility (`IsFeasiblePricing`) of
every pricing solution (Section 4.3.2). -/
theorem IsFeasiblePricing.mono_droneRange {S C A Ω : Type*}
    [Fintype S] [Fintype C] [Fintype A] [DecidableEq S] [DecidableEq C]
    {inst₁ inst₂ : Instance S C A}
    (hEqRest : inst₂ = { inst₁ with droneRange := inst₂.droneRange })
    (hW : inst₁.droneRange ≤ inst₂.droneRange)
    {scenarios : Finset Ω} {s : S} {activeComm : Finset C} {sol : PricingSolution S C Ω}
    (hFeas : IsFeasiblePricing inst₁ scenarios s activeComm sol) :
    IsFeasiblePricing inst₂ scenarios s activeComm sol := by
  rw [hEqRest]
  rcases hFeas with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  refine ⟨h1.trans hW, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  intro e he hNe
  have ⟨ht1, ht2⟩ := h5 e he hNe
  have hv1 : 0 ≤ 1 - sol.v e.1 e.2 := sub_nonneg.mpr (h9 e he).le_one
  have hMul := mul_le_mul_of_nonneg_right hW hv1
  exact ⟨by linarith, by linarith⟩

/-- Regional budget dominance for Table 1 (Section 4.2, line 986):
when Puerto Rico's 10 regions each have regional budget `Γ_a = |C^a| / 2` (`50%` per subregion),
any global budget `Γ ≥ |C| / 2` (such as `50%` or `70%` of `|C|`) satisfies `∑_a Γ_a ≤ Γ`, so the
uncertainty sets for `50%` and `70%` coincide identically. -/
theorem uncertaintySet_eq_of_regionBudgets_saturate {S C A : Type*}
    [Fintype S] [Fintype C] [Fintype A]
    {inst₁ inst₂ : Instance S C A}
    (hRegComm : inst₁.regionComm = inst₂.regionComm)
    (hRegBudget : inst₁.regionBudget = inst₂.regionBudget)
    (hNom : inst₁.nominalDemand = inst₂.nominalDemand)
    (hDev : inst₁.devDemand = inst₂.devDemand)
    (hPart : inst₁.IsRegionPartition)
    (hSum₁ : ∑ a : A, inst₁.regionBudget a ≤ inst₁.globalBudget)
    (hSum₂ : ∑ a : A, inst₁.regionBudget a ≤ inst₂.globalBudget) :
    uncertaintySet inst₁ = uncertaintySet inst₂ := by
  have hFeasEq : ∀ y : C → ℝ, IsBudgetFeasible inst₁ y ↔ IsBudgetFeasible inst₂ y := by
    intro y
    constructor
    · intro hy
      refine isBudgetFeasible_of_regionBudgets_of_sum_le ?_ ?_ hy.1 ?_
      · simpa [Instance.isRegionPartition_def, hRegComm] using hPart
      · simpa [hRegBudget] using hSum₂
      · intro a; rw [← hRegComm, ← hRegBudget]; exact hy.2.2 a
    · intro hy
      refine isBudgetFeasible_of_regionBudgets_of_sum_le hPart hSum₁ hy.1 ?_
      · intro a; rw [hRegComm, hRegBudget]; exact hy.2.2 a
  have hDemEq : demandOfBinary inst₁ = demandOfBinary inst₂ := by
    ext y c
    simp only [demandOfBinary_apply, hNom, hDev]
  ext Q
  simp only [mem_uncertaintySet_iff, hDemEq]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hFeasEq y).mp hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hFeasEq y).mpr hy, rfl⟩

end ResultsAndWitness

end Papers.arxiv_2207_11879
