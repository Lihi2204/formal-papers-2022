module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Kaan Topaloglu, Banu Kabakulak, "A
   Two-Phase Method for Production Planning and Machine Speed Optimization Problem",
   arXiv:2205.07524 (v1), https://arxiv.org/abs/2205.07524. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2205_07524.TwoPhaseHeuristic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Computational Parameters, Factory Scenarios, JIT Schedules, and Bottleneck Analysis

This module formalizes Section 4 (including Tables 3 and 4 of the compiled numbering, labeled
`tab:locp`, and Sections 4.1–4.3) of Mustafa Kaan Topaloglu and Banu Kabakulak,
*A Two-Phase Method for Production Planning and Machine Speed Optimization Problem*
(`arXiv:2205.07524v1`), including:

* **Concrete Felt Factory Parameters (Tables 3 & 4, )**: VAO costs
  $c_m = [2400, 5400, 1000]$, inventory transportation costs $\bar{t}_i = [100, 120, 120, 140]$,
  end-item holding costs $h_i = [300, 150, 300, 150]$, WIP holding costs $w_i = [0, 50, 0, 50]$,
  operating energy cost rates $r_m = [1.16, 3.09, 0]$, unit product length $L = 400$ m, unit
  processing time bounds $(v_m^{\min}, v_m^{\max}) = [(50, 80), (22.2, 26.6), (80, 80)]$, product
  demand ratios $[16\%, 4\%, 64\%, 16\%]$, and the $3 \times 3 \times 3 \times 10 = 270$ scenario
  grid (`totalScenarioInstances_eq`).
* **Constant CM Processing Time and Optimal PL2 Processing Time**: on every feasible solution of
  the felt factory model, the Cutting Machine ($m = 3$) operates at $v_{3t} = 80$ min/unit
  (`felt_cm_speed_eq_eighty`), and on every per-period chemical-flow feasible solution
  (`IsLSMSFeasiblePerPeriod`), PL2 load never exceeds PL1 load (`pl2_load_le_pl1_load`) so the
  $\text{SP}_2$-optimal unit processing time on PL2 ($m = 2$) is constant at
  $v_{2t}^* = 26.6$ min/unit (`felt_pl2_sp2OptimalSpeed_eq`).
* **Maximum Single-Period PL1 Output and WIP Surpass Characterization**: maximum single-period
  PL1 production $m_t / v_1^{\min}$ equals $12.6$, $14.4$, and $16.2$ units for the `low`,
  `med`, and `high` daily capacity scenarios (`maxSinglePeriodPL1Output_low`,
  `maxSinglePeriodPL1Output_med`, `maxSinglePeriodPL1Output_high`), bounds every feasible PL1
  period output (`felt_pl1_period_output_le_max`), and under per-period chemical flow can be
  surpassed by total finished output in a period only when accumulated WIP inventory from earlier
  periods is consumed (`felt_finished_output_surpass_requires_prior_wip`).
* **Strict Cost Preference for WIP over End-Item Inventory (Section 4.2)**: for both plaque
  products (`nonChemPlaque` and `chemPlaque`), unit WIP carrying cost $w_i + \bar{t}_i$ is
  strictly less than unit end-item carrying cost $h_i + \bar{t}_i$
  (`felt_wip_carryingCost_lt_end_carryingCost`).
* **Demand–Processing-Time Antitonicity, Capacity Monotonicity, JIT Optimality, and Non-Convexity
  (Sections 4.1–4.3)**: antitone dependence of $\text{SP}_2$-optimal unit processing time on
  period demand load (`felt_optimal_pl1_speed_antitone_load`), monotone increase with daily
  capacity $m_t$ (`felt_optimal_pl1_speed_monotone_capacity`), enlargement of the LSMS feasible
  region with higher capacity scenarios (`lsmsFeasibleSet_mono_scenarios`,
  `lsmsPerPeriodFeasibleSet_mono_scenarios`), full per-period feasibility and $\text{SP}_1$
  global optimality of the zero-inventory Just-In-Time (JIT) production schedule (`jitSolution`,
  `isLSMSFeasiblePerPeriod_jitSolution`, `sp1Objective_jitSolution_le`), non-vacuity of the
  Two-Phase heuristic via a concrete optimal fixed point on `feltBenchmarkParams`
  (`feltBenchmark_twoPhase_jit_fixedPoint`), and non-convexity of both the literal and per-period
  LSMS feasible regions on `feltBenchmarkParams` (`not_convex_lsmsFeasibleSet_feltBenchmark`,
  `not_convex_lsmsPerPeriodFeasibleSet_feltBenchmark`).

## Main declarations

* `Papers.arxiv_2205_07524.feltVaoCost`, `Papers.arxiv_2205_07524.feltTransportCost`,
  `Papers.arxiv_2205_07524.feltEndHoldingCost`, `Papers.arxiv_2205_07524.feltWipHoldingCost`,
  `Papers.arxiv_2205_07524.feltOperatingCost`, `Papers.arxiv_2205_07524.feltVMin`,
  `Papers.arxiv_2205_07524.feltVMax`, `Papers.arxiv_2205_07524.feltDemandRatio`,
  `Papers.arxiv_2205_07524.CapacityScenario`, `Papers.arxiv_2205_07524.InventoryScenario`,
  `Papers.arxiv_2205_07524.HorizonScenario`,
  `Papers.arxiv_2205_07524.totalScenarioInstances_eq`,
  `Papers.arxiv_2205_07524.feltLSMSParams`.
* `Papers.arxiv_2205_07524.felt_cm_speed_eq_eighty`,
  `Papers.arxiv_2205_07524.pl2_load_le_pl1_load`,
  `Papers.arxiv_2205_07524.felt_pl2_sp2OptimalSpeed_eq`,
  `Papers.arxiv_2205_07524.maxSinglePeriodPL1Output`,
  `Papers.arxiv_2205_07524.felt_pl1_period_output_le_max`,
  `Papers.arxiv_2205_07524.felt_finished_output_surpass_requires_prior_wip`,
  `Papers.arxiv_2205_07524.felt_wip_carryingCost_lt_end_carryingCost`.
* `Papers.arxiv_2205_07524.jitSolution`,
  `Papers.arxiv_2205_07524.isLSMSFeasiblePerPeriod_jitSolution`,
  `Papers.arxiv_2205_07524.sp1Objective_jitSolution_le`,
  `Papers.arxiv_2205_07524.feltBenchmarkParams`,
  `Papers.arxiv_2205_07524.feltBenchmark_twoPhase_jit_fixedPoint`,
  `Papers.arxiv_2205_07524.not_convex_lsmsFeasibleSet_feltBenchmark`,
  `Papers.arxiv_2205_07524.not_convex_lsmsPerPeriodFeasibleSet_feltBenchmark`.

## Source correspondence

* Section 4, Tables 3 & 4 (, `main.tex:422-472`): computational parameters,
  demand ratios, unit processing time bounds, and $3 \times 3 \times 3 \times 10 = 270$ scenario
  structure (`feltVaoCost` through `feltLSMSParams`, `totalScenarioInstances_eq`).
* Section 4, lines 475–481, 542–548: constant unit processing times $v_{3t} = 80$ and
  $v_{2t} = 26.6$, maximum single-period PL1 output $m_t / v_1^{\min} \in \{12.6, 14.4, 16.2\}$,
  and WIP surpass condition (`felt_cm_speed_eq_eighty`, `felt_pl2_sp2OptimalSpeed_eq`,
  `maxSinglePeriodPL1Output_low`, `maxSinglePeriodPL1Output_med`, `maxSinglePeriodPL1Output_high`,
  `felt_pl1_period_output_le_max`, `felt_finished_output_surpass_requires_prior_wip`).
* Sections 4.1–4.3 (`main.tex:553-646`): inverse relationship between period demand and PL1 unit
  processing time, strict cost preference for WIP over end-item inventory, daily capacity
  monotonicity, and Just-In-Time (JIT) zero-inventory production (`jitSolution`,
  `isLSMSFeasiblePerPeriod_jitSolution`, `felt_wip_carryingCost_lt_end_carryingCost`,
  `felt_optimal_pl1_speed_antitone_load`, `felt_optimal_pl1_speed_monotone_capacity`,
  `lsmsFeasibleSet_mono_scenarios`).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2205_07524/SourceDiscrepancies.lean`
(Discrepancy 1): under literal horizon-sum constraint (4), `felt_pl2_sp2OptimalSpeed_eq` and
`felt_finished_output_surpass_requires_prior_wip` fail; both hold cleanly under the repaired
per-period chemical flow constraint `IsLSMSFeasiblePerPeriod` matching `main.tex:320`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07524

variable {T : ℕ}

/-- Value-added operation (VAO) cost $c_m$ per unit on machine $m$ from Table 3:
$c_1 = 2400$, $c_2 = 5400$, $c_3 = 1000$. -/
def feltVaoCost (m : MachineIdx) : ℝ :=
  match m.val with
  | 0 => 2400
  | 1 => 5400
  | _ => 1000

/-- Inventory transportation (IT) cost $\bar{t}_i$ per unit of product $i$ from Table 3:
$\bar{t} = [100, 120, 120, 140]$. -/
def feltTransportCost (i : ProductIdx) : ℝ :=
  match i.val with
  | 0 => 100
  | 1 => 120
  | 2 => 120
  | _ => 140

/-- End-item inventory holding (IH) cost $h_i$ per unit of product $i$ from Table 3:
$h = [300, 150, 300, 150]$. -/
def feltEndHoldingCost (i : ProductIdx) : ℝ :=
  match i.val with
  | 0 => 300
  | 1 => 150
  | 2 => 300
  | _ => 150

/-- Work-in-process (WIP) inventory holding cost $w_i$ per unit of product $i$ from Table 3:
$w = [0, 50, 0, 50]$. -/
def feltWipHoldingCost (i : ProductIdx) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 50
  | 2 => 0
  | _ => 50

/-- Operating (energy) cost rate $r_m$ per minute on machine $m$ from Table 3:
$r = [1.16, 3.09, 0]$. -/
def feltOperatingCost (m : MachineIdx) : ℝ :=
  match m.val with
  | 0 => 1.16
  | 1 => 3.09
  | _ => 0

/-- Physical length $L = 400$ meters corresponding to one unit of felt product (Table 3). -/
def feltUnitLength : ℝ := 400

/-- Lower bound $v_m^{\min}$ on unit processing time (min/unit) of machine $m$ from Table 4:
$v_1^{\min} = 50$, $v_2^{\min} = 22.2$, $v_3^{\min} = 80$. -/
def feltVMin (m : MachineIdx) : ℝ :=
  match m.val with
  | 0 => 50
  | 1 => 22.2
  | _ => 80

/-- Upper bound $v_m^{\max}$ on unit processing time (min/unit) of machine $m$ from Table 4:
$v_1^{\max} = 80$, $v_2^{\max} = 26.6$, $v_3^{\max} = 80$. -/
def feltVMax (m : MachineIdx) : ℝ :=
  match m.val with
  | 0 => 80
  | 1 => 26.6
  | _ => 80

/-- Product demand share ratios provided by the felt company (Section 4):
$16\%$ for $i = 1$, $4\%$ for $i = 2$, $64\%$ for $i = 3$, and $16\%$ for $i = 4$. -/
def feltDemandRatio (i : ProductIdx) : ℝ :=
  match i.val with
  | 0 => 0.16
  | 1 => 0.04
  | 2 => 0.64
  | _ => 0.16

@[simp]
lemma feltVMin_pl1 : feltVMin pl1 = 50 := rfl

@[simp]
lemma feltVMin_pl2 : feltVMin pl2 = 22.2 := rfl

@[simp]
lemma feltVMin_cm : feltVMin cm = 80 := rfl

@[simp]
lemma feltVMax_pl1 : feltVMax pl1 = 80 := rfl

@[simp]
lemma feltVMax_pl2 : feltVMax pl2 = 26.6 := rfl

@[simp]
lemma feltVMax_cm : feltVMax cm = 80 := rfl

/-- All machine unit processing time bounds in Table 4 satisfy $0 < v_m^{\min} \le v_m^{\max}$. -/
theorem feltVMin_pos_and_le_feltVMax (m : MachineIdx) :
    0 < feltVMin m ∧ feltVMin m ≤ feltVMax m := by
  fin_cases m <;> dsimp [feltVMin, feltVMax] <;> norm_num

/-- All machine operating cost rates in Table 3 are nonnegative ($r_m \ge 0$). -/
theorem feltOperatingCost_nonneg (m : MachineIdx) : 0 ≤ feltOperatingCost m := by
  fin_cases m <;> dsimp [feltOperatingCost] <;> norm_num

/-- The four product demand ratios $[0.16, 0.04, 0.64, 0.16]$ are strictly positive and sum to
$1$. -/
theorem sum_feltDemandRatio :
    (∀ i : ProductIdx, 0 < feltDemandRatio i) ∧
      ∑ i : ProductIdx, feltDemandRatio i = 1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> dsimp [feltDemandRatio] <;> norm_num
  · rw [Fin.sum_univ_four]
    dsimp [feltDemandRatio]
    norm_num

/-- The three daily plant capacity scenario levels $m_t \in \{630, 720, 810\}$ minutes (Table 3). -/
inductive CapacityScenario : Type
  /-- Low daily plant capacity: $m_t = 630$ minutes. -/
  | low : CapacityScenario
  /-- Medium daily plant capacity: $m_t = 720$ minutes. -/
  | med : CapacityScenario
  /-- High daily plant capacity: $m_t = 810$ minutes. -/
  | high : CapacityScenario
  deriving DecidableEq, Repr

/-- Daily plant capacity $m_t$ in minutes for a `CapacityScenario`. -/
def CapacityScenario.minutes : CapacityScenario → ℝ
  | .low => 630
  | .med => 720
  | .high => 810

@[simp]
lemma CapacityScenario.minutes_low : CapacityScenario.low.minutes = 630 := rfl

@[simp]
lemma CapacityScenario.minutes_med : CapacityScenario.med.minutes = 720 := rfl

@[simp]
lemma CapacityScenario.minutes_high : CapacityScenario.high.minutes = 810 := rfl

/-- Every daily capacity scenario provides strictly positive machine minutes ($m_t > 0$). -/
theorem CapacityScenario.minutes_pos (cap : CapacityScenario) : 0 < cap.minutes := by
  cases cap <;> dsimp [CapacityScenario.minutes] <;> norm_num

/-- The three warehouse inventory capacity scenario levels
$(s^{\max}, u^{\max}) \in \{(6, 3), (12, 6), (18, 9)\}$ (Table 3). -/
inductive InventoryScenario : Type
  /-- Low warehouse inventory capacity: $(s^{\max}, u^{\max}) = (6, 3)$. -/
  | low : InventoryScenario
  /-- Medium warehouse inventory capacity: $(s^{\max}, u^{\max}) = (12, 6)$. -/
  | med : InventoryScenario
  /-- High warehouse inventory capacity: $(s^{\max}, u^{\max}) = (18, 9)$. -/
  | high : InventoryScenario
  deriving DecidableEq, Repr

/-- Maximum end-item inventory capacity $s^{\max}$ for an `InventoryScenario`. -/
def InventoryScenario.sMax : InventoryScenario → ℝ
  | .low => 6
  | .med => 12
  | .high => 18

/-- Maximum WIP inventory capacity $u^{\max}$ for an `InventoryScenario`. -/
def InventoryScenario.uMax : InventoryScenario → ℝ
  | .low => 3
  | .med => 6
  | .high => 9

@[simp]
lemma InventoryScenario.sMax_low : InventoryScenario.low.sMax = 6 := rfl

@[simp]
lemma InventoryScenario.sMax_med : InventoryScenario.med.sMax = 12 := rfl

@[simp]
lemma InventoryScenario.sMax_high : InventoryScenario.high.sMax = 18 := rfl

@[simp]
lemma InventoryScenario.uMax_low : InventoryScenario.low.uMax = 3 := rfl

@[simp]
lemma InventoryScenario.uMax_med : InventoryScenario.med.uMax = 6 := rfl

@[simp]
lemma InventoryScenario.uMax_high : InventoryScenario.high.uMax = 9 := rfl

/-- Every inventory capacity scenario has strictly positive end-item and WIP capacities. -/
theorem InventoryScenario.capacities_pos (inv : InventoryScenario) :
    0 < inv.sMax ∧ 0 < inv.uMax := by
  cases inv <;> dsimp [InventoryScenario.sMax, InventoryScenario.uMax] <;> norm_num

/-- The three planning horizon scenario levels $T \in \{10, 20, 30\}$ periods (Table 3). -/
inductive HorizonScenario : Type
  /-- Short planning horizon: $T = 10$ periods, total demand range $(80, 120)$. -/
  | t10 : HorizonScenario
  /-- Medium planning horizon: $T = 20$ periods, total demand range $(180, 250)$. -/
  | t20 : HorizonScenario
  /-- Long planning horizon: $T = 30$ periods, total demand range $(290, 350)$. -/
  | t30 : HorizonScenario
  deriving DecidableEq, Repr

/-- Number of periods $T$ in a `HorizonScenario`. -/
def HorizonScenario.periods : HorizonScenario → ℕ
  | .t10 => 10
  | .t20 => 20
  | .t30 => 30

/-- Total horizon demand interval $(D_T^{\min}, D_T^{\max})$ from Table 3. -/
def HorizonScenario.demandBounds : HorizonScenario → ℝ × ℝ
  | .t10 => (80, 120)
  | .t20 => (180, 250)
  | .t30 => (290, 350)

/-- Canonical `Fintype` instance on the three daily capacity scenarios. -/
instance instFintypeCapacityScenario : Fintype CapacityScenario where
  elems := {.low, .med, .high}
  complete := by intro x; cases x <;> simp

/-- Canonical `Fintype` instance on the three warehouse inventory scenarios. -/
instance instFintypeInventoryScenario : Fintype InventoryScenario where
  elems := {.low, .med, .high}
  complete := by intro x; cases x <;> simp

/-- Canonical `Fintype` instance on the three planning horizon scenarios. -/
instance instFintypeHorizonScenario : Fintype HorizonScenario where
  elems := {.t10, .t20, .t30}
  complete := by intro x; cases x <;> simp

/-- Total number of computational test instances in Section 4: the full scenario grid
`HorizonScenario × CapacityScenario × InventoryScenario × Fin 10` has cardinality
$3 \times 3 \times 3 \times 10 = 270$. -/
theorem totalScenarioInstances_eq :
    Fintype.card (HorizonScenario × CapacityScenario × InventoryScenario × Fin 10) = 270 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  rfl

/-- Construct the `LSMSParams T` parameter bundle for the Turkish felt factory under daily
capacity scenario `cap`, inventory capacity scenario `inv`, and demand profile `d`. -/
def feltLSMSParams (cap : CapacityScenario) (inv : InventoryScenario)
    (d : ProductIdx → Fin T → ℝ) : LSMSParams T where
  vMin := feltVMin
  vMax := feltVMax
  r := feltOperatingCost
  tBar := feltTransportCost
  c := feltVaoCost
  h := feltEndHoldingCost
  w := feltWipHoldingCost
  d := d
  mCap := fun _ ↦ cap.minutes
  uMax := inv.uMax
  sMax := inv.sMax
  unitLength := feltUnitLength
  sInit := fun _ ↦ 0
  uInit := fun _ ↦ 0

/-- Because $v_3^{\min} = v_3^{\max} = 80$ in Table 4, every feasible solution of the felt
factory LSMS model has constant Cutting Machine ($m = 3$) unit processing time $v_{3t} = 80$
min/unit in every period $t$. -/
theorem felt_cm_speed_eq_eighty (cap : CapacityScenario) (inv : InventoryScenario)
    (d : ProductIdx → Fin T → ℝ) {sol : LSMSSolution T}
    (hFeas : IsLSMSFeasible (feltLSMSParams cap inv d) sol) (t : Fin T) :
    sol.v cm t = 80 := by
  have hBnd := hFeas.2.2.2.2.2.2.1 cm t
  change 80 ≤ sol.v cm t ∧ sol.v cm t ≤ 80 at hBnd
  linarith

/-- Under per-period chemical flow (`IsLSMSFeasiblePerPeriod`), route gating forces
$y_{1,2,t} = y_{2,2,t} = 0$ and per-period chemical balance forces $y_{3,2,t} = y_{3,1,t}$ and
$y_{4,2,t} = y_{4,1,t}$, so total period-$t$ production on PL2 ($m = 2$) never exceeds total
period-$t$ production on PL1 ($m = 1$). -/
theorem pl2_load_le_pl1_load (P : LSMSParams T) {sol : LSMSSolution T}
    (hFeas : IsLSMSFeasiblePerPeriod P sol) (t : Fin T) :
    ∑ i : ProductIdx, sol.y i pl2 t ≤ ∑ i : ProductIdx, sol.y i pl1 t := by
  have hDem := hFeas.1.2.1
  have hFlow := hFeas.2 t
  have hNN := hFeas.1.2.2.2.2.2.2.2.2.2.2.1
  have hy0 : sol.y nonChemCylinder pl2 t = 0 :=
    production_eq_zero_of_routeMatrix_eq_zero P hDem hNN routeMatrix_nonChemCylinder_pl2 t
  have hy1 : sol.y nonChemPlaque pl2 t = 0 :=
    production_eq_zero_of_routeMatrix_eq_zero P hDem hNN routeMatrix_nonChemPlaque_pl2 t
  have hnn0 : 0 ≤ sol.y nonChemCylinder pl1 t := hNN nonChemCylinder pl1 t
  have hnn1 : 0 ≤ sol.y nonChemPlaque pl1 t := hNN nonChemPlaque pl1 t
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change sol.y nonChemCylinder pl2 t + sol.y nonChemPlaque pl2 t +
      sol.y chemCylinder pl2 t + sol.y chemPlaque pl2 t ≤
    sol.y nonChemCylinder pl1 t + sol.y nonChemPlaque pl1 t +
      sol.y chemCylinder pl1 t + sol.y chemPlaque pl1 t
  linarith [hFlow.1, hFlow.2]

/-- In every per-period chemical-flow feasible solution of the felt factory model
(`IsLSMSFeasiblePerPeriod`), the $\text{SP}_2$-optimal unit processing time on PL2 ($m = 2$) in
every period $t$ is equal to its upper bound $v_2^{\max} = 26.6$ min/unit (Section 4,
`main.tex:475, 477, 542`; see `README.md#formalization-notes` for why per-period chemical flow is
required). -/
theorem felt_pl2_sp2OptimalSpeed_eq (cap : CapacityScenario) (inv : InventoryScenario)
    (d : ProductIdx → Fin T → ℝ) {sol : LSMSSolution T}
    (hFeas : IsLSMSFeasiblePerPeriod (feltLSMSParams cap inv d) sol) (t : Fin T) :
    sp2OptimalSpeed (feltLSMSParams cap inv d) sol.y pl2 t = 26.6 := by
  have hLoad := pl2_load_le_pl1_load (feltLSMSParams cap inv d) hFeas t
  rw [sp2OptimalSpeed_def]
  change (if ∑ i : ProductIdx, sol.y i pl2 t ≤ 0 then feltVMax pl2
    else min (feltVMax pl2) (cap.minutes / ∑ i : ProductIdx, sol.y i pl2 t)) = 26.6
  rw [feltVMax_pl2]
  split_ifs with hsum
  · rfl
  · push Not at hsum
    refine min_eq_left ?_
    rw [le_div_iff₀' hsum]
    have hCap1 := hFeas.1.1 pl1 t
    rw [← Finset.sum_mul] at hCap1
    have hSpeed1 : 50 ≤ sol.v pl1 t := (hFeas.1.2.2.2.2.2.2.1 pl1 t).1
    change (∑ i : ProductIdx, sol.y i pl1 t) * sol.v pl1 t ≤ cap.minutes at hCap1
    have hsum1_nonneg : 0 ≤ ∑ i : ProductIdx, sol.y i pl1 t :=
      le_trans (le_of_lt hsum) hLoad
    calc
      (∑ i : ProductIdx, sol.y i pl2 t) * 26.6
        ≤ (∑ i : ProductIdx, sol.y i pl1 t) * 26.6 :=
          mul_le_mul_of_nonneg_right hLoad (by norm_num)
      _ ≤ (∑ i : ProductIdx, sol.y i pl1 t) * 50 :=
          mul_le_mul_of_nonneg_left (by norm_num) hsum1_nonneg
      _ ≤ (∑ i : ProductIdx, sol.y i pl1 t) * sol.v pl1 t :=
          mul_le_mul_of_nonneg_left hSpeed1 hsum1_nonneg
      _ ≤ cap.minutes := hCap1

/-- Maximum number of product units $m_t / v_1^{\min}$ that can be produced by Production Line 1
($m = 1$) in a single period under daily capacity scenario `cap` (Section 4, line 548). -/
noncomputable def maxSinglePeriodPL1Output (cap : CapacityScenario) : ℝ :=
  cap.minutes / feltVMin pl1

/-- At the `low` daily capacity level ($m_t = 630$ min), the maximum single-period production on
PL1 is $630 / 50 = 12.6$ units. -/
@[simp]
theorem maxSinglePeriodPL1Output_low : maxSinglePeriodPL1Output .low = 12.6 := by
  dsimp [maxSinglePeriodPL1Output, CapacityScenario.minutes, feltVMin]
  norm_num

/-- At the `med` daily capacity level ($m_t = 720$ min), the maximum single-period production on
PL1 is $720 / 50 = 14.4$ units. -/
@[simp]
theorem maxSinglePeriodPL1Output_med : maxSinglePeriodPL1Output .med = 14.4 := by
  dsimp [maxSinglePeriodPL1Output, CapacityScenario.minutes, feltVMin]
  norm_num

/-- At the `high` daily capacity level ($m_t = 810$ min), the maximum single-period production on
PL1 is $810 / 50 = 16.2$ units. -/
@[simp]
theorem maxSinglePeriodPL1Output_high : maxSinglePeriodPL1Output .high = 16.2 := by
  dsimp [maxSinglePeriodPL1Output, CapacityScenario.minutes, feltVMin]
  norm_num

/-- In every feasible solution of the felt factory LSMS model, single-period production on PL1
($m = 1$) is bounded above by `maxSinglePeriodPL1Output cap` ($m_t / v_1^{\min}$). -/
theorem felt_pl1_period_output_le_max (cap : CapacityScenario) (inv : InventoryScenario)
    (d : ProductIdx → Fin T → ℝ) {sol : LSMSSolution T}
    (hFeas : IsLSMSFeasible (feltLSMSParams cap inv d) sol) (t : Fin T) :
    ∑ i : ProductIdx, sol.y i pl1 t ≤ maxSinglePeriodPL1Output cap := by
  change ∑ i : ProductIdx, sol.y i pl1 t ≤ cap.minutes / 50
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 50)]
  have hCap := hFeas.1 pl1 t
  rw [← Finset.sum_mul] at hCap
  have hSpeed : 50 ≤ sol.v pl1 t := (hFeas.2.2.2.2.2.2.1 pl1 t).1
  change (∑ i : ProductIdx, sol.y i pl1 t) * sol.v pl1 t ≤ cap.minutes at hCap
  have hNN : 0 ≤ ∑ i : ProductIdx, sol.y i pl1 t :=
    Finset.sum_nonneg fun i _ ↦ hFeas.2.2.2.2.2.2.2.2.2.2.1 i pl1 t
  calc
    (∑ i : ProductIdx, sol.y i pl1 t) * 50
      ≤ (∑ i : ProductIdx, sol.y i pl1 t) * sol.v pl1 t :=
        mul_le_mul_of_nonneg_left hSpeed hNN
    _ ≤ cap.minutes := hCap

/-- As stated in Section 4 (`main.tex:548, 599`), in every per-period chemical-flow feasible
solution (`IsLSMSFeasiblePerPeriod`), total finished goods output
$\sum_{i \in \mathbf{I}} y_{i, m^*(i), t}$ can surpass the single-period PL1 capacity bound
`maxSinglePeriodPL1Output cap` only if strictly positive WIP inventory was accumulated in earlier
periods ($u_{2, t-1} + u_{4, t-1} > 0$; see `README.md#formalization-notes` for why per-period
chemical flow is
required). -/
theorem felt_finished_output_surpass_requires_prior_wip
    (cap : CapacityScenario) (inv : InventoryScenario)
    (d : ProductIdx → Fin T → ℝ) {sol : LSMSSolution T}
    (hFeas : IsLSMSFeasiblePerPeriod (feltLSMSParams cap inv d) sol) (t : Fin T)
    (hSurpass : maxSinglePeriodPL1Output cap < ∑ i : ProductIdx, sol.y i (lastMachine i) t) :
    0 < prevWipInv (feltLSMSParams cap inv d) sol.u nonChemPlaque t +
          prevWipInv (feltLSMSParams cap inv d) sol.u chemPlaque t := by
  have hPL1 := felt_pl1_period_output_le_max cap inv d hFeas.to_isLSMSFeasible t
  have hChem3 : sol.y chemCylinder pl1 t = sol.y chemCylinder pl2 t := (hFeas.2 t).1
  have hChem4 : sol.y chemPlaque pl1 t = sol.y chemPlaque pl2 t := (hFeas.2 t).2
  have hWip2 := hFeas.1.2.2.2.2.1 t
  have hWip4 := hFeas.1.2.2.2.2.2.1 t
  have hNNu2 := hFeas.1.2.2.2.2.2.2.2.2.2.2.2.2 nonChemPlaque t
  have hNNu4 := hFeas.1.2.2.2.2.2.2.2.2.2.2.2.2 chemPlaque t
  rw [Fin.sum_univ_four] at hPL1 hSurpass
  change sol.y nonChemCylinder pl1 t + sol.y nonChemPlaque pl1 t +
      sol.y chemCylinder pl1 t + sol.y chemPlaque pl1 t ≤
    maxSinglePeriodPL1Output cap at hPL1
  change maxSinglePeriodPL1Output cap <
    sol.y nonChemCylinder (lastMachine nonChemCylinder) t +
      sol.y nonChemPlaque (lastMachine nonChemPlaque) t +
      sol.y chemCylinder (lastMachine chemCylinder) t +
      sol.y chemPlaque (lastMachine chemPlaque) t at hSurpass
  rw [lastMachine_nonChemCylinder, lastMachine_nonChemPlaque,
    lastMachine_chemCylinder, lastMachine_chemPlaque] at hSurpass
  linarith

/-- Section 4.2 cost comparison (lines 481, 589, 623): for both plaque products
(`nonChemPlaque` and `chemPlaque`), unit WIP carrying cost $w_i + \bar{t}_i$ is strictly smaller
than unit end-item carrying cost $h_i + \bar{t}_i$. -/
theorem felt_wip_carryingCost_lt_end_carryingCost :
    (feltWipHoldingCost nonChemPlaque + feltTransportCost nonChemPlaque <
      feltEndHoldingCost nonChemPlaque + feltTransportCost nonChemPlaque) ∧
    (feltWipHoldingCost chemPlaque + feltTransportCost chemPlaque <
      feltEndHoldingCost chemPlaque + feltTransportCost chemPlaque) := by
  dsimp [feltWipHoldingCost, feltEndHoldingCost, feltTransportCost]
  norm_num

/-- Section 4.1 demand–speed antitonicity: for a fixed daily capacity $m_t \ge 0$, as the period
production load $Y > 0$ on PL1 increases ($0 < Y_1 \le Y_2$), the $\text{SP}_2$-optimal unit
processing time $\min(v_1^{\max}, m_t / Y)$ is monotonically non-increasing (machine operating
speed increases with demand). -/
theorem felt_optimal_pl1_speed_antitone_load {mCap Y₁ Y₂ : ℝ}
    (hm : 0 ≤ mCap) (hY₁ : 0 < Y₁) (hY₁₂ : Y₁ ≤ Y₂) :
    min (feltVMax pl1) (mCap / Y₂) ≤ min (feltVMax pl1) (mCap / Y₁) := by
  refine min_le_min le_rfl ?_
  exact div_le_div_of_nonneg_left hm hY₁ hY₁₂

/-- Section 4.3 daily-capacity monotonicity: for a fixed positive period production load $Y > 0$,
increasing the daily machine capacity $m_t$ ($m_{t,1} \le m_{t,2}$) monotonically increases the
$\text{SP}_2$-optimal unit processing time $\min(v_1^{\max}, m_t / Y)$ (allowing slower machine
operation and lower energy consumption). -/
theorem felt_optimal_pl1_speed_monotone_capacity {mCap₁ mCap₂ Y : ℝ}
    (hm : mCap₁ ≤ mCap₂) (hY : 0 < Y) :
    min (feltVMax pl1) (mCap₁ / Y) ≤ min (feltVMax pl1) (mCap₂ / Y) := by
  refine min_le_min le_rfl ?_
  exact div_le_div_of_nonneg_right hm (le_of_lt hY)

/-- Increasing the daily plant capacity $m_t$ and warehouse capacities $(s^{\max}, u^{\max})$
enlarges the feasible set of the LSMS model. -/
theorem lsmsFeasibleSet_mono_scenarios
    {cap₁ cap₂ : CapacityScenario} {inv₁ inv₂ : InventoryScenario}
    (d : ProductIdx → Fin T → ℝ)
    (hCap : cap₁.minutes ≤ cap₂.minutes)
    (hS : inv₁.sMax ≤ inv₂.sMax) (hU : inv₁.uMax ≤ inv₂.uMax) :
    lsmsFeasibleSet (feltLSMSParams cap₁ inv₁ d) ⊆
      lsmsFeasibleSet (feltLSMSParams cap₂ inv₂ d) := by
  intro x hx
  rcases hx with ⟨hC, hDem, hFlow, hEnd, hWip2, hWip4, hBnd, hMaxS, hMaxU, hZero, hNN⟩
  refine ⟨fun m t ↦ le_trans (hC m t) hCap, hDem, hFlow, hEnd, hWip2, hWip4, hBnd,
    fun t ↦ le_trans (hMaxS t) hS, fun t ↦ le_trans (hMaxU t) hU, hZero, hNN⟩

/-- Increasing the daily plant capacity $m_t$ and warehouse capacities $(s^{\max}, u^{\max})$
enlarges the per-period chemical-flow feasible set of the LSMS model. -/
theorem lsmsPerPeriodFeasibleSet_mono_scenarios
    {cap₁ cap₂ : CapacityScenario} {inv₁ inv₂ : InventoryScenario}
    (d : ProductIdx → Fin T → ℝ)
    (hCap : cap₁.minutes ≤ cap₂.minutes)
    (hS : inv₁.sMax ≤ inv₂.sMax) (hU : inv₁.uMax ≤ inv₂.uMax) :
    lsmsPerPeriodFeasibleSet (feltLSMSParams cap₁ inv₁ d) ⊆
      lsmsPerPeriodFeasibleSet (feltLSMSParams cap₂ inv₂ d) := by
  intro x hx
  exact ⟨lsmsFeasibleSet_mono_scenarios d hCap hS hU hx.1, hx.2⟩

/-- Canonical Just-In-Time (JIT) production schedule for an LSMS instance $P$ with zero initial
inventories: every period's demand $d_{it}$ is produced directly in period $t$ along product
$i$'s required machines ($y_{imt} = d_{it} \mathbf{A}_{im}$), zero WIP or end-item inventory is
carried ($s_{it} = u_{it} = 0$), and machines operate at their $\text{SP}_2$-optimal unit
processing times. -/
noncomputable def jitSolution (P : LSMSParams T) : LSMSSolution T where
  y := fun i m t ↦ P.d i t * routeMatrix i m
  s := fun _ _ ↦ 0
  u := fun _ _ ↦ 0
  v := sp2OptimalSpeed P (fun i m t ↦ P.d i t * routeMatrix i m)

@[simp]
lemma jitSolution_y (P : LSMSParams T) (i : ProductIdx) (m : MachineIdx) (t : Fin T) :
    (jitSolution P).y i m t = P.d i t * routeMatrix i m := rfl

@[simp]
lemma jitSolution_s (P : LSMSParams T) (i : ProductIdx) (t : Fin T) :
    (jitSolution P).s i t = 0 := rfl

@[simp]
lemma jitSolution_u (P : LSMSParams T) (i : ProductIdx) (t : Fin T) :
    (jitSolution P).u i t = 0 := rfl

/-- Total production of the JIT schedule on Production Line 1 ($m = 1$) in period $t$ equals the
total period demand $d_t = \sum_{i \in \mathbf{I}} d_{it}$. -/
theorem jitSolution_pl1_load_eq_periodDemand (P : LSMSParams T) (t : Fin T) :
    ∑ i : ProductIdx, (jitSolution P).y i pl1 t = P.periodDemand t := by
  simp [jitSolution, LSMSParams.periodDemand_def]

/-- Total production of the JIT schedule on machine $m$ in period $t$ never exceeds the total
period demand $d_t = \sum_{i \in \mathbf{I}} d_{it}$ when demands are nonnegative. -/
theorem jitSolution_machine_load_le_periodDemand (P : LSMSParams T)
    (hd : ∀ i t, 0 ≤ P.d i t) (m : MachineIdx) (t : Fin T) :
    ∑ i : ProductIdx, (jitSolution P).y i m t ≤ P.periodDemand t := by
  rw [LSMSParams.periodDemand_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    P.d i t * routeMatrix i m ≤ P.d i t * 1 :=
      mul_le_mul_of_nonneg_left (routeMatrix_le_one i m) (hd i t)
    _ = P.d i t := mul_one _

/-- For any LSMS parameter bundle $P$ with zero initial inventories, nonnegative warehouse
capacities, valid speed bounds $v_m^{\min} \le v_m^{\max}$, nonnegative period demands
$d_{it} \ge 0$, and per-period machine capacity compatibility
$\left(\sum_{i \in \mathbf{I}} d_{it} \mathbf{A}_{im}\right) v_m^{\min} \le m_t$, the
zero-inventory Just-In-Time (JIT) schedule `jitSolution P` is feasible for the per-period
chemical-flow LSMS model. -/
theorem isLSMSFeasiblePerPeriod_jitSolution (P : LSMSParams T)
    (hsInit : ∀ i, P.sInit i = 0)
    (huInit : ∀ i, P.uInit i = 0)
    (hsMax : 0 ≤ P.sMax)
    (huMax : 0 ≤ P.uMax)
    (hmCap : ∀ t, 0 ≤ P.mCap t)
    (hVMinMax : ∀ m, P.vMin m ≤ P.vMax m)
    (hd : ∀ i t, 0 ≤ P.d i t)
    (hCapMin : ∀ m t,
      (∑ i : ProductIdx, P.d i t * routeMatrix i m) * P.vMin m ≤ P.mCap t) :
    IsLSMSFeasiblePerPeriod P (jitSolution P) := by
  have hy_nonneg : ∀ i m t, 0 ≤ (jitSolution P).y i m t :=
    fun i m t ↦ mul_nonneg (hd i t) (routeMatrix_nonneg i m)
  have hEnd : SatisfiesEndBalance P (jitSolution P).y (jitSolution P).s := by
    intro i t
    have hprev : prevEndInv P (jitSolution P).s i t = 0 := by
      simp only [prevEndInv_def, prevPeriodVal_def, jitSolution]
      split_ifs
      · exact hsInit i
      · rfl
    rw [hprev, jitSolution_y, jitSolution_s, routeMatrix_lastMachine]
    ring
  have hWip2 : SatisfiesWipBalanceNonChemPlaque P (jitSolution P).y (jitSolution P).u := by
    intro t
    have hprev : prevWipInv P (jitSolution P).u nonChemPlaque t = 0 := by
      simp only [prevWipInv_def, prevPeriodVal_def, jitSolution]
      split_ifs
      · exact huInit nonChemPlaque
      · rfl
    rw [hprev]
    dsimp [jitSolution]
    rw [routeMatrix_pl1, routeMatrix_nonChemPlaque_cm]
    ring
  have hWip4 : SatisfiesWipBalanceChemPlaque P (jitSolution P).y (jitSolution P).u := by
    intro t
    have hprev : prevWipInv P (jitSolution P).u chemPlaque t = 0 := by
      simp only [prevWipInv_def, prevPeriodVal_def, jitSolution]
      split_ifs
      · exact huInit chemPlaque
      · rfl
    rw [hprev]
    dsimp [jitSolution]
    rw [routeMatrix_chemPlaque_pl2, routeMatrix_chemPlaque_cm]
    ring
  have hMaxS : SatisfiesMaxEndInv P (jitSolution P).s := by
    intro t
    simpa [jitSolution] using hsMax
  have hMaxU : SatisfiesMaxWipInv P (jitSolution P).u := by
    intro t
    simpa [jitSolution] using huMax
  have hZero : SatisfiesZeroCylinderWip (jitSolution P).u := by
    intro t
    exact ⟨rfl, rfl⟩
  have hSP2Init :
      IsSP2Feasible P (jitSolution P).y
        (initialSpeed P, (jitSolution P).s, (jitSolution P).u) := by
    refine ⟨?_, hEnd, hWip2, hWip4, satisfiesSpeedBounds_initialSpeed P hVMinMax,
      hMaxS, hMaxU, hZero, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
    intro m t
    simp only [initialSpeed_apply, jitSolution_y]
    rw [← Finset.sum_mul]
    exact hCapMin m t
  have hSP2Opt :
      IsSP2Feasible P (jitSolution P).y
        ((jitSolution P).v, (jitSolution P).s, (jitSolution P).u) :=
    isSP2Feasible_sp2OptimalSpeed P (jitSolution P).y hy_nonneg hmCap hSP2Init
  have hPer : SatisfiesPerPeriodChemicalFlow (jitSolution P).y := by
    intro t
    constructor
    · dsimp [jitSolution]
      rw [routeMatrix_pl1, routeMatrix_chemCylinder_pl2]
    · dsimp [jitSolution]
      rw [routeMatrix_pl1, routeMatrix_chemPlaque_pl2]
  refine ⟨⟨hSP2Opt.1, ?_, hPer.to_chemicalFlow, hEnd, hWip2, hWip4, hSP2Opt.2.2.2.2.1, hMaxS,
    hMaxU, hZero, ⟨hy_nonneg, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩⟩, hPer⟩
  intro i m t
  dsimp [jitSolution]
  refine mul_le_mul_of_nonneg_right ?_ (routeMatrix_nonneg i m)
  rw [LSMSParams.totalDemand_def]
  exact Finset.single_le_sum (fun s _ ↦ hd i s) (Finset.mem_univ t)

/-- The zero-inventory Just-In-Time (JIT) schedule `jitSolution P` is feasible for the full
nonlinear LSMS model under the hypotheses of `isLSMSFeasiblePerPeriod_jitSolution`. -/
theorem isLSMSFeasible_jitSolution (P : LSMSParams T)
    (hsInit : ∀ i, P.sInit i = 0)
    (huInit : ∀ i, P.uInit i = 0)
    (hsMax : 0 ≤ P.sMax)
    (huMax : 0 ≤ P.uMax)
    (hmCap : ∀ t, 0 ≤ P.mCap t)
    (hVMinMax : ∀ m, P.vMin m ≤ P.vMax m)
    (hd : ∀ i t, 0 ≤ P.d i t)
    (hCapMin : ∀ m t,
      (∑ i : ProductIdx, P.d i t * routeMatrix i m) * P.vMin m ≤ P.mCap t) :
    IsLSMSFeasible P (jitSolution P) :=
  (isLSMSFeasiblePerPeriod_jitSolution P hsInit huInit hsMax huMax hmCap hVMinMax hd
    hCapMin).to_isLSMSFeasible

/-- Global $\text{SP}_1$-optimality of the Just-In-Time (JIT) production schedule: when initial
inventories are zero and VAO and inventory carrying costs are nonnegative, no $\text{SP}_1$-feasible
schedule can achieve a lower $\text{SP}_1$ objective value than `jitSolution P` at any fixed
processing-time schedule `vHat`. -/
theorem sp1Objective_jitSolution_le {n : ℕ} (P : LSMSParams (n + 1))
    (hsInit : ∀ i, P.sInit i = 0)
    (huInit : ∀ i, P.uInit i = 0)
    (hc : ∀ m, 0 ≤ P.c m)
    (hh : ∀ i, 0 ≤ P.h i + P.tBar i)
    (hw : ∀ i, 0 ≤ P.w i + P.tBar i)
    (vHat : MachineIdx → Fin (n + 1) → ℝ)
    {x : SP1Vars (n + 1)} (hx : IsSP1Feasible P vHat x) :
    sp1Objective P vHat ((jitSolution P).y, (jitSolution P).s, (jitSolution P).u) ≤
      sp1Objective P vHat x := by
  rcases x with ⟨y, s, u⟩
  rcases hx with ⟨_hCap, _hDem, hFlow, hEnd, hWip2, hWip4, _hMaxS, _hMaxU, _hZero, hNN⟩
  have hEndLe : ∀ i : ProductIdx, P.totalDemand i ≤ ∑ t : Fin (n + 1), y i (lastMachine i) t := by
    intro i
    have hEq := sum_lastMachine_production_eq_totalDemand_add_terminal_endInv P hEnd i
    have hsTerm : 0 ≤ s i (Fin.last n) := hNN.2.1 i (Fin.last n)
    linarith [hsInit i]
  have hWip2Eq := sum_nonChemPlaque_wip_conservation P hWip2
  have hWip4Eq := sum_chemPlaque_wip_conservation P hWip4
  have hu2Term : 0 ≤ u nonChemPlaque (Fin.last n) := hNN.2.2 nonChemPlaque (Fin.last n)
  have hu4Term : 0 ≤ u chemPlaque (Fin.last n) := hNN.2.2 chemPlaque (Fin.last n)
  have hSumLe : ∀ i : ProductIdx, ∀ m : MachineIdx,
      ∑ t : Fin (n + 1), (jitSolution P).y i m t ≤ ∑ t : Fin (n + 1), y i m t := by
    intro i m
    have hJitSum : ∑ t : Fin (n + 1), (jitSolution P).y i m t =
        P.totalDemand i * routeMatrix i m := by
      simp only [jitSolution_y]
      rw [← Finset.sum_mul, ← LSMSParams.totalDemand_def]
    rw [hJitSum]
    have hNNsum : 0 ≤ ∑ t : Fin (n + 1), y i m t :=
      Finset.sum_nonneg fun t _ ↦ hNN.1 i m t
    fin_cases i <;> fin_cases m
    · simpa [nonChemCylinder_def, pl1_def] using hEndLe nonChemCylinder
    · simpa [nonChemCylinder_def, pl2_def] using hNNsum
    · simpa [nonChemCylinder_def, cm_def] using hNNsum
    · have hcm : P.totalDemand nonChemPlaque ≤ ∑ t : Fin (n + 1), y nonChemPlaque cm t := by
        simpa using hEndLe nonChemPlaque
      have h1 : P.totalDemand nonChemPlaque ≤ ∑ t : Fin (n + 1), y nonChemPlaque pl1 t := by
        linarith [huInit nonChemPlaque]
      simpa [nonChemPlaque_def, pl1_def] using h1
    · simpa [nonChemPlaque_def, pl2_def] using hNNsum
    · simpa [nonChemPlaque_def, cm_def] using hEndLe nonChemPlaque
    · have h2 : P.totalDemand chemCylinder ≤ ∑ t : Fin (n + 1), y chemCylinder pl2 t := by
        simpa using hEndLe chemCylinder
      have h1 : P.totalDemand chemCylinder ≤ ∑ t : Fin (n + 1), y chemCylinder pl1 t := by
        linarith [hFlow.1]
      simpa [chemCylinder_def, pl1_def] using h1
    · simpa [chemCylinder_def, pl2_def] using hEndLe chemCylinder
    · simpa [chemCylinder_def, cm_def] using hNNsum
    · have hcm : P.totalDemand chemPlaque ≤ ∑ t : Fin (n + 1), y chemPlaque cm t := by
        simpa using hEndLe chemPlaque
      have h2 : P.totalDemand chemPlaque ≤ ∑ t : Fin (n + 1), y chemPlaque pl2 t := by
        linarith [huInit chemPlaque]
      have h1 : P.totalDemand chemPlaque ≤ ∑ t : Fin (n + 1), y chemPlaque pl1 t := by
        linarith [hFlow.2]
      simpa [chemPlaque_def, pl1_def] using h1
    · have hcm : P.totalDemand chemPlaque ≤ ∑ t : Fin (n + 1), y chemPlaque cm t := by
        simpa using hEndLe chemPlaque
      have h2 : P.totalDemand chemPlaque ≤ ∑ t : Fin (n + 1), y chemPlaque pl2 t := by
        linarith [huInit chemPlaque]
      simpa [chemPlaque_def, pl2_def] using h2
    · simpa [chemPlaque_def, cm_def] using hEndLe chemPlaque
  have hVao : vaoCost P (jitSolution P).y ≤ vaoCost P y := by
    rw [vaoCost_def, vaoCost_def]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hSumLe i m) (hc m)
  have hHold : holdingAndTransportCost P (jitSolution P).s (jitSolution P).u ≤
      holdingAndTransportCost P s u := by
    rw [holdingAndTransportCost_def, holdingAndTransportCost_def]
    have hZero :
        ∑ t : Fin (n + 1), ∑ i : ProductIdx,
          ((jitSolution P).s i t * (P.h i + P.tBar i) +
            (jitSolution P).u i t * (P.w i + P.tBar i)) = 0 := by
      simp [jitSolution]
    rw [hZero]
    refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    exact add_nonneg (mul_nonneg (hNN.2.1 i t) (hh i)) (mul_nonneg (hNN.2.2 i t) (hw i))
  rw [sp1Objective_def, sp1Objective_def]
  linarith

/-- Global $\text{SP}_2$-optimality of the Just-In-Time (JIT) production schedule: whenever
machine operating cost rates satisfy $r_m \ge 0$ and the JIT schedule is $\text{SP}_2$-feasible,
it minimizes `sp2Objective P (jitSolution P).y` over the entire $\text{SP}_2$ feasible set. -/
theorem sp2Objective_jitSolution_le (P : LSMSParams T)
    (hr : ∀ m, 0 ≤ P.r m)
    (hOpt : IsSP2Feasible P (jitSolution P).y
      ((jitSolution P).v, (jitSolution P).s, (jitSolution P).u))
    {x : SP2Vars T} (hx : IsSP2Feasible P (jitSolution P).y x) :
    sp2Objective P (jitSolution P).y
      ((jitSolution P).v, (jitSolution P).s, (jitSolution P).u) ≤
      sp2Objective P (jitSolution P).y x := by
  have hv : (jitSolution P).v = sp2OptimalSpeed P (jitSolution P).y :=
    congrArg (sp2OptimalSpeed P) (funext fun i ↦ funext fun m ↦ funext fun t ↦ rfl)
  rw [hv]
  have h := sp2Objective_sp2OptimalSpeed_le P (jitSolution P).y hr hOpt hx
  exact h

/-- Under the felt company's product demand ratios $[16\%, 4\%, 64\%, 16\%]$ ($d_{it} = D_t \cdot
\mathrm{feltDemandRatio}(i)$ with $D_t \ge 0$), PL1 ($m = 1$) is the sole capacity bottleneck:
whenever $50 D_t \le m_t$ holds for each period $t$, the Just-In-Time (JIT) schedule
`jitSolution (feltLSMSParams cap inv d)` is per-period chemical-flow feasible across all three
machines. -/
theorem isLSMSFeasiblePerPeriod_jitSolution_of_feltDemandRatio
    (cap : CapacityScenario) (inv : InventoryScenario)
    (D : Fin T → ℝ) (hD : ∀ t, 0 ≤ D t)
    (hCapPL1 : ∀ t : Fin T, D t * 50 ≤ cap.minutes) :
    IsLSMSFeasiblePerPeriod
      (feltLSMSParams cap inv (fun i t ↦ D t * feltDemandRatio i))
      (jitSolution (feltLSMSParams cap inv (fun i t ↦ D t * feltDemandRatio i))) := by
  let d : ProductIdx → Fin T → ℝ := fun i t ↦ D t * feltDemandRatio i
  let P := feltLSMSParams cap inv d
  refine isLSMSFeasiblePerPeriod_jitSolution P
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (le_of_lt (InventoryScenario.capacities_pos inv).1)
    (le_of_lt (InventoryScenario.capacities_pos inv).2)
    (fun _ ↦ le_of_lt (CapacityScenario.minutes_pos cap))
    (fun m ↦ (feltVMin_pos_and_le_feltVMax m).2)
    (fun i t ↦ mul_nonneg (hD t) (le_of_lt (sum_feltDemandRatio.1 i)))
    ?_
  intro m t
  have hDt := hD t
  have hCap := hCapPL1 t
  fin_cases m
  · change (∑ i : ProductIdx, P.d i t * routeMatrix i pl1) * P.vMin pl1 ≤ cap.minutes
    have hsum : (∑ i : ProductIdx, P.d i t * routeMatrix i pl1) * P.vMin pl1 = D t * 50 := by
      rw [Fin.sum_univ_four]
      simp only [routeMatrix_def, routeMatrixNat_def]
      dsimp [P, d, feltLSMSParams, feltDemandRatio, feltVMin]
      norm_num
      ring
    rw [hsum]
    exact hCap
  · change (∑ i : ProductIdx, P.d i t * routeMatrix i pl2) * P.vMin pl2 ≤ cap.minutes
    have hsum :
        (∑ i : ProductIdx, P.d i t * routeMatrix i pl2) * P.vMin pl2 = D t * 17.76 := by
      rw [Fin.sum_univ_four]
      simp only [routeMatrix_def, routeMatrixNat_def]
      dsimp [P, d, feltLSMSParams, feltDemandRatio, feltVMin]
      norm_num
      ring
    rw [hsum]
    linarith
  · change (∑ i : ProductIdx, P.d i t * routeMatrix i cm) * P.vMin cm ≤ cap.minutes
    have hsum :
        (∑ i : ProductIdx, P.d i t * routeMatrix i cm) * P.vMin cm = D t * 16 := by
      rw [Fin.sum_univ_four]
      simp only [routeMatrix_def, routeMatrixNat_def]
      dsimp [P, d, feltLSMSParams, feltDemandRatio, feltVMin]
      norm_num
      ring
    rw [hsum]
    linarith

/-- Corollary of `isLSMSFeasiblePerPeriod_jitSolution_of_feltDemandRatio` for the literal LSMS
feasible set. -/
theorem isLSMSFeasible_jitSolution_of_feltDemandRatio
    (cap : CapacityScenario) (inv : InventoryScenario)
    (D : Fin T → ℝ) (hD : ∀ t, 0 ≤ D t)
    (hCapPL1 : ∀ t : Fin T, D t * 50 ≤ cap.minutes) :
    IsLSMSFeasible
      (feltLSMSParams cap inv (fun i t ↦ D t * feltDemandRatio i))
      (jitSolution (feltLSMSParams cap inv (fun i t ↦ D t * feltDemandRatio i))) :=
  (isLSMSFeasiblePerPeriod_jitSolution_of_feltDemandRatio cap inv D hD
    hCapPL1).to_isLSMSFeasible

/-- Concrete $T = 10$ period benchmark demand profile for the Turkish felt factory from Table 3:
each period $t \in \mathrm{Fin}\ 10$ has total demand $10$ units (total horizon demand
$D_{10} = 100 \in [80, 120]$) distributed across the four products according to the factory
demand ratios $[16\%, 4\%, 64\%, 16\%]$. -/
def feltBenchmarkDemand (i : ProductIdx) (_t : Fin 10) : ℝ :=
  10 * feltDemandRatio i

/-- Concrete $T = 10$ felt factory parameter instance (`cap = .low` with $m_t = 630$ min,
`inv = .low` with $(s^{\max}, u^{\max}) = (6, 3)$, and `feltBenchmarkDemand`). -/
def feltBenchmarkParams : LSMSParams 10 :=
  feltLSMSParams .low .low feltBenchmarkDemand

/-- In every period $t \in \mathrm{Fin}\ 10$, the total period demand of `feltBenchmarkParams` is
$10$ units. -/
@[simp]
theorem feltBenchmarkParams_periodDemand (t : Fin 10) :
    feltBenchmarkParams.periodDemand t = 10 := by
  rw [LSMSParams.periodDemand_def, Fin.sum_univ_four]
  dsimp [feltBenchmarkParams, feltLSMSParams, feltBenchmarkDemand, feltDemandRatio]
  norm_num

/-- For each product $i \in \mathbf{I}$, the horizon total demand of `feltBenchmarkParams` is
$100 \cdot \mathrm{feltDemandRatio}(i)$. -/
@[simp]
theorem feltBenchmarkParams_totalDemand (i : ProductIdx) :
    feltBenchmarkParams.totalDemand i = 100 * feltDemandRatio i := by
  rw [LSMSParams.totalDemand_def]
  dsimp [feltBenchmarkParams, feltLSMSParams, feltBenchmarkDemand]
  simp [Finset.sum_const]
  ring

/-- The concrete $T = 10$ felt factory benchmark instance has grand total demand $D_{10} = 100$
units, lying inside the Table 3 interval $[80, 120]$. -/
theorem feltBenchmarkParams_horizonDemand :
    feltBenchmarkParams.horizonDemand = 100 ∧
      (80 : ℝ) ≤ feltBenchmarkParams.horizonDemand ∧
      feltBenchmarkParams.horizonDemand ≤ 120 := by
  have hEq : feltBenchmarkParams.horizonDemand = 100 := by
    rw [LSMSParams.horizonDemand_eq_sum_periodDemand]
    simp [feltBenchmarkParams_periodDemand]
    norm_num
  refine ⟨hEq, by linarith, by linarith⟩

/-- The Just-In-Time (JIT) zero-inventory schedule is per-period chemical-flow feasible on the
concrete $T = 10$ felt factory benchmark instance `feltBenchmarkParams`, operating PL1 at
$v_{1t} = 63$ min/unit, PL2 at $v_{2t} = 26.6$ min/unit, and CM at $v_{3t} = 80$ min/unit. -/
theorem isLSMSFeasiblePerPeriod_jit_feltBenchmarkParams :
    IsLSMSFeasiblePerPeriod feltBenchmarkParams (jitSolution feltBenchmarkParams) := by
  exact isLSMSFeasiblePerPeriod_jitSolution_of_feltDemandRatio .low .low
    (fun _ : Fin 10 ↦ (10 : ℝ)) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

/-- The Just-In-Time (JIT) zero-inventory schedule is feasible on `feltBenchmarkParams`. -/
theorem isLSMSFeasible_jit_feltBenchmarkParams :
    IsLSMSFeasible feltBenchmarkParams (jitSolution feltBenchmarkParams) :=
  isLSMSFeasiblePerPeriod_jit_feltBenchmarkParams.to_isLSMSFeasible

/-- Non-vacuity and optimal fixed-point theorem for the Two-Phase heuristic on the concrete
$T = 10$ felt factory benchmark `feltBenchmarkParams`: the JIT schedule
`jit := jitSolution feltBenchmarkParams` is simultaneously a global minimizer of $\text{SP}_1$
at both `initialSpeed feltBenchmarkParams` and `jit.v` and a global minimizer of $\text{SP}_2$
at `jit.y`; consequently, any optimal LP solver pair selecting `jit` converges to `jit` on
`twoPhaseRun` in a single refinement cycle (`twoPhaseCycles = 1`). -/
theorem feltBenchmark_twoPhase_jit_fixedPoint :
    let jit := jitSolution feltBenchmarkParams
    (IsSP1Feasible feltBenchmarkParams (initialSpeed feltBenchmarkParams) (jit.y, jit.s, jit.u) ∧
      ∀ x, IsSP1Feasible feltBenchmarkParams (initialSpeed feltBenchmarkParams) x →
        sp1Objective feltBenchmarkParams (initialSpeed feltBenchmarkParams) (jit.y, jit.s, jit.u) ≤
          sp1Objective feltBenchmarkParams (initialSpeed feltBenchmarkParams) x) ∧
    (IsSP1Feasible feltBenchmarkParams jit.v (jit.y, jit.s, jit.u) ∧
      ∀ x, IsSP1Feasible feltBenchmarkParams jit.v x →
        sp1Objective feltBenchmarkParams jit.v (jit.y, jit.s, jit.u) ≤
          sp1Objective feltBenchmarkParams jit.v x) ∧
    (IsSP2Feasible feltBenchmarkParams jit.y (jit.v, jit.s, jit.u) ∧
      ∀ x, IsSP2Feasible feltBenchmarkParams jit.y x →
        sp2Objective feltBenchmarkParams jit.y (jit.v, jit.s, jit.u) ≤
          sp2Objective feltBenchmarkParams jit.y x) ∧
    (∀ sp1Solve sp2Solve,
      sp1Solve (initialSpeed feltBenchmarkParams) = (jit.y, jit.s, jit.u) →
      sp1Solve jit.v = (jit.y, jit.s, jit.u) →
      sp2Solve jit.y = (jit.v, jit.s, jit.u) →
      ∀ Tmax : ℕ,
        twoPhaseRun feltBenchmarkParams sp1Solve sp2Solve Tmax = jit ∧
          twoPhaseCycles sp1Solve sp2Solve (Tmax + 1) jit = 1) := by
  dsimp only
  set jit := jitSolution feltBenchmarkParams
  have hFeas := isLSMSFeasible_jit_feltBenchmarkParams
  have hSP1Jit : IsSP1Feasible feltBenchmarkParams jit.v (jit.y, jit.s, jit.u) :=
    (isLSMSFeasible_iff_sp1_and_speedBounds feltBenchmarkParams jit).mp hFeas |>.1
  have hSP2Jit : IsSP2Feasible feltBenchmarkParams jit.y (jit.v, jit.s, jit.u) :=
    (isLSMSFeasible_iff_sp1_and_sp2 feltBenchmarkParams jit).mp hFeas |>.2
  have hSP1Init :
      IsSP1Feasible feltBenchmarkParams (initialSpeed feltBenchmarkParams)
        (jit.y, jit.s, jit.u) := by
    refine ⟨?_, hSP1Jit.2⟩
    intro m t
    have hBnd : initialSpeed feltBenchmarkParams m t ≤ jit.v m t :=
      (hFeas.2.2.2.2.2.2.1 m t).1
    have hCap := hFeas.1 m t
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hCap
    exact mul_le_mul_of_nonneg_left hBnd (hFeas.2.2.2.2.2.2.2.2.2.2.1 i m t)
  have hc : ∀ m, 0 ≤ feltBenchmarkParams.c m := by
    intro m; fin_cases m <;> dsimp [feltBenchmarkParams, feltLSMSParams, feltVaoCost] <;> norm_num
  have hh : ∀ i, 0 ≤ feltBenchmarkParams.h i + feltBenchmarkParams.tBar i := by
    intro i
    fin_cases i <;>
      dsimp [feltBenchmarkParams, feltLSMSParams, feltEndHoldingCost, feltTransportCost] <;>
      norm_num
  have hw : ∀ i, 0 ≤ feltBenchmarkParams.w i + feltBenchmarkParams.tBar i := by
    intro i
    fin_cases i <;>
      dsimp [feltBenchmarkParams, feltLSMSParams, feltWipHoldingCost, feltTransportCost] <;>
      norm_num
  have hSP1Opt : ∀ vHat x, IsSP1Feasible feltBenchmarkParams vHat x →
      sp1Objective feltBenchmarkParams vHat (jit.y, jit.s, jit.u) ≤
        sp1Objective feltBenchmarkParams vHat x :=
    fun vHat _ hx ↦ sp1Objective_jitSolution_le feltBenchmarkParams
      (fun _ ↦ rfl) (fun _ ↦ rfl) hc hh hw vHat hx
  have hSP2Opt : ∀ x, IsSP2Feasible feltBenchmarkParams jit.y x →
      sp2Objective feltBenchmarkParams jit.y (jit.v, jit.s, jit.u) ≤
        sp2Objective feltBenchmarkParams jit.y x :=
    fun _ hx ↦ sp2Objective_jitSolution_le feltBenchmarkParams
      feltOperatingCost_nonneg hSP2Jit hx
  refine ⟨⟨hSP1Init, hSP1Opt _⟩, ⟨hSP1Jit, hSP1Opt _⟩, ⟨hSP2Jit, hSP2Opt⟩, ?_⟩
  intro sp1Solve sp2Solve h1Init h1Jit h2Jit Tmax
  have hStepInit : twoPhaseStep sp1Solve sp2Solve (initialSpeed feltBenchmarkParams) = jit := by
    rw [twoPhaseStep_def, h1Init, h2Jit]
  have hStepJit : twoPhaseStep sp1Solve sp2Solve jit.v = jit := by
    rw [twoPhaseStep_def, h1Jit, h2Jit]
  refine ⟨?_, twoPhaseCycles_eq_one_of_fixedPoint sp1Solve sp2Solve Tmax jit hStepJit⟩
  rw [twoPhaseRun_def, hStepInit]
  cases Tmax with
  | zero => rfl
  | succ k => exact twoPhaseIter_eq_of_fixedPoint sp1Solve sp2Solve k jit hStepJit

/-- Alternative feasible schedule on `feltBenchmarkParams` that produces $+0.4$ extra units of
Non-Chemical Plaque ($i = 2$) on PL1 ($m = 1$) in period $0$ at unit processing time
$v_{1,0} = 630 / 10.4$ min/unit, holds $u_{2,0} = 0.4$ units in WIP inventory at the end of
period $0$, and consumes that WIP inventory in period $1$ ($y_{2, 1, 1} = 0$). -/
noncomputable def feltBenchmarkWipShiftedSolution : LSMSSolution 10 where
  y := fun i m t ↦
    if i = nonChemPlaque ∧ m = pl1 then
      if t.val = 0 then 0.8
      else if t.val = 1 then 0
      else 0.4
    else feltBenchmarkDemand i t * routeMatrix i m
  s := fun _ _ ↦ 0
  u := fun i t ↦
    if i = nonChemPlaque ∧ t.val = 0 then 0.4 else 0
  v := fun m t ↦
    match m.val with
    | 0 =>
      if t.val = 0 then 630 / 10.4
      else if t.val = 1 then 630 / 9.6
      else 63
    | 1 => 26.6
    | _ => 80

/-- The WIP-shifted lot-sizing schedule `feltBenchmarkWipShiftedSolution` is per-period
chemical-flow feasible on the concrete $T = 10$ felt factory benchmark instance
`feltBenchmarkParams`. -/
theorem isLSMSFeasiblePerPeriod_feltBenchmarkWipShiftedSolution :
    IsLSMSFeasiblePerPeriod feltBenchmarkParams feltBenchmarkWipShiftedSolution := by
  have hJit := isLSMSFeasible_jit_feltBenchmarkParams
  have hPer : SatisfiesPerPeriodChemicalFlow feltBenchmarkWipShiftedSolution.y := by
    intro t
    constructor
    · simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkDemand, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, chemCylinder_def, nonChemPlaque_def,
        pl1_def, pl2_def]
      norm_num
    · simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkDemand, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, chemPlaque_def, nonChemPlaque_def,
        pl1_def, pl2_def]
      norm_num
  refine ⟨⟨?_, ?_, hPer.to_chemicalFlow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hPer⟩
  · intro m t
    rw [Fin.sum_univ_four]
    fin_cases m
    · change (feltBenchmarkWipShiftedSolution.y 0 pl1 t *
            feltBenchmarkWipShiftedSolution.v pl1 t +
          feltBenchmarkWipShiftedSolution.y 1 pl1 t *
            feltBenchmarkWipShiftedSolution.v pl1 t +
          feltBenchmarkWipShiftedSolution.y 2 pl1 t *
            feltBenchmarkWipShiftedSolution.v pl1 t +
          feltBenchmarkWipShiftedSolution.y 3 pl1 t *
            feltBenchmarkWipShiftedSolution.v pl1 t) ≤ 630
      simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkDemand, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, nonChemPlaque_def, pl1_def]
      by_cases h0 : t.val = 0
      · simp [h0]; norm_num
      · by_cases h1 : t.val = 1
        · simp [h1]; norm_num
        · simp [h0, h1]; norm_num
    · change (feltBenchmarkWipShiftedSolution.y 0 pl2 t *
            feltBenchmarkWipShiftedSolution.v pl2 t +
          feltBenchmarkWipShiftedSolution.y 1 pl2 t *
            feltBenchmarkWipShiftedSolution.v pl2 t +
          feltBenchmarkWipShiftedSolution.y 2 pl2 t *
            feltBenchmarkWipShiftedSolution.v pl2 t +
          feltBenchmarkWipShiftedSolution.y 3 pl2 t *
            feltBenchmarkWipShiftedSolution.v pl2 t) ≤ 630
      simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkDemand, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, nonChemPlaque_def, pl1_def, pl2_def]
      norm_num
    · change (feltBenchmarkWipShiftedSolution.y 0 cm t *
            feltBenchmarkWipShiftedSolution.v cm t +
          feltBenchmarkWipShiftedSolution.y 1 cm t *
            feltBenchmarkWipShiftedSolution.v cm t +
          feltBenchmarkWipShiftedSolution.y 2 cm t *
            feltBenchmarkWipShiftedSolution.v cm t +
          feltBenchmarkWipShiftedSolution.y 3 cm t *
            feltBenchmarkWipShiftedSolution.v cm t) ≤ 630
      simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkDemand, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, nonChemPlaque_def, pl1_def, cm_def]
      norm_num
  · intro i m t
    rw [feltBenchmarkParams_totalDemand]
    by_cases him : i = nonChemPlaque ∧ m = pl1
    · rcases him with ⟨rfl, rfl⟩
      simp only [feltBenchmarkWipShiftedSolution, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, nonChemPlaque_def, pl1_def, and_self, ↓reduceIte]
      split_ifs <;> norm_num
    · have hy : feltBenchmarkWipShiftedSolution.y i m t =
          (jitSolution feltBenchmarkParams).y i m t := by
        dsimp [feltBenchmarkWipShiftedSolution, jitSolution, feltBenchmarkParams, feltLSMSParams]
        simp [him]
      rw [hy, ← feltBenchmarkParams_totalDemand]
      exact hJit.2.1 i m t
  · intro i t
    have him : ¬ (i = nonChemPlaque ∧ lastMachine i = pl1) := by
      rintro ⟨rfl, hlast⟩
      cases hlast
    have hy : feltBenchmarkWipShiftedSolution.y i (lastMachine i) t =
        (jitSolution feltBenchmarkParams).y i (lastMachine i) t := by
      dsimp [feltBenchmarkWipShiftedSolution, jitSolution, feltBenchmarkParams, feltLSMSParams]
      simp [him]
    have hs : feltBenchmarkWipShiftedSolution.s = (jitSolution feltBenchmarkParams).s := rfl
    rw [hs, hy]
    exact hJit.2.2.2.1 i t
  · intro t
    fin_cases t <;>
      simp only [prevWipInv_def, prevPeriodVal_def, feltBenchmarkParams, feltLSMSParams,
        feltBenchmarkWipShiftedSolution, feltBenchmarkDemand, feltDemandRatio,
        routeMatrix_def, routeMatrixNat_def, nonChemPlaque_def, pl1_def, cm_def] <;>
      norm_num
  · intro t
    have hu : feltBenchmarkWipShiftedSolution.u chemPlaque =
        (jitSolution feltBenchmarkParams).u chemPlaque := by
      funext s
      simp [feltBenchmarkWipShiftedSolution, jitSolution, chemPlaque_def, nonChemPlaque_def]
    have hy2 : feltBenchmarkWipShiftedSolution.y chemPlaque pl2 t =
        (jitSolution feltBenchmarkParams).y chemPlaque pl2 t := by
      simp [feltBenchmarkWipShiftedSolution, jitSolution, feltBenchmarkParams, feltLSMSParams,
        chemPlaque_def, nonChemPlaque_def]
    have hy3 : feltBenchmarkWipShiftedSolution.y chemPlaque cm t =
        (jitSolution feltBenchmarkParams).y chemPlaque cm t := by
      simp [feltBenchmarkWipShiftedSolution, jitSolution, feltBenchmarkParams, feltLSMSParams,
        chemPlaque_def, nonChemPlaque_def]
    have h4 := hJit.2.2.2.2.2.1 t
    simpa only [prevWipInv_def, hu, hy2, hy3] using h4
  · intro m t
    fin_cases m <;>
      dsimp [feltBenchmarkParams, feltLSMSParams, feltBenchmarkWipShiftedSolution,
        feltVMin, feltVMax] <;>
      split_ifs <;> norm_num
  · exact hJit.2.2.2.2.2.2.2.1
  · intro t
    rw [Fin.sum_univ_four]
    simp only [feltBenchmarkParams, feltLSMSParams, feltBenchmarkWipShiftedSolution,
      InventoryScenario.uMax, nonChemPlaque_def]
    by_cases h0 : t.val = 0
    · simp [h0]; norm_num
    · simp [h0]
  · intro t
    exact ⟨rfl, rfl⟩
  · refine ⟨fun i m t ↦ ?_, fun _ _ ↦ le_rfl, fun i t ↦ ?_⟩
    · by_cases him : i = nonChemPlaque ∧ m = pl1
      · rcases him with ⟨rfl, rfl⟩
        simp only [feltBenchmarkWipShiftedSolution, nonChemPlaque_def, pl1_def,
          and_self, ↓reduceIte]
        split_ifs <;> norm_num
      · have hy : feltBenchmarkWipShiftedSolution.y i m t =
            (jitSolution feltBenchmarkParams).y i m t := by
          dsimp [feltBenchmarkWipShiftedSolution, jitSolution, feltBenchmarkParams,
            feltLSMSParams]
          simp [him]
        rw [hy]
        exact hJit.2.2.2.2.2.2.2.2.2.2.1 i m t
    · dsimp [feltBenchmarkWipShiftedSolution]
      split_ifs <;> norm_num

/-- The WIP-shifted lot-sizing schedule `feltBenchmarkWipShiftedSolution` is feasible for the
full nonlinear LSMS model on `feltBenchmarkParams`. -/
theorem isLSMSFeasible_feltBenchmarkWipShiftedSolution :
    IsLSMSFeasible feltBenchmarkParams feltBenchmarkWipShiftedSolution :=
  isLSMSFeasiblePerPeriod_feltBenchmarkWipShiftedSolution.to_isLSMSFeasible

/-- Intended-domain non-convexity theorem for the Turkish felt factory LSMS model: on the
concrete $T = 10$ benchmark instance `feltBenchmarkParams` with all Table 3 and Table 4 factory
parameters active, the full LSMS feasible region `lsmsFeasibleSet feltBenchmarkParams` is not a
convex set. -/
theorem not_convex_lsmsFeasibleSet_feltBenchmark :
    ¬ Convex ℝ (lsmsFeasibleSet feltBenchmarkParams) := by
  have hFeas₁ := isLSMSFeasible_jit_feltBenchmarkParams
  have hFeas₂ := isLSMSFeasible_feltBenchmarkWipShiftedSolution
  have hSum₁ : ∑ i : ProductIdx, (jitSolution feltBenchmarkParams).y i pl1 0 = 10 := by
    rw [jitSolution_pl1_load_eq_periodDemand, feltBenchmarkParams_periodDemand]
  have hv₁ : (jitSolution feltBenchmarkParams).v pl1 0 = 63 := by
    change sp2OptimalSpeed feltBenchmarkParams (jitSolution feltBenchmarkParams).y pl1 0 = 63
    rw [sp2OptimalSpeed_def, hSum₁]
    change (if (10 : ℝ) ≤ 0 then (80 : ℝ) else min 80 (630 / 10)) = 63
    norm_num
  have hv₂ : feltBenchmarkWipShiftedSolution.v pl1 0 = 630 / 10.4 := rfl
  refine not_convex_lsmsFeasibleSet_of_tight_pair feltBenchmarkParams hFeas₁ hFeas₂
    pl1 0 (by norm_num [feltBenchmarkParams, feltLSMSParams, CapacityScenario.minutes])
    (by rw [hv₁]; norm_num) (by rw [hv₂]; norm_num) (by rw [hv₁, hv₂]; norm_num) ?_ ?_
  · rw [← Finset.sum_mul, hSum₁, hv₁]
    dsimp [feltBenchmarkParams, feltLSMSParams, CapacityScenario.minutes]
    norm_num
  · rw [← Finset.sum_mul, hv₂, Fin.sum_univ_four]
    simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkParams, feltLSMSParams,
      feltBenchmarkDemand, feltDemandRatio, routeMatrix_def, routeMatrixNat_def,
      CapacityScenario.minutes, nonChemPlaque_def, pl1_def]
    norm_num

/-- Intended-domain non-convexity theorem for the per-period chemical-flow LSMS model on
`feltBenchmarkParams`. -/
theorem not_convex_lsmsPerPeriodFeasibleSet_feltBenchmark :
    ¬ Convex ℝ (lsmsPerPeriodFeasibleSet feltBenchmarkParams) := by
  have hFeas₁ := isLSMSFeasiblePerPeriod_jit_feltBenchmarkParams
  have hFeas₂ := isLSMSFeasiblePerPeriod_feltBenchmarkWipShiftedSolution
  have hSum₁ : ∑ i : ProductIdx, (jitSolution feltBenchmarkParams).y i pl1 0 = 10 := by
    rw [jitSolution_pl1_load_eq_periodDemand, feltBenchmarkParams_periodDemand]
  have hv₁ : (jitSolution feltBenchmarkParams).v pl1 0 = 63 := by
    change sp2OptimalSpeed feltBenchmarkParams (jitSolution feltBenchmarkParams).y pl1 0 = 63
    rw [sp2OptimalSpeed_def, hSum₁]
    change (if (10 : ℝ) ≤ 0 then (80 : ℝ) else min 80 (630 / 10)) = 63
    norm_num
  have hv₂ : feltBenchmarkWipShiftedSolution.v pl1 0 = 630 / 10.4 := rfl
  refine not_convex_lsmsPerPeriodFeasibleSet_of_tight_pair feltBenchmarkParams hFeas₁ hFeas₂
    pl1 0 (by norm_num [feltBenchmarkParams, feltLSMSParams, CapacityScenario.minutes])
    (by rw [hv₁]; norm_num) (by rw [hv₂]; norm_num) (by rw [hv₁, hv₂]; norm_num) ?_ ?_
  · rw [← Finset.sum_mul, hSum₁, hv₁]
    dsimp [feltBenchmarkParams, feltLSMSParams, CapacityScenario.minutes]
    norm_num
  · rw [← Finset.sum_mul, hv₂, Fin.sum_univ_four]
    simp only [feltBenchmarkWipShiftedSolution, feltBenchmarkParams, feltLSMSParams,
      feltBenchmarkDemand, feltDemandRatio, routeMatrix_def, routeMatrixNat_def,
      CapacityScenario.minutes, nonChemPlaque_def, pl1_def]
    norm_num

end Papers.arxiv_2205_07524

end
