module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junesoo Shin, Yannick Werner, Jalal
   Kazempour, "Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility
   to Power Systems?", arXiv:2204.11246 (v1), https://arxiv.org/abs/2204.11246v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11246.ApproximationAnalysis
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stylized Radial and Meshed Flexibility Case Studies and Linepack Utilization Analysis

Formalization under standard Lean axioms of the stylized radial (`SimpleGraph.IsTree`) and meshed
(`SimpleGraph.Connected ∧ ¬SimpleGraph.IsAcyclic`) natural gas pipeline topologies, gas-fired power
plant (GFPP) share of total electricity demand, orientation-universal strict operational cost and
GFPP-share separation on a coupled radial power-gas network with topologically separated gas
suppliers, and strict operational cost, GFPP-share, and cumulative linepack charge/discharge
utilization separation on a cyclic meshed power-gas network.

## Main declarations

- **Radial tree vs. cyclic meshed pipeline topologies**:
  `radialPipelines`, `meshedPipelines`, `isOneWayOrientation_radialPipelines`,
  `isOneWayOrientation_meshedPipelines`, `meshedPipelines_erase_chord`,
  `underlyingGraph_radialPipelines_eq_pathGraph`, `isTree_underlyingGraph_radialPipelines`,
  `not_adj_radial_endpoints`, `meshedCycleWalk`, `isCycle_meshedCycleWalk`,
  `connected_underlyingGraph_meshedPipelines`, `not_isAcyclic_underlyingGraph_meshedPipelines`.
- **GFPP share of total electricity demand**:
  `totalGFPPGeneration`, `totalElecDemand`, `gfppDemandShare`, `totalGFPPGeneration_nonneg`,
  `gfppDemandShare_nonneg`, `gfppDemandShare_lt_iff`.
- **Orientation-universal radial flexibility separation**:
  `caseTaylorPoint`, `caseTaylorPoints`, `radialFlexPowerNetwork`, `radialFlexGasNetwork`,
  `radialFlexNetwork`, `radialFlexPowerBi`, `radialFlexGasBi`, `radialFlexScheduleBi`,
  `radialFlex_bi_feasible`, `radialFlex_uni_nonempty_all_orientations`,
  `radialFlex_uni_strictly_costlier_all_orientations`, `sInf_approxBi_lt_sInf_approxUni_radial`.
- **Cyclic meshed flexibility and linepack charge/discharge separation**:
  `meshedFlexPowerNetwork`, `meshedFlexGasNetwork`, `meshedFlexNetwork`, `meshedFlexPowerBi`,
  `meshedFlexGasBi`, `meshedFlexScheduleBi`, `meshedFlex_bi_feasible`, `meshedFlex_sInf_bi_lt_uni`,
  `meshedFlex_gfppShare_gt`, `meshedFlex_linepack_utilization_gt`.

## Source correspondence

Corresponds to `1-Intro.tex` (lines 11--14, 65--68),
`4-Analysis.tex` (lines 1--98), and
`5-Conclusion.tex` (lines 1--8):
- Radial versus meshed gas network topologies obtained by removing or retaining a loop-closing
  pipeline, with distant gas suppliers at opposite ends: `4-Analysis.tex` (`\label{fig:LPvsMILP}`,
  lines 6--15) and `1-Intro.tex` (lines 11--13).
- Operational cost savings and increased GFPP share of total electricity demand under bidirectional
  flow optimization in both radial and meshed networks: `4-Analysis.tex` (Subsections 4.1--4.2,
  lines 26--55) and `5-Conclusion.tex` (line 4).
- Increased network-wide linepack charging and discharging utilization under bidirectional gas flow
  optimization: `4-Analysis.tex` (Subsection 4.3, lines 58--65).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11246

/-! ### 1. Radial (`SimpleGraph.IsTree`) vs. Meshed (`Connected ∧ ¬IsAcyclic`) Topologies -/

section NetworkTopologies

/-- Three-node radial path pipeline set `{(0, 1), (1, 2)}` forming the tree `0 — 1 — 2` with
non-adjacent leaf endpoints `0` and `2`. -/
def radialPipelines : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

lemma radialPipelines_def : radialPipelines = ({(0, 1), (1, 2)} : Finset (Fin 3 × Fin 3)) := rfl

/-- Membership characterization for `radialPipelines`. -/
@[simp, grind =]
lemma mem_radialPipelines_iff (e : Fin 3 × Fin 3) :
    e ∈ radialPipelines ↔ e = (0, 1) ∨ e = (1, 2) := by
  simp [radialPipelines_def]

/-- Three-node cyclic meshed pipeline set `{(0, 1), (1, 2), (0, 2)}` obtained from `radialPipelines`
by adjoining the loop-closing chord `(0, 2)`. -/
def meshedPipelines : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (0, 2)}

lemma meshedPipelines_def :
    meshedPipelines = ({(0, 1), (1, 2), (0, 2)} : Finset (Fin 3 × Fin 3)) := rfl

/-- Membership characterization for `meshedPipelines`. -/
@[simp, grind =]
lemma mem_meshedPipelines_iff (e : Fin 3 × Fin 3) :
    e ∈ meshedPipelines ↔ e = (0, 1) ∨ e = (1, 2) ∨ e = (0, 2) := by
  simp [meshedPipelines_def]

/-- `radialPipelines` is a valid one-way pipeline orientation with no self-loops or anti-parallel
pipeline pairs. -/
theorem isOneWayOrientation_radialPipelines : IsOneWayOrientation radialPipelines := by
  rw [isOneWayOrientation_iff]
  refine ⟨fun e he ↦ ?_, fun m u hmu hum ↦ ?_⟩
  · rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> decide
  · fin_cases m <;> fin_cases u <;> simp at hmu hum

/-- `meshedPipelines` is a valid one-way pipeline orientation with no self-loops or anti-parallel
pipeline pairs. -/
theorem isOneWayOrientation_meshedPipelines : IsOneWayOrientation meshedPipelines := by
  rw [isOneWayOrientation_iff]
  refine ⟨fun e he ↦ ?_, fun m u hmu hum ↦ ?_⟩
  · rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;> decide
  · fin_cases m <;> fin_cases u <;> simp at hmu hum

/-- Removing the loop-closing chord `(0, 2)` from `meshedPipelines` recovers `radialPipelines`. -/
theorem meshedPipelines_erase_chord : meshedPipelines.erase (0, 2) = radialPipelines := by
  decide

/-- The undirected graph underlying `radialPipelines` coincides with `SimpleGraph.pathGraph 3`. -/
theorem underlyingGraph_radialPipelines_eq_pathGraph :
    underlyingGraph radialPipelines = SimpleGraph.pathGraph 3 := by
  ext m u
  rw [underlyingGraph_adj, SimpleGraph.pathGraph_adj]
  fin_cases m <;> fin_cases u <;> simp

/-- The undirected graph underlying `radialPipelines` is a genuine tree (`SimpleGraph.IsTree`:
connected and acyclic). -/
theorem isTree_underlyingGraph_radialPipelines : (underlyingGraph radialPipelines).IsTree := by
  rw [underlyingGraph_radialPipelines_eq_pathGraph]
  exact SimpleGraph.isTree_pathGraph_add_one 2

/-- Leaf endpoints `0` and `2` of `radialPipelines` are not directly adjacent in the underlying
radial graph. -/
theorem not_adj_radial_endpoints : ¬(underlyingGraph radialPipelines).Adj 0 2 := by
  rw [underlyingGraph_adj]
  simp

/-- Explicit closed three-edge walk `0 — 1 — 2 — 0` in `underlyingGraph meshedPipelines`. -/
def meshedCycleWalk : (underlyingGraph meshedPipelines).Walk 0 0 :=
  SimpleGraph.Walk.cons (v := 1) (by rw [underlyingGraph_adj]; simp)
    (SimpleGraph.Walk.cons (v := 2) (by rw [underlyingGraph_adj]; simp)
      (SimpleGraph.Walk.cons (v := 0) (by rw [underlyingGraph_adj]; simp)
        SimpleGraph.Walk.nil))

/-- The closed walk `meshedCycleWalk` (`0 — 1 — 2 — 0`) is a simple graph cycle. -/
theorem isCycle_meshedCycleWalk : meshedCycleWalk.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · simp [meshedCycleWalk]
  · intro hNil
    have hLen := congrArg SimpleGraph.Walk.length hNil
    simp [meshedCycleWalk] at hLen
  · simp [meshedCycleWalk]

/-- The undirected graph underlying `meshedPipelines` is connected. -/
theorem connected_underlyingGraph_meshedPipelines :
    (underlyingGraph meshedPipelines).Connected := by
  have h01 : (underlyingGraph meshedPipelines).Adj 0 1 := by rw [underlyingGraph_adj]; simp
  have h12 : (underlyingGraph meshedPipelines).Adj 1 2 := by rw [underlyingGraph_adj]; simp
  have h20 : (underlyingGraph meshedPipelines).Adj 2 0 := by rw [underlyingGraph_adj]; simp
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  all_goals first
    | exact SimpleGraph.Reachable.refl _
    | exact h01.reachable
    | exact h01.symm.reachable
    | exact h12.reachable
    | exact h12.symm.reachable
    | exact h20.reachable
    | exact h20.symm.reachable

/-- The undirected graph underlying `meshedPipelines` is not acyclic, witnessed by the triangle
cycle `meshedCycleWalk`. -/
theorem not_isAcyclic_underlyingGraph_meshedPipelines :
    ¬(underlyingGraph meshedPipelines).IsAcyclic :=
  fun hAcyc ↦ hAcyc meshedCycleWalk isCycle_meshedCycleWalk

end NetworkTopologies

/-! ### 2. GFPP Share of Total Electricity Demand -/

section GFPPDemandShare
variable {Bus Gen Wind ELoad GNode GSupp GLoad : Type*} {T : ℕ}

/-- Cumulative electricity generation dispatched from gas-fired power plants (generators outside
`net.power.nonGFPP`) over the planning horizon `Fin T`. -/
def totalGFPPGeneration [DecidableEq Gen] [Fintype Gen]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) : ℝ :=
  ∑ t : Fin T, ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ net.power.nonGFPP), sp.p i t

lemma totalGFPPGeneration_def [DecidableEq Gen] [Fintype Gen]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) :
    totalGFPPGeneration net sp =
      ∑ t : Fin T, ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ net.power.nonGFPP), sp.p i t := rfl

/-- Evaluation formula for `totalGFPPGeneration`. -/
@[simp, grind =]
lemma totalGFPPGeneration_apply [DecidableEq Gen] [Fintype Gen]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) :
    totalGFPPGeneration net sp =
      ∑ t : Fin T, ∑ i ∈ Finset.univ.filter (fun i ↦ i ∉ net.power.nonGFPP), sp.p i t := rfl

/-- Cumulative inelastic electricity demand summed over all electric loads `ELoad` and periods
`Fin T`. -/
def totalElecDemand [Fintype ELoad] (pnet : PowerNetwork Bus Gen Wind ELoad T) : ℝ :=
  ∑ t : Fin T, ∑ l : ELoad, pnet.elecDemand l t

lemma totalElecDemand_def [Fintype ELoad] (pnet : PowerNetwork Bus Gen Wind ELoad T) :
    totalElecDemand pnet = ∑ t : Fin T, ∑ l : ELoad, pnet.elecDemand l t := rfl

/-- Evaluation formula for `totalElecDemand`. -/
@[simp, grind =]
lemma totalElecDemand_apply [Fintype ELoad] (pnet : PowerNetwork Bus Gen Wind ELoad T) :
    totalElecDemand pnet = ∑ t : Fin T, ∑ l : ELoad, pnet.elecDemand l t := rfl

/-- Share of cumulative electricity demand served by gas-fired power plants:
`totalGFPPGeneration net sp / totalElecDemand net.power`. -/
noncomputable def gfppDemandShare [DecidableEq Gen] [Fintype Gen] [Fintype ELoad]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) : ℝ :=
  totalGFPPGeneration net sp / totalElecDemand net.power

lemma gfppDemandShare_def [DecidableEq Gen] [Fintype Gen] [Fintype ELoad]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) :
    gfppDemandShare net sp = totalGFPPGeneration net sp / totalElecDemand net.power := rfl

/-- Evaluation formula for `gfppDemandShare`. -/
@[simp, grind =]
lemma gfppDemandShare_apply [DecidableEq Gen] [Fintype Gen] [Fintype ELoad]
    (net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T)
    (sp : PowerSchedule Bus Gen Wind T) :
    gfppDemandShare net sp = totalGFPPGeneration net sp / totalElecDemand net.power := rfl

/-- Under `IsPowerFeasible`, cumulative GFPP electricity generation is nonnegative. -/
theorem totalGFPPGeneration_nonneg [DecidableEq Bus] [DecidableEq Gen] [Fintype Gen]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {sp : PowerSchedule Bus Gen Wind T} (hPow : IsPowerFeasible net.power sp) :
    0 ≤ totalGFPPGeneration net sp := by
  rw [isPowerFeasible_iff] at hPow
  rw [totalGFPPGeneration_apply]
  exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ (hPow.1 i t).1

/-- Under `IsPowerFeasible` and strictly positive `totalElecDemand`, `gfppDemandShare` is
nonnegative. -/
theorem gfppDemandShare_nonneg [DecidableEq Bus] [DecidableEq Gen] [Fintype Gen] [Fintype ELoad]
    {net : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {sp : PowerSchedule Bus Gen Wind T} (hPow : IsPowerFeasible net.power sp)
    (hDem : 0 < totalElecDemand net.power) :
    0 ≤ gfppDemandShare net sp := by
  rw [gfppDemandShare_apply]
  exact div_nonneg (totalGFPPGeneration_nonneg hPow) hDem.le

/-- For two integrated networks sharing the same power subsystem with strictly positive
`totalElecDemand`, comparing `gfppDemandShare` is equivalent to comparing `totalGFPPGeneration`. -/
theorem gfppDemandShare_lt_iff [DecidableEq Gen] [Fintype Gen] [Fintype ELoad]
    {net₁ net₂ : IntegratedNetwork Bus Gen Wind ELoad GNode GSupp GLoad T}
    {sp₁ sp₂ : PowerSchedule Bus Gen Wind T}
    (hPowEq : net₁.power = net₂.power) (hDem : 0 < totalElecDemand net₂.power) :
    gfppDemandShare net₁ sp₁ < gfppDemandShare net₂ sp₂ ↔
      totalGFPPGeneration net₁ sp₁ < totalGFPPGeneration net₂ sp₂ := by
  rw [gfppDemandShare_apply, gfppDemandShare_apply, hPowEq, div_lt_div_iff_of_pos_right hDem]

end GFPPDemandShare

/-! ### 3. Orientation-Universal Strict Radial Flexibility Separation -/

section RadialFlexibilitySeparation

/-- Canonical Pythagorean Taylor linearization reference point `⟨13, 12⟩` satisfying
`13 ^ 2 - 12 ^ 2 = 25 = 5 ^ 2`. -/
def caseTaylorPoint : PressurePoint := ⟨13, 12⟩

lemma caseTaylorPoint_def : caseTaylorPoint = (⟨13, 12⟩ : PressurePoint) := rfl

/-- Constant singleton family `{caseTaylorPoint}` of Taylor linearization points across all
pipelines. -/
def caseTaylorPoints {GNode : Type*} : GNode × GNode → Finset PressurePoint :=
  fun _ ↦ {caseTaylorPoint}

lemma caseTaylorPoints_def {GNode : Type*} (e : GNode × GNode) :
    caseTaylorPoints e = {caseTaylorPoint} := rfl

/-- Membership characterization for `caseTaylorPoints`. -/
@[simp, grind =]
lemma mem_caseTaylorPoints_iff {GNode : Type*} (e : GNode × GNode) (pt : PressurePoint) :
    pt ∈ caseTaylorPoints e ↔ pt = caseTaylorPoint := by
  simp [caseTaylorPoints_def]

private lemma sqrt_caseTaylorPoint :
    Real.sqrt (caseTaylorPoint.prSrc ^ 2 - caseTaylorPoint.prDst ^ 2) = 5 := by
  rw [caseTaylorPoint_def, show (13 : ℝ) ^ 2 - 12 ^ 2 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma weymouthTangentRHS_two_caseTaylorPoint (pr_m pr_u : ℝ) :
    weymouthTangentRHS 2 caseTaylorPoint pr_m pr_u = (26 / 5) * pr_m - (24 / 5) * pr_u := by
  rw [weymouthTangentRHS_apply, sqrt_caseTaylorPoint, caseTaylorPoint_def]
  ring

/-- Two-bus, two-period DC lossless electricity subsystem for the radial flexibility case study:
bus `0` (slack bus) hosts GFPP `0` and expensive non-GFPP `2`, bus `1` hosts GFPP `1`, expensive
non-GFPP `3`, and wind farm `0` (`W = 2`), connected by symmetric lines `{(0, 1), (1, 0)}` with
susceptance `10` and thermal limit `1`. -/
def radialFlexPowerNetwork : PowerNetwork (Fin 2) (Fin 4) (Fin 1) (Fin 2) 2 where
  nonGFPP := {2, 3}
  lines := {(0, 1), (1, 0)}
  gensAtBus n := if n = 0 then {0, 2} else {1, 3}
  windsAtBus n := if n = 1 then {0} else ∅
  eLoadsAtBus n := if n = 0 then {0} else {1}
  isRefBus n := n = 0
  costGen i := if i = 2 ∨ i = 3 then 10 else 0
  pMax i := if i = 0 ∨ i = 1 then 15 else 30
  windForecast _ _ := 2
  susceptance _ := 10
  lineCap _ := 1
  elecDemand l t := if l = 0 then (if t = 0 then 15 else 1) else (if t = 0 then 2 else 16)

/-- Three-node, two-period passive natural gas subsystem parameterized by an arbitrary pipeline
orientation `Z : Finset (Fin 3 × Fin 3)`: gas suppliers `0` and `1` (`gMax = 8`, `costSupp = 1`)
and GFPPs `0` and `1` (`convFactor = 1`) are placed at the opposite leaf nodes `0` and `2`, with
pressure bounds `[12, 16]`, Weymouth constant `2`, linepack constant `1 / 10`, and initial linepack
`27 / 20`. -/
noncomputable def radialFlexGasNetwork (Z : Finset (Fin 3 × Fin 3)) :
    GasNetwork (Fin 3) (Fin 2) (Fin 1) (Fin 4) 2 where
  pipelines := Z
  suppsAtNode m := if m = 0 then {0} else if m = 2 then {1} else ∅
  gfppsAtNode m := if m = 0 then {0} else if m = 2 then {1} else ∅
  gLoadsAtNode m := if m = 1 then {0} else ∅
  costSupp _ := 1
  gMax _ := 8
  prMin _ := 12
  prMax _ := 16
  gamma _ := 1
  weymouthConst _ := 2
  linepackConst _ := 1 / 10
  initLinepack _ := 27 / 20
  convFactor _ := 1
  gasDemand _ _ := 0

/-- Coupled two-period power-gas network for the radial flexibility case study parameterized by
pipeline orientation `Z`. -/
noncomputable def radialFlexNetwork (Z : Finset (Fin 3 × Fin 3)) :
    IntegratedNetwork (Fin 2) (Fin 4) (Fin 1) (Fin 2) (Fin 3) (Fin 2) (Fin 1) 2 :=
  ⟨radialFlexPowerNetwork, radialFlexGasNetwork Z⟩

/-- Bidirectional DC power dispatch schedule for `radialFlexNetwork radialPipelines`, serving all
net electricity demand from GFPPs `0` and `1` (`p = (14, 1, 0, 0)` at `t = 0` and `(2, 13, 0, 0)`
at `t = 1`) with active inter-bus DC transmission flow `f = ±1`. -/
noncomputable def radialFlexPowerBi : PowerSchedule (Fin 2) (Fin 4) (Fin 1) 2 where
  p i t :=
    if t = 0 then (if i = 0 then 14 else if i = 1 then 1 else 0)
    else (if i = 0 then 2 else if i = 1 then 13 else 0)
  w _ _ := 2
  theta n t := if n = 0 then 0 else if t = 0 then 1 / 10 else -(1 / 10)
  f e t :=
    if t = 0 then (if e = (0, 1) then -1 else if e = (1, 0) then 1 else 0)
    else (if e = (0, 1) then 1 else if e = (1, 0) then -1 else 0)

/-- Bidirectional gas schedule on `radialPipelines` reversing gas flow across the entire radial path
from `2 → 1 → 0` at `t = 0` (`pr = (13, 14, 15)`, `q = -6` and `-121 / 20`) to `0 → 1 → 2` at
`t = 1` (`pr = (15, 14, 13)`, `q = 99 / 20` on both pipelines). -/
noncomputable def radialFlexGasBi : BidirectionalGasSchedule (Fin 3) (Fin 2) 2 where
  g k t :=
    if t = 0 then (if k = 0 then 8 else 71 / 10)
    else (if k = 0 then 7 else 8)
  pr m t :=
    if t = 0 then (if m = 0 then 13 else if m = 1 then 14 else 15)
    else (if m = 0 then 15 else if m = 1 then 14 else 13)
  h e t :=
    if t = 0 then (if e = (0, 1) then 27 / 20 else if e = (1, 2) then 29 / 20 else 0)
    else (if e = (0, 1) then 29 / 20 else if e = (1, 2) then 27 / 20 else 0)
  q e t :=
    if t = 0 then (if e = (0, 1) then -6 else if e = (1, 2) then -(121 / 20) else 0)
    else (if e = (0, 1) then 99 / 20 else if e = (1, 2) then 99 / 20 else 0)
  qPos e t :=
    if t = 0 then 0
    else (if e = (0, 1) then 99 / 20 else if e = (1, 2) then 99 / 20 else 0)
  qNeg e t :=
    if t = 0 then (if e = (0, 1) then 6 else if e = (1, 2) then 121 / 20 else 0)
    else 0
  qIn e t :=
    if t = 0 then (if e = (1, 0) then 6 else if e = (2, 1) then 61 / 10 else 0)
    else (if e = (0, 1) then 5 else if e = (1, 2) then 49 / 10 else 0)
  qOut e t :=
    if t = 0 then (if e = (1, 0) then 6 else if e = (2, 1) then 6 else 0)
    else (if e = (0, 1) then 49 / 10 else if e = (1, 2) then 5 else 0)
  y _ t := if t = 0 then 0 else 1

/-- Extended `TightenedBiSchedule` lift of `radialFlexGasBi`. -/
noncomputable def radialFlexScheduleBi : TightenedBiSchedule (Fin 3) (Fin 2) 2 :=
  radialFlexGasBi.toTightened

private lemma radialFlex_totalElecDemand : totalElecDemand radialFlexPowerNetwork = 34 := by
  rw [totalElecDemand_apply]
  simp [Fin.sum_univ_two, radialFlexPowerNetwork]
  norm_num

/-- Feasibility, full pipeline flow reversal, GFPP demand share (`15 / 17`), and operational cost
(`301 / 10`) of `(radialFlexPowerBi, radialFlexScheduleBi)` on
`radialFlexNetwork radialPipelines`. -/
theorem radialFlex_bi_feasible :
    IsApproxBiFeasible (radialFlexNetwork radialPipelines)
        caseTaylorPoints caseTaylorPoints 50 radialFlexPowerBi radialFlexScheduleBi ∧
      (∀ e ∈ radialPipelines,
        radialFlexScheduleBi.base.q e 0 < 0 ∧ 0 < radialFlexScheduleBi.base.q e 1) ∧
      gfppDemandShare (radialFlexNetwork radialPipelines) radialFlexPowerBi = 15 / 17 ∧
      totalOperationalCost (radialFlexNetwork radialPipelines)
        radialFlexPowerBi radialFlexScheduleBi.base.g = 301 / 10 := by
  have hPi : (1 / 10 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hSplit : IsFlowSplitBi (radialFlexGasNetwork radialPipelines) 50 radialFlexGasBi := by
    rw [isFlowSplitBi_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ hGam ↦ (hGam rfl).elim, ?_⟩
    · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        norm_num [radialFlexGasBi]
    · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        norm_num [radialFlexGasBi]
    · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        norm_num [radialFlexGasBi]
    · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        norm_num [radialFlexGasBi]
    · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        norm_num [radialFlexGasBi, Prod.swap]
    · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        [exact Optimization.isBinary_zero; exact Optimization.isBinary_one;
         exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [radialFlexScheduleBi, isApproxBiFeasible_iff]
    refine ⟨?_, ?_, (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim,
      hSplit, ?_, ?_, ?_, ?_⟩
    · rw [isPowerFeasible_iff]
      refine ⟨fun i t ↦ by
            fin_cases i <;> fin_cases t <;>
              norm_num [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi],
          fun j t ↦ by
            fin_cases j; fin_cases t <;>
              norm_num [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi],
          fun e he t ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · fin_cases t <;>
                norm_num [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi]
            · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
                norm_num [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi],
          fun e he t ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · fin_cases t <;>
                norm_num [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi]
            · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
                norm_num [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi],
          fun n t ↦ by
            fin_cases n <;> fin_cases t <;>
              (dsimp only [radialFlexPowerBi]; split_ifs <;>
                exact ⟨by linarith, by linarith⟩),
          fun n hn t ↦ by
            have hn0 : n = 0 := hn; subst hn0; simp [radialFlexPowerBi],
          fun n t ↦ by
            (fin_cases n <;> fin_cases t <;>
              simp [radialFlexNetwork, radialFlexPowerNetwork, radialFlexPowerBi,
                Finset.filter_insert, Finset.filter_singleton])
            all_goals norm_num⟩
    · rw [BidirectionalGasSchedule.toTightened_base, isSupplyPressureBounded_iff]
      exact ⟨fun k t ↦ by
          fin_cases k <;> fin_cases t <;>
            norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi],
        fun m t ↦ by
          fin_cases m <;> fin_cases t <;>
            norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi]⟩
    · rw [BidirectionalGasSchedule.toTightened_base, isLinepackBi_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
          norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi]
      · intro e he t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl
        · fin_cases t
          · rw [prevLinepack_zero _ _ _ (by omega)]
            norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi, Prod.swap]
          · rw [prevLinepack_succ _ _ _ 0 (by omega)]
            norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi, Prod.swap]
        · fin_cases t
          · rw [prevLinepack_zero _ _ _ (by omega)]
            norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi, Prod.swap]
          · rw [prevLinepack_succ _ _ _ 0 (by omega)]
            norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi, Prod.swap]
      · intro e he _; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;>
          norm_num [radialFlexNetwork, radialFlexGasNetwork, radialFlexGasBi]
    · rw [BidirectionalGasSchedule.toTightened_base, isGasBalanceBi_iff]
      intro m t
      have hPipes : (radialFlexNetwork radialPipelines).gas.pipelines = {(0, 1), (1, 2)} := rfl
      (fin_cases m <;> fin_cases t <;>
        (rw [netPipelineOutflowBi_apply, hPipes]
         simp [radialFlexNetwork, radialFlexGasNetwork, radialFlexPowerBi, radialFlexGasBi,
           Prod.swap, Finset.filter_insert, Finset.filter_singleton]))
      all_goals norm_num
    · refine (isEdgeLinearTightenedBi_toTightened_iff hSplit (fun e he _ t ↦ by
          rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
            norm_num [radialFlexGasBi])).mpr ?_
      rw [isBilinearTightenedBi_iff]
      intro e he _ t; rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
        (rw [isBilinearTightenedEdge_iff]; norm_num [radialFlexGasBi])
    · rw [BidirectionalGasSchedule.toTightened_base, isWeymouthOuterBi_iff]
      refine ⟨fun e he _ pt hpt t ↦ ?_, fun e he _ pt hpt t ↦ ?_⟩
      · rw [(mem_caseTaylorPoints_iff e pt).mp hpt]
        rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
          (change radialFlexGasBi.qPos _ _ ≤ weymouthTangentRHS 2 caseTaylorPoint _ _ + _;
           rw [weymouthTangentRHS_two_caseTaylorPoint]; norm_num [radialFlexGasBi])
      · rw [(mem_caseTaylorPoints_iff e pt).mp hpt]
        rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;> fin_cases t <;>
          (change radialFlexGasBi.qNeg _ _ ≤ weymouthTangentRHS 2 caseTaylorPoint _ _ + _;
           rw [weymouthTangentRHS_two_caseTaylorPoint]; norm_num [radialFlexGasBi])
  · intro e he
    rcases (mem_radialPipelines_iff e).mp he with rfl | rfl <;>
      norm_num [radialFlexScheduleBi, radialFlexGasBi]
  · rw [gfppDemandShare_apply, show (radialFlexNetwork radialPipelines).power =
      radialFlexPowerNetwork from rfl, radialFlex_totalElecDemand, totalGFPPGeneration_apply]
    have hFilt : Finset.univ.filter (fun i : Fin 4 ↦ i ∉ radialFlexPowerNetwork.nonGFPP) =
        {0, 1} := by decide
    change (∑ t : Fin 2, ∑ i ∈ Finset.univ.filter
      (fun i : Fin 4 ↦ i ∉ radialFlexPowerNetwork.nonGFPP), radialFlexPowerBi.p i t) / 34 = 15 / 17
    rw [hFilt]
    simp [Fin.sum_univ_two, radialFlexPowerBi]
    norm_num
  · rw [radialFlexScheduleBi, BidirectionalGasSchedule.toTightened_base,
      totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    simp [Fin.sum_univ_two, radialFlexNetwork, radialFlexPowerNetwork, radialFlexGasNetwork,
      radialFlexPowerBi, radialFlexGasBi]
    norm_num

/-- For every pipeline set `Z : Finset (Fin 3 × Fin 3)`, the unidirectional feasible cost set
`approxUniCostSet (radialFlexNetwork Z) caseTaylorPoints 50` is nonempty, witnessed by local gas
dispatch at zero pipeline flow together with backup non-GFPP generation. -/
theorem radialFlex_uni_nonempty_all_orientations (Z : Finset (Fin 3 × Fin 3)) :
    (approxUniCostSet (radialFlexNetwork Z) caseTaylorPoints 50).Nonempty := by
  have hPi : (1 / 10 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  let spU : PowerSchedule (Fin 2) (Fin 4) (Fin 1) 2 :=
    ⟨fun i t ↦
        if t = 0 then (if i = 0 then 8 else if i = 1 then 1 else if i = 2 then 6 else 0)
        else (if i = 0 then 2 else if i = 1 then 8 else if i = 3 then 5 else 0),
      fun _ _ ↦ 2,
      fun n t ↦ if n = 0 then 0 else if t = 0 then 1 / 10 else -(1 / 10),
      fun e t ↦
        if t = 0 then (if e = (0, 1) then -1 else if e = (1, 0) then 1 else 0)
        else (if e = (0, 1) then 1 else if e = (1, 0) then -1 else 0)⟩
  let sgU : UnidirectionalGasSchedule (Fin 3) (Fin 2) 2 :=
    ⟨fun k t ↦
        if t = 0 then (if k = 0 then 8 else 1)
        else (if k = 0 then 2 else 8),
      fun _ _ ↦ 27 / 2, fun _ _ ↦ 27 / 20, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  refine ⟨totalOperationalCost (radialFlexNetwork Z) spU sgU.g, spU, sgU, ?_, rfl⟩
  rw [isApproxUniFeasible_iff]
  refine ⟨?_, ?_, (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim,
    (isFlowUni_iff _ _).mpr ⟨fun _ _ _ ↦ by norm_num [sgU], fun _ _ _ ↦ by norm_num [sgU]⟩,
    ?_, ?_, (isTightenedUni_iff _ _ _).mpr ⟨fun _ _ _ _ ↦ by norm_num [sgU],
      fun _ _ _ _ ↦ by norm_num [sgU]⟩, ?_⟩
  · rw [isPowerFeasible_iff]
    refine ⟨fun i t ↦ by
          fin_cases i <;> fin_cases t <;>
            norm_num [radialFlexNetwork, radialFlexPowerNetwork, spU],
        fun j t ↦ by
          fin_cases j; fin_cases t <;>
            norm_num [radialFlexNetwork, radialFlexPowerNetwork, spU],
        fun e he t ↦ by
          rcases Finset.mem_insert.mp he with rfl | he'
          · fin_cases t <;> norm_num [radialFlexNetwork, radialFlexPowerNetwork, spU]
          · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
              norm_num [radialFlexNetwork, radialFlexPowerNetwork, spU],
        fun e he t ↦ by
          rcases Finset.mem_insert.mp he with rfl | he'
          · fin_cases t <;> norm_num [radialFlexNetwork, radialFlexPowerNetwork, spU]
          · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
              norm_num [radialFlexNetwork, radialFlexPowerNetwork, spU],
        fun n t ↦ by
          fin_cases n <;> fin_cases t <;>
            (dsimp only [spU]; split_ifs <;> exact ⟨by linarith, by linarith⟩),
        fun n hn t ↦ by have hn0 : n = 0 := hn; subst hn0; simp [spU],
        fun n t ↦ by
          (fin_cases n <;> fin_cases t <;>
            simp [radialFlexNetwork, radialFlexPowerNetwork, spU, Finset.filter_insert,
              Finset.filter_singleton])
          all_goals norm_num⟩
  · rw [isSupplyPressureBounded_iff]
    exact ⟨fun k t ↦ by
        fin_cases k <;> fin_cases t <;> norm_num [radialFlexNetwork, radialFlexGasNetwork, sgU],
      fun _ _ ↦ by norm_num [radialFlexNetwork, radialFlexGasNetwork, sgU]⟩
  · rw [isLinepackUni_iff]
    refine ⟨fun _ _ _ ↦ by norm_num [radialFlexNetwork, radialFlexGasNetwork, sgU],
      fun _ _ t ↦ ?_, fun _ _ _ ↦ by norm_num [radialFlexNetwork, radialFlexGasNetwork, sgU]⟩
    fin_cases t
    · rw [prevLinepack_zero _ _ _ (by omega)]
      norm_num [radialFlexNetwork, radialFlexGasNetwork, sgU]
    · rw [prevLinepack_succ _ _ _ 0 (by omega)]
      norm_num [radialFlexNetwork, radialFlexGasNetwork, sgU]
  · rw [isGasBalanceUni_iff]
    intro m t; rw [netPipelineOutflowUni_apply]
    fin_cases m <;> fin_cases t <;>
      simp [radialFlexNetwork, radialFlexGasNetwork, spU, sgU]
  · rw [isWeymouthOuterUni_iff]
    intro e _ _ pt hpt _
    rw [(mem_caseTaylorPoints_iff e pt).mp hpt]
    change sgU.q _ _ ≤ weymouthTangentRHS 2 caseTaylorPoint _ _
    rw [weymouthTangentRHS_two_caseTaylorPoint]
    norm_num [sgU]

private lemma radial_orientation_structure {Z : Finset (Fin 3 × Fin 3)}
    (hOneWay : IsOneWayOrientation Z)
    (hGraph : underlyingGraph Z = underlyingGraph radialPipelines) :
    ((0, 1) ∈ Z ∧ Z.filter (fun e ↦ e.1 = 0) = {(0, 1)} ∧ Z.filter (fun e ↦ e.2 = 0) = ∅) ∨
      ((1, 0) ∈ Z ∧ Z.filter (fun e ↦ e.1 = 0) = ∅ ∧ Z.filter (fun e ↦ e.2 = 0) = {(1, 0)} ∧
        ∃ e₂ ∈ ({(1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)), Z = {(1, 0), e₂}) := by
  rw [isOneWayOrientation_iff] at hOneWay
  have hAdj : ∀ m u : Fin 3, (m ≠ u ∧ ((m, u) ∈ Z ∨ (u, m) ∈ Z)) ↔
      (m ≠ u ∧ ((m, u) ∈ radialPipelines ∨ (u, m) ∈ radialPipelines)) := fun m u ↦ by
    simpa only [underlyingGraph_adj] using
      eq_iff_iff.mp (congrFun (congrFun (congrArg SimpleGraph.Adj hGraph) m) u)
  have h01 : (0, 1) ∈ Z ∨ (1, 0) ∈ Z := by
    have := (hAdj 0 1).mpr (by decide); exact this.2
  have h12 : (1, 2) ∈ Z ∨ (2, 1) ∈ Z := by
    have := (hAdj 1 2).mpr (by decide); exact this.2
  have hNo02 : (0, 2) ∉ Z ∧ (2, 0) ∉ Z := by
    have hNot : ¬((0 : Fin 3) ≠ 2 ∧ ((0, 2) ∈ radialPipelines ∨ (2, 0) ∈ radialPipelines)) := by
      decide
    have hZ02 := mt (hAdj 0 2).mp hNot
    exact ⟨fun h ↦ hZ02 ⟨by decide, Or.inl h⟩, fun h ↦ hZ02 ⟨by decide, Or.inr h⟩⟩
  have hMem : ∀ e ∈ Z, e = (0, 1) ∨ e = (1, 0) ∨ e = (1, 2) ∨ e = (2, 1) := by
    rintro ⟨m, u⟩ he
    have hne : m ≠ u := hOneWay.1 (m, u) he
    fin_cases m <;> fin_cases u
    all_goals first
      | exact (hne rfl).elim
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact (hNo02.1 he).elim
      | exact (hNo02.2 he).elim
  rcases h01 with h01Z | h10Z
  · left
    have hNot10 : (1, 0) ∉ Z := hOneWay.2 0 1 h01Z
    refine ⟨h01Z, ?_, ?_⟩
    · ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨he, he1⟩ ↦ by rcases hMem e he with rfl | rfl | rfl | rfl <;> simp at he1 ⊢,
        fun h ↦ h ▸ ⟨h01Z, rfl⟩⟩
    · ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he; rcases hMem e he with rfl | rfl | rfl | rfl
      · decide
      · exact (hNot10 he).elim
      · decide
      · decide
  · right
    have hNot01 : (0, 1) ∉ Z := hOneWay.2 1 0 h10Z
    refine ⟨h10Z, ?_, ?_, ?_⟩
    · ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he; rcases hMem e he with rfl | rfl | rfl | rfl
      · exact (hNot01 he).elim
      · decide
      · decide
      · decide
    · ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨he, he2⟩ ↦ by rcases hMem e he with rfl | rfl | rfl | rfl <;> simp at he2 ⊢,
        fun h ↦ h ▸ ⟨h10Z, rfl⟩⟩
    · rcases h12 with h12Z | h21Z
      · have hNot21 : (2, 1) ∉ Z := hOneWay.2 1 2 h12Z
        refine ⟨(1, 2), by decide, ?_⟩
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun he ↦ by
            rcases hMem e he with rfl | rfl | rfl | rfl
            · exact (hNot01 he).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hNot21 he).elim,
          fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      · have hNot12 : (1, 2) ∉ Z := hOneWay.2 2 1 h21Z
        refine ⟨(2, 1), by decide, ?_⟩
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun he ↦ by
            rcases hMem e he with rfl | rfl | rfl | rfl
            · exact (hNot01 he).elim
            · exact Or.inl rfl
            · exact (hNot12 he).elim
            · exact Or.inr rfl,
          fun h ↦ by rcases h with rfl | rfl <;> assumption⟩

/-- Orientation-universal suboptimality of predetermined unidirectional gas flows on the radial
tree: for **every** one-way pipeline orientation `Z` whose underlying graph is `0 — 1 — 2` and
**every** unidirectional feasible schedule `(sp, sg)` of `radialFlexNetwork Z`, the unidirectional
schedule incurs strictly higher total operational cost (`≥ 44 > 301 / 10`) and achieves strictly
lower GFPP share of electricity demand (`< 15 / 17`) than the bidirectional schedule
`(radialFlexPowerBi, radialFlexScheduleBi)`. -/
theorem radialFlex_uni_strictly_costlier_all_orientations
    {Z : Finset (Fin 3 × Fin 3)} (hOneWay : IsOneWayOrientation Z)
    (hGraph : underlyingGraph Z = underlyingGraph radialPipelines)
    {sp : PowerSchedule (Fin 2) (Fin 4) (Fin 1) 2}
    {sg : UnidirectionalGasSchedule (Fin 3) (Fin 2) 2}
    (hUni : IsApproxUniFeasible (radialFlexNetwork Z) caseTaylorPoints 50 sp sg) :
    44 ≤ totalOperationalCost (radialFlexNetwork Z) sp sg.g ∧
      totalOperationalCost (radialFlexNetwork radialPipelines)
          radialFlexPowerBi radialFlexScheduleBi.base.g <
        totalOperationalCost (radialFlexNetwork Z) sp sg.g ∧
      gfppDemandShare (radialFlexNetwork Z) sp <
        gfppDemandShare (radialFlexNetwork radialPipelines) radialFlexPowerBi := by
  obtain ⟨_, _, hBiShare, hBiCost⟩ := radialFlex_bi_feasible
  obtain ⟨hPow, hSP, _, hFlow, hLP, hBal, _, _⟩ :=
    (isApproxUniFeasible_iff _ _ _ _ _).mp hUni
  have hPowSub : (radialFlexNetwork Z).power = radialFlexPowerNetwork := rfl
  have hPowFeas : IsPowerFeasible radialFlexPowerNetwork sp := hPowSub ▸ hPow
  have hSumP0 := sum_bus_power_balance hPowFeas
    (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 0
  have hSumP1 := sum_bus_power_balance hPowFeas
    (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 1
  rw [isPowerFeasible_iff] at hPowFeas
  rw [isSupplyPressureBounded_iff] at hSP
  rw [isFlowUni_iff] at hFlow
  rw [isLinepackUni_iff] at hLP
  have hNonGFPPBound : 22 / 5 ≤ sp.p 2 0 + sp.p 3 0 + sp.p 2 1 + sp.p 3 1 := by
    have hp20 := (hPowFeas.1 2 0).1; have hp30 := (hPowFeas.1 3 0).1
    have hp21 := (hPowFeas.1 2 1).1; have hp31 := (hPowFeas.1 3 1).1
    rcases radial_orientation_structure hOneWay hGraph with
      ⟨h01Z, hF1, hF2⟩ | ⟨h10Z, hF1, hF2, e₂, he₂Mem, hZEq⟩
    · have hBal0 := (isGasBalanceUni_iff _ _ _).mp hBal 0 0
      rw [netPipelineOutflowUni_apply] at hBal0
      change (∑ k ∈ (radialFlexGasNetwork Z).suppsAtNode 0, sg.g k 0) -
          (∑ i ∈ (radialFlexGasNetwork Z).gfppsAtNode 0, (radialFlexGasNetwork Z).convFactor i *
            sp.p i 0) -
          ((∑ e ∈ Z with e.1 = 0, sg.qIn e 0) - ∑ e ∈ Z with e.2 = 0, sg.qOut e 0) =
        ∑ d ∈ (radialFlexGasNetwork Z).gLoadsAtNode 0, (radialFlexGasNetwork Z).gasDemand d 0
        at hBal0
      rw [hF1, hF2] at hBal0
      simp only [radialFlexGasNetwork, ↓reduceIte, Finset.sum_singleton, Finset.sum_empty, one_mul,
        sub_zero, Finset.sum_const_zero] at hBal0
      have hq0 := hFlow.1 (0, 1) h01Z 0
      have hqAvg := hFlow.2 (0, 1) h01Z 0
      have hLpDef := hLP.1 (0, 1) h01Z 0
      have hLpDyn := hLP.2.1 (0, 1) h01Z ⟨0, by omega⟩
      rw [prevLinepack_zero _ _ _ (by omega)] at hLpDyn
      change sg.h (0, 1) 0 = (1 / 10) * ((sg.pr 0 0 + sg.pr 1 0) / 2) at hLpDef
      change sg.h (0, 1) 0 = 27 / 20 + sg.qIn (0, 1) 0 - sg.qOut (0, 1) 0 at hLpDyn
      have hpr0 := (hSP.2 0 0).1; have hpr1 := (hSP.2 1 0).1
      have hg0 := (hSP.1 0 0).2
      change 12 ≤ sg.pr 0 0 at hpr0; change 12 ≤ sg.pr 1 0 at hpr1; change sg.g 0 0 ≤ 8 at hg0
      have hfCap := (hPowFeas.2.2.2.1 (0, 1) (by decide) 0).1
      change -1 ≤ sp.f (0, 1) 0 at hfCap
      have hBus0 := hPowFeas.2.2.2.2.2.2 0 0
      have hL0 : Finset.filter (fun e : Fin 2 × Fin 2 ↦ e.1 = 0)
          radialFlexPowerNetwork.lines = {(0, 1)} := by decide
      rw [hL0] at hBus0
      have hG0 : radialFlexPowerNetwork.gensAtBus 0 = {0, 2} := rfl
      rw [hG0, Finset.sum_pair (by decide)] at hBus0
      simp only [radialFlexPowerNetwork, zero_ne_one, ↓reduceIte, Finset.sum_empty,
        Finset.sum_singleton, add_zero] at hBus0
      linarith
    · have hSumG1 := sum_node_gasBalanceUni hBal hLP ⟨0 + 1, by omega⟩
      have hBal01 := (isGasBalanceUni_iff _ _ _).mp hBal 0 1
      rw [netPipelineOutflowUni_apply] at hBal01
      change (∑ k ∈ (radialFlexGasNetwork Z).suppsAtNode 0, sg.g k 1) -
          (∑ i ∈ (radialFlexGasNetwork Z).gfppsAtNode 0, (radialFlexGasNetwork Z).convFactor i *
            sp.p i 1) -
          ((∑ e ∈ Z with e.1 = 0, sg.qIn e 1) - ∑ e ∈ Z with e.2 = 0, sg.qOut e 1) =
        ∑ d ∈ (radialFlexGasNetwork Z).gLoadsAtNode 0, (radialFlexGasNetwork Z).gasDemand d 1
        at hBal01
      rw [hF1, hF2] at hBal01
      simp only [radialFlexGasNetwork, ↓reduceIte, Finset.sum_singleton, Finset.sum_empty, one_mul,
        zero_sub, Finset.sum_const_zero] at hBal01
      have hNeEdge : ((1 : Fin 3), (0 : Fin 3)) ≠ e₂ := by
        rcases Finset.mem_insert.mp he₂Mem with rfl | h21
        · decide
        · rw [Finset.mem_singleton.mp h21]; decide
      have he₂Z : e₂ ∈ Z := by
        rw [hZEq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Fin.sum_univ_three, radialFlexNetwork, radialFlexGasNetwork, Fin.isValue,
        ↓reduceIte, one_ne_zero, Finset.sum_singleton, Finset.sum_empty, one_mul, sub_zero,
        show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        Finset.sum_const_zero] at hSumG1
      rw [hZEq, Finset.sum_pair hNeEdge, prevLinepack_succ _ _ _ 0 (by omega),
        prevLinepack_succ _ _ _ 0 (by omega)] at hSumG1
      change (sg.g 0 1 - sp.p 0 1) + 0 + (sg.g 1 1 - sp.p 1 1) =
        (sg.h (1, 0) 1 - sg.h (1, 0) 0) + (sg.h e₂ 1 - sg.h e₂ 0) at hSumG1
      have hq10 := hFlow.1 (1, 0) h10Z 1
      have hqAvg10 := hFlow.2 (1, 0) h10Z 1
      have hDyn10 := hLP.2.1 (1, 0) h10Z ⟨0 + 1, by omega⟩
      rw [prevLinepack_succ _ _ _ 0 (by omega)] at hDyn10
      change sg.h (1, 0) 1 = sg.h (1, 0) 0 + sg.qIn (1, 0) 1 - sg.qOut (1, 0) 1 at hDyn10
      have hLp10_0 := hLP.1 (1, 0) h10Z 0
      have hLp10_1 := hLP.1 (1, 0) h10Z 1
      have hLpE2_0 := hLP.1 e₂ he₂Z 0
      have hLpE2_1 := hLP.1 e₂ he₂Z 1
      change sg.h (1, 0) 0 = (1 / 10) * ((sg.pr 1 0 + sg.pr 0 0) / 2) at hLp10_0
      change sg.h (1, 0) 1 = (1 / 10) * ((sg.pr 1 1 + sg.pr 0 1) / 2) at hLp10_1
      change sg.h e₂ 0 = (1 / 10) * ((sg.pr e₂.1 0 + sg.pr e₂.2 0) / 2) at hLpE2_0
      change sg.h e₂ 1 = (1 / 10) * ((sg.pr e₂.1 1 + sg.pr e₂.2 1) / 2) at hLpE2_1
      have hp10U := (hSP.2 1 0).2; have hp00U := (hSP.2 0 0).2
      have hp11L := (hSP.2 1 1).1; have hp01L := (hSP.2 0 1).1
      have hpe10U := (hSP.2 e₂.1 0).2; have hpe20U := (hSP.2 e₂.2 0).2
      have hpe11L := (hSP.2 e₂.1 1).1; have hpe21L := (hSP.2 e₂.2 1).1
      change sg.pr 1 0 ≤ 16 at hp10U; change sg.pr 0 0 ≤ 16 at hp00U
      change 12 ≤ sg.pr 1 1 at hp11L; change 12 ≤ sg.pr 0 1 at hp01L
      change sg.pr e₂.1 0 ≤ 16 at hpe10U; change sg.pr e₂.2 0 ≤ 16 at hpe20U
      change 12 ≤ sg.pr e₂.1 1 at hpe11L; change 12 ≤ sg.pr e₂.2 1 at hpe21L
      have hg11 := (hSP.1 1 1).2; change sg.g 1 1 ≤ 8 at hg11
      have hw01 := (hPowFeas.2.1 0 1).2; change sp.w 0 1 ≤ 2 at hw01
      have hfCap1 := (hPowFeas.2.2.2.1 (1, 0) (by decide) 1).1
      change -1 ≤ sp.f (1, 0) 1 at hfCap1
      have hBus1 := hPowFeas.2.2.2.2.2.2 1 1
      have hL1 : Finset.filter (fun e : Fin 2 × Fin 2 ↦ e.1 = 1)
          radialFlexPowerNetwork.lines = {(1, 0)} := by decide
      rw [hL1] at hBus1
      have hG1 : radialFlexPowerNetwork.gensAtBus 1 = {1, 3} := rfl
      rw [hG1, Finset.sum_pair (by decide)] at hBus1
      simp only [radialFlexPowerNetwork, one_ne_zero, ↓reduceIte, Finset.sum_singleton] at hBus1
      linarith
  have hCost44 : 44 ≤ totalOperationalCost (radialFlexNetwork Z) sp sg.g := by
    rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    have hg00 := (hSP.1 0 0).1; have hg10 := (hSP.1 1 0).1
    have hg01 := (hSP.1 0 1).1; have hg11 := (hSP.1 1 1).1
    have hNonGFPPSet : (radialFlexNetwork Z).power.nonGFPP = {2, 3} := rfl
    rw [hNonGFPPSet]
    simp only [Fin.sum_univ_two, Finset.sum_pair (show (2 : Fin 4) ≠ 3 by decide),
      radialFlexNetwork, radialFlexPowerNetwork, radialFlexGasNetwork, Fin.isValue, true_or,
      or_true, ↓reduceIte, one_mul]
    linarith
  refine ⟨hCost44, by linarith, ?_⟩
  rw [hBiShare, gfppDemandShare_apply, hPowSub, radialFlex_totalElecDemand,
    totalGFPPGeneration_apply, hPowSub]
  have hFilt : Finset.univ.filter (fun i : Fin 4 ↦ i ∉ radialFlexPowerNetwork.nonGFPP) =
      {0, 1} := by decide
  rw [hFilt]
  simp only [Fin.sum_univ_two, Finset.sum_pair (show (0 : Fin 4) ≠ 1 by decide)]
  simp only [Fin.sum_univ_two, radialFlexPowerNetwork, Fin.isValue, ↓reduceIte, zero_ne_one,
    one_ne_zero, Finset.sum_pair (show (0 : Fin 4) ≠ 2 by decide),
    Finset.sum_pair (show (1 : Fin 4) ≠ 3 by decide), Finset.sum_empty, Finset.sum_singleton,
    add_zero] at hSumP0 hSumP1
  have hw00 := (hPowFeas.2.1 0 0).1; have hw01 := (hPowFeas.2.1 0 1).1
  linarith

/-- Orientation-universal optimal cost separation on the radial tree: for **every** one-way
orientation `Z` of `0 — 1 — 2`, the optimal bidirectional MILP cost on `radialPipelines` is
strictly smaller than the optimal unidirectional LP cost on `Z`. -/
theorem sInf_approxBi_lt_sInf_approxUni_radial
    {Z : Finset (Fin 3 × Fin 3)} (hOneWay : IsOneWayOrientation Z)
    (hGraph : underlyingGraph Z = underlyingGraph radialPipelines) :
    sInf (approxBiCostSet (radialFlexNetwork radialPipelines)
        caseTaylorPoints caseTaylorPoints 50) <
      sInf (approxUniCostSet (radialFlexNetwork Z) caseTaylorPoints 50) := by
  obtain ⟨hBiFeas, _, _, hBiCost⟩ := radialFlex_bi_feasible
  have hBddBi : BddBelow (approxBiCostSet (radialFlexNetwork radialPipelines)
      caseTaylorPoints caseTaylorPoints 50) :=
    approxBiCostSet_bddBelow caseTaylorPoints caseTaylorPoints 50
      (fun i _ ↦ by fin_cases i <;> norm_num [radialFlexNetwork, radialFlexPowerNetwork])
      (fun _ ↦ by norm_num [radialFlexNetwork, radialFlexGasNetwork])
  have hBiLe : sInf (approxBiCostSet (radialFlexNetwork radialPipelines)
      caseTaylorPoints caseTaylorPoints 50) ≤ 301 / 10 :=
    csInf_le hBddBi ⟨radialFlexPowerBi, radialFlexScheduleBi, hBiFeas, hBiCost⟩
  have hUniGe : 44 ≤ sInf (approxUniCostSet (radialFlexNetwork Z) caseTaylorPoints 50) :=
    le_csInf (radialFlex_uni_nonempty_all_orientations Z) fun _ ⟨_, _, hUni, hEq⟩ ↦
      hEq ▸ (radialFlex_uni_strictly_costlier_all_orientations hOneWay hGraph hUni).1
  linarith

end RadialFlexibilitySeparation

/-! ### 4. Cyclic Meshed Flexibility and Linepack Charge/Discharge Separation -/

section MeshedFlexibilityAndLinepack

/-- Two-bus, two-period DC lossless electricity subsystem for the cyclic meshed flexibility and
linepack utilization case study: bus `0` (slack bus) hosts expensive non-GFPP `1` (`costGen = 10`,
`pMax = 30`) and electric load `0`, while bus `1` hosts GFPP `0` (`pMax = 15`), wind farm `0`
(`W = 2`), and electric load `1` ramping from `6` at `t = 0` to `14` at `t = 1`. -/
def meshedFlexPowerNetwork : PowerNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) 2 where
  nonGFPP := {1}
  lines := {(0, 1), (1, 0)}
  gensAtBus n := if n = 0 then {1} else {0}
  windsAtBus n := if n = 1 then {0} else ∅
  eLoadsAtBus n := if n = 0 then {0} else {1}
  isRefBus n := n = 0
  costGen i := if i = 1 then 10 else 0
  pMax i := if i = 0 then 15 else 30
  windForecast _ _ := 2
  susceptance _ := 10
  lineCap _ := 50
  elecDemand l t := if l = 0 then 2 else if t = 0 then 6 else 14

/-- Three-node, two-period passive cyclic natural gas subsystem on `meshedPipelines =
{(0, 1), (1, 2), (0, 2)}`: gas supplier (`gMax = 12`, `costSupp = 1`) is placed at high-pressure
node `2` (`[13, 16]`), intermediate node `1` has pressure interval `[12, 14]`, and GFPP `0`
(`convFactor = 1`) withdraws fuel at low-pressure node `0` (`[11, 13]`), with Weymouth constant `2`,
linepack constant `2`, and initial linepack `26`. -/
def meshedFlexGasNetwork : GasNetwork (Fin 3) Unit Empty (Fin 2) 2 where
  pipelines := meshedPipelines
  suppsAtNode m := if m = 2 then {()} else ∅
  gfppsAtNode m := if m = 0 then {0} else ∅
  gLoadsAtNode _ := ∅
  costSupp _ := 1
  gMax _ := 12
  prMin m := if m = 0 then 11 else if m = 1 then 12 else 13
  prMax m := if m = 0 then 13 else if m = 1 then 14 else 16
  gamma _ := 1
  weymouthConst _ := 2
  linepackConst _ := 2
  initLinepack _ := 26
  convFactor _ := 1
  gasDemand := Empty.elim

/-- Coupled two-period cyclic meshed power-gas network `⟨meshedFlexPowerNetwork,
meshedFlexGasNetwork⟩`. -/
def meshedFlexNetwork : IntegratedNetwork (Fin 2) (Fin 2) (Fin 1) (Fin 2) (Fin 3) Unit Empty 2 :=
  ⟨meshedFlexPowerNetwork, meshedFlexGasNetwork⟩

/-- Bidirectional DC power dispatch schedule for `meshedFlexNetwork`, dispatching GFPP `0` at
`p 0 0 = 6` and peak `p 0 1 = 14` (exceeding per-period gas supply `gMax = 12` via stored linepack!)
with zero expensive non-GFPP generation and active DC flow `f (1, 0) t = 2`. -/
noncomputable def meshedFlexPowerBi : PowerSchedule (Fin 2) (Fin 2) (Fin 1) 2 where
  p i t := if i = 0 then (if t = 0 then 6 else 14) else 0
  w _ _ := 2
  theta n _ := if n = 0 then 0 else 1 / 5
  f e _ := if e = (0, 1) then -2 else if e = (1, 0) then 2 else 0

/-- Bidirectional gas schedule on `meshedFlexGasNetwork` operating all three meshed pipelines in
reverse flow (`y = 0`), charging `6` units of linepack at off-peak period `t = 0` (`pr =
(12, 14, 16)`, `h = (26, 30, 28)`) and discharging `2` units at peak period `t = 1` (`pr =
(12, 14, 15)`, `h = (26, 29, 27)`) so GFPP `0` receives `14 > 12 = gMax` units of gas at `t = 1`. -/
noncomputable def meshedFlexGasBi : BidirectionalGasSchedule (Fin 3) Unit 2 where
  g _ _ := 12
  pr m t := if m = 0 then 12 else if m = 1 then 14 else if t = 0 then 16 else 15
  h e t :=
    if t = 0 then (if e = (0, 1) then 26 else if e = (1, 2) then 30 else if e = (0, 2) then 28
      else 0)
    else (if e = (0, 1) then 26 else if e = (1, 2) then 29 else if e = (0, 2) then 27 else 0)
  q e t :=
    if t = 0 then (if e = (0, 1) then -3 else if e = (1, 2) then -5 else if e = (0, 2) then -4
      else 0)
    else (if e = (0, 1) then -6 else if e = (1, 2) then -(11 / 2) else if e = (0, 2) then -(15 / 2)
      else 0)
  qPos _ _ := 0
  qNeg e t :=
    if t = 0 then (if e = (0, 1) then 3 else if e = (1, 2) then 5 else if e = (0, 2) then 4
      else 0)
    else (if e = (0, 1) then 6 else if e = (1, 2) then 11 / 2 else if e = (0, 2) then 15 / 2
      else 0)
  qIn e t :=
    if t = 0 then (if e = (1, 0) then 3 else if e = (2, 1) then 7 else if e = (2, 0) then 5
      else 0)
    else (if e = (1, 0) then 6 else if e = (2, 1) then 5 else if e = (2, 0) then 7 else 0)
  qOut e t :=
    if t = 0 then (if e = (1, 0) then 3 else if e = (2, 1) then 3 else if e = (2, 0) then 3
      else 0)
    else (if e = (1, 0) then 6 else if e = (2, 1) then 6 else if e = (2, 0) then 8 else 0)
  y _ _ := 0

/-- Extended `TightenedBiSchedule` lift of `meshedFlexGasBi`. -/
noncomputable def meshedFlexScheduleBi : TightenedBiSchedule (Fin 3) Unit 2 :=
  meshedFlexGasBi.toTightened

private lemma meshedFlex_totalElecDemand : totalElecDemand meshedFlexPowerNetwork = 24 := by
  rw [totalElecDemand_apply]
  simp [Fin.sum_univ_two, meshedFlexPowerNetwork]
  norm_num

/-- Feasibility, operational cost (`24`), GFPP demand share (`5 / 6`), cumulative linepack charge
(`6`), and cumulative linepack discharge (`2`) of `(meshedFlexPowerBi, meshedFlexScheduleBi)` on the
cyclic meshed network `meshedFlexNetwork`. -/
theorem meshedFlex_bi_feasible :
    IsApproxBiFeasible meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50
        meshedFlexPowerBi meshedFlexScheduleBi ∧
      totalOperationalCost meshedFlexNetwork meshedFlexPowerBi meshedFlexScheduleBi.base.g = 24 ∧
      gfppDemandShare meshedFlexNetwork meshedFlexPowerBi = 5 / 6 ∧
      totalLinepackCharge meshedPipelines meshedFlexNetwork.gas.initLinepack
        meshedFlexScheduleBi.base.h = 6 ∧
      totalLinepackDischarge meshedPipelines meshedFlexNetwork.gas.initLinepack
        meshedFlexScheduleBi.base.h = 2 := by
  have hPi : (1 / 5 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hSplit : IsFlowSplitBi meshedFlexGasNetwork 50 meshedFlexGasBi := by
    rw [isFlowSplitBi_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ hGam ↦ (hGam rfl).elim,
      fun _ _ _ ↦ Optimization.isBinary_zero⟩
    · intro e he t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
        fin_cases t <;> norm_num [meshedFlexGasBi]
    · intro e he t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
        fin_cases t <;> norm_num [meshedFlexGasBi]
    · intro e he t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
        fin_cases t <;> norm_num [meshedFlexGasBi]
    · intro e he t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
        fin_cases t <;> norm_num [meshedFlexGasBi]
    · intro e he t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
        fin_cases t <;> norm_num [meshedFlexGasBi, Prod.swap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [meshedFlexScheduleBi, isApproxBiFeasible_iff]
    refine ⟨?_, ?_, (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim,
      hSplit, ?_, ?_, ?_, ?_⟩
    · rw [isPowerFeasible_iff]
      refine ⟨fun i t ↦ by
            fin_cases i <;> fin_cases t <;>
              norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi],
          fun j t ↦ by
            fin_cases j; fin_cases t <;>
              norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi],
          fun e he t ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · fin_cases t <;>
                norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi]
            · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
                norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi],
          fun e he t ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · fin_cases t <;>
                norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi]
            · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
                norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi],
          fun n t ↦ by
            fin_cases n <;> fin_cases t <;>
              (dsimp only [meshedFlexPowerBi]; split_ifs <;> exact ⟨by linarith, by linarith⟩),
          fun n hn _ ↦ by have hn0 : n = 0 := hn; subst hn0; simp [meshedFlexPowerBi],
          fun n t ↦ by
            fin_cases n <;> fin_cases t <;>
              simp [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexPowerBi,
                Finset.filter_insert, Finset.filter_singleton]⟩
    · rw [BidirectionalGasSchedule.toTightened_base, isSupplyPressureBounded_iff]
      exact ⟨fun _ t ↦ by
          fin_cases t <;> norm_num [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexGasBi],
        fun m t ↦ by
          fin_cases m <;> fin_cases t <;>
            norm_num [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexGasBi]⟩
    · rw [BidirectionalGasSchedule.toTightened_base, isLinepackBi_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro e he t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
          fin_cases t <;> norm_num [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexGasBi]
      · intro e he t
        rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
          (fin_cases t
           · rw [prevLinepack_zero _ _ _ (by omega)]
             norm_num [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexGasBi, Prod.swap]
           · rw [prevLinepack_succ _ _ _ 0 (by omega)]
             norm_num [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexGasBi, Prod.swap])
      · intro e he _; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
          norm_num [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexGasBi]
    · rw [BidirectionalGasSchedule.toTightened_base, isGasBalanceBi_iff]
      intro m t
      have hPipes : meshedFlexNetwork.gas.pipelines = {(0, 1), (1, 2), (0, 2)} := rfl
      (fin_cases m <;> fin_cases t <;>
        (rw [netPipelineOutflowBi_apply, hPipes]
         simp [meshedFlexNetwork, meshedFlexGasNetwork, meshedFlexPowerBi, meshedFlexGasBi,
           Prod.swap, Finset.filter_insert, Finset.filter_singleton]))
      all_goals norm_num
    · refine (isEdgeLinearTightenedBi_toTightened_iff hSplit (fun e he _ t ↦ by
          rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;> fin_cases t <;>
            norm_num [meshedFlexGasBi])).mpr ?_
      rw [isBilinearTightenedBi_iff]
      intro e he _ t; rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;>
        fin_cases t <;> (rw [isBilinearTightenedEdge_iff]; norm_num [meshedFlexGasBi])
    · rw [BidirectionalGasSchedule.toTightened_base, isWeymouthOuterBi_iff]
      refine ⟨fun e he _ pt hpt t ↦ ?_, fun e he _ pt hpt t ↦ ?_⟩
      · rw [(mem_caseTaylorPoints_iff e pt).mp hpt]
        rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;> fin_cases t <;>
          (change meshedFlexGasBi.qPos _ _ ≤ weymouthTangentRHS 2 caseTaylorPoint _ _ + _;
           rw [weymouthTangentRHS_two_caseTaylorPoint]; norm_num [meshedFlexGasBi])
      · rw [(mem_caseTaylorPoints_iff e pt).mp hpt]
        rcases (mem_meshedPipelines_iff e).mp he with rfl | rfl | rfl <;> fin_cases t <;>
          (change meshedFlexGasBi.qNeg _ _ ≤ weymouthTangentRHS 2 caseTaylorPoint _ _ + _;
           rw [weymouthTangentRHS_two_caseTaylorPoint]; norm_num [meshedFlexGasBi])
  · rw [meshedFlexScheduleBi, BidirectionalGasSchedule.toTightened_base,
      totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    simp [meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexGasNetwork, meshedFlexPowerBi,
      meshedFlexGasBi]
    norm_num
  · rw [gfppDemandShare_apply, show meshedFlexNetwork.power = meshedFlexPowerNetwork from rfl,
      meshedFlex_totalElecDemand, totalGFPPGeneration_apply]
    have hFilt : Finset.univ.filter (fun i : Fin 2 ↦ i ∉ meshedFlexPowerNetwork.nonGFPP) =
        {0} := by decide
    change (∑ t : Fin 2, ∑ i ∈ Finset.univ.filter
      (fun i : Fin 2 ↦ i ∉ meshedFlexPowerNetwork.nonGFPP), meshedFlexPowerBi.p i t) / 24 = 5 / 6
    rw [hFilt]
    simp [Fin.sum_univ_two, meshedFlexPowerBi]
    norm_num
  · rw [meshedFlexScheduleBi, BidirectionalGasSchedule.toTightened_base,
      totalLinepackCharge_apply, meshedPipelines_def,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h0 : ∀ e : Fin 3 × Fin 3,
        prevLinepack meshedFlexNetwork.gas.initLinepack meshedFlexGasBi.h e 0 = 26 :=
      fun e ↦ prevLinepack_zero _ _ e (by omega)
    have h1 : ∀ e : Fin 3 × Fin 3,
        prevLinepack meshedFlexNetwork.gas.initLinepack meshedFlexGasBi.h e 1 =
          meshedFlexGasBi.h e 0 :=
      fun e ↦ prevLinepack_succ _ _ e 0 (by omega)
    simp only [pipelineLinepackCharge_apply, Fin.sum_univ_two, linepackCharge_apply, h0, h1]
    norm_num [meshedFlexGasBi]
  · rw [meshedFlexScheduleBi, BidirectionalGasSchedule.toTightened_base,
      totalLinepackDischarge_apply, meshedPipelines_def,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h0 : ∀ e : Fin 3 × Fin 3,
        prevLinepack meshedFlexNetwork.gas.initLinepack meshedFlexGasBi.h e 0 = 26 :=
      fun e ↦ prevLinepack_zero _ _ e (by omega)
    have h1 : ∀ e : Fin 3 × Fin 3,
        prevLinepack meshedFlexNetwork.gas.initLinepack meshedFlexGasBi.h e 1 =
          meshedFlexGasBi.h e 0 :=
      fun e ↦ prevLinepack_succ _ _ e 0 (by omega)
    simp only [pipelineLinepackDischarge_apply, Fin.sum_univ_two, linepackDischarge_apply, h0, h1]
    norm_num [meshedFlexGasBi]

private lemma meshedFlex_uni_characterization
    {sp : PowerSchedule (Fin 2) (Fin 2) (Fin 1) 2}
    {sg : UnidirectionalGasSchedule (Fin 3) Unit 2}
    (hUni : IsApproxUniFeasible meshedFlexNetwork caseTaylorPoints 50 sp sg) :
    200 ≤ totalOperationalCost meshedFlexNetwork sp sg.g ∧
      gfppDemandShare meshedFlexNetwork sp = 0 ∧
      totalLinepackCharge meshedPipelines meshedFlexNetwork.gas.initLinepack sg.h = 0 ∧
      totalLinepackDischarge meshedPipelines meshedFlexNetwork.gas.initLinepack sg.h = 0 := by
  obtain ⟨hPow, hSP, _, hFlow, hLP, hBal, hTight, _⟩ :=
    (isApproxUniFeasible_iff _ _ _ _ _).mp hUni
  have hSumP0 := sum_bus_power_balance hPow
    (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 0
  have hSumP1 := sum_bus_power_balance hPow
    (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 1
  rw [isPowerFeasible_iff] at hPow
  rw [isSupplyPressureBounded_iff] at hSP
  rw [isFlowUni_iff] at hFlow
  rw [isLinepackUni_iff] at hLP
  rw [isTightenedUni_iff] at hTight
  have hPr13 : ∀ (m : Fin 3) (t : Fin 2), sg.pr m t = 13 := by
    intro m t
    have h2L : 13 ≤ sg.pr 2 t := (hSP.2 2 t).1
    have h0U : sg.pr 0 t ≤ 13 := (hSP.2 0 t).2
    have h10 : sg.pr 1 t ≤ sg.pr 0 t := hTight.1 (0, 1) (by decide) rfl t
    have h21 : sg.pr 2 t ≤ sg.pr 1 t := hTight.1 (1, 2) (by decide) rfl t
    match m with | 0 => linarith | 1 => linarith | 2 => linarith
  have hH26 : ∀ e ∈ meshedPipelines, ∀ t : Fin 2, sg.h e t = 26 := by
    intro e he t
    have hDef := hLP.1 e he t
    change sg.h e t = 2 * ((sg.pr e.1 t + sg.pr e.2 t) / 2) at hDef
    rw [hPr13 e.1 t, hPr13 e.2 t] at hDef; linarith
  have hPrev26 : ∀ e ∈ meshedPipelines, ∀ t : Fin 2,
      prevLinepack meshedFlexNetwork.gas.initLinepack sg.h e t = 26 := by
    intro e he t; fin_cases t
    · exact prevLinepack_zero _ _ e (by omega)
    · rw [prevLinepack_succ _ _ e 0 (by omega)]; exact hH26 e he 0
  have hQInZero : ∀ e ∈ meshedPipelines, ∀ t : Fin 2, sg.qIn e t = 0 := by
    intro e he t
    have hqZero : sg.q e t = 0 :=
      (tightenedUni_eq_zero_of_pr_eq
        ((isApproxUniFeasible_iff _ _ _ _ _).mp hUni).2.2.2.2.2.2.1 he rfl
        ((hPr13 e.1 t).trans (hPr13 e.2 t).symm)).1
    have hAvg := hFlow.2 e he t
    have hDyn := hLP.2.1 e he t
    rw [hH26 e he t, hPrev26 e he t] at hDyn
    linarith
  have hp0Zero : ∀ t : Fin 2, sp.p 0 t = 0 := by
    intro t
    have hB := (isGasBalanceUni_iff _ _ _).mp hBal 0 t
    rw [netPipelineOutflowUni_apply] at hB
    have hF1 : Finset.filter (fun e : Fin 3 × Fin 3 ↦ e.1 = 0) meshedPipelines =
        {(0, 1), (0, 2)} := by decide
    have hF2 : Finset.filter (fun e : Fin 3 × Fin 3 ↦ e.2 = 0) meshedPipelines = ∅ := by decide
    change (∑ k ∈ meshedFlexGasNetwork.suppsAtNode 0, sg.g k t) -
        (∑ i ∈ meshedFlexGasNetwork.gfppsAtNode 0, meshedFlexGasNetwork.convFactor i * sp.p i t) -
        ((∑ e ∈ meshedPipelines with e.1 = 0, sg.qIn e t) -
          ∑ e ∈ meshedPipelines with e.2 = 0, sg.qOut e t) =
      ∑ d ∈ meshedFlexGasNetwork.gLoadsAtNode 0, meshedFlexGasNetwork.gasDemand d t at hB
    rw [hF1, hF2, Finset.sum_pair (by decide), hQInZero (0, 1) (by decide) t,
      hQInZero (0, 2) (by decide) t] at hB
    simp only [meshedFlexGasNetwork, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
      Finset.sum_empty, Finset.sum_singleton, one_mul] at hB
    linarith
  simp only [Fin.sum_univ_two, meshedFlexNetwork, meshedFlexPowerNetwork, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, Finset.sum_singleton, Finset.sum_empty, add_zero, hp0Zero 0,
    hp0Zero 1] at hSumP0 hSumP1
  have hw0 := (hPow.2.1 0 0).2; have hw1 := (hPow.2.1 0 1).2
  change sp.w 0 0 ≤ 2 at hw0; change sp.w 0 1 ≤ 2 at hw1
  have hg0 := (hSP.1 () 0).1; have hg1 := (hSP.1 () 1).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    simp only [Fin.sum_univ_two, Finset.univ_unique, PUnit.default_eq_unit, meshedFlexNetwork,
      meshedFlexPowerNetwork, meshedFlexGasNetwork, Fin.isValue, Finset.sum_singleton, ↓reduceIte,
      one_mul]
    linarith
  · rw [gfppDemandShare_apply, totalGFPPGeneration_apply]
    have hFilt : Finset.univ.filter (fun i : Fin 2 ↦ i ∉ meshedFlexNetwork.power.nonGFPP) =
        {0} := by decide
    rw [hFilt]
    simp [Fin.sum_univ_two, hp0Zero 0, hp0Zero 1]
  · rw [totalLinepackCharge_apply]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [pipelineLinepackCharge_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [linepackCharge_apply, hH26 e he t, hPrev26 e he t, sub_self, max_self]
  · rw [totalLinepackDischarge_apply]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [pipelineLinepackDischarge_apply]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [linepackDischarge_apply, hH26 e he t, hPrev26 e he t, sub_self, max_self]

/-- Strict optimal operational cost reduction on the cyclic (`Connected ∧ ¬IsAcyclic`) meshed
network `meshedFlexNetwork`: both `approxUniCostSet` and `approxBiCostSet` are nonempty, the
optimal bidirectional MILP cost satisfies `20 ≤ sInf ≤ 24`, and the optimal unidirectional LP cost
equals `200`. -/
theorem meshedFlex_sInf_bi_lt_uni :
    (approxUniCostSet meshedFlexNetwork caseTaylorPoints 50).Nonempty ∧
      (approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50).Nonempty ∧
      20 ≤ sInf (approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50) ∧
      sInf (approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50) ≤ 24 ∧
      sInf (approxUniCostSet meshedFlexNetwork caseTaylorPoints 50) = 200 ∧
      sInf (approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50) <
        sInf (approxUniCostSet meshedFlexNetwork caseTaylorPoints 50) := by
  obtain ⟨hBiFeas, hBiCost, _, _, _⟩ := meshedFlex_bi_feasible
  have hPi65 : (6 / 5 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  let spU : PowerSchedule (Fin 2) (Fin 2) (Fin 1) 2 :=
    ⟨fun i t ↦ if i = 1 then (if t = 0 then 6 else 14) else 0,
      fun _ _ ↦ 2,
      fun n t ↦ if n = 0 then 0 else if t = 0 then -(2 / 5) else -(6 / 5),
      fun e t ↦
        if t = 0 then (if e = (0, 1) then 4 else if e = (1, 0) then -4 else 0)
        else (if e = (0, 1) then 12 else if e = (1, 0) then -12 else 0)⟩
  let sgU : UnidirectionalGasSchedule (Fin 3) Unit 2 :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 13, fun _ _ ↦ 26, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0⟩
  have hUniFeas : IsApproxUniFeasible meshedFlexNetwork caseTaylorPoints 50 spU sgU := by
    rw [isApproxUniFeasible_iff]
    refine ⟨?_, ?_, (isActiveCompressorBounded_iff _ _).mpr fun _ _ hGam ↦ (hGam rfl).elim,
      (isFlowUni_iff _ _).mpr ⟨fun _ _ _ ↦ by norm_num [sgU], fun _ _ _ ↦ by norm_num [sgU]⟩,
      ?_, ?_, (isTightenedUni_iff _ _ _).mpr ⟨fun _ _ _ _ ↦ by norm_num [sgU],
        fun _ _ _ _ ↦ by norm_num [sgU]⟩, ?_⟩
    · rw [isPowerFeasible_iff]
      refine ⟨fun i t ↦ by
            fin_cases i <;> fin_cases t <;>
              norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, spU],
          fun j t ↦ by
            fin_cases j; fin_cases t <;>
              norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, spU],
          fun e he t ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · fin_cases t <;> norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, spU]
            · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
                norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, spU],
          fun e he t ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · fin_cases t <;> norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, spU]
            · rw [Finset.mem_singleton.mp he']; fin_cases t <;>
                norm_num [meshedFlexNetwork, meshedFlexPowerNetwork, spU],
          fun n t ↦ by
            fin_cases n <;> fin_cases t <;>
              (dsimp only [spU]; split_ifs <;> exact ⟨by linarith, by linarith⟩),
          fun n hn _ ↦ by have hn0 : n = 0 := hn; subst hn0; simp [spU],
          fun n t ↦ by
            (fin_cases n <;> fin_cases t <;>
              simp [meshedFlexNetwork, meshedFlexPowerNetwork, spU, Finset.filter_insert,
                Finset.filter_singleton])
            all_goals norm_num⟩
    · rw [isSupplyPressureBounded_iff]
      exact ⟨fun _ _ ↦ by norm_num [meshedFlexNetwork, meshedFlexGasNetwork, sgU],
        fun m _ ↦ by fin_cases m <;> norm_num [meshedFlexNetwork, meshedFlexGasNetwork, sgU]⟩
    · rw [isLinepackUni_iff]
      refine ⟨fun _ _ _ ↦ by norm_num [meshedFlexNetwork, meshedFlexGasNetwork, sgU],
        fun _ _ t ↦ ?_, fun _ _ _ ↦ by norm_num [meshedFlexNetwork, meshedFlexGasNetwork, sgU]⟩
      fin_cases t
      · rw [prevLinepack_zero _ _ _ (by omega)]
        norm_num [meshedFlexNetwork, meshedFlexGasNetwork, sgU]
      · rw [prevLinepack_succ _ _ _ 0 (by omega)]
        norm_num [meshedFlexNetwork, meshedFlexGasNetwork, sgU]
    · rw [isGasBalanceUni_iff]
      intro m t; rw [netPipelineOutflowUni_apply]
      fin_cases m <;> fin_cases t <;>
        simp [meshedFlexNetwork, meshedFlexGasNetwork, spU, sgU]
    · rw [isWeymouthOuterUni_iff]
      intro e _ _ pt hpt _
      rw [(mem_caseTaylorPoints_iff e pt).mp hpt]
      change sgU.q _ _ ≤ weymouthTangentRHS 2 caseTaylorPoint _ _
      rw [weymouthTangentRHS_two_caseTaylorPoint]
      norm_num [sgU]
  have hMemUni : (200 : ℝ) ∈ approxUniCostSet meshedFlexNetwork caseTaylorPoints 50 :=
    ⟨spU, sgU, hUniFeas, by
      rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
      simp [Fin.sum_univ_two, meshedFlexNetwork, meshedFlexPowerNetwork, meshedFlexGasNetwork,
        spU, sgU]
      norm_num⟩
  have hMemBi : (24 : ℝ) ∈
      approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50 :=
    ⟨meshedFlexPowerBi, meshedFlexScheduleBi, hBiFeas, hBiCost⟩
  have hLowerUni : ∀ v ∈ approxUniCostSet meshedFlexNetwork caseTaylorPoints 50, 200 ≤ v :=
    fun _ ⟨_, _, hUni, hEq⟩ ↦ hEq ▸ (meshedFlex_uni_characterization hUni).1
  have hLowerBi :
      ∀ v ∈ approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50, 20 ≤ v := by
    rintro v ⟨sp, ts, hFeas, rfl⟩
    obtain ⟨hPow, _, _, _, hLP, hBal, _, _⟩ :=
      (isApproxBiFeasible_iff _ _ _ _ _ _).mp hFeas
    have hSumP0 := sum_bus_power_balance hPow
      (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 0
    have hSumP1 := sum_bus_power_balance hPow
      (fun n r ↦ by fin_cases n <;> fin_cases r <;> decide) (fun _ _ ↦ rfl) 1
    have hSumG0 := sum_node_gasBalanceBi hBal hLP ⟨0, by omega⟩
    have hSumG1 := sum_node_gasBalanceBi hBal hLP ⟨0 + 1, by omega⟩
    rw [isPowerFeasible_iff] at hPow; rw [isLinepackBi_iff] at hLP
    simp only [Fin.sum_univ_two, meshedFlexNetwork, meshedFlexPowerNetwork, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, Finset.sum_singleton, Finset.sum_empty, add_zero]
      at hSumP0 hSumP1
    simp only [Fin.sum_univ_three, meshedFlexNetwork, meshedFlexGasNetwork, Fin.isValue,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, one_ne_zero, ↓reduceIte,
      Finset.sum_empty, Finset.sum_singleton, one_mul, zero_sub, sub_zero] at hSumG0 hSumG1
    rw [meshedPipelines_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      prevLinepack_zero _ _ _ (by omega), prevLinepack_zero _ _ _ (by omega),
      prevLinepack_zero _ _ _ (by omega)] at hSumG0
    rw [meshedPipelines_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      prevLinepack_succ _ _ _ 0 (by omega), prevLinepack_succ _ _ _ 0 (by omega),
      prevLinepack_succ _ _ _ 0 (by omega)] at hSumG1
    change -sp.p 0 0 + 0 + ts.base.g () 0 =
      (ts.base.h (0, 1) 0 - 26) + ((ts.base.h (1, 2) 0 - 26) + (ts.base.h (0, 2) 0 - 26))
      at hSumG0
    change -sp.p 0 1 + 0 + ts.base.g () 1 =
      (ts.base.h (0, 1) 1 - ts.base.h (0, 1) 0) +
        ((ts.base.h (1, 2) 1 - ts.base.h (1, 2) 0) + (ts.base.h (0, 2) 1 - ts.base.h (0, 2) 0))
      at hSumG1
    have hTerm01 : 26 ≤ ts.base.h (0, 1) 1 := hLP.2.2 (0, 1) (by decide) (by omega)
    have hTerm12 : 26 ≤ ts.base.h (1, 2) 1 := hLP.2.2 (1, 2) (by decide) (by omega)
    have hTerm02 : 26 ≤ ts.base.h (0, 2) 1 := hLP.2.2 (0, 2) (by decide) (by omega)
    have hw0 := (hPow.2.1 0 0).2; have hw1 := (hPow.2.1 0 1).2
    change sp.w 0 0 ≤ 2 at hw0; change sp.w 0 1 ≤ 2 at hw1
    have hp10 := (hPow.1 1 0).1; have hp11 := (hPow.1 1 1).1
    rw [totalOperationalCost_apply, powerCost_apply, gasSupplyCost_apply]
    simp only [Fin.sum_univ_two, Finset.univ_unique, PUnit.default_eq_unit, meshedFlexNetwork,
      meshedFlexPowerNetwork, meshedFlexGasNetwork, Fin.isValue, Finset.sum_singleton, ↓reduceIte,
      one_mul]
    linarith
  have hBiGe : 20 ≤ sInf (approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50) :=
    le_csInf ⟨24, hMemBi⟩ hLowerBi
  have hBiLe : sInf (approxBiCostSet meshedFlexNetwork caseTaylorPoints caseTaylorPoints 50) ≤ 24 :=
    csInf_le ⟨20, hLowerBi⟩ hMemBi
  have hEqUni : sInf (approxUniCostSet meshedFlexNetwork caseTaylorPoints 50) = 200 :=
    le_antisymm (csInf_le ⟨200, hLowerUni⟩ hMemUni) (le_csInf ⟨200, hMemUni⟩ hLowerUni)
  exact ⟨⟨200, hMemUni⟩, ⟨24, hMemBi⟩, hBiGe, hBiLe, hEqUni, by linarith⟩

/-- Strict GFPP electricity demand share increase on the cyclic meshed network `meshedFlexNetwork`:
every unidirectional feasible schedule `(sp, sg)` achieves strictly lower `gfppDemandShare` (`0`)
than the bidirectional schedule `meshedFlexPowerBi` (`5 / 6`). -/
theorem meshedFlex_gfppShare_gt
    {sp : PowerSchedule (Fin 2) (Fin 2) (Fin 1) 2}
    {sg : UnidirectionalGasSchedule (Fin 3) Unit 2}
    (hUni : IsApproxUniFeasible meshedFlexNetwork caseTaylorPoints 50 sp sg) :
    gfppDemandShare meshedFlexNetwork sp <
      gfppDemandShare meshedFlexNetwork meshedFlexPowerBi := by
  rw [(meshedFlex_uni_characterization hUni).2.1, meshedFlex_bi_feasible.2.2.1]
  norm_num

/-- Strict network-wide linepack charging and discharging utilization theorem on the cyclic meshed
network `meshedFlexNetwork`: relative to **every** feasible unidirectional LP schedule `(sp, sg)`,
the bidirectional schedule `(meshedFlexPowerBi, meshedFlexScheduleBi)` simultaneously achieves
strictly lower total operational cost (`24 < 200 ≤ cost`), strictly greater network-wide cumulative
linepack charge (`0 < 6`), and strictly greater network-wide cumulative linepack discharge
(`0 < 2`). -/
theorem meshedFlex_linepack_utilization_gt
    {sp : PowerSchedule (Fin 2) (Fin 2) (Fin 1) 2}
    {sg : UnidirectionalGasSchedule (Fin 3) Unit 2}
    (hUni : IsApproxUniFeasible meshedFlexNetwork caseTaylorPoints 50 sp sg) :
    totalOperationalCost meshedFlexNetwork meshedFlexPowerBi meshedFlexScheduleBi.base.g <
        totalOperationalCost meshedFlexNetwork sp sg.g ∧
      totalLinepackCharge meshedPipelines meshedFlexNetwork.gas.initLinepack sg.h <
        totalLinepackCharge meshedPipelines meshedFlexNetwork.gas.initLinepack
          meshedFlexScheduleBi.base.h ∧
      totalLinepackDischarge meshedPipelines meshedFlexNetwork.gas.initLinepack sg.h <
        totalLinepackDischarge meshedPipelines meshedFlexNetwork.gas.initLinepack
          meshedFlexScheduleBi.base.h := by
  obtain ⟨_, hBiCost, _, hBiChg, hBiDis⟩ := meshedFlex_bi_feasible
  obtain ⟨hUniCost, _, hUniChg, hUniDis⟩ := meshedFlex_uni_characterization hUni
  exact ⟨by linarith, by linarith, by linarith⟩

end MeshedFlexibilityAndLinepack

end Papers.arxiv_2204_11246
