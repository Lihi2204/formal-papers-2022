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

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2207_11879.Network
public import Papers.arxiv_2207_11879.ScenarioGeneration

import Mathlib.Tactic.Linarith

/-!
# Robust Restricted Main Problem (R-RMP)

Formalization of Section 3.2 (`\label{subsec:main_problem}`, Eq. `\label{main_problem}`) of
Faiz, Vogiatzis, and Noor-E-Alam, *A Robust Optimization Framework for Two-Echelon Vehicle and UAV
Routing for Post-Disaster Humanitarian Logistics Operations* (`arXiv:2207.11879v1`).

## Main declarations

- **Decision variables and objective**:
  - `Papers.arxiv_2207_11879.MainProblemSolution`: first-echelon truck arc flows `x_{ij}`,
    second-echelon drone route assignments `z_p^{sℓ}`, unreached indicators `J_c`, satellite
    arrival times `T_s`, satellite idle durations `Δ_s`, community drone arrival times `T_{sc}^d`,
    per-scenario missed demands `R_c^ω`, and worst-case recourse epigraph variable `𝒴`.
  - `Papers.arxiv_2207_11879.mainObj`: objective `\label{obj}` minimizing
    `∑_{s ∈ S} ∑_{c ∈ C} F_c^T T_{sc}^d + ∑_{c ∈ C} F_c^R J_c + 𝒴`.
- **Linear constraint system (`\label{number_of_trucks}`--`\label{variable_restriction_last}`)**:
  - `Papers.arxiv_2207_11879.SatisfiesMainLinearConstraints`: the complete system of linear
    constraints (truck count `\label{number_of_trucks}`, flow preservation
    `\label{flow_preservation}`, big-$M$ truck timing `\label{timing1}`--`\label{timing2}`, drone
    dispatch `\label{number_of_drones}`--`\label{allowed_to_visit}`, truck idle
    `\label{time_for_truck}`, community visit-or-miss `\label{visited_or_not}`, community arrival
    timing `\label{time_for_community}`, recourse epigraph `\label{recourse_constraint}`,
    missed-demand balance `\label{missed_demand}`, and nonnegativity
    `\label{variable_restriction_first}`--`\label{variable_restriction_last}`).
  - `Papers.arxiv_2207_11879.IsFeasibleMain`: integer-feasible R-RMP (`x, z, J ∈ {0, 1}`).
  - `Papers.arxiv_2207_11879.IsRelaxedMain`: LP relaxation (`x, z, J ∈ [0, 1]`, Step 2).
  - `Papers.arxiv_2207_11879.IsRelaxFixStage1Main`,
    `Papers.arxiv_2207_11879.IsRelaxFixStage2Main`:
    two-stage Relax-and-Fix heuristic feasibility (Step 5: `x` binary / `z` relaxed, then
    `x` fixed / `z` binary).
  - `Papers.arxiv_2207_11879.toMixedBinaryProgram`: canonical bridge to
    `Optimization.MixedBinaryProgram` from
    `PaperLib.Optimization.IntegerProgramming.BlockFixing`.
- **Structural theorems**:
  - `Papers.arxiv_2207_11879.IsFeasibleMain.isRelaxedMain`: MIP feasibility implies LP-relaxation
    feasibility.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.isRelaxFixStage1Main`: MIP feasibility implies Stage-1
    Relax-and-Fix feasibility.
  - `Papers.arxiv_2207_11879.IsRelaxFixStage2Main.isFeasibleMain`: Stage-2 Relax-and-Fix
    feasibility implies full MIP feasibility.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.mainObj_nonneg`: nonnegativity of `mainObj` under
    nonnegative cost parameters.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.recourse_ge_innerRecourseValue`: for every active
    scenario `ω ∈ Ω'`, the recourse epigraph `𝒴` dominates `innerRecourseValue F^D (Q^ω)
    (delivered^ω)`.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.idleTime_ge_routeDuration`: whenever drone `ℓ` at
    satellite `s` flies route `p` (`z_p^{sℓ} = 1`), the truck idle time satisfies `Π_{sp}^d ≤ Δ_s`.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.truckTiming_eq_of_arc_used`: whenever truck arc
    `(i, j)` is used (`x_{ij} = 1`), `T_j = T_i + Δ_i + τ_{ij}^t`.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.visit_sum_eq_one_sub_J`: by `\label{visited_or_not}`
    and `J_c ∈ {0, 1}`, each community `c ∈ C` is visited at most once across `(s, ℓ, p)`.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.extendRoutes`: enlarging the restricted route pools
    `V_s ⊆ V_s'` extends every feasible solution (zero-padded on new routes) with identical
    objective value, so column generation can only decrease or preserve the R-RMP optimum.
  - `Papers.arxiv_2207_11879.IsFeasibleMain.of_scenarios_subset`: enlarging the active scenario
    set `Ω'_1 ⊆ Ω'_2` restricts the feasible set, so adding violated scenarios in C&CG can only
    increase or preserve the R-RMP lower bound.
  - `Papers.arxiv_2207_11879.trivialUnreachedSolution`,
    `Papers.arxiv_2207_11879.isFeasibleMain_trivialUnreached`: complete recourse — leaving every
    community unreached (`x = 0, z = 0, J = 1`) is always MIP-feasible, guaranteeing
    nonemptiness of R-RMP for every scenario subset `Ω'`.
- **Dual multipliers (`Section 3.2`, line 792) and LP weak duality**:
  - `Papers.arxiv_2207_11879.MainDualVars`: the dual multipliers
    `(θ_s, φ_{sℓ}, ρ_{sℓ}, ξ_c, α_{sc}, β_c^ω)` of constraints
    `\label{number_of_drones}`--`\label{missed_demand}`.
  - `Papers.arxiv_2207_11879.routeReducedCost`: exact column reduced cost of a route variable
    `z_p^{sℓ}` induced by `MainDualVars`, connecting R-RMP to the Section 3.3 pricing
    subproblem.

## Source correspondence

Corresponds to `Paper.tex`, Section 3.2
(`\label{subsec:main_problem}`, Eq. `\label{main_problem}`, lines 739--793).

## Formalization Notes

Documents the literal index `x_{ij}` (free index `i`) in Eq. `\label{number_of_trucks}` (line 756,
intended `x_{0j}`, witnessed by `exists_literal_number_of_trucks_free_index_gap`), the cyclic
return-arc timing wrap-around in `\label{timing1}`--`\label{timing2}` (lines 760--762, witnessed by
`not_feasible_truck_return_under_literal_all_arc_timing`), and the route-vs-drone index
`\overline{t}_c^{sℓ}` vs. `\overline{t}_c^{sp}` in Eq. `\label{time_for_community}` (line 772);
see `README.md#formalization-notes`.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2207_11879

section MainProblemCore

/-- Decision variables of the Robust Restricted Main Problem (R-RMP, Section 3.2, lines 742--746):
truck arc variables `x`, drone route assignments `z`, unreached indicators `J`, truck arrival
times `T`, truck idle times `Δ`, community arrival times `Td`, scenario missed deliveries `R`,
and recourse epigraph variable `Y`. -/
@[ext]
structure MainProblemSolution (S C Ω : Type*) (D : S → Type*) (P : S → Type*) where
  /-- First-echelon truck routing variable `x_{ij}`. -/
  x : NetworkNode S C → NetworkNode S C → ℝ
  /-- Second-echelon drone routing variable `z_p^{sℓ}`. -/
  z : (s : S) → D s → P s → ℝ
  /-- Indicator `J_c` equal to `1` if community `c` is not reached by any drone. -/
  J : C → ℝ
  /-- Truck arrival time `T_i` at node `i ∈ V` (with `T_0 = 0`, `Δ_0 = 0` at depot). -/
  T : NetworkNode S C → ℝ
  /-- Truck idle duration `Δ_i` at node `i ∈ V` (with `Δ_0 = 0` at depot). -/
  delta : NetworkNode S C → ℝ
  /-- Elapsed time `T_{sc}^d` until community `c` is reached by a drone from satellite `s`. -/
  Td : S → C → ℝ
  /-- Missed delivery quantity `R_c^ω` at community `c` under scenario `ω`. -/
  R : Ω → C → ℝ
  /-- Artificial recourse cost variable `𝒴`. -/
  Y : ℝ

/-- Objective function `\label{obj}` (line 754) of R-RMP:
`∑_{s ∈ S} ∑_{c ∈ C} F_c^T T_{sc}^d + ∑_{c ∈ C} F_c^R J_c + 𝒴`. -/
def mainObj {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
    {D : S → Type*} {P : S → Type*}
    (inst : Instance S C A) (sol : MainProblemSolution S C Ω D P) : ℝ :=
  (∑ s : S, ∑ c : C, inst.delayCost c * sol.Td s c) +
    (∑ c : C, inst.unreachedCost c * sol.J c) +
    sol.Y

lemma mainObj_def {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
    {D : S → Type*} {P : S → Type*}
    (inst : Instance S C A) (sol : MainProblemSolution S C Ω D P) :
    mainObj inst sol =
      (∑ s : S, ∑ c : C, inst.delayCost c * sol.Td s c) +
        (∑ c : C, inst.unreachedCost c * sol.J c) +
        sol.Y := rfl

/-- Total quantity delivered to community `c` under scenario `ω` by a main-problem route
assignment `sol.z`. -/
def mainDelivered {S C Ω : Type*} [Fintype S] {D : S → Type*} [∀ s, Fintype (D s)]
    {P : S → Type*} [∀ s, Fintype (P s)]
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) (ω : Ω) (c : C) : ℝ :=
  ∑ s : S, ∑ l : D s, ∑ p : P s, sol.z s l p * (routes s p).delivery ω c

lemma mainDelivered_def {S C Ω : Type*} [Fintype S] {D : S → Type*} [∀ s, Fintype (D s)]
    {P : S → Type*} [∀ s, Fintype (P s)]
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) (ω : Ω) (c : C) :
    mainDelivered routes sol ω c =
      ∑ s : S, ∑ l : D s, ∑ p : P s, sol.z s l p * (routes s p).delivery ω c := rfl

end MainProblemCore

section MainProblem

variable {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
variable {D : S → Type*} [∀ s, Fintype (D s)]
variable {P : S → Type*} [∀ s, Fintype (P s)]

/-- Linear constraints `\label{number_of_trucks}`--`\label{variable_restriction_last}` of R-RMP
(before imposing binary integrality vs. `[0, 1]` relaxation on `x, z, J`).
- `scenarios : Finset Ω` is the active scenario set `\Omega'`.
- `demand : Ω → C → ℝ` gives `Q_c^ω` for each scenario `ω ∈ Ω'`.
- `routes : ∀ s, P s → DroneRoute C Ω` gives the restricted route pool `V_s`. -/
def SatisfiesMainLinearConstraints [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) : Prop :=
  -- (1b) `\label{number_of_trucks}`: max trucks departing depot 0
  (∑ j : NetworkNode S C with (depotNode, j) ∈ inst.truckArcs, sol.x depotNode j ≤ inst.maxTrucks) ∧
  -- (1c) `\label{flow_preservation}`: truck flow conservation at non-depot nodes
  (∀ i : NetworkNode S C, i ≠ depotNode →
    (∑ j : NetworkNode S C with (i, j) ∈ inst.truckArcs, sol.x i j) -
      (∑ j : NetworkNode S C with (j, i) ∈ inst.truckArcs, sol.x j i) = 0) ∧
  -- (1d) `\label{timing1}` & (1e) `\label{timing2}`: big-M truck arrival timing on arcs
  -- entering non-depot nodes (j ≠ 0, avoiding cyclic wrap-around to T_0 = 0 on return to depot)
  (∀ e ∈ inst.truckArcs, e.2 ≠ depotNode →
    sol.T e.1 + sol.delta e.1 + inst.truckTime e.1 e.2 - inst.bigM * (1 - sol.x e.1 e.2) ≤
      sol.T e.2 ∧
    sol.T e.2 ≤
      sol.T e.1 + sol.delta e.1 + inst.truckTime e.1 e.2 + inst.bigM * (1 - sol.x e.1 e.2)) ∧
  -- (1f) `\label{number_of_drones}`: total drones dispatched at satellite s
  (∀ s : S,
    (∑ l : D s, ∑ p : P s, sol.z s l p) -
      inst.maxDronesPerTruck *
        (∑ i : NetworkNode S C with (i, satNode s) ∈ inst.truckArcs, sol.x i (satNode s)) ≤ 0) ∧
  -- (1g) `\label{allowed_to_visit}`: at most one route per drone, only if truck visits s
  (∀ (s : S) (l : D s),
    (∑ p : P s, sol.z s l p) -
      (∑ i : NetworkNode S C with (i, satNode s) ∈ inst.truckArcs, sol.x i (satNode s)) ≤ 0) ∧
  -- (1h) `\label{time_for_truck}`: truck idle time bounds every deployed drone's duration
  (∀ (s : S) (l : D s),
    (∑ p : P s, (routes s p).duration * sol.z s l p) - sol.delta (satNode s) ≤ 0) ∧
  -- (1i) `\label{visited_or_not}`: each community visited or marked unreached
  (∀ c : C,
    (∑ s : S, ∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p) + sol.J c = 1) ∧
  -- (1j) `\label{time_for_community}`: community arrival time via big-M
  (∀ (s : S) (c : C), c ∈ inst.reachComm s →
    sol.T (satNode s) +
      (∑ l : D s, ∑ p : P s, (routes s p).visitTime c * sol.z s l p) -
      inst.bigM * (1 - ∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p) ≤
      sol.Td s c) ∧
  -- (1k) `\label{recourse_constraint}`: recourse epigraph over active scenarios Ω'
  (∀ ω ∈ scenarios, ∑ c : C, inst.shortageCost c * sol.R ω c ≤ sol.Y) ∧
  -- (1l) `\label{missed_demand}`: demand satisfaction or missed demand under each ω ∈ Ω'
  (∀ ω ∈ scenarios, ∀ c : C,
    demand ω c ≤ mainDelivered routes sol ω c + sol.R ω c) ∧
  -- (1m)--(1t) continuous nonnegativity and depot time normalization
  sol.T depotNode = 0 ∧
  sol.delta depotNode = 0 ∧
  (∀ i : NetworkNode S C, 0 ≤ sol.T i) ∧
  (∀ i : NetworkNode S C, 0 ≤ sol.delta i) ∧
  (∀ (s : S) (c : C), 0 ≤ sol.Td s c) ∧
  (∀ (ω : Ω) (c : C), 0 ≤ sol.R ω c) ∧
  0 ≤ sol.Y

/-- Full mixed-integer feasibility for R-RMP (`\label{main_problem}`, Section 3.2):
linear constraints plus binary restrictions `x_{ij}, z_p^{sℓ}, J_c ∈ {0, 1}`. -/
def IsFeasibleMain [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) : Prop :=
  SatisfiesMainLinearConstraints inst scenarios demand routes sol ∧
    (∀ e ∈ inst.truckArcs, IsBinary (sol.x e.1 e.2)) ∧
    (∀ (s : S) (l : D s) (p : P s), IsBinary (sol.z s l p)) ∧
    (∀ c : C, IsBinary (sol.J c))

/-- LP-relaxation feasibility for R-RMP (Step 2 of Section 3.5): linear constraints plus
unit-interval bounds `x_{ij}, z_p^{sℓ}, J_c ∈ [0, 1]`. -/
def IsRelaxedMain [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) : Prop :=
  SatisfiesMainLinearConstraints inst scenarios demand routes sol ∧
    (∀ e ∈ inst.truckArcs, 0 ≤ sol.x e.1 e.2 ∧ sol.x e.1 e.2 ≤ 1) ∧
    (∀ (s : S) (l : D s) (p : P s), 0 ≤ sol.z s l p ∧ sol.z s l p ≤ 1) ∧
    (∀ c : C, 0 ≤ sol.J c ∧ sol.J c ≤ 1)

/-- Stage-1 Relax-and-Fix feasibility (Step 5, line 907): truck routes `x` are binary, while
drone route variables `z` and unreached indicators `J` are relaxed to `[0, 1]`. -/
def IsRelaxFixStage1Main [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) : Prop :=
  SatisfiesMainLinearConstraints inst scenarios demand routes sol ∧
    (∀ e ∈ inst.truckArcs, IsBinary (sol.x e.1 e.2)) ∧
    (∀ (s : S) (l : D s) (p : P s), 0 ≤ sol.z s l p ∧ sol.z s l p ≤ 1) ∧
    (∀ c : C, 0 ≤ sol.J c ∧ sol.J c ≤ 1)

/-- Stage-2 Relax-and-Fix feasibility (Step 5, line 907): truck routes `x` are fixed to the
Stage-1 binary solution `xFixed`, and integrality is restored on `z` and `J`. -/
def IsRelaxFixStage2Main [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (xFixed : NetworkNode S C → NetworkNode S C → ℝ)
    (sol : MainProblemSolution S C Ω D P) : Prop :=
  IsFeasibleMain inst scenarios demand routes sol ∧
    ∀ e ∈ inst.truckArcs, sol.x e.1 e.2 = xFixed e.1 e.2

/-- Every MIP-feasible R-RMP solution is feasible for the Stage-1 Relax-and-Fix subproblem. -/
theorem IsFeasibleMain.isRelaxFixStage1Main [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (h : IsFeasibleMain inst scenarios demand routes sol) :
    IsRelaxFixStage1Main inst scenarios demand routes sol :=
  ⟨h.1, h.2.1, fun s l p ↦ (h.2.2.1 s l p).mem_Icc, fun c ↦ (h.2.2.2 c).mem_Icc⟩

/-- Every Stage-1 Relax-and-Fix solution is feasible for the full LP relaxation of R-RMP. -/
theorem IsRelaxFixStage1Main.isRelaxedMain [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (h : IsRelaxFixStage1Main inst scenarios demand routes sol) :
    IsRelaxedMain inst scenarios demand routes sol :=
  ⟨h.1, fun e he ↦ (h.2.1 e he).mem_Icc, h.2.2.1, h.2.2.2⟩

/-- Every MIP-feasible R-RMP solution is feasible for the LP relaxation of R-RMP. -/
theorem IsFeasibleMain.isRelaxedMain [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (h : IsFeasibleMain inst scenarios demand routes sol) :
    IsRelaxedMain inst scenarios demand routes sol :=
  h.isRelaxFixStage1Main.isRelaxedMain

/-- Every Stage-2 Relax-and-Fix solution is MIP-feasible for R-RMP. -/
theorem IsRelaxFixStage2Main.isFeasibleMain [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {xFixed : NetworkNode S C → NetworkNode S C → ℝ}
    {sol : MainProblemSolution S C Ω D P}
    (h : IsRelaxFixStage2Main inst scenarios demand routes xFixed sol) :
    IsFeasibleMain inst scenarios demand routes sol :=
  h.1

/-- Under nonnegative cost parameters, the R-RMP objective is nonnegative on every LP-relaxed
(hence every MIP-feasible) solution. -/
theorem IsRelaxedMain.mainObj_nonneg [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (hDelay : ∀ c, 0 ≤ inst.delayCost c)
    (hUnreach : ∀ c, 0 ≤ inst.unreachedCost c)
    (h : IsRelaxedMain inst scenarios demand routes sol) :
    0 ≤ mainObj inst sol := by
  rw [mainObj_def]
  have hTd : 0 ≤ ∑ s : S, ∑ c : C, inst.delayCost c * sol.Td s c :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg (hDelay c) (h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c)
  have hJ : 0 ≤ ∑ c : C, inst.unreachedCost c * sol.J c :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hUnreach c) (h.2.2.2 c).1
  have hY : 0 ≤ sol.Y := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  linarith

/-- Whenever a truck arc `(i, j) ∈ E^t` entering a non-depot node (`j ≠ depotNode`) is traversed
(`x_{ij} = 1`), the big-$M$ timing constraints `\label{timing1}` and `\label{timing2}` force exact
arrival time `T_j = T_i + Δ_i + τ_{ij}^t`. -/
theorem SatisfiesMainLinearConstraints.truckTiming_eq_of_arc_used [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (h : SatisfiesMainLinearConstraints inst scenarios demand routes sol)
    {e : NetworkNode S C × NetworkNode S C} (he : e ∈ inst.truckArcs)
    (hNeDepot : e.2 ≠ depotNode) (hx : sol.x e.1 e.2 = 1) :
    sol.T e.2 = sol.T e.1 + sol.delta e.1 + inst.truckTime e.1 e.2 := by
  have ⟨h1, h2⟩ := h.2.2.1 e he hNeDepot
  rw [hx] at h1 h2
  linarith

/-- Whenever drone `ℓ ∈ D_s` is assigned route `p` (`z_p^{sℓ} = 1`) and all route durations are
nonnegative, constraint `\label{time_for_truck}` forces the truck idle time `Δ_s` at satellite `s`
to be at least `Π_{sp}^d`. -/
theorem IsFeasibleMain.idleTime_ge_routeDuration [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (hDur : ∀ (s : S) (p : P s), 0 ≤ (routes s p).duration)
    (h : IsFeasibleMain inst scenarios demand routes sol)
    {s : S} {l : D s} {p : P s} (hz : sol.z s l p = 1) :
    (routes s p).duration ≤ sol.delta (satNode s) := by
  have hBound := h.1.2.2.2.2.2.1 s l
  have hSingle : (routes s p).duration * sol.z s l p ≤
      ∑ q : P s, (routes s q).duration * sol.z s l q := by
    refine Finset.single_le_sum (f := fun q ↦ (routes s q).duration * sol.z s l q)
      (fun q _ ↦ mul_nonneg (hDur s q) (h.2.2.1 s l q).nonneg) (Finset.mem_univ p)
  rw [hz, mul_one] at hSingle
  linarith

/-- On every MIP-feasible solution, constraint `\label{visited_or_not}` together with `J_c ∈ {0, 1}`
guarantees that each community `c ∈ C` is visited at most once across all satellites, drones, and
routes, and is visited exactly once iff `J_c = 0`. -/
theorem IsFeasibleMain.visit_sum_eq_one_sub_J [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (h : IsFeasibleMain inst scenarios demand routes sol) (c : C) :
    (∑ s : S, ∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p) = 1 - sol.J c ∧
      (∑ s : S, ∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p) ≤ 1 := by
  have hEq := h.1.2.2.2.2.2.2.1 c
  have hJ0 := (h.2.2.2 c).nonneg
  exact ⟨by linarith, by linarith⟩

/-- Recourse lower bound: for every active scenario `ω ∈ Ω'`, the epigraph variable `𝒴` in any
feasible R-RMP solution is at least the optimal inner recourse cost
`innerRecourseValue F^D (Q^ω) (mainDelivered routes sol ω)`. -/
theorem SatisfiesMainLinearConstraints.recourse_ge_innerRecourseValue
    [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω} {sol : MainProblemSolution S C Ω D P}
    (hF : ∀ c, 0 ≤ inst.shortageCost c)
    (h : SatisfiesMainLinearConstraints inst scenarios demand routes sol)
    {ω : Ω} (hω : ω ∈ scenarios) :
    innerRecourseValue inst.shortageCost (demand ω) (mainDelivered routes sol ω) ≤ sol.Y := by
  have hRfeas :
      IsInnerRecourseFeasible (demand ω) (mainDelivered routes sol ω) (sol.R ω) := by
    intro c
    exact ⟨by rw [add_comm]; exact h.2.2.2.2.2.2.2.2.2.1 ω hω c,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ω c⟩
  exact (innerRecourseValue_le_of_feasible hF hRfeas).trans
    (h.2.2.2.2.2.2.2.2.1 ω hω)

/-- Complete recourse (nonemptiness of R-RMP): leaving all communities unreached (`x = 0, z = 0,
J = 1`, `R_c^ω = max(Q_c^ω, 0)`, `𝒴 = max_{ω ∈ Ω'} ∑_c F_c^D max(Q_c^ω, 0)`) is always
MIP-feasible whenever `0 ≤ m^t`, `0 ≤ M`, and `0 ≤ F_c^D`. -/
noncomputable def trivialUnreachedSolution (inst : Instance S C A) (scenarios : Finset Ω)
    (demand : Ω → C → ℝ) : MainProblemSolution S C Ω D P where
  x := fun _ _ ↦ 0
  z := fun _ _ _ ↦ 0
  J := fun _ ↦ 1
  T := fun _ ↦ 0
  delta := fun _ ↦ 0
  Td := fun _ _ ↦ 0
  R := fun ω c ↦ max (demand ω c) 0
  Y := if h : scenarios.Nonempty then
      scenarios.sup' h fun ω ↦ ∑ c : C, inst.shortageCost c * max (demand ω c) 0
    else 0

/-- Complete-recourse feasibility theorem: `trivialUnreachedSolution` is MIP-feasible for R-RMP
under basic parameter nonnegativity (`0 ≤ m^t`, `0 ≤ M`, `0 ≤ τ^t`, `0 ≤ F^D`, and `τ^t ≤ M`
on truck arcs). -/
theorem isFeasibleMain_trivialUnreached [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (hMt : 0 ≤ inst.maxTrucks)
    (hM : 0 ≤ inst.bigM)
    (hTruckLeM : ∀ e ∈ inst.truckArcs, inst.truckTime e.1 e.2 ≤ inst.bigM ∧
      -inst.bigM ≤ inst.truckTime e.1 e.2)
    (hF : ∀ c : C, 0 ≤ inst.shortageCost c) :
    IsFeasibleMain inst scenarios demand routes
      (trivialUnreachedSolution (D := D) (P := P) inst scenarios demand) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_max_right _ _, ?_⟩,
    fun _ _ ↦ isBinary_zero, fun _ _ _ ↦ isBinary_zero, fun _ ↦ isBinary_one⟩
  · simpa [trivialUnreachedSolution] using hMt
  · intro i _; simp [trivialUnreachedSolution]
  · intro e he _
    have ⟨h1, h2⟩ := hTruckLeM e he
    simp only [trivialUnreachedSolution]
    exact ⟨by linarith, by linarith⟩
  · intro s; simp [trivialUnreachedSolution]
  · intro s l; simp [trivialUnreachedSolution]
  · intro s l; simp [trivialUnreachedSolution]
  · intro c; simp [trivialUnreachedSolution]
  · intro s c _
    simp only [trivialUnreachedSolution, mul_zero, Finset.sum_const_zero, add_zero,
      sub_zero, mul_one]
    linarith
  · intro ω hω
    have hNe : scenarios.Nonempty := ⟨ω, hω⟩
    dsimp only [trivialUnreachedSolution]
    split_ifs
    exact Finset.le_sup' (f := fun ω' ↦ ∑ c : C, inst.shortageCost c * max (demand ω' c) 0) hω
  · intro ω _ c
    simp only [trivialUnreachedSolution, mainDelivered, zero_mul, Finset.sum_const_zero, zero_add]
    exact le_max_left _ _
  · dsimp only [trivialUnreachedSolution]
    split_ifs with hNe
    · obtain ⟨ω₀, hω₀⟩ := hNe
      refine le_trans ?_
        (Finset.le_sup' (f := fun ω' ↦ ∑ c : C, inst.shortageCost c * max (demand ω' c) 0) hω₀)
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hF c) (le_max_right _ _)
    · exact le_rfl

/-- Scenario monotonicity (C&CG cut tightening): enlarging the active scenario set
`scenarios₁ ⊆ scenarios₂` preserves `IsFeasibleMain` in the reverse direction, so adding new
worst-case scenarios restricts the feasible set and can only increase the R-RMP optimum. -/
theorem IsFeasibleMain.of_scenarios_subset [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios₁ scenarios₂ : Finset Ω} (hSub : scenarios₁ ⊆ scenarios₂)
    {demand : Ω → C → ℝ} {routes : ∀ s : S, P s → DroneRoute C Ω}
    {sol : MainProblemSolution S C Ω D P}
    (h : IsFeasibleMain inst scenarios₂ demand routes sol) :
    IsFeasibleMain inst scenarios₁ demand routes sol := by
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hbin⟩
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8,
    fun ω hω ↦ h9 ω (hSub hω),
    fun ω hω c ↦ h10 ω (hSub hω) c, h11⟩, hbin⟩

/-- Column-generation extension: extending each satellite's route pool from `P s` to `P s ⊕ Q s`
embeds any feasible R-RMP solution (by setting `z = 0` on newly added routes) into a feasible
solution of the enlarged R-RMP with identical objective value. -/
def MainProblemSolution.extendRoutes {Q : S → Type*}
    (sol : MainProblemSolution S C Ω D P) :
    MainProblemSolution S C Ω D (fun s ↦ P s ⊕ Q s) where
  x := sol.x
  z := fun s l pq ↦ match pq with
    | Sum.inl p => sol.z s l p
    | Sum.inr _ => 0
  J := sol.J
  T := sol.T
  delta := sol.delta
  Td := sol.Td
  R := sol.R
  Y := sol.Y

end MainProblem

section MainProblemExtendAndDuals

variable {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
variable {D : S → Type*} {P : S → Type*}

/-- Extending the route pools preserves the R-RMP objective identically. -/
lemma mainObj_extendRoutes {Q : S → Type*} (inst : Instance S C A)
    (sol : MainProblemSolution S C Ω D P) :
    mainObj inst (sol.extendRoutes (Q := Q)) = mainObj inst sol := rfl

section ExtendFeasible
variable [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]

/-- Extending the route pools via zero-padding preserves MIP feasibility (`IsFeasibleMain`). -/
theorem IsFeasibleMain.extendRoutes [DecidableEq S] [DecidableEq C]
    {Q : S → Type*} [∀ s, Fintype (Q s)]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {newRoutes : ∀ s : S, Q s → DroneRoute C Ω}
    {sol : MainProblemSolution S C Ω D P}
    (h : IsFeasibleMain inst scenarios demand routes sol) :
    IsFeasibleMain inst scenarios demand
      (fun s ↦ Sum.elim (routes s) (newRoutes s))
      (sol.extendRoutes (Q := Q)) := by
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hbinX, hbinZ, hbinJ⟩
  refine ⟨⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, h9, ?_, h11⟩, hbinX, ?_, hbinJ⟩
  · intro s
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h4 s
  · intro s l
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h5 s l
  · intro s l
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h6 s l
  · intro c
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h7 c
  · intro s c hc
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h8 s c hc
  · intro ω hω c
    simpa [MainProblemSolution.extendRoutes, mainDelivered, Fintype.sum_sum_type] using h10 ω hω c
  · intro s l pq
    cases pq with
    | inl p => exact hbinZ s l p
    | inr _ => exact isBinary_zero

/-- Extending the route pools via zero-padding also preserves LP-relaxation feasibility
(`IsRelaxedMain`). -/
theorem IsRelaxedMain.extendRoutes [DecidableEq S] [DecidableEq C]
    {Q : S → Type*} [∀ s, Fintype (Q s)]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {newRoutes : ∀ s : S, Q s → DroneRoute C Ω}
    {sol : MainProblemSolution S C Ω D P}
    (h : IsRelaxedMain inst scenarios demand routes sol) :
    IsRelaxedMain inst scenarios demand
      (fun s ↦ Sum.elim (routes s) (newRoutes s))
      (sol.extendRoutes (Q := Q)) := by
  rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hboxX, hboxZ, hboxJ⟩
  refine ⟨⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, h9, ?_, h11⟩, hboxX, ?_, hboxJ⟩
  · intro s
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h4 s
  · intro s l
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h5 s l
  · intro s l
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h6 s l
  · intro c
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h7 c
  · intro s c hc
    simpa [MainProblemSolution.extendRoutes, Fintype.sum_sum_type] using h8 s c hc
  · intro ω hω c
    simpa [MainProblemSolution.extendRoutes, mainDelivered, Fintype.sum_sum_type] using h10 ω hω c
  · intro s l pq
    cases pq with
    | inl p => exact hboxZ s l p
    | inr _ => exact ⟨le_rfl, zero_le_one⟩

end ExtendFeasible

/-! ### Dual Variables of R-RMP (Section 3.2, line 792) and Column Reduced Cost -/

/-- Dual variables of the R-RMP LP relaxation associated with the constraints containing `z_p^{sℓ}`
(Section 3.2, line 792):
- `theta s` (`θ_s`) for `\label{number_of_drones}` (`≤ 0`, so `θ_s ≤ 0` in minimization),
- `phi s l` (`φ_{sℓ}`) for `\label{allowed_to_visit}` (`≤ 0`, so `φ_{sℓ} ≤ 0`),
- `rho s l` (`ρ_{sℓ}`) for `\label{time_for_truck}` (`≤ 0`, so `ρ_{sℓ} ≤ 0`),
- `xi c` (`ξ_c`) for `\label{visited_or_not}` (`= 1`, unrestricted sign),
- `alpha s c` (`α_{sc}`) for `\label{time_for_community}` (`≤ 0`, so `α_{sc} ≤ 0`),
- `beta ω c` (`β_c^ω`) for `\label{missed_demand}` (`≥ Q_c^ω`, so `β_c^ω ≥ 0`). -/
@[ext]
structure MainDualVars (S C Ω : Type*) (D : S → Type*) where
  /-- Dual variable `θ_s` for `\label{number_of_drones}`. -/
  theta : S → ℝ
  /-- Dual variable `φ_{sℓ}` for `\label{allowed_to_visit}`. -/
  phi : (s : S) → D s → ℝ
  /-- Dual variable `ρ_{sℓ}` for `\label{time_for_truck}`. -/
  rho : (s : S) → D s → ℝ
  /-- Dual variable `ξ_c` for `\label{visited_or_not}`. -/
  xi : C → ℝ
  /-- Dual variable `α_{sc}` for `\label{time_for_community}`. -/
  alpha : S → C → ℝ
  /-- Dual variable `β_c^ω` for `\label{missed_demand}`. -/
  beta : Ω → C → ℝ

/-- Exact column reduced cost of route `r : DroneRoute C Ω` for satellite `s` and drone `ℓ`
with respect to R-RMP dual multipliers `duals` (matching Section 3.3, line 799):
`RC_{sℓ}(r) = -θ_s - φ_{sℓ} - ρ_{sℓ} Π^d(r) - ∑_{c ∈ C_s} ξ_c b_c(r)
  - ∑_{c ∈ C_s} α_{sc} (\overline{t}_c(r) + M b_c(r))
  - ∑_{ω ∈ Ω'} ∑_{c ∈ C_s} β_c^ω d_c^ω(r)`.

Under standard LP sign conventions for minimizing `cᵀ z` subject to `A z ≥ b` (with constraint
multipliers `λ` matching the paper's signs), `routeReducedCost` equals `0 - (column · duals)`. -/
def routeReducedCost (inst : Instance S C A) (scenarios : Finset Ω)
    (duals : MainDualVars S C Ω D) (s : S) (l : D s) (r : DroneRoute C Ω) : ℝ :=
  -duals.theta s - duals.phi s l - duals.rho s l * r.duration -
    (∑ c ∈ inst.reachComm s, duals.xi c * r.visitInd c) -
    (∑ c ∈ inst.reachComm s, duals.alpha s c * (r.visitTime c + inst.bigM * r.visitInd c)) -
    (∑ ω ∈ scenarios, ∑ c ∈ inst.reachComm s, duals.beta ω c * r.delivery ω c)

lemma routeReducedCost_def (inst : Instance S C A) (scenarios : Finset Ω)
    (duals : MainDualVars S C Ω D) (s : S) (l : D s) (r : DroneRoute C Ω) :
    routeReducedCost inst scenarios duals s l r =
      -duals.theta s - duals.phi s l - duals.rho s l * r.duration -
        (∑ c ∈ inst.reachComm s, duals.xi c * r.visitInd c) -
        (∑ c ∈ inst.reachComm s, duals.alpha s c * (r.visitTime c + inst.bigM * r.visitInd c)) -
        (∑ ω ∈ scenarios, ∑ c ∈ inst.reachComm s, duals.beta ω c * r.delivery ω c) := rfl

/-- Column-generation Lagrangian identity: for any route pool `routes`, any R-RMP solution `sol`,
and any dual vector `duals`, summing `z_p^{sℓ} * routeReducedCost` over `(s, ℓ, p)` equals the
negative weighted combination of the `z`-terms across constraints `\label{number_of_drones}`--
`\label{missed_demand}` (assuming each route in `V_s` only visits and delivers to `C_s`). -/
theorem sum_z_mul_routeReducedCost [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    (inst : Instance S C A) (scenarios : Finset Ω)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (hSupportVisit : ∀ (s : S) (p : P s) (c : C),
      c ∉ inst.reachComm s → (routes s p).visitInd c = 0)
    (hSupportDeliv : ∀ (s : S) (p : P s) (ω : Ω) (c : C),
      c ∉ inst.reachComm s → (routes s p).delivery ω c = 0)
    (duals : MainDualVars S C Ω D) (sol : MainProblemSolution S C Ω D P) :
    (∑ s : S, ∑ l : D s, ∑ p : P s,
      sol.z s l p * routeReducedCost inst scenarios duals s l (routes s p)) =
      -(∑ s : S, duals.theta s * (∑ l : D s, ∑ p : P s, sol.z s l p)) -
      (∑ s : S, ∑ l : D s, duals.phi s l * (∑ p : P s, sol.z s l p)) -
      (∑ s : S, ∑ l : D s, duals.rho s l *
        (∑ p : P s, (routes s p).duration * sol.z s l p)) -
      (∑ c : C, duals.xi c *
        (∑ s : S, ∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p)) -
      (∑ s : S, ∑ c ∈ inst.reachComm s, duals.alpha s c *
        ((∑ l : D s, ∑ p : P s, (routes s p).visitTime c * sol.z s l p) +
          inst.bigM * (∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p))) -
      (∑ ω ∈ scenarios, ∑ c : C, duals.beta ω c * mainDelivered routes sol ω c) := by
  have hExtendVisit : ∀ (s : S) (p : P s),
      (∑ c ∈ inst.reachComm s, duals.xi c * (routes s p).visitInd c) =
        ∑ c : C, duals.xi c * (routes s p).visitInd c := fun s p ↦
    Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      rw [hSupportVisit s p c hc, mul_zero]
  have hExtendDeliv : ∀ (s : S) (p : P s) (ω : Ω),
      (∑ c ∈ inst.reachComm s, duals.beta ω c * (routes s p).delivery ω c) =
        ∑ c : C, duals.beta ω c * (routes s p).delivery ω c := fun s p ω ↦
    Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      rw [hSupportDeliv s p ω c hc, mul_zero]
  have hExpand : ∀ (s : S) (l : D s) (p : P s),
      sol.z s l p * routeReducedCost inst scenarios duals s l (routes s p) =
        -(duals.theta s * sol.z s l p) -
        (duals.phi s l * sol.z s l p) -
        (duals.rho s l * ((routes s p).duration * sol.z s l p)) -
        (∑ c : C, duals.xi c * ((routes s p).visitInd c * sol.z s l p)) -
        (∑ c ∈ inst.reachComm s, duals.alpha s c *
          ((routes s p).visitTime c * sol.z s l p +
            inst.bigM * ((routes s p).visitInd c * sol.z s l p))) -
        (∑ ω ∈ scenarios, ∑ c : C,
          duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c)) := by
    intro s l p
    rw [routeReducedCost_def, hExtendVisit s p]
    simp_rw [hExtendDeliv s p]
    have hXi' : sol.z s l p * ∑ c : C, duals.xi c * (routes s p).visitInd c =
        ∑ c : C, duals.xi c * ((routes s p).visitInd c * sol.z s l p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hAlpha' :
        sol.z s l p * ∑ c ∈ inst.reachComm s,
          duals.alpha s c * ((routes s p).visitTime c + inst.bigM * (routes s p).visitInd c) =
        ∑ c ∈ inst.reachComm s, duals.alpha s c *
          ((routes s p).visitTime c * sol.z s l p +
            inst.bigM * ((routes s p).visitInd c * sol.z s l p)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hBeta' :
        sol.z s l p * ∑ ω ∈ scenarios, ∑ c : C,
          duals.beta ω c * (routes s p).delivery ω c =
        ∑ ω ∈ scenarios, ∑ c : C,
          duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    linarith [hXi', hAlpha', hBeta',
      show sol.z s l p * (-duals.theta s - duals.phi s l - duals.rho s l * (routes s p).duration -
            (∑ c : C, duals.xi c * (routes s p).visitInd c) -
            (∑ c ∈ inst.reachComm s,
              duals.alpha s c * ((routes s p).visitTime c + inst.bigM * (routes s p).visitInd c)) -
            (∑ ω ∈ scenarios, ∑ c : C, duals.beta ω c * (routes s p).delivery ω c)) =
          -(duals.theta s * sol.z s l p) - (duals.phi s l * sol.z s l p) -
            (duals.rho s l * ((routes s p).duration * sol.z s l p)) -
            sol.z s l p * (∑ c : C, duals.xi c * (routes s p).visitInd c) -
            sol.z s l p * (∑ c ∈ inst.reachComm s,
              duals.alpha s c * ((routes s p).visitTime c + inst.bigM * (routes s p).visitInd c)) -
            sol.z s l p * (∑ ω ∈ scenarios, ∑ c : C,
              duals.beta ω c * (routes s p).delivery ω c) by ring]
  simp_rw [hExpand, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have h1 :
      (∑ s : S, ∑ l : D s, ∑ p : P s, duals.theta s * sol.z s l p) =
        ∑ s : S, duals.theta s * ∑ l : D s, ∑ p : P s, sol.z s l p := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  have h2 :
      (∑ s : S, ∑ l : D s, ∑ p : P s, duals.phi s l * sol.z s l p) =
        ∑ s : S, ∑ l : D s, duals.phi s l * ∑ p : P s, sol.z s l p := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum]
  have h3 :
      (∑ s : S, ∑ l : D s, ∑ p : P s, duals.rho s l * ((routes s p).duration * sol.z s l p)) =
        ∑ s : S, ∑ l : D s, duals.rho s l * ∑ p : P s, (routes s p).duration * sol.z s l p := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum]
  have h4 :
      (∑ s : S, ∑ l : D s, ∑ p : P s,
        ∑ c : C, duals.xi c * ((routes s p).visitInd c * sol.z s l p)) =
        ∑ c : C, duals.xi c *
          ∑ s : S, ∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p := by
    trans (∑ s : S, ∑ c : C, ∑ l : D s, ∑ p : P s,
        duals.xi c * ((routes s p).visitInd c * sol.z s l p))
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      trans (∑ l : D s, ∑ c : C, ∑ p : P s,
          duals.xi c * ((routes s p).visitInd c * sol.z s l p))
      · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [← Finset.mul_sum]
  have h5 :
      (∑ s : S, ∑ l : D s, ∑ p : P s,
        ∑ c ∈ inst.reachComm s, duals.alpha s c *
          ((routes s p).visitTime c * sol.z s l p +
            inst.bigM * ((routes s p).visitInd c * sol.z s l p))) =
        ∑ s : S, ∑ c ∈ inst.reachComm s, duals.alpha s c *
          ((∑ l : D s, ∑ p : P s, (routes s p).visitTime c * sol.z s l p) +
            inst.bigM * (∑ l : D s, ∑ p : P s, (routes s p).visitInd c * sol.z s l p)) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    trans (∑ l : D s, ∑ c ∈ inst.reachComm s, ∑ p : P s,
        duals.alpha s c * ((routes s p).visitTime c * sol.z s l p +
          inst.bigM * ((routes s p).visitInd c * sol.z s l p)))
    · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      simp_rw [← Finset.mul_sum]
  have h6 :
      (∑ s : S, ∑ l : D s, ∑ p : P s,
        ∑ ω ∈ scenarios, ∑ c : C,
          duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c)) =
        ∑ ω ∈ scenarios, ∑ c : C, duals.beta ω c * mainDelivered routes sol ω c := by
    trans (∑ s : S, ∑ ω ∈ scenarios, ∑ l : D s, ∑ p : P s, ∑ c : C,
        duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c))
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      trans (∑ l : D s, ∑ ω ∈ scenarios, ∑ p : P s, ∑ c : C,
          duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c))
      · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      trans (∑ s : S, ∑ c : C, ∑ l : D s, ∑ p : P s,
          duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c))
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        trans (∑ l : D s, ∑ c : C, ∑ p : P s,
            duals.beta ω c * (sol.z s l p * (routes s p).delivery ω c))
        · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [mainDelivered_def]
        simp_rw [← Finset.mul_sum]
  rw [h1, h2, h3, h4, h5, h6]

end MainProblemExtendAndDuals

section MixedBinaryBridge

/-- Bridge to `PaperLib.Optimization.IntegerProgramming.BlockFixing`: packaging the binary
decision variables `(x, z, J)` and continuous decision variables `(T, Δ, T^d, R, 𝒴)` of R-RMP as
an instance of `Optimization.MixedBinaryProgram`. -/
abbrev MainBinIdx (S C : Type*) (D P : S → Type*) :=
  (NetworkNode S C × NetworkNode S C) ⊕ ((s : S) × D s × P s) ⊕ C

/-- Continuous decision variable carrier `(T, Δ, T^d, R, 𝒴)` for `MainProblemSolution`. -/
abbrev MainContVars (S C Ω : Type*) :=
  (NetworkNode S C → ℝ) × (NetworkNode S C → ℝ) × (S → C → ℝ) × (Ω → C → ℝ) × ℝ

/-- Pack a `MainProblemSolution` into `(xBin, yCont)` coordinates for
`Optimization.MixedBinaryProgram`. -/
def MainProblemSolution.toBinCont {S C Ω : Type*} {D : S → Type*} {P : S → Type*}
    (sol : MainProblemSolution S C Ω D P) :
    (MainBinIdx S C D P → ℝ) × MainContVars S C Ω :=
  (fun idx ↦ match idx with
    | Sum.inl e => sol.x e.1 e.2
    | Sum.inr (Sum.inl ⟨s, l, p⟩) => sol.z s l p
    | Sum.inr (Sum.inr c) => sol.J c,
   (sol.T, sol.delta, sol.Td, sol.R, sol.Y))

/-- Unpack `(xBin, yCont)` coordinates into a `MainProblemSolution`. -/
def MainProblemSolution.ofBinCont {S C Ω : Type*} {D : S → Type*} {P : S → Type*}
    (b : MainBinIdx S C D P → ℝ) (y : MainContVars S C Ω) :
    MainProblemSolution S C Ω D P where
  x u v := b (Sum.inl (u, v))
  z s l p := b (Sum.inr (Sum.inl ⟨s, l, p⟩))
  J c := b (Sum.inr (Sum.inr c))
  T := y.1
  delta := y.2.1
  Td := y.2.2.1
  R := y.2.2.2.1
  Y := y.2.2.2.2

@[simp]
lemma MainProblemSolution.ofBinCont_toBinCont {S C Ω : Type*} {D : S → Type*} {P : S → Type*}
    (sol : MainProblemSolution S C Ω D P) :
    MainProblemSolution.ofBinCont sol.toBinCont.1 sol.toBinCont.2 = sol := rfl

/-- Canonical `Optimization.MixedBinaryProgram` representation of R-RMP. -/
def toMixedBinaryProgram {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
    {D : S → Type*} [∀ s, Fintype (D s)] {P : S → Type*} [∀ s, Fintype (P s)]
    [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) (scenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω) :
    MixedBinaryProgram (MainBinIdx S C D P) (MainContVars S C Ω) where
  obj b y := mainObj inst (MainProblemSolution.ofBinCont b y)
  constraintSet :=
    {p | SatisfiesMainLinearConstraints inst scenarios demand routes
      (MainProblemSolution.ofBinCont p.1 p.2)}

/-- Every `IsMIPFeasible` pair of `toMixedBinaryProgram` unpacks to an `IsFeasibleMain`
solution of R-RMP. -/
theorem isMIPFeasible_toMixedBinaryProgram_imp {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
    {D : S → Type*} [∀ s, Fintype (D s)] {P : S → Type*} [∀ s, Fintype (P s)]
    [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {b : MainBinIdx S C D P → ℝ} {y : MainContVars S C Ω}
    (h : (toMixedBinaryProgram (D := D) (P := P) inst scenarios demand routes).IsMIPFeasible b y) :
    IsFeasibleMain inst scenarios demand routes (MainProblemSolution.ofBinCont b y) :=
  ⟨h.2, fun e _ ↦ h.1 (Sum.inl e), fun s l p ↦ h.1 (Sum.inr (Sum.inl ⟨s, l, p⟩)),
    fun c ↦ h.1 (Sum.inr (Sum.inr c))⟩

/-- Two-block Relax-and-Fix partition of `MainBinIdx` corresponding to Step 5 (line 907):
Block 0 consists of the first-echelon truck arcs `x_{ij}`; Block 1 consists of the second-echelon
drone route assignments `z_p^{sℓ}` and unreached indicators `J_c`. -/
def relaxFixBlocks (S C : Type*) (D P : S → Type*) : Fin 2 → Set (MainBinIdx S C D P)
  | ⟨0, _⟩ => {idx | ∃ e, idx = Sum.inl e}
  | ⟨1, _⟩ => {idx | (∃ slp, idx = Sum.inr (Sum.inl slp)) ∨ ∃ c, idx = Sum.inr (Sum.inr c)}

/-- Covering property of the 2-block Relax-and-Fix partition: every binary index belongs to
block 0 (trucks) or block 1 (drones and community reach indicators). -/
theorem mem_relaxFixBlocks_union {S C : Type*} {D P : S → Type*} (idx : MainBinIdx S C D P) :
    idx ∈ relaxFixBlocks S C D P 0 ∨ idx ∈ relaxFixBlocks S C D P 1 := by
  rcases idx with e | (slp | c)
  · exact Or.inl ⟨e, rfl⟩
  · exact Or.inr (Or.inl ⟨slp, rfl⟩)
  · exact Or.inr (Or.inr ⟨c, rfl⟩)

/-- Exact connection to `PaperLib.Optimization.IntegerProgramming.BlockFixing`: any 2-stage
`IsRelaxFixTrajectory` for `toMixedBinaryProgram` with `relaxFixBlocks` produces a MIP-feasible
R-RMP solution at Stage 1 (the final stage). -/
theorem isFeasibleMain_of_isRelaxFixTrajectory {S C A Ω : Type*}
    [Fintype S] [Fintype C] [Fintype A]
    {D : S → Type*} [∀ s, Fintype (D s)] {P : S → Type*} [∀ s, Fintype (P s)]
    [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {scenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {xSeq : Fin 2 → MainBinIdx S C D P → ℝ} {ySeq : Fin 2 → MainContVars S C Ω}
    (hTraj :
      (toMixedBinaryProgram (D := D) (P := P) inst scenarios demand routes).IsRelaxFixTrajectory
        (relaxFixBlocks S C D P) xSeq ySeq) :
    IsFeasibleMain inst scenarios demand routes
      (MainProblemSolution.ofBinCont (xSeq 1) (ySeq 1)) := by
  have hCover : (⋃ k : Fin 2, relaxFixBlocks S C D P k) = Set.univ := by
    ext idx
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases mem_relaxFixBlocks_union idx with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have hMIP := hTraj.isMIPFeasible_last (by norm_num) hCover
  exact isMIPFeasible_toMixedBinaryProgram_imp hMIP

end MixedBinaryBridge

section MainErrata

/-- Literal-index note for Eq. `\label{number_of_trucks}` (line 756 of `Paper.tex`):
the display writes `\sum_{j \in V : (0,j) \in E^t} x_{ij} \le m^t`, where `i` is a free index
in `x_{ij}` rather than `x_{0j}`. On a graph with an arc `(s₀, s₁)` between satellites (`i = s₀`)
and an arc `(0, s₀)` departing the depot, summing `x_{s₀, s₀}` vanishes (hence trivially `≤ m^t`
even if `> m^t` trucks leave the depot), whereas the intended bound sums `x_{0, j}` over arcs
`(0, j) ∈ E^t`. -/
theorem exists_literal_number_of_trucks_free_index_gap :
    ∃ (inst : Instance (Fin 2) Unit Unit)
      (x : NetworkNode (Fin 2) Unit → NetworkNode (Fin 2) Unit → ℝ),
      (∀ e ∈ inst.truckArcs, IsBinary (x e.1 e.2)) ∧
      inst.maxTrucks = 1 ∧
      (∑ j : NetworkNode (Fin 2) Unit with (depotNode, j) ∈ inst.truckArcs,
        x (satNode 1) j) ≤ inst.maxTrucks ∧
      inst.maxTrucks <
        ∑ j : NetworkNode (Fin 2) Unit with (depotNode, j) ∈ inst.truckArcs, x depotNode j := by
  let inst : Instance (Fin 2) Unit Unit :=
    { truckArcs := {(depotNode, satNode 0), (depotNode, satNode 1)}
      truckTime := fun _ _ ↦ 1
      reachComm := fun _ ↦ Finset.univ
      droneArcs := fun _ ↦ ∅
      droneTime := fun _ _ ↦ 1
      maxTrucks := 1
      maxDronesPerTruck := 1
      droneRange := 10
      maxLoad := 10
      bigM := 100
      delayCost := fun _ ↦ 1
      unreachedCost := fun _ ↦ 10000
      shortageCost := fun _ ↦ 10
      nominalDemand := fun _ ↦ 1
      devDemand := fun _ ↦ 1
      regionComm := fun _ ↦ Finset.univ
      globalBudget := 1
      regionBudget := fun _ ↦ 1 }
  let x : NetworkNode (Fin 2) Unit → NetworkNode (Fin 2) Unit → ℝ := fun u v ↦
    if u = depotNode ∧ (v = satNode 0 ∨ v = satNode 1) then 1 else 0
  have hNe : (satNode (0 : Fin 2) : NetworkNode (Fin 2) Unit) ≠ satNode 1 := by decide
  have hFilt : (Finset.univ.filter fun j : NetworkNode (Fin 2) Unit ↦
      (depotNode, j) ∈ inst.truckArcs) = {satNode 0, satNode 1} := by
    ext j
    rcases j with ⟨⟩ | (s | ⟨⟩)
    · simp [inst]
    · fin_cases s <;> decide
    · simp [inst]
  refine ⟨inst, x, ?_, rfl, ?_, ?_⟩
  · intro e _
    exact isBinary_ite _
  · rw [hFilt, Finset.sum_pair hNe]
    have hs10 : (satNode (1 : Fin 2) : NetworkNode (Fin 2) Unit) ≠ depotNode :=
      satNode_ne_depotNode 1
    simp only [x, hs10, false_and, ↓reduceIte, add_zero]
    norm_num [inst]
  · rw [hFilt, Finset.sum_pair hNe]
    simp only [x, true_and, or_true, true_or, ↓reduceIte]
    norm_num [inst]

/-- Cyclic truck-return timing note for `\label{timing1}`--`\label{timing2}` (lines 760--762):
if `T_0 = 0` is shared as both depot departure and depot return time, enforcing the big-$M$ timing
inequalities literally for *every* `(i, j) ∈ E^t` including return arcs `(s, 0)` with
`τ_{s,0}^t > 0` makes any nonempty truck tour `0 → s → 0` infeasible (`0 + τ_{0,s}^t ≤ T_s` and
`T_s + Δ_s + τ_{s,0}^t ≤ 0` yield `τ_{0,s}^t + Δ_s + τ_{s,0}^t ≤ 0`, contradiction). -/
theorem not_feasible_truck_return_under_literal_all_arc_timing
    {S C A Ω : Type*} [Fintype S] [Fintype C] [Fintype A]
    {D : S → Type*} {P : S → Type*}
    (inst : Instance S C A) (sol : MainProblemSolution S C Ω D P) (s : S)
    (hT0 : sol.T depotNode = 0) (hD0 : sol.delta depotNode = 0)
    (hDs : 0 ≤ sol.delta (satNode s))
    (hτ₁ : 0 < inst.truckTime depotNode (satNode s))
    (hτ₂ : 0 < inst.truckTime (satNode s) depotNode)
    (hx₁ : sol.x depotNode (satNode s) = 1)
    (hx₂ : sol.x (satNode s) depotNode = 1)
    (h1 : sol.T depotNode + sol.delta depotNode + inst.truckTime depotNode (satNode s) -
      inst.bigM * (1 - sol.x depotNode (satNode s)) ≤ sol.T (satNode s))
    (h2 : sol.T (satNode s) + sol.delta (satNode s) + inst.truckTime (satNode s) depotNode -
      inst.bigM * (1 - sol.x (satNode s) depotNode) ≤ sol.T depotNode) : False := by
  rw [hT0, hD0, hx₁, sub_self, mul_zero, sub_zero, zero_add, zero_add] at h1
  rw [hT0, hx₂, sub_self, mul_zero, sub_zero] at h2
  linarith

end MainErrata

end Papers.arxiv_2207_11879
