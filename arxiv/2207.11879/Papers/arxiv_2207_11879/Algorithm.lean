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

public import PaperLib.Optimization.Benders.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2207_11879.MainProblem
public import Papers.arxiv_2207_11879.Network
public import Papers.arxiv_2207_11879.Pricing
public import Papers.arxiv_2207_11879.ScenarioGeneration

import Mathlib.Tactic.Linarith

/-!
# Two-Stage Column-and-Constraint Generation (C&CG) Framework and Convergence

Formalization of Section 3.5 (Steps 1--7) and the two-stage robust
R-2EVRP-UAV formulation of Faiz, Vogiatzis, and Noor-E-Alam,
*A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for Post-Disaster
Humanitarian Logistics Operations* (`arXiv:2207.11879v1`).

## Main declarations

- **True two-stage robust optimization problem (`R-2EVRP-UAV`)**:
  - `Papers.arxiv_2207_11879.firstStageObj`: deterministic first-stage cost
    `∑_{s ∈ S} ∑_{c ∈ C} F_c^T T_{sc}^d + ∑_{c ∈ C} F_c^R J_c` (Step 5/6).
  - `Papers.arxiv_2207_11879.envelopePsi`, `Papers.arxiv_2207_11879.totalEnvelopePsi`:
    delivered envelope `Ψ_c^{sℓ}(ω ∈ Ω')` and total delivered quantity `∑_{s, ℓ} Ψ_c^{sℓ}`.
  - `Papers.arxiv_2207_11879.totalEnvelopePsi_eq_mainDelivered_of_const`: equality with
    `mainDelivered` for scenario-invariant route deliveries.
  - `Papers.arxiv_2207_11879.fullRobustObj`: true two-stage robust objective
    `firstStageObj + bilevelRecourseOpt`.
  - `Papers.arxiv_2207_11879.optRobustObj`: infimal two-stage robust objective over all
    MIP-feasible solutions with scenario-invariant route deliveries.
- **Exact Column-and-Constraint Generation (C&CG) updates and convergence (`Steps 1--7`)**:
  - `Papers.arxiv_2207_11879.ccgUpperBoundUpdate`,
    `Papers.arxiv_2207_11879.optRobustObj_le_ccgUpperBoundUpdate`:
    Step 6 upper-bound update `min ub (firstStageObj sol + bilevelRecourseOpt inst delivered)`.
  - `Papers.arxiv_2207_11879.rrMP_lowerBound_le_fullRobustObj`: for any subset `Ω' ⊆ Ω_U` of
    scenarios, the exact R-RMP optimal objective is a valid lower bound on `fullRobustObj`.
  - `Papers.arxiv_2207_11879.ccg_eps_optimal_of_termination`,
    `Papers.arxiv_2207_11879.ccg_eps_optimal_le_feasible`,
    `Papers.arxiv_2207_11879.ccg_relativeOptimalityGap_le`: whenever `lb ≤ optRobustObj ≤ ub`
    and `ub - lb ≤ ε`, the incumbent achieves `fullRobustObj ≤ optRobustObj + ε` (Step 7b
    $\varepsilon$-optimality guarantee, bridged to `Optimization.relativeOptimalityGap`).
  - `Papers.arxiv_2207_11879.ccg_new_scenario_not_mem`: if `mainObj sol < firstStageObj sol +
    innerRecourseValue (y*)`, then `y* ∉ subScenarios`, so Step 7a strictly enlarges `Ω'`.
  - `Papers.arxiv_2207_11879.ccg_finite_termination`: since `{y | IsBudgetFeasible inst y}` is
    finite, a strictly growing C&CG sequence terminates in at most
    `|{y | IsBudgetFeasible inst y}|` outer iterations.
  - `Papers.arxiv_2207_11879.step3_step4_sign_contradiction`: formalization of the Step 3/4
    reduced-cost sign reversal (`RC_{sℓ} ≥ 0` on line 903 vs. `RC_{\hat{s}\hat{\ell}} < 0` on
    line 905).
  - `Papers.arxiv_2207_11879.exists_relaxFix_strictly_gt_opt_and_gap`: concrete instance where a
    feasible Stage-2 Relax-and-Fix solution (`IsRelaxFixStage2Main`) achieves strictly higher
    objective than the global R-RMP / full-robust optimum (showing why heuristic Relax-and-Fix
    cannot lower-bound the true optimum).

## Source correspondence

Corresponds to `Paper.tex`, Section 3.5 (Steps 1--7, lines 886--924). Also documents the Step 3/4
reduced-cost sign contradiction (`RC_{sℓ} ≥ 0` on line 903 vs. `RC_{\hat{s}\hat{\ell}} < 0` on
line 905) and the Relax-and-Fix lower-bound note in Step 5 (line 907); see
`README.md#formalization-notes`.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2207_11879

section AlgorithmAndConvergence

section BasicObjs

variable {S C A : Type*} [Fintype S] [Fintype C] [Fintype A]
variable {D : S → Type*} {P : S → Type*}

/-- First-stage objective cost `∑_{s ∈ S} ∑_{c ∈ C} F_c^T T_{sc}^d + ∑_{c ∈ C} F_c^R J_c`
appearing in Eq. (1a), Step 5, and Step 6 (lines 754, 907, 912). -/
def firstStageObj {Ω : Type*} (inst : Instance S C A) (sol : MainProblemSolution S C Ω D P) :
    ℝ :=
  (∑ s : S, ∑ c : C, inst.delayCost c * sol.Td s c) +
    ∑ c : C, inst.unreachedCost c * sol.J c

lemma firstStageObj_def {Ω : Type*} (inst : Instance S C A)
    (sol : MainProblemSolution S C Ω D P) :
    firstStageObj inst sol =
      (∑ s : S, ∑ c : C, inst.delayCost c * sol.Td s c) +
        ∑ c : C, inst.unreachedCost c * sol.J c := rfl

/-- Decomposition of R-RMP objective: `mainObj inst sol = firstStageObj inst sol + sol.Y`. -/
@[simp, grind =]
lemma mainObj_eq_firstStageObj_add_Y {Ω : Type*} (inst : Instance S C A)
    (sol : MainProblemSolution S C Ω D P) :
    mainObj inst sol = firstStageObj inst sol + sol.Y := rfl

/-- Full two-stage robust objective evaluated at a main-problem solution `sol` with scenario-
invariant delivery capacities `delivered = mainDelivered`:
`firstStageObj inst sol + bilevelRecourseOpt inst delivered`. -/
noncomputable def fullRobustObj {Ω : Type*} (inst : Instance S C A)
    (sol : MainProblemSolution S C Ω D P) (delivered : C → ℝ) : ℝ :=
  firstStageObj inst sol + bilevelRecourseOpt inst delivered

lemma fullRobustObj_def {Ω : Type*} (inst : Instance S C A)
    (sol : MainProblemSolution S C Ω D P) (delivered : C → ℝ) :
    fullRobustObj inst sol delivered =
      firstStageObj inst sol + bilevelRecourseOpt inst delivered := rfl

/-- Optimal two-stage robust objective value `OPT_robust` over all MIP-feasible solutions
`sol` of R-RMP on `allScenarios` with scenario-invariant route deliveries `delivered`. -/
noncomputable def optRobustObj {Ω : Type*} [DecidableEq S] [DecidableEq C]
    (D P : S → Type*) [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    (inst : Instance S C A) (allScenarios : Finset Ω) (demand : Ω → C → ℝ)
    (routes : ∀ s : S, P s → DroneRoute C Ω) : ℝ :=
  sInf {v : ℝ | ∃ (sol : MainProblemSolution S C Ω D P) (delivered : C → ℝ),
    IsFeasibleMain inst allScenarios demand routes sol ∧
    (∀ ω ∈ allScenarios, delivered = mainDelivered routes sol ω) ∧
    v = fullRobustObj inst sol delivered}

/-- Under nonnegative cost parameters and nonnegative uncertainty budgets, every robust-feasible
pair `(sol, delivered)` has nonnegative `fullRobustObj`. -/
theorem fullRobustObj_nonneg {Ω : Type*} [DecidableEq S] [DecidableEq C]
    [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    {inst : Instance S C A} {allScenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    (hDelay : ∀ c : C, 0 ≤ inst.delayCost c)
    (hUnreach : ∀ c : C, 0 ≤ inst.unreachedCost c)
    (hShortage : ∀ c : C, 0 ≤ inst.shortageCost c)
    (hGlob : 0 ≤ inst.globalBudget)
    (hReg : ∀ a : A, 0 ≤ inst.regionBudget a)
    {sol : MainProblemSolution S C Ω D P}
    (hFeas : IsFeasibleMain inst allScenarios demand routes sol)
    (delivered : C → ℝ) :
    0 ≤ fullRobustObj inst sol delivered := by
  rw [fullRobustObj_def, firstStageObj_def]
  have hTd : 0 ≤ ∑ s : S, ∑ c : C, inst.delayCost c * sol.Td s c :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg (hDelay c) (hFeas.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c)
  have hJ : 0 ≤ ∑ c : C, inst.unreachedCost c * sol.J c :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hUnreach c) (hFeas.2.2.2 c).nonneg
  have hRec0 : 0 ≤ innerRecourseValue inst.shortageCost (demandOfBinary inst 0) delivered :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hShortage c) (le_max_right _ _)
  have hBilevel : 0 ≤ bilevelRecourseOpt inst delivered :=
    hRec0.trans (innerRecourseValue_le_bilevelRecourseOpt
      (isBudgetFeasible_zero_iff.mpr ⟨hGlob, hReg⟩))
  linarith

/-- Any robust-feasible pair `(sol, delivered)` upper-bounds `optRobustObj`. -/
theorem optRobustObj_le_fullRobustObj {Ω : Type*} [DecidableEq S] [DecidableEq C]
    [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    {inst : Instance S C A} {allScenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    (hDelay : ∀ c : C, 0 ≤ inst.delayCost c)
    (hUnreach : ∀ c : C, 0 ≤ inst.unreachedCost c)
    (hShortage : ∀ c : C, 0 ≤ inst.shortageCost c)
    (hGlob : 0 ≤ inst.globalBudget)
    (hReg : ∀ a : A, 0 ≤ inst.regionBudget a)
    {sol : MainProblemSolution S C Ω D P}
    (hFeas : IsFeasibleMain inst allScenarios demand routes sol)
    {delivered : C → ℝ}
    (hDeliv : ∀ ω ∈ allScenarios, delivered = mainDelivered routes sol ω) :
    optRobustObj D P inst allScenarios demand routes ≤ fullRobustObj inst sol delivered := by
  refine csInf_le ⟨0, ?_⟩ ⟨sol, delivered, hFeas, hDeliv, rfl⟩
  rintro _ ⟨sol', delivered', hFeas', _, rfl⟩
  exact fullRobustObj_nonneg hDelay hUnreach hShortage hGlob hReg hFeas' delivered'

/-- Step 6 upper-bound update rule (line 912):
`UB ← min UB (firstStageObj sol + OPT(Γ_Q))`. -/
noncomputable def ccgUpperBoundUpdate {Ω : Type*} (ub : ℝ) (inst : Instance S C A)
    (sol : MainProblemSolution S C Ω D P) (delivered : C → ℝ) : ℝ :=
  min ub (fullRobustObj inst sol delivered)

/-- Step 6 upper-bound validity: if `optRobustObj ≤ ub` and `(sol, delivered)` is robust-feasible,
then `optRobustObj ≤ ccgUpperBoundUpdate ub inst sol delivered`. -/
theorem optRobustObj_le_ccgUpperBoundUpdate {Ω : Type*} [DecidableEq S] [DecidableEq C]
    [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    {inst : Instance S C A} {allScenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    (hDelay : ∀ c : C, 0 ≤ inst.delayCost c)
    (hUnreach : ∀ c : C, 0 ≤ inst.unreachedCost c)
    (hShortage : ∀ c : C, 0 ≤ inst.shortageCost c)
    (hGlob : 0 ≤ inst.globalBudget)
    (hReg : ∀ a : A, 0 ≤ inst.regionBudget a)
    {sol : MainProblemSolution S C Ω D P}
    (hFeas : IsFeasibleMain inst allScenarios demand routes sol)
    {delivered : C → ℝ}
    (hDeliv : ∀ ω ∈ allScenarios, delivered = mainDelivered routes sol ω)
    {ub : ℝ} (hUb : optRobustObj D P inst allScenarios demand routes ≤ ub) :
    optRobustObj D P inst allScenarios demand routes ≤
      ccgUpperBoundUpdate ub inst sol delivered :=
  le_min hUb (optRobustObj_le_fullRobustObj hDelay hUnreach hShortage hGlob hReg hFeas hDeliv)

/-- Step 7b $\varepsilon$-optimality certificate (Section 3.5, lines 915--923):
whenever a lower bound `lb ≤ optRobustObj`, an incumbent `(sol, delivered)` has upper bound
`ub` (`fullRobustObj inst sol delivered ≤ ub`), and the termination criterion `ub - lb ≤ ε` holds,
the incumbent achieves `fullRobustObj inst sol delivered ≤ optRobustObj + ε`. -/
theorem ccg_eps_optimal_of_termination {Ω : Type*} [DecidableEq S] [DecidableEq C]
    (D : S → Type*) [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    {inst : Instance S C A} {allScenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    {sol : MainProblemSolution S C Ω D P} {delivered : C → ℝ}
    {lb ub eps : ℝ}
    (hLb : lb ≤ optRobustObj D P inst allScenarios demand routes)
    (hUb : fullRobustObj inst sol delivered ≤ ub)
    (hTerm : ub - lb ≤ eps) :
    fullRobustObj inst sol delivered ≤ optRobustObj D P inst allScenarios demand routes + eps := by
  linarith

/-- Pointwise Step 7b $\varepsilon$-optimality against every robust-feasible candidate
`(sol', delivered')`. -/
theorem ccg_eps_optimal_le_feasible {Ω : Type*} [DecidableEq S] [DecidableEq C]
    [∀ s, Fintype (D s)] [∀ s, Fintype (P s)]
    {inst : Instance S C A} {allScenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    (hDelay : ∀ c : C, 0 ≤ inst.delayCost c)
    (hUnreach : ∀ c : C, 0 ≤ inst.unreachedCost c)
    (hShortage : ∀ c : C, 0 ≤ inst.shortageCost c)
    (hGlob : 0 ≤ inst.globalBudget)
    (hReg : ∀ a : A, 0 ≤ inst.regionBudget a)
    {sol : MainProblemSolution S C Ω D P} {delivered : C → ℝ}
    {lb ub eps : ℝ}
    (hLb : lb ≤ optRobustObj D P inst allScenarios demand routes)
    (hUb : fullRobustObj inst sol delivered ≤ ub)
    (hTerm : ub - lb ≤ eps)
    {sol' : MainProblemSolution S C Ω D P}
    (hFeas' : IsFeasibleMain inst allScenarios demand routes sol')
    {delivered' : C → ℝ}
    (hDeliv' : ∀ ω ∈ allScenarios, delivered' = mainDelivered routes sol' ω) :
    fullRobustObj inst sol delivered ≤ fullRobustObj inst sol' delivered' + eps := by
  have h1 := ccg_eps_optimal_of_termination D hLb hUb hTerm
  have h2 := optRobustObj_le_fullRobustObj hDelay hUnreach hShortage hGlob hReg hFeas' hDeliv'
  linarith

/-- Bridge to `PaperLib.Optimization.Benders.Basic`: converting the C&CG absolute gap
`ub - lb ≤ eps * ub` into the relative optimality gap certificate
`Optimization.relativeOptimalityGap` when `0 < ub`. -/
theorem ccg_relativeOptimalityGap_le {lb ub eps : ℝ} (hUbPos : 0 < ub)
    (hGap : ub - lb ≤ eps * ub) :
    relativeOptimalityGap ub lb ≤ eps := by
  rw [relativeOptimalityGap_le_iff hUbPos]
  linarith

end BasicObjs

section Envelopes

variable {S C A : Type*} [Fintype S] [Fintype A]
variable {D : S → Type*} [∀ s, Fintype (D s)]
variable {P : S → Type*} [∀ s, Fintype (P s)]

/-- Step 5 envelope `Ψ_c^{sℓ}` (line 858, 907):
`Ψ_c^{sℓ} = max_{ω ∈ Ω'} ∑_{p ∈ V_s} z_p^{sℓ} d_{sc}^{ωp}`, or `0` if `Ω'` is empty. -/
noncomputable def envelopePsi {Ω : Type*} (scenarios : Finset Ω)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) (s : S) (l : D s) (c : C) : ℝ :=
  if h : scenarios.Nonempty then
    scenarios.sup' h fun ω ↦ ∑ p : P s, sol.z s l p * (routes s p).delivery ω c
  else 0

/-- Total delivered quantity `∑_{s ∈ S} ∑_{ℓ ∈ D_s} Ψ_c^{sℓ}` used in the scenario-generation
subproblem (4b) and (5) (lines 861, 870). -/
noncomputable def totalEnvelopePsi {Ω : Type*} (scenarios : Finset Ω)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (sol : MainProblemSolution S C Ω D P) (c : C) : ℝ :=
  ∑ s : S, ∑ l : D s, envelopePsi scenarios routes sol s l c

/-- When delivery quantities `d_{sc}^{ωp}` are independent of the demand scenario `ω`
(scenario-invariant route deliveries `d_{sc}^p`), `totalEnvelopePsi` equals `mainDelivered` at
every active scenario `ω ∈ scenarios`. -/
theorem totalEnvelopePsi_eq_mainDelivered_of_const {Ω : Type*} (scenarios : Finset Ω)
    (routes : ∀ s : S, P s → DroneRoute C Ω)
    (hConst : ∀ (s : S) (p : P s) (ω₁ ω₂ : Ω) (c : C),
      (routes s p).delivery ω₁ c = (routes s p).delivery ω₂ c)
    (sol : MainProblemSolution S C Ω D P) {ω₀ : Ω} (hω₀ : ω₀ ∈ scenarios) (c : C) :
    totalEnvelopePsi scenarios routes sol c = mainDelivered routes sol ω₀ c := by
  have hNe : scenarios.Nonempty := ⟨ω₀, hω₀⟩
  rw [totalEnvelopePsi, mainDelivered_def]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [envelopePsi, hNe, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hNe _ fun ω _ ↦ ?_
    refine le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [hConst s p ω ω₀ c]
  · exact Finset.le_sup' (f := fun ω ↦ ∑ p : P s, sol.z s l p * (routes s p).delivery ω c) hω₀

end Envelopes

variable {S C A : Type*} [Fintype S] [Fintype C] [Fintype A]
variable {D : S → Type*} [∀ s, Fintype (D s)]
variable {P : S → Type*} [∀ s, Fintype (P s)]

/-- Every feasible solution to R-RMP over a scenario subset `subScenarios ⊆ allScenarios` whose
`demand` on `allScenarios` covers `{demandOfBinary inst y | IsBudgetFeasible inst y}` provides a
lower bound on `fullRobustObj` whenever `mainDelivered` is scenario-invariant:
specifically, if `sol` is feasible on the full scenario set with `sol.Y` tight, or if `sol'`
is feasible on `subScenarios` and minimizes `mainObj` over all R-RMP-feasible solutions for
`subScenarios`, then `mainObj sol' ≤ fullRobustObj sol (mainDelivered ...)` for every
robust-feasible `sol`. -/
theorem rrMP_lowerBound_le_fullRobustObj [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A} {Ω : Type*}
    {subScenarios : Finset Ω} {demand : Ω → C → ℝ}
    {routes : ∀ s : S, P s → DroneRoute C Ω}
    (hInU : ∀ ω ∈ subScenarios,
      ∃ y : C → ℝ, IsBudgetFeasible inst y ∧ demand ω = demandOfBinary inst y)
    (hF : ∀ c : C, 0 ≤ inst.shortageCost c)
    {solOpt : MainProblemSolution S C Ω D P}
    (hMin : ∀ sol' : MainProblemSolution S C Ω D P,
      IsFeasibleMain inst subScenarios demand routes sol' →
      mainObj inst solOpt ≤ mainObj inst sol')
    {solCand : MainProblemSolution S C Ω D P}
    (hCand : IsFeasibleMain inst subScenarios demand routes solCand)
    (delivered : C → ℝ)
    (hDeliv : ∀ ω ∈ subScenarios, delivered = mainDelivered routes solCand ω) :
    mainObj inst solOpt ≤ fullRobustObj inst solCand delivered := by
  have hBdd : ∀ ω ∈ subScenarios,
      innerRecourseValue inst.shortageCost (demand ω) delivered ≤
        bilevelRecourseOpt inst delivered := by
    intro ω hω
    obtain ⟨y, hyFeas, hyEq⟩ := hInU ω hω
    rw [hyEq]
    exact innerRecourseValue_le_bilevelRecourseOpt hyFeas
  -- Replace `solCand.R` with optimal recourse `max (demand ω c - delivered c) 0` and
  -- `solCand.Y` with `bilevelRecourseOpt inst delivered` (or `0` if `subScenarios` empty).
  let solExact : MainProblemSolution S C Ω D P :=
    { x := solCand.x
      z := solCand.z
      J := solCand.J
      T := solCand.T
      delta := solCand.delta
      Td := solCand.Td
      R := fun ω ↦ optInnerRecourse (demand ω) delivered
      Y := max (bilevelRecourseOpt inst delivered) 0 }
  -- Note: `bilevelRecourseOpt` is nonnegative if `subScenarios.Nonempty` (or budgets ≥ 0).
  -- When `subScenarios` is nonempty, `0 ≤ bilevelRecourseOpt`, so `max ... 0 = bilevelRecourseOpt`.
  by_cases hNe : subScenarios.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hNe
    have hPosOpt : 0 ≤ bilevelRecourseOpt inst delivered := by
      refine le_trans ?_ (hBdd ω₀ hω₀)
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hF c) (le_max_right _ _)
    have hMaxEq : max (bilevelRecourseOpt inst delivered) 0 = bilevelRecourseOpt inst delivered :=
      max_eq_left hPosOpt
    have hExactFeas : IsFeasibleMain inst subScenarios demand routes solExact := by
      rcases hCand with
        ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, hT0, hD0, hTpos, hDpos, hTdpos, _, _⟩,
          hbinX, hbinZ, hbinJ⟩
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, hT0, hD0, hTpos, hDpos, hTdpos,
        fun _ _ ↦ le_max_right _ _, le_max_right _ _⟩, hbinX, hbinZ, hbinJ⟩
      · intro ω hω
        change innerRecourseValue inst.shortageCost (demand ω) delivered ≤
          max (bilevelRecourseOpt inst delivered) 0
        exact (hBdd ω hω).trans (le_max_left _ _)
      · intro ω hω c
        have hDelivEq := hDeliv ω hω
        have hMainEq : mainDelivered routes solExact ω c = mainDelivered routes solCand ω c := rfl
        rw [hMainEq, ← hDelivEq, add_comm]
        exact (isInnerRecourseFeasible_optInnerRecourse (demand ω) delivered c).1
    have hLe := hMin solExact hExactFeas
    have hObjEq : mainObj inst solExact = fullRobustObj inst solCand delivered := by
      rw [mainObj_def, fullRobustObj_def, firstStageObj_def]
      change (∑ s : S, ∑ c : C, inst.delayCost c * solCand.Td s c) +
          (∑ c : C, inst.unreachedCost c * solCand.J c) +
          max (bilevelRecourseOpt inst delivered) 0 =
        (∑ s : S, ∑ c : C, inst.delayCost c * solCand.Td s c) +
          (∑ c : C, inst.unreachedCost c * solCand.J c) +
          bilevelRecourseOpt inst delivered
      rw [hMaxEq]
    linarith
  · -- If `subScenarios = ∅`, `solCand` with `R = 0, Y = 0` is feasible and `0 ≤ bilevelRecourseOpt`
    have hEmpty : subScenarios = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
    have hZeroOpt : 0 ≤ bilevelRecourseOpt inst delivered := by
      by_cases hU : ({y : C → ℝ | IsBudgetFeasible inst y}).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hU
        have hNonneg :
            0 ≤ innerRecourseValue inst.shortageCost (demandOfBinary inst y₀) delivered :=
          Finset.sum_nonneg fun c _ ↦ mul_nonneg (hF c) (le_max_right _ _)
        exact hNonneg.trans (innerRecourseValue_le_bilevelRecourseOpt hy₀)
      · have hSetEmpty : ((fun y : C → ℝ ↦
            innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered) ''
            {y | IsBudgetFeasible inst y}) = ∅ := by
          ext v
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_exists, not_and]
          intro y hy _; exact hU ⟨y, hy⟩
        rw [bilevelRecourseOpt_def, hSetEmpty, Real.sSup_empty]
    let solZeroY : MainProblemSolution S C Ω D P :=
      { x := solCand.x
        z := solCand.z
        J := solCand.J
        T := solCand.T
        delta := solCand.delta
        Td := solCand.Td
        R := fun _ _ ↦ 0
        Y := 0 }
    have hZeroFeas : IsFeasibleMain inst subScenarios demand routes solZeroY := by
      rcases hCand with
        ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, hT0, hD0, hTpos, hDpos, hTdpos, _, _⟩,
          hbinX, hbinZ, hbinJ⟩
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, hT0, hD0, hTpos, hDpos, hTdpos,
        fun _ _ ↦ le_rfl, le_rfl⟩, hbinX, hbinZ, hbinJ⟩
      · intro ω hω; rw [hEmpty] at hω; simp at hω
      · intro ω hω; rw [hEmpty] at hω; simp at hω
    have hLe := hMin solZeroY hZeroFeas
    have hObjZero : mainObj inst solZeroY = firstStageObj inst solCand := by
      rw [mainObj_def, firstStageObj_def]
      change (∑ s : S, ∑ c : C, inst.delayCost c * solCand.Td s c) +
          (∑ c : C, inst.unreachedCost c * solCand.J c) + 0 =
        (∑ s : S, ∑ c : C, inst.delayCost c * solCand.Td s c) +
          ∑ c : C, inst.unreachedCost c * solCand.J c
      ring
    rw [fullRobustObj_def]
    linarith

/-- Scenario separation guarantee (Step 7a, lines 919--920):
Suppose at iteration `n`, `sol` is feasible for the current R-RMP over scenario subset
`subScenarios ⊆ {y | IsBudgetFeasible inst y}` (with `demand y = demandOfBinary inst y`),
with `lb = mainObj inst sol`, and `yStar` is a worst-case scenario generated at Step 6 attaining
`firstStageObj inst sol + innerRecourseValue F^D (demandOfBinary inst yStar) delivered = ub`,
where `delivered = mainDelivered routes sol yStar` and `mainDelivered` is scenario-invariant.
If `ub - lb > 0` (in particular, if `ub - lb > ε` with `ε ≥ 0`), then `yStar ∉ subScenarios` —
so every Step 7a iteration strictly enlarges `subScenarios`. -/
theorem ccg_new_scenario_not_mem [DecidableEq S] [DecidableEq C]
    {inst : Instance S C A}
    {subScenarios : Finset (C → ℝ)}
    {routes : ∀ s : S, P s → DroneRoute C (C → ℝ)}
    (hF : ∀ c : C, 0 ≤ inst.shortageCost c)
    {sol : MainProblemSolution S C (C → ℝ) D P}
    (hSol : IsFeasibleMain inst subScenarios (demandOfBinary inst) routes sol)
    {yStar : C → ℝ}
    (hGapPos : mainObj inst sol <
      firstStageObj inst sol +
        innerRecourseValue inst.shortageCost (demandOfBinary inst yStar)
          (mainDelivered routes sol yStar)) :
    yStar ∉ subScenarios := by
  intro hMem
  have hRec : innerRecourseValue inst.shortageCost (demandOfBinary inst yStar)
      (mainDelivered routes sol yStar) ≤ sol.Y :=
    hSol.1.recourse_ge_innerRecourseValue hF hMem
  rw [mainObj_eq_firstStageObj_add_Y] at hGapPos
  linarith

omit [∀ s, Fintype (D s)] [∀ s, Fintype (P s)] in
/-- Finite termination of C&CG over the regional budgeted uncertainty set $\mathcal{U}_Q$
(Section 3.5, Steps 1--7): because the binary uncertainty domain
`U_Y = {y : C → ℝ | IsBudgetFeasible inst y}` is finite (`finite_isBudgetFeasible`), any
sequence of active scenario subsets `Ω'_0 ⊂ Ω'_1 ⊂ ... ⊂ Ω'_k ⊆ U_Y` satisfies
`k ≤ |U_Y|`, guaranteeing termination in finitely many C&CG iterations. -/
theorem ccg_finite_termination (inst : Instance S C A)
    (seq : ℕ → Finset (C → ℝ))
    (hInU : ∀ k : ℕ, ∀ y ∈ seq k, IsBudgetFeasible inst y)
    (K : ℕ)
    (hStrict : ∀ k < K, seq k ⊂ seq (k + 1)) :
    K ≤ (finite_isBudgetFeasible inst).toFinset.card := by
  have hSubU : ∀ k : ℕ, seq k ⊆ (finite_isBudgetFeasible inst).toFinset := by
    intro k y hy
    rw [Set.Finite.mem_toFinset]
    exact hInU k y hy
  have hCardGrow : ∀ m ≤ K, (seq 0).card + m ≤ (seq m).card := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hlt : (seq m).card < (seq (m + 1)).card :=
        Finset.card_lt_card (hStrict m (Nat.lt_of_succ_le hm))
      have hprev := ih (Nat.le_of_succ_le hm)
      omega
  have hK := hCardGrow K le_rfl
  have hLeU : (seq K).card ≤ (finite_isBudgetFeasible inst).toFinset.card :=
    Finset.card_le_card (hSubU K)
  omega

omit [∀ s, Fintype (D s)] [∀ s, Fintype (P s)] in
/-- Step 3--4 reduced-cost sign note (Section 3.5, lines 903--905):
In `Paper.tex`, Step 3 adds routes with `RC_{sℓ} ≥ 0` (line 903), whereas Step 4 terminates
when `RC_{sℓ} ≥ 0` for all `(s, ℓ)` and loops back to Step 2 when `∃ (\hat{s}, \hat{\ell}),
RC_{\hat{s}\hat{\ell}} < 0` (line 905). Because the pricing subproblem (2)
is a minimization problem (`min RC_{sℓ}`), any entering column with negative reduced cost satisfies
`RC_{sℓ} < 0` (and optimality holds iff `RC_{sℓ} ≥ 0` for all `s, ℓ`); no pricing solution
can simultaneously satisfy both `0 ≤ pricingReducedCost ...` and
`pricingReducedCost ... < 0`. -/
theorem step3_step4_sign_contradiction [DecidableEq S] [DecidableEq C]
    (inst : Instance S C A) {Ω : Type*} (scenarios : Finset Ω) (duals : MainDualVars S C Ω D)
    (s : S) (l : D s) (activeComm : Finset C) (sol : PricingSolution S C Ω) :
    ¬ (0 ≤ pricingReducedCost inst scenarios duals s l activeComm sol ∧
        pricingReducedCost inst scenarios duals s l activeComm sol < 0) :=
  fun ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2

/-- Step 5 Relax-and-Fix heuristic vs. C&CG lower bound (Section 3.5, line 907):
On a non-degenerate R-RMP instance (`inst : Instance Unit Unit Unit`), any fixed Stage-1 truck
routing `xFixed` that skips satellite `s` forces `IsRelaxFixStage2Main` to leave the community
unreached (`J = 1`, objective `F^R + ...`), strictly exceeding an exact R-RMP / robust-optimal
solution (`mainObj solOpt < mainObj solRF`). Thus heuristic Relax-and-Fix solutions need not
satisfy `LB ≤ opt_full`, whereas exact MIP optima do (`rrMP_lowerBound_le_fullRobustObj`). -/
theorem exists_relaxFix_strictly_gt_opt_and_gap :
    ∃ (inst : Instance Unit Unit Unit)
      (routes : ∀ _ : Unit, Unit → DroneRoute Unit Unit)
      (xFixed : NetworkNode Unit Unit → NetworkNode Unit Unit → ℝ)
      (solOpt solRF : MainProblemSolution Unit Unit Unit (fun _ ↦ Unit) (fun _ ↦ Unit)),
      IsFeasibleMain inst {()} (fun _ _ ↦ 1) routes solOpt ∧
      IsRelaxFixStage2Main inst {()} (fun _ _ ↦ 1) routes xFixed solRF ∧
      (∀ sol' : MainProblemSolution Unit Unit Unit (fun _ ↦ Unit) (fun _ ↦ Unit),
        IsRelaxFixStage2Main inst {()} (fun _ _ ↦ 1) routes xFixed sol' →
        mainObj inst solRF ≤ mainObj inst sol') ∧
      mainObj inst solOpt < mainObj inst solRF := by
  let inst : Instance Unit Unit Unit :=
    { truckArcs := {(depotNode, satNode ()), (satNode (), depotNode)}
      truckTime := fun _ _ ↦ 1
      reachComm := fun _ ↦ Finset.univ
      droneArcs := fun _ ↦ {(satNode (), commNode ()), (commNode (), satNode ())}
      droneTime := fun _ _ ↦ 1
      maxTrucks := 1
      maxDronesPerTruck := 1
      droneRange := 10
      maxLoad := 10
      bigM := 100
      delayCost := fun _ ↦ 1
      unreachedCost := fun _ ↦ 100
      shortageCost := fun _ ↦ 10
      nominalDemand := fun _ ↦ 1
      devDemand := fun _ ↦ 0
      regionComm := fun _ ↦ Finset.univ
      globalBudget := 0
      regionBudget := fun _ ↦ 0 }
  let r : DroneRoute Unit Unit :=
    { visits := fun _ ↦ true
      duration := 2
      visitTime := fun _ ↦ 1
      delivery := fun _ _ ↦ 1 }
  let routes : ∀ _ : Unit, Unit → DroneRoute Unit Unit := fun _ _ ↦ r
  let xFixed : NetworkNode Unit Unit → NetworkNode Unit Unit → ℝ := fun _ _ ↦ 0
  let solOpt : MainProblemSolution Unit Unit Unit (fun _ ↦ Unit) (fun _ ↦ Unit) :=
    { x := fun u w ↦
        if (u = depotNode ∧ w = satNode ()) ∨ (u = satNode () ∧ w = depotNode) then 1 else 0
      z := fun _ _ _ ↦ 1
      J := fun _ ↦ 0
      T := fun u ↦ if u = satNode () then 1 else 0
      delta := fun u ↦ if u = satNode () then 2 else 0
      Td := fun _ _ ↦ 2
      R := fun _ _ ↦ 0
      Y := 0 }
  let solRF : MainProblemSolution Unit Unit Unit (fun _ ↦ Unit) (fun _ ↦ Unit) :=
    { x := fun _ _ ↦ 0
      z := fun _ _ _ ↦ 0
      J := fun _ ↦ 1
      T := fun _ ↦ 0
      delta := fun _ ↦ 0
      Td := fun _ _ ↦ 0
      R := fun _ _ ↦ 1
      Y := 10 }
  have hFiltDepot : (Finset.univ.filter fun j : NetworkNode Unit Unit ↦
      (depotNode, j) ∈ inst.truckArcs) = {satNode ()} := by
    ext j
    rcases j with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [inst]
  have hFiltSatOut : (Finset.univ.filter fun j : NetworkNode Unit Unit ↦
      (satNode (), j) ∈ inst.truckArcs) = {depotNode} := by
    ext j
    rcases j with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [inst]
  have hFiltSatIn : (Finset.univ.filter fun i : NetworkNode Unit Unit ↦
      (i, satNode ()) ∈ inst.truckArcs) = {depotNode} := by
    ext i
    rcases i with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [inst]
  have hFiltCommOut : (Finset.univ.filter fun j : NetworkNode Unit Unit ↦
      (commNode (), j) ∈ inst.truckArcs) = ∅ := by
    ext j
    rcases j with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [inst]
  have hFiltCommIn : (Finset.univ.filter fun i : NetworkNode Unit Unit ↦
      (i, commNode ()) ∈ inst.truckArcs) = ∅ := by
    ext i
    rcases i with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [inst]
  have hOptFeas : IsFeasibleMain inst {()} (fun _ _ ↦ 1) routes solOpt := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · rw [hFiltDepot, Finset.sum_singleton]
      simp [solOpt, inst]
    · intro i hi
      rcases i with ⟨⟩ | (s | c)
      · exact absurd rfl hi
      · cases s
        rw [show Sum.inr (Sum.inl ()) = (satNode () : NetworkNode Unit Unit) from rfl,
          hFiltSatOut, hFiltSatIn, Finset.sum_singleton, Finset.sum_singleton]
        simp [solOpt]
      · cases c
        rw [show Sum.inr (Sum.inr ()) = (commNode () : NetworkNode Unit Unit) from rfl,
          hFiltCommOut, hFiltCommIn]
        norm_num
    · intro e he hNe
      simp only [inst, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simp [solOpt, inst]
      · exact absurd rfl hNe
    · intro s; cases s
      rw [hFiltSatIn, Finset.sum_singleton]
      simp [solOpt, inst]
    · intro s l; cases s; cases l
      rw [hFiltSatIn, Finset.sum_singleton]
      simp [solOpt]
    · intro s l; cases s; cases l
      simp [solOpt, routes, r]
    · intro c; cases c
      simp [solOpt, routes, r]
    · intro s c _; cases s; cases c
      dsimp [solOpt, routes, r, inst]
      norm_num
    · intro ω _; cases ω
      simp [solOpt, inst]
    · intro ω _ c; cases ω; cases c
      rw [mainDelivered_def]
      simp [solOpt, routes, r]
    · simp [solOpt]
    · simp [solOpt]
    · intro i; dsimp [solOpt]; split_ifs <;> norm_num
    · intro i; dsimp [solOpt]; split_ifs <;> norm_num
    · intro _ _; norm_num [solOpt]
    · intro _ _; norm_num [solOpt]
    · norm_num [solOpt]
    · intro e _; exact isBinary_ite _
    · intro _ _ _; exact isBinary_one
    · intro _; exact isBinary_zero
  have hRFFeas : IsFeasibleMain inst {()} (fun _ _ ↦ 1) routes solRF := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · rw [hFiltDepot, Finset.sum_singleton]; simp [solRF, inst]
    · intro i _; rcases i with ⟨⟩ | (⟨⟩ | ⟨⟩) <;> simp [solRF]
    · intro e he _; simp only [inst, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [solRF, inst] <;> norm_num
    · intro s; cases s; simp [solRF]
    · intro s l; cases s; cases l; simp [solRF]
    · intro s l; cases s; cases l; simp [solRF]
    · intro c; cases c; simp [solRF]
    · intro s c _; cases s; cases c; simp [solRF, inst]
    · intro ω _; cases ω; simp [solRF, inst]
    · intro ω _ c; cases ω; cases c; rw [mainDelivered_def]; simp [solRF]
    · rfl
    · rfl
    · intro _; exact le_rfl
    · intro _; exact le_rfl
    · intro _ _; exact le_rfl
    · intro _ _; norm_num [solRF]
    · norm_num [solRF]
    · intro _ _; exact isBinary_zero
    · intro _ _ _; exact isBinary_zero
    · intro _; exact isBinary_one
  have hRF2 : IsRelaxFixStage2Main inst {()} (fun _ _ ↦ 1) routes xFixed solRF :=
    ⟨hRFFeas, fun _ _ ↦ rfl⟩
  have hRFMin : ∀ sol' : MainProblemSolution Unit Unit Unit (fun _ ↦ Unit) (fun _ ↦ Unit),
      IsRelaxFixStage2Main inst {()} (fun _ _ ↦ 1) routes xFixed sol' →
      mainObj inst solRF ≤ mainObj inst sol' := by
    intro sol' ⟨hFeas', hFix'⟩
    have hZ0 : sol'.z () () () = 0 := by
      have hAllowed := hFeas'.1.2.2.2.2.1 () ()
      rw [hFiltSatIn, Finset.sum_singleton] at hAllowed
      have hEq : sol'.x depotNode (satNode ()) = 0 :=
        hFix' (depotNode, satNode ()) (Finset.mem_insert_self _ _)
      have hZnn : 0 ≤ sol'.z () () () := (hFeas'.2.2.1 () () ()).nonneg
      simp only [Finset.univ_unique, Finset.sum_singleton, hEq, sub_zero] at hAllowed
      linarith
    have hJ1 : sol'.J () = 1 := by
      have hVis := hFeas'.1.2.2.2.2.2.2.1 ()
      simp only [Finset.univ_unique, Finset.sum_singleton, hZ0, mul_zero, zero_add] at hVis
      exact hVis
    have hDeliv0 : mainDelivered routes sol' () () = 0 := by
      simp [mainDelivered_def, hZ0]
    have hR1 : 1 ≤ sol'.R () () := by
      have hMis := hFeas'.1.2.2.2.2.2.2.2.2.2.1 () (Finset.mem_singleton_self _) ()
      rw [hDeliv0, zero_add] at hMis
      exact hMis
    have hY10 : 10 ≤ sol'.Y := by
      have hRec := hFeas'.1.2.2.2.2.2.2.2.2.1 () (Finset.mem_singleton_self _)
      simp only [Finset.univ_unique, Finset.sum_singleton] at hRec
      have hF : inst.shortageCost () = 10 := rfl
      linarith
    have hTd0 : 0 ≤ sol'.Td () () := hFeas'.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 () ()
    have hPrimeGe : 110 ≤ mainObj inst sol' := by
      rw [mainObj_def]
      simp only [Finset.univ_unique, Finset.sum_singleton, hJ1, mul_one]
      have hD : inst.delayCost () = 1 := rfl
      have hU : inst.unreachedCost () = 100 := rfl
      linarith
    have hRFVal : mainObj inst solRF = 110 := by
      rw [mainObj_def]
      simp [solRF, inst]
      norm_num
    linarith
  have hOptVal : mainObj inst solOpt = 2 := by
    rw [mainObj_def]
    simp [solOpt, inst]
  have hRFVal : mainObj inst solRF = 110 := by
    rw [mainObj_def]
    simp [solRF, inst]
    norm_num
  exact ⟨inst, routes, xFixed, solOpt, solRF, hOptFeas, hRF2, hRFMin, by linarith⟩

end AlgorithmAndConvergence

end Papers.arxiv_2207_11879
