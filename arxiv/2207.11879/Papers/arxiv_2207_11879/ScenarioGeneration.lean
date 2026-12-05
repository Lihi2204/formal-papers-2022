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
public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2207_11879.Network

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Worst-Case Demand Scenario Generation, Inner-LP Duality, and McCormick Linearization

Formalization of Section 3.4 of Faiz, Vogiatzis, and
Noor-E-Alam, *A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for
Post-Disaster Humanitarian Logistics Operations* (`arXiv:2207.11879v1`).

## Main declarations

- **Regional budgeted uncertainty set $\mathcal{U}_Q$**:
  - `Papers.arxiv_2207_11879.IsBudgetFeasible`: binary perturbation vector `y : C → ℝ` satisfying
    `y_c ∈ {0, 1}`, global budget `∑ c, y c ≤ Γ`, and regional budgets `∑ c ∈ C^a, y c ≤ Γ_a`.
  - `Papers.arxiv_2207_11879.demandOfBinary`: affine demand vector
    `\tilde{Q}_c(y) = \overline{Q}_c + y_c \hat{Q}_c`.
  - `Papers.arxiv_2207_11879.uncertaintySet`:
    $\mathcal{U}_Q = \{\tilde{Q}(y) \mid \mathrm{IsBudgetFeasible}(y)\}$,
    bridged to `Optimization.budgetPolytope` (`IsBudgetFeasible.mem_budgetPolytope`) and
    proved finite, nonempty under `0 ≤ Γ, 0 ≤ Γ_a`.
  - `Papers.arxiv_2207_11879.isBudgetFeasible_of_regionBudgets_of_sum_le`: when `∑_a Γ_a ≤ Γ` on a
    region partition, the global budget constraint is redundant (explaining the Section 4.2
    empirical observation that `Γ = 50%` and `Γ = 70%` behave similarly when `Γ_a = 50%`).
- **Delivered-quantity envelope $\Psi^{s\ell}_c$ and bilevel recourse problem $OPT(\Gamma_Q)$**:
  - `Papers.arxiv_2207_11879.innerRecourseValue`: closed-form inner minimization value
    $\min_{R \ge 0} \{ \sum_c F^D_c R_c \mid R_c + \sum_{s,\ell} \Psi^{s\ell}_c \ge \tilde{Q}_c \}$
    equal to $\sum_c F^D_c \max(\tilde{Q}_c - \Psi_c, 0)$.
  - `Papers.arxiv_2207_11879.sInf_innerRecourse_eq`: exact optimality proof of
    `innerRecourseValue` for any demand vector `Q` and nonnegative `F^D`.
  - `Papers.arxiv_2207_11879.inner_strong_duality`: exact strong LP duality proving that for
    every fixed scenario `Q`,
    $\min_{R \ge 0, R_c + \Psi_c \ge Q_c} \sum_c F^D_c R_c =
     \max_{0 \le \pi_c \le F^D_c} \sum_c \pi_c (Q_c - \Psi_c)$.
  - `Papers.arxiv_2207_11879.bilevelRecourseOpt`: $OPT(\Gamma_Q) = \max_{y \in \mathcal{Y}}
    \mathrm{innerRecourseValue}(\tilde{Q}(y))$.
- **Exact McCormick MILP reformulation (Eq. `\label{final_mip}`)**:
  - `Papers.arxiv_2207_11879.ScenarioGenSolution`: tuple `(y, π, δ)` of binary scenario
    indicators, dual variables `π_c`, and bilinear linearization variables `δ_c`.
  - `Papers.arxiv_2207_11879.IsFeasibleScenarioGen`: exact constraint system of
    `\label{final_mip}` including `\label{linearization1}`--`\label{linearization4}`.
  - `Papers.arxiv_2207_11879.scenarioGenObj`: linear objective of `\label{final_mip}`.
  - `Papers.arxiv_2207_11879.mccormick_binary_exact`: for `y_c ∈ {0, 1}`, `0 ≤ π_c ≤ F^D_c`, and
    `0 ≤ δ_c`, constraints `\label{linearization2}`--`\label{linearization4}` hold if and only
    if `δ_c = y_c * π_c`.
  - `Papers.arxiv_2207_11879.scenarioGen_exact_reformulation`: main equivalence theorem
    establishing that
    `sSup (scenarioGenObj '' {sol | IsFeasibleScenarioGen ... sol}) = bilevelRecourseOpt ...`,
    together with explicit optimal witness attainment.
- **Compiled-source erratum witness**:
  - `Papers.arxiv_2207_11879.exists_literal_dualize_this_strictly_gt_bilevelOpt`: in Eq.
    `\label{dualize_this}` (line 861), the right-hand side is written `\overline{Q}_c + \hat{Q}_c`
    (omitting the binary factor `y_c` on `\hat{Q}_c`), which makes the literal constraint
    independent of `y` and strictly larger than the intended recourse value `bilevelRecourseOpt`
    whenever `Γ < |C|`, `F^D_c > 0`, and `\hat{Q}_c > 0`.

## Source correspondence

Corresponds to `Paper.tex`, Section 3.4
(`\label{subsec:scenario_generation}`, lines 843--884):
- Uncertainty set $\mathcal{U}_Q$ (line 855): `IsBudgetFeasible`, `demandOfBinary`,
  `uncertaintySet`.
- Max-min bilevel problem $OPT(\Gamma_Q)$ (lines 858--864):
  `innerRecourseValue`, `sInf_innerRecourse_eq`, `bilevelRecourseOpt`.
- Dualization & McCormick MILP `\label{final_mip}` (`\label{linearization1}`--
  `\label{linearization4}`, lines 866--883): `ScenarioGenSolution`, `IsFeasibleScenarioGen`,
  `scenarioGenObj`, `mccormick_binary_exact`, `scenarioGen_exact_reformulation`.

## Formalization Notes

Documents the missing `y_c` factor in Eq. `\label{dualize_this}` (line 861, `\overline{Q}_c +
\hat{Q}_c` vs. `\overline{Q}_c + y_c \hat{Q}_c`, which is already restored in the dualized MILP
`\label{final_mip}` on line 870); see `README.md#formalization-notes`.
-/

@[expose] public section

open Optimization PaperLib.Optimization

namespace Papers.arxiv_2207_11879

section UncertaintySet

variable {S C A : Type*} [Fintype S] [Fintype C] [Fintype A]

/-- Binary perturbation feasibility for the budgeted regional uncertainty set $\mathcal{U}_Q$
(Section 3.4, line 855): `y_c ∈ {0, 1}` for all `c ∈ C`, global budget `∑ c, y c ≤ Γ`, and
regional budgets `∑ c ∈ C^a, y c ≤ Γ_a` for all `a ∈ A`. -/
def IsBudgetFeasible (inst : Instance S C A) (y : C → ℝ) : Prop :=
  (∀ c : C, IsBinary (y c)) ∧
    (∑ c : C, y c ≤ inst.globalBudget) ∧
    ∀ a : A, ∑ c ∈ inst.regionComm a, y c ≤ inst.regionBudget a

lemma isBudgetFeasible_def (inst : Instance S C A) (y : C → ℝ) :
    IsBudgetFeasible inst y =
      ((∀ c : C, IsBinary (y c)) ∧
        (∑ c : C, y c ≤ inst.globalBudget) ∧
        ∀ a : A, ∑ c ∈ inst.regionComm a, y c ≤ inst.regionBudget a) := rfl

@[simp, grind =]
lemma isBudgetFeasible_iff {inst : Instance S C A} {y : C → ℝ} :
    IsBudgetFeasible inst y ↔
      (∀ c : C, IsBinary (y c)) ∧
        (∑ c : C, y c ≤ inst.globalBudget) ∧
        ∀ a : A, ∑ c ∈ inst.regionComm a, y c ≤ inst.regionBudget a := Iff.rfl

/-- Every budget-feasible binary vector `y` belongs to the Bertsimas--Sim budgeted polytope
`Optimization.budgetPolytope C inst.globalBudget`. -/
theorem IsBudgetFeasible.mem_budgetPolytope {inst : Instance S C A} {y : C → ℝ}
    (hy : IsBudgetFeasible inst y) :
    y ∈ budgetPolytope C inst.globalBudget := by
  rw [mem_budgetPolytope_iff]
  exact ⟨fun c ↦ (hy.1 c).mem_Icc, hy.2.1⟩

/-- The zero perturbation vector is budget-feasible if and only if `0 ≤ Γ` and `∀ a, 0 ≤ Γ_a`. -/
theorem isBudgetFeasible_zero_iff {inst : Instance S C A} :
    IsBudgetFeasible inst 0 ↔ 0 ≤ inst.globalBudget ∧ ∀ a : A, 0 ≤ inst.regionBudget a := by
  simp [isBudgetFeasible_iff]

/-- Monotonicity of `IsBudgetFeasible` in the global and regional uncertainty budgets. -/
theorem IsBudgetFeasible.mono_budgets {inst₁ inst₂ : Instance S C A} {y : C → ℝ}
    (hReg : inst₁.regionComm = inst₂.regionComm)
    (hGlob : inst₁.globalBudget ≤ inst₂.globalBudget)
    (hRegB : ∀ a : A, inst₁.regionBudget a ≤ inst₂.regionBudget a)
    (hy : IsBudgetFeasible inst₁ y) :
    IsBudgetFeasible inst₂ y := by
  refine ⟨hy.1, hy.2.1.trans hGlob, fun a ↦ ?_⟩
  rw [← hReg]
  exact (hy.2.2 a).trans (hRegB a)

/-- When `inst.IsRegionPartition` holds and the sum of regional budgets is at most the global
budget (`∑ a, Γ_a ≤ Γ`), the global budget constraint `∑ c, y c ≤ Γ` is automatically implied
by the regional constraints `∑ c ∈ C^a, y c ≤ Γ_a`.
This explains the Section 4.2 observation that increasing `Γ` beyond `∑_a Γ_a` (e.g., from 50%
to 70% when every region has `Γ_a = 50%`) does not enlarge the uncertainty set. -/
theorem isBudgetFeasible_of_regionBudgets_of_sum_le
    {inst : Instance S C A} (hPart : inst.IsRegionPartition)
    (hDom : ∑ a : A, inst.regionBudget a ≤ inst.globalBudget)
    {y : C → ℝ} (hBin : ∀ c : C, IsBinary (y c))
    (hReg : ∀ a : A, ∑ c ∈ inst.regionComm a, y c ≤ inst.regionBudget a) :
    IsBudgetFeasible inst y := by
  refine ⟨hBin, ?_, hReg⟩
  rw [inst.sum_eq_sum_regionComm hPart y]
  exact (Finset.sum_le_sum fun a _ ↦ hReg a).trans hDom

/-- Affine demand vector `\tilde{Q}_c(y) = \overline{Q}_c + y_c \hat{Q}_c` associated with a
binary deviation indicator `y : C → ℝ` (Section 3.4, line 855). -/
def demandOfBinary (inst : Instance S C A) (y : C → ℝ) (c : C) : ℝ :=
  inst.nominalDemand c + y c * inst.devDemand c

lemma demandOfBinary_def (inst : Instance S C A) (y : C → ℝ) (c : C) :
    demandOfBinary inst y c = inst.nominalDemand c + y c * inst.devDemand c := rfl

@[simp, grind =]
lemma demandOfBinary_apply (inst : Instance S C A) (y : C → ℝ) (c : C) :
    demandOfBinary inst y c = inst.nominalDemand c + y c * inst.devDemand c := rfl

/-- At `y = 0`, `demandOfBinary` recovers the nominal demand `\overline{Q}`. -/
@[simp, grind =]
lemma demandOfBinary_zero (inst : Instance S C A) :
    demandOfBinary inst 0 = inst.nominalDemand := by
  ext c
  simp [demandOfBinary]

/-- The discrete regional budgeted demand uncertainty set $\mathcal{U}_Q$ (Section 3.4,
line 855). -/
def uncertaintySet (inst : Instance S C A) : Set (C → ℝ) :=
  demandOfBinary inst '' {y | IsBudgetFeasible inst y}

lemma uncertaintySet_def (inst : Instance S C A) :
    uncertaintySet inst = demandOfBinary inst '' {y | IsBudgetFeasible inst y} := rfl

@[simp, grind =]
lemma mem_uncertaintySet_iff {inst : Instance S C A} {Q : C → ℝ} :
    Q ∈ uncertaintySet inst ↔ ∃ y : C → ℝ, IsBudgetFeasible inst y ∧ demandOfBinary inst y = Q :=
  Iff.rfl

/-- Every scenario in `uncertaintySet inst` belongs to the continuous Bertsimas--Sim budgeted
uncertainty set `Optimization.budgetedUncertaintySet inst.nominalDemand inst.devDemand
inst.globalBudget`. -/
theorem uncertaintySet_subset_budgetedUncertaintySet (inst : Instance S C A) :
    uncertaintySet inst ⊆
      budgetedUncertaintySet inst.nominalDemand inst.devDemand inst.globalBudget := by
  rintro Q ⟨y, hy, rfl⟩
  rw [mem_budgetedUncertaintySet_iff]
  refine ⟨y, hy.mem_budgetPolytope, ?_⟩
  intro c
  simp [demandOfBinary, mul_comm]

/-- The set of budget-feasible binary vectors `{y | IsBudgetFeasible inst y}` is finite. -/
theorem finite_isBudgetFeasible (inst : Instance S C A) :
    {y : C → ℝ | IsBudgetFeasible inst y}.Finite := by
  have hSub : {y : C → ℝ | IsBudgetFeasible inst y} ⊆
      Set.univ.pi (fun _ : C ↦ ({(0 : ℝ), 1} : Set ℝ)) := by
    intro y hy c _
    rcases hy.1 c with h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1
  exact (Set.Finite.pi fun _ ↦ Set.toFinite _).subset hSub

/-- The discrete demand uncertainty set $\mathcal{U}_Q$ is finite. -/
theorem finite_uncertaintySet (inst : Instance S C A) :
    (uncertaintySet inst).Finite :=
  (finite_isBudgetFeasible inst).image (demandOfBinary inst)

/-- The nominal demand scenario `\overline{Q}` lies in $\mathcal{U}_Q$ whenever all budgets
are nonnegative. -/
theorem nominalDemand_mem_uncertaintySet {inst : Instance S C A}
    (hGlob : 0 ≤ inst.globalBudget) (hReg : ∀ a : A, 0 ≤ inst.regionBudget a) :
    inst.nominalDemand ∈ uncertaintySet inst :=
  ⟨0, isBudgetFeasible_zero_iff.mpr ⟨hGlob, hReg⟩, demandOfBinary_zero inst⟩

/-- Under nonnegative budgets, $\mathcal{U}_Q$ is nonempty. -/
theorem uncertaintySet_nonempty {inst : Instance S C A}
    (hGlob : 0 ≤ inst.globalBudget) (hReg : ∀ a : A, 0 ≤ inst.regionBudget a) :
    (uncertaintySet inst).Nonempty :=
  ⟨inst.nominalDemand, nominalDemand_mem_uncertaintySet hGlob hReg⟩

end UncertaintySet

/-! ### Inner Recourse Minimization, Strong LP Duality, and McCormick Linearization -/

section InnerRecoursePointwise

variable {C : Type*}

/-- Feasibility of the inner recourse vector `R : C → ℝ` for a given demand vector `Q : C → ℝ`
and total delivered quantity `delivered : C → ℝ` (`∑_{s,ℓ} Ψ_c^{sℓ}`):
`R_c + delivered_c ≥ Q_c` and `R_c ≥ 0` for all `c ∈ C`. -/
def IsInnerRecourseFeasible (Q delivered R : C → ℝ) : Prop :=
  ∀ c : C, Q c ≤ R c + delivered c ∧ 0 ≤ R c

lemma isInnerRecourseFeasible_def (Q delivered R : C → ℝ) :
    IsInnerRecourseFeasible Q delivered R =
      ∀ c : C, Q c ≤ R c + delivered c ∧ 0 ≤ R c := rfl

@[simp, grind =]
lemma isInnerRecourseFeasible_iff {Q delivered R : C → ℝ} :
    IsInnerRecourseFeasible Q delivered R ↔
      ∀ c : C, Q c ≤ R c + delivered c ∧ 0 ≤ R c := Iff.rfl

/-- Canonical optimal inner recourse vector `R^*_c = max (Q_c - delivered_c) 0`. -/
def optInnerRecourse (Q delivered : C → ℝ) (c : C) : ℝ :=
  max (Q c - delivered c) 0

lemma optInnerRecourse_def (Q delivered : C → ℝ) (c : C) :
    optInnerRecourse Q delivered c = max (Q c - delivered c) 0 := rfl

@[simp, grind =]
lemma optInnerRecourse_apply (Q delivered : C → ℝ) (c : C) :
    optInnerRecourse Q delivered c = max (Q c - delivered c) 0 := rfl

/-- `optInnerRecourse Q delivered` is feasible for the inner recourse LP. -/
theorem isInnerRecourseFeasible_optInnerRecourse (Q delivered : C → ℝ) :
    IsInnerRecourseFeasible Q delivered (optInnerRecourse Q delivered) := by
  intro c
  refine ⟨?_, le_max_right _ _⟩
  rw [optInnerRecourse_apply]
  have h1 : Q c - delivered c ≤ max (Q c - delivered c) 0 := le_max_left _ _
  linarith

/-- Dual feasibility of the inner minimization LP (Section 3.4, line 866 and
`\label{linearization1}`): `0 ≤ π_c ≤ F_c^D` for all `c ∈ C`. -/
def IsInnerDualFeasible (shortageCost π : C → ℝ) : Prop :=
  ∀ c : C, 0 ≤ π c ∧ π c ≤ shortageCost c

lemma isInnerDualFeasible_def (shortageCost π : C → ℝ) :
    IsInnerDualFeasible shortageCost π = ∀ c : C, 0 ≤ π c ∧ π c ≤ shortageCost c := rfl

@[simp, grind =]
lemma isInnerDualFeasible_iff {shortageCost π : C → ℝ} :
    IsInnerDualFeasible shortageCost π ↔ ∀ c : C, 0 ≤ π c ∧ π c ≤ shortageCost c := Iff.rfl

/-- Canonical optimal dual vector `π^*_c = F_c^D` if `delivered_c < Q_c`, else `0`. -/
noncomputable def optInnerDual (shortageCost Q delivered : C → ℝ) (c : C) : ℝ :=
  if delivered c < Q c then shortageCost c else 0

lemma optInnerDual_def (shortageCost Q delivered : C → ℝ) (c : C) :
    optInnerDual shortageCost Q delivered c =
      if delivered c < Q c then shortageCost c else 0 := rfl

end InnerRecoursePointwise

section RecourseAndLinearization

variable {S C A : Type*} [Fintype S] [Fintype C] [Fintype A]

/-- Closed-form inner recourse objective value `\sum_{c ∈ C} F_c^D \max(Q_c - delivered_c, 0)`. -/
def innerRecourseValue (shortageCost Q delivered : C → ℝ) : ℝ :=
  ∑ c : C, shortageCost c * max (Q c - delivered c) 0

lemma innerRecourseValue_def (shortageCost Q delivered : C → ℝ) :
    innerRecourseValue shortageCost Q delivered =
      ∑ c : C, shortageCost c * max (Q c - delivered c) 0 := rfl

/-- For nonnegative shortage costs `F_c^D ≥ 0`, `optInnerRecourse Q delivered` minimizes the
inner recourse objective `∑ c, F_c^D * R_c` over all feasible `R`. -/
theorem innerRecourseValue_le_of_feasible {shortageCost Q delivered R : C → ℝ}
    (hF : ∀ c : C, 0 ≤ shortageCost c) (hR : IsInnerRecourseFeasible Q delivered R) :
    innerRecourseValue shortageCost Q delivered ≤ ∑ c : C, shortageCost c * R c := by
  rw [innerRecourseValue_def]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hF c)
  exact max_le (by linarith [(hR c).1]) (hR c).2

/-- Exact infimal characterization of the inner minimization LP:
`sInf ((fun R ↦ ∑ c, F_c^D * R_c) '' {R | IsInnerRecourseFeasible Q delivered R}) =
 innerRecourseValue F^D Q delivered`. -/
theorem sInf_innerRecourse_eq {shortageCost Q delivered : C → ℝ}
    (hF : ∀ c : C, 0 ≤ shortageCost c) :
    sInf ((fun R : C → ℝ ↦ ∑ c : C, shortageCost c * R c) ''
      {R | IsInnerRecourseFeasible Q delivered R}) =
      innerRecourseValue shortageCost Q delivered := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ?_ ⟨optInnerRecourse Q delivered,
      isInnerRecourseFeasible_optInnerRecourse Q delivered, rfl⟩
    exact ⟨innerRecourseValue shortageCost Q delivered, by
      rintro _ ⟨R, hR, rfl⟩; exact innerRecourseValue_le_of_feasible hF hR⟩
  · refine le_csInf ⟨innerRecourseValue shortageCost Q delivered, optInnerRecourse Q delivered,
      isInnerRecourseFeasible_optInnerRecourse Q delivered, rfl⟩ ?_
    rintro _ ⟨R, hR, rfl⟩
    exact innerRecourseValue_le_of_feasible hF hR

/-- Weak LP duality for the inner recourse problem: for every dual-feasible `π`,
`∑ c, π_c * (Q_c - delivered_c) ≤ innerRecourseValue F^D Q delivered`. -/
theorem inner_weak_duality {shortageCost Q delivered π : C → ℝ}
    (hπ : IsInnerDualFeasible shortageCost π) :
    ∑ c : C, π c * (Q c - delivered c) ≤ innerRecourseValue shortageCost Q delivered := by
  rw [innerRecourseValue_def]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  by_cases hPos : 0 ≤ Q c - delivered c
  · rw [max_eq_left hPos]
    exact mul_le_mul_of_nonneg_right (hπ c).2 hPos
  · have hNeg : Q c - delivered c ≤ 0 := le_of_not_ge hPos
    rw [max_eq_right hNeg, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hπ c).1 hNeg

/-- Exact strong LP duality for the inner recourse problem: `optInnerDual` is dual-feasible and
attains `innerRecourseValue F^D Q delivered`. -/
theorem inner_strong_duality_witness {shortageCost Q delivered : C → ℝ}
    (hF : ∀ c : C, 0 ≤ shortageCost c) :
    IsInnerDualFeasible shortageCost (optInnerDual shortageCost Q delivered) ∧
      ∑ c : C, optInnerDual shortageCost Q delivered c * (Q c - delivered c) =
        innerRecourseValue shortageCost Q delivered := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · unfold optInnerDual
    split_ifs
    · exact ⟨hF c, le_rfl⟩
    · exact ⟨le_rfl, hF c⟩
  · rw [innerRecourseValue_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    unfold optInnerDual
    split_ifs with hlt
    · rw [max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), zero_mul, mul_zero]

/-- Strong LP duality identity for the inner recourse minimization problem:
`sSup {∑ c, π_c * (Q_c - delivered_c) | 0 ≤ π ≤ F^D} = innerRecourseValue F^D Q delivered`. -/
theorem inner_strong_duality {shortageCost Q delivered : C → ℝ}
    (hF : ∀ c : C, 0 ≤ shortageCost c) :
    sSup ((fun π : C → ℝ ↦ ∑ c : C, π c * (Q c - delivered c)) ''
      {π | IsInnerDualFeasible shortageCost π}) =
      innerRecourseValue shortageCost Q delivered := by
  obtain ⟨hπFeas, hπEq⟩ := inner_strong_duality_witness (Q := Q) (delivered := delivered) hF
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨innerRecourseValue shortageCost Q delivered,
      optInnerDual shortageCost Q delivered, hπFeas, hπEq⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact inner_weak_duality hπ
  · refine le_csSup ?_ ⟨optInnerDual shortageCost Q delivered, hπFeas, hπEq⟩
    exact ⟨innerRecourseValue shortageCost Q delivered, by
      rintro _ ⟨π, hπ, rfl⟩; exact inner_weak_duality hπ⟩

/-- Bilevel max-min worst-case recourse value $OPT(\Gamma_Q)$ (Section 3.4, lines 858--864):
`sSup { innerRecourseValue F^D (\tilde{Q}(y)) delivered | IsBudgetFeasible inst y }`. -/
noncomputable def bilevelRecourseOpt (inst : Instance S C A) (delivered : C → ℝ) : ℝ :=
  sSup ((fun y : C → ℝ ↦ innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered) ''
    {y | IsBudgetFeasible inst y})

lemma bilevelRecourseOpt_def (inst : Instance S C A) (delivered : C → ℝ) :
    bilevelRecourseOpt inst delivered =
      sSup ((fun y : C → ℝ ↦
        innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered) ''
        {y | IsBudgetFeasible inst y}) := rfl

/-- On any nonempty uncertainty set (i.e., `0 ≤ Γ` and `0 ≤ Γ_a`), the finite max-min problem
`bilevelRecourseOpt` attains its maximum at some budget-feasible binary vector `y*`. -/
theorem exists_isGreatest_bilevelRecourseOpt {inst : Instance S C A} (delivered : C → ℝ)
    (hGlob : 0 ≤ inst.globalBudget) (hReg : ∀ a : A, 0 ≤ inst.regionBudget a) :
    ∃ y : C → ℝ, IsBudgetFeasible inst y ∧
      innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered =
        bilevelRecourseOpt inst delivered ∧
      ∀ y' : C → ℝ, IsBudgetFeasible inst y' →
        innerRecourseValue inst.shortageCost (demandOfBinary inst y') delivered ≤
          bilevelRecourseOpt inst delivered := by
  let f : (C → ℝ) → ℝ := fun y ↦
    innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered
  let S_img : Set ℝ := f '' {y | IsBudgetFeasible inst y}
  have hFin : S_img.Finite := (finite_isBudgetFeasible inst).image f
  have hNe : S_img.Nonempty := ⟨f 0, 0, isBudgetFeasible_zero_iff.mpr ⟨hGlob, hReg⟩, rfl⟩
  obtain ⟨v, hvMem, hvMax⟩ := hFin.exists_maximal hNe
  have hGreatest : IsGreatest S_img v := by
    refine ⟨hvMem, fun x hx ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hvMax hx hlt.le |>.not_gt hlt
  have hvEq : v = bilevelRecourseOpt inst delivered := hGreatest.csSup_eq.symm
  rcases hvMem with ⟨y, hy, hyEq⟩
  refine ⟨y, hy, hyEq.trans hvEq, fun y' hy' ↦ ?_⟩
  rw [← hvEq]
  exact hGreatest.2 ⟨y', hy', rfl⟩

/-- Every budget-feasible scenario `y` has inner recourse value at most `bilevelRecourseOpt`. -/
theorem innerRecourseValue_le_bilevelRecourseOpt {inst : Instance S C A} {delivered y : C → ℝ}
    (hy : IsBudgetFeasible inst y) :
    innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered ≤
      bilevelRecourseOpt inst delivered := by
  have hBdd : BddAbove ((fun y' : C → ℝ ↦
      innerRecourseValue inst.shortageCost (demandOfBinary inst y') delivered) ''
      {y' | IsBudgetFeasible inst y'}) :=
    ((finite_isBudgetFeasible inst).image _).bddAbove
  exact le_csSup hBdd ⟨y, hy, rfl⟩

/-! ### Exact McCormick Linearization (Section 3.4, Eq. `\label{final_mip}`) -/

/-- Exactness of the McCormick bilinear linearization constraints `\label{linearization1}`--
`\label{linearization4}` (lines 873--881): for binary `y ∈ {0, 1}` and bounded `0 ≤ π ≤ U`,
a nonnegative scalar `δ ≥ 0` satisfies `δ ≤ π`, `δ ≤ U * y`, and `δ ≥ π - U * (1 - y)` if and
only if `δ = y * π`. -/
theorem mccormick_binary_exact {U y π δ : ℝ}
    (hy : IsBinary y) (hπ0 : 0 ≤ π) (hπU : π ≤ U) :
    (0 ≤ δ ∧ δ ≤ π ∧ δ ≤ U * y ∧ π - U * (1 - y) ≤ δ) ↔ δ = y * π := by
  rcases hy with rfl | rfl
  · simp only [zero_mul, mul_zero, sub_zero, mul_one]
    constructor
    · rintro ⟨h0, _, hle, _⟩
      exact le_antisymm hle h0
    · rintro rfl
      exact ⟨le_rfl, hπ0, le_rfl, by linarith⟩
  · simp only [one_mul, mul_one, sub_self, mul_zero, sub_zero]
    constructor
    · rintro ⟨_, hle, _, hge⟩
      exact le_antisymm hle hge
    · rintro rfl
      exact ⟨hπ0, le_rfl, hπU, le_rfl⟩

/-- Decision variables `(y, π, δ)` for the linearized scenario-generation MILP `\label{final_mip}`
(Section 3.4, lines 867--883). -/
@[ext]
structure ScenarioGenSolution (C : Type*) where
  /-- Binary indicator `y_c ∈ {0, 1}` of maximum demand deviation at community `c`. -/
  y : C → ℝ
  /-- Dual variable `π_c ∈ [0, F_c^D]` for recourse constraint `\label{dualize_this}`. -/
  pi : C → ℝ
  /-- Linearization variable `δ_c = y_c * π_c ≥ 0`. -/
  delta : C → ℝ

/-- Feasibility predicate for the scenario-generation MILP `\label{final_mip}`
(Section 3.4, lines 871--882). -/
def IsFeasibleScenarioGen (inst : Instance S C A) (sol : ScenarioGenSolution C) : Prop :=
  IsBudgetFeasible inst sol.y ∧
    IsInnerDualFeasible inst.shortageCost sol.pi ∧
    ∀ c : C,
      0 ≤ sol.delta c ∧
        sol.delta c ≤ sol.pi c ∧
        sol.delta c ≤ inst.shortageCost c * sol.y c ∧
        sol.pi c - inst.shortageCost c * (1 - sol.y c) ≤ sol.delta c

lemma isFeasibleScenarioGen_def (inst : Instance S C A) (sol : ScenarioGenSolution C) :
    IsFeasibleScenarioGen inst sol =
      (IsBudgetFeasible inst sol.y ∧
        IsInnerDualFeasible inst.shortageCost sol.pi ∧
        ∀ c : C,
          0 ≤ sol.delta c ∧
            sol.delta c ≤ sol.pi c ∧
            sol.delta c ≤ inst.shortageCost c * sol.y c ∧
            sol.pi c - inst.shortageCost c * (1 - sol.y c) ≤ sol.delta c) := rfl

@[simp, grind =]
lemma isFeasibleScenarioGen_iff {inst : Instance S C A} {sol : ScenarioGenSolution C} :
    IsFeasibleScenarioGen inst sol ↔
      IsBudgetFeasible inst sol.y ∧
        IsInnerDualFeasible inst.shortageCost sol.pi ∧
        ∀ c : C,
          0 ≤ sol.delta c ∧
            sol.delta c ≤ sol.pi c ∧
            sol.delta c ≤ inst.shortageCost c * sol.y c ∧
            sol.pi c - inst.shortageCost c * (1 - sol.y c) ≤ sol.delta c := Iff.rfl

/-- Every feasible solution to `\label{final_mip}` satisfies `δ_c = y_c * π_c` identically. -/
theorem IsFeasibleScenarioGen.delta_eq_mul {inst : Instance S C A} {sol : ScenarioGenSolution C}
    (hSol : IsFeasibleScenarioGen inst sol) (c : C) :
    sol.delta c = sol.y c * sol.pi c :=
  (mccormick_binary_exact (hSol.1.1 c) (hSol.2.1 c).1 (hSol.2.1 c).2).mp (hSol.2.2 c)

/-- Objective function of the linearized scenario-generation MILP `\label{final_mip}`
(Section 3.4, line 870), parameterized by the total delivered amount `delivered c =
∑_{s ∈ S} ∑_{ℓ ∈ D_s} Ψ_c^{sℓ}` at each community `c`. -/
def scenarioGenObj (inst : Instance S C A) (delivered : C → ℝ) (sol : ScenarioGenSolution C) : ℝ :=
  ∑ c : C, (inst.nominalDemand c * sol.pi c + sol.delta c * inst.devDemand c) -
    ∑ c : C, sol.pi c * delivered c

lemma scenarioGenObj_def (inst : Instance S C A) (delivered : C → ℝ)
    (sol : ScenarioGenSolution C) :
    scenarioGenObj inst delivered sol =
      ∑ c : C, (inst.nominalDemand c * sol.pi c + sol.delta c * inst.devDemand c) -
        ∑ c : C, sol.pi c * delivered c := rfl

/-- On any feasible solution `(y, π, δ)` of `\label{final_mip}`, the linearized objective equals
the bilinear dualized inner-LP objective `∑ c, π_c * (\tilde{Q}_c(y) - delivered_c)`. -/
theorem IsFeasibleScenarioGen.obj_eq_dual_inner {inst : Instance S C A} {delivered : C → ℝ}
    {sol : ScenarioGenSolution C} (hSol : IsFeasibleScenarioGen inst sol) :
    scenarioGenObj inst delivered sol =
      ∑ c : C, sol.pi c * (demandOfBinary inst sol.y c - delivered c) := by
  rw [scenarioGenObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hSol.delta_eq_mul c, demandOfBinary_apply]
  ring

/-- Upper bound: every feasible solution of `\label{final_mip}` has objective value at most
`bilevelRecourseOpt inst delivered`. -/
theorem IsFeasibleScenarioGen.obj_le_bilevelRecourseOpt {inst : Instance S C A}
    {delivered : C → ℝ} {sol : ScenarioGenSolution C} (hSol : IsFeasibleScenarioGen inst sol) :
    scenarioGenObj inst delivered sol ≤ bilevelRecourseOpt inst delivered := by
  rw [hSol.obj_eq_dual_inner]
  exact (inner_weak_duality hSol.2.1).trans
    (innerRecourseValue_le_bilevelRecourseOpt hSol.1)

/-- Main exact reformulation theorem for Section 3.4:
under nonnegative shortage costs and nonnegative global/regional budgets, the single-level
linearized MILP `\label{final_mip}` admits an optimal feasible solution whose objective equals
the bilevel max-min recourse value `bilevelRecourseOpt inst delivered` (`OPT(Γ_Q)`), and its
supremum equals `bilevelRecourseOpt inst delivered`. -/
theorem scenarioGen_exact_reformulation {inst : Instance S C A} (delivered : C → ℝ)
    (hF : ∀ c : C, 0 ≤ inst.shortageCost c)
    (hGlob : 0 ≤ inst.globalBudget) (hReg : ∀ a : A, 0 ≤ inst.regionBudget a) :
    (∃ sol : ScenarioGenSolution C,
      IsFeasibleScenarioGen inst sol ∧
        scenarioGenObj inst delivered sol = bilevelRecourseOpt inst delivered) ∧
    sSup (scenarioGenObj inst delivered '' {sol | IsFeasibleScenarioGen inst sol}) =
      bilevelRecourseOpt inst delivered := by
  obtain ⟨y, hyFeas, hyEq, _⟩ := exists_isGreatest_bilevelRecourseOpt delivered hGlob hReg
  let πStar : C → ℝ := optInnerDual inst.shortageCost (demandOfBinary inst y) delivered
  obtain ⟨hπFeas, hπEq⟩ :=
    inner_strong_duality_witness (Q := demandOfBinary inst y) (delivered := delivered) hF
  let solStar : ScenarioGenSolution C :=
    { y := y
      pi := πStar
      delta := fun c ↦ y c * πStar c }
  have hSolFeas : IsFeasibleScenarioGen inst solStar := by
    refine ⟨hyFeas, hπFeas, fun c ↦ ?_⟩
    exact (mccormick_binary_exact (hyFeas.1 c) (hπFeas c).1 (hπFeas c).2).mpr rfl
  have hSolObj : scenarioGenObj inst delivered solStar = bilevelRecourseOpt inst delivered := by
    rw [hSolFeas.obj_eq_dual_inner]
    exact hπEq.trans hyEq
  refine ⟨⟨solStar, hSolFeas, hSolObj⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨bilevelRecourseOpt inst delivered, solStar, hSolFeas, hSolObj⟩ ?_
    rintro _ ⟨sol, hSol, rfl⟩
    exact hSol.obj_le_bilevelRecourseOpt
  · refine le_csSup ?_ ⟨solStar, hSolFeas, hSolObj⟩
    exact ⟨bilevelRecourseOpt inst delivered, by
      rintro _ ⟨sol, hSol, rfl⟩; exact hSol.obj_le_bilevelRecourseOpt⟩

/-! ### Compiled-Source Erratum Witness for Eq. `\label{dualize_this}` (line 861) -/

/-- Literal inner recourse value corresponding to Eq. `\label{dualize_this}` as written on
line 861 of `Paper.tex`, where the right-hand side is `\overline{Q}_c + \hat{Q}_c` (omitting
the factor `y_c` on `\hat{Q}_c`). -/
def literalDualizeThisValue (inst : Instance S C A) (delivered : C → ℝ) : ℝ :=
  innerRecourseValue inst.shortageCost (fun c ↦ inst.nominalDemand c + inst.devDemand c) delivered

/-- Counterexample demonstrating that Eq. `\label{dualize_this}` (line 861) as literally printed
(`R_c + ∑_{s,ℓ} Ψ_c^{sℓ} ≥ \overline{Q}_c + \hat{Q}_c`, omitting `y_c`) is strictly larger than
the true budgeted recourse value `OPT(Γ_Q)` (and the MILP `\label{final_mip}` value) on a
concrete non-degenerate 2-community, 1-satellite, 1-region R-2EVRP-UAV instance satisfying every
standing assumption of the paper (`Γ = 1 < 2 = |C|`, all parameters strictly positive). -/
theorem exists_literal_dualize_this_strictly_gt_bilevelOpt :
    ∃ (inst : Instance Unit (Fin 2) Unit) (delivered : Fin 2 → ℝ),
      inst.HasNonnegParams ∧
      inst.IsCoveringSatellites ∧
      inst.IsRegionPartition ∧
      bilevelRecourseOpt inst delivered < literalDualizeThisValue inst delivered := by
  let inst : Instance Unit (Fin 2) Unit :=
    { truckArcs := {(depotNode, satNode ()), (satNode (), depotNode)}
      truckTime := fun _ _ ↦ 1
      reachComm := fun _ ↦ Finset.univ
      droneArcs := fun _ ↦
        {(satNode (), commNode 0), (commNode 0, satNode ()),
         (satNode (), commNode 1), (commNode 1, satNode ())}
      droneTime := fun _ _ ↦ 1
      maxTrucks := 1
      maxDronesPerTruck := 1
      droneRange := 10
      maxLoad := 10
      bigM := 100
      delayCost := fun _ ↦ 1
      unreachedCost := fun _ ↦ 10000
      shortageCost := fun _ ↦ 10
      nominalDemand := fun _ ↦ 4
      devDemand := fun _ ↦ 2
      regionComm := fun _ ↦ Finset.univ
      globalBudget := 1
      regionBudget := fun _ ↦ 1 }
  let delivered : Fin 2 → ℝ := fun _ ↦ 4
  refine ⟨inst, delivered, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      fun _ ↦ by norm_num⟩
  · intro c; exact ⟨(), Finset.mem_univ c⟩
  · exact ⟨fun c ↦ ⟨(), Finset.mem_univ c⟩, fun a₁ a₂ hne ↦ absurd (Subsingleton.elim a₁ a₂) hne⟩
  · have hLit : literalDualizeThisValue inst delivered = 40 := by
      simp [literalDualizeThisValue, innerRecourseValue, inst, delivered]
      norm_num
    have hOptLe : bilevelRecourseOpt inst delivered ≤ 20 := by
      rw [bilevelRecourseOpt_def]
      refine csSup_le ⟨innerRecourseValue inst.shortageCost (demandOfBinary inst 0) delivered,
        0, isBudgetFeasible_zero_iff.mpr ⟨by norm_num, fun _ ↦ by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h0 : 0 ≤ y 0 := (hy.1 0).nonneg
      have h1 : 0 ≤ y 1 := (hy.1 1).nonneg
      have hSum : y 0 + y 1 ≤ 1 := by
        simpa [inst, Fin.sum_univ_two] using hy.2.1
      have hVal : innerRecourseValue inst.shortageCost (demandOfBinary inst y) delivered =
          20 * (y 0 + y 1) := by
        simp only [innerRecourseValue, demandOfBinary, inst, delivered, Fin.sum_univ_two]
        have hm0 : max (4 + y 0 * 2 - 4) 0 = 2 * y 0 := by
          rw [show 4 + y 0 * 2 - 4 = 2 * y 0 by ring, max_eq_left (by linarith)]
        have hm1 : max (4 + y 1 * 2 - 4) 0 = 2 * y 1 := by
          rw [show 4 + y 1 * 2 - 4 = 2 * y 1 by ring, max_eq_left (by linarith)]
        rw [hm0, hm1]
        ring
      dsimp only
      rw [hVal]
      linarith
    linarith

end RecourseAndLinearization

end Papers.arxiv_2207_11879
