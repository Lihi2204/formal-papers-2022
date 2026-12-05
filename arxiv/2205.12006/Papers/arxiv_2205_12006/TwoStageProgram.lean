module

/-
Source paper attribution (adapted work):
Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur, "Neur2SP: Neural Two-Stage
Stochastic Programming," arXiv:2205.12006v2 (2022), https://arxiv.org/abs/2205.12006.
Copyright (c) 2022 Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur. Licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties;
see Section 5 disclaimer of warranties).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
No endorsement by the original authors or licensor is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.LinearProgramming.BlockAngular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-Stage Stochastic Programming and Extensive Formulations

Mathematical formalization of Section 2.1 of Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and
Merve Bodur, *Neur2SP: Neural Two-Stage Stochastic Programming* (`arXiv:2205.12006v2`):

1. **General two-stage stochastic programs with recourse**:
   `Papers.arxiv_2205_12006.TwoStageRecourseModel` represents
   $\min_{x \in \mathcal{X}} \{ c^\top x + \mathbb{E}_\xi[Q(x, \xi)] \}$ with recourse value
   function $Q(x, \xi) = \inf_{y \in \mathcal{Y}(x, \xi)} F(y, \xi)$ over an unrestricted
   second-stage decision type `Y`, uniformly covering continuous linear (LP), mixed-integer (MIP),
   and nonlinear (NLP) recourse subproblems.
2. **Discrete scenario measures and sample-average extensive form**: finite-scenario measures
   $\sum_{k=1}^K p_k \delta_{\xi_k}$ (`Papers.arxiv_2205_12006.discreteScenarioMeasure`), reduction
   of the Bochner expected recourse and expected objective to the finite-scenario value-function
   extensive form $\mathrm{EF}(K)$, and permutation invariance under scenario relabeling.
3. **Monolithic extensive form and deterministic reformulation equivalence**: exact equivalence of
   infimal objective values and global minimizers between the value-function extensive form
   $\min_{x \in \mathcal{X}} \{ c^\top x + \sum_{k=1}^K p_k Q(x, \xi_k) \}$ and the monolithic
   extensive form
   $\min_{x, y} \{ c^\top x + \sum_{k=1}^K p_k F(y_k, \xi_k) :
   x \in \mathcal{X},\, y_k \in \mathcal{Y}(x, \xi_k)\ \forall k \}$, scenario-wise decoupling of
   second-stage decisions for fixed first-stage solutions, and linear scaling of extensive-form
   variables and constraints in the scenario count $K$.
4. **Concrete mixed-integer recourse instantiation**: a two-dimensional continuous-first-stage,
   binary-second-stage recourse model on $[0, 5]^2$ with stochastic vector scenarios in
   $\mathbb{R}^2$ witnessing joint satisfiability of all extensive-form equivalence hypotheses.

## Main declarations

- **Two-stage recourse model & expectation objective**:
  - `Papers.arxiv_2205_12006.TwoStageRecourseModel`
  - `Papers.arxiv_2205_12006.TwoStageRecourseModel.recourseValue`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.recourseValue_le`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.le_recourseValue`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.recourseValue_eq_of_isMinOn`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.recourseValue_eq_infimalValue`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.convexOn_recourseValue`
  - `Papers.arxiv_2205_12006.TwoStageRecourseModel.expectedRecourse`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.expectedObjective`
- **Discrete scenario measure & value-function extensive form**:
  - `Papers.arxiv_2205_12006.discreteScenarioMeasure`,
    `Papers.arxiv_2205_12006.isProbabilityMeasure_discreteScenarioMeasure`,
    `Papers.arxiv_2205_12006.discreteScenarioMeasure_comp_perm`
  - `Papers.arxiv_2205_12006.TwoStageRecourseModel.efRecourse`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.efValueObj`,
    `Papers.arxiv_2205_12006.convexOn_efRecourse`
  - `Papers.arxiv_2205_12006.expectedRecourse_discreteScenarioMeasure`,
    `Papers.arxiv_2205_12006.expectedObjective_discreteScenarioMeasure`,
    `Papers.arxiv_2205_12006.expectedRecourse_discreteScenarioMeasure_of_measurable`,
    `Papers.arxiv_2205_12006.expectedObjective_discreteScenarioMeasure_of_measurable`
  - `Papers.arxiv_2205_12006.efRecourse_comp_perm`,
    `Papers.arxiv_2205_12006.efValueObj_comp_perm`
- **Monolithic extensive form, equivalence & linear size scaling**:
  - `Papers.arxiv_2205_12006.TwoStageRecourseModel.IsMonolithicEFFeasible`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.monolithicEFFeasibleSet`,
    `Papers.arxiv_2205_12006.TwoStageRecourseModel.monolithicEFObj`
  - `Papers.arxiv_2205_12006.efValueObj_le_monolithicEFObj`,
    `Papers.arxiv_2205_12006.monolithicEFFeasibleSet_nonempty_iff`,
    `Papers.arxiv_2205_12006.bddBelow_monolithicEFObj_iff_bddBelow_efValueObj`,
    `Papers.arxiv_2205_12006.sInf_efValueObj_eq_sInf_monolithicEFObj`,
    `Papers.arxiv_2205_12006.isMinOn_efValueObj_of_isMinOn_monolithicEFObj`,
    `Papers.arxiv_2205_12006.monolithicEFObj_eq_efValueObj_of_forall_isMinOn`,
    `Papers.arxiv_2205_12006.isMinOn_monolithicEFObj_of_isMinOn_efValueObj`,
    `Papers.arxiv_2205_12006.isMinOn_monolithicEFObj_fiber_of_forall_isMinOn`,
    `Papers.arxiv_2205_12006.forall_isMinOn_of_isMinOn_monolithicEFObj_fiber`
  - `Papers.arxiv_2205_12006.efTotalVariables`,
    `Papers.arxiv_2205_12006.efTotalConstraints`,
    `Papers.arxiv_2205_12006.efTotalVariables_succ`,
    `Papers.arxiv_2205_12006.efTotalConstraints_succ`
- **Concrete mixed-integer recourse model witness**:
  - `Papers.arxiv_2205_12006.binaryRecourseInvestmentExample`,
    `Papers.arxiv_2205_12006.binaryRecourseInvestmentExample_ef_equiv`

## Source correspondence

`sections/02_prelim.tex` (`\label{sec:preliminaries_twosp}`,
lines 13–59 of `arXiv:2205.12006v2`), together with Section 1 (`sections/01_intro.tex`, line 49)
and Appendix A (`sections/08_Appendix.tex`, `\label{app:symbols}`, Table `\label{tab:symbols}`):
- Expectation formulation $\min_x \{ c^\top x + \mathbb{E}_\xi[Q(x, \xi)] : x \in \mathcal{X} \}$
  (`02_prelim.tex` lines 15–31): `TwoStageRecourseModel`, `TwoStageRecourseModel.recourseValue`,
  `TwoStageRecourseModel.expectedRecourse`, `TwoStageRecourseModel.expectedObjective`.
- Finite-scenario extensive form
  $\mathrm{EF}(K) \equiv \min_x \{ c^\top x + \sum_{k=1}^K p_k Q(x, \xi_k) : x \in \mathcal{X} \}$
  (`02_prelim.tex` lines 32–46): `discreteScenarioMeasure`,
  `isProbabilityMeasure_discreteScenarioMeasure`, `TwoStageRecourseModel.efRecourse`,
  `TwoStageRecourseModel.efValueObj`, `expectedRecourse_discreteScenarioMeasure`,
  `expectedObjective_discreteScenarioMeasure`, `efRecourse_comp_perm`, `efValueObj_comp_perm`.
- Monolithic deterministic reformulation
  $\min_{x, y} \{ c^\top x + \sum_{k=1}^K p_k F(y_k, \xi_k) :
  x \in \mathcal{X},\, y_k \in \mathcal{Y}(x, \xi_k)\ \forall k = 1, \ldots, K \}$
  (`02_prelim.tex` lines 47–48) and scenario-wise recourse decoupling (`01_intro.tex` line 49):
  `TwoStageRecourseModel.IsMonolithicEFFeasible`, `TwoStageRecourseModel.monolithicEFFeasibleSet`,
  `TwoStageRecourseModel.monolithicEFObj`, `efValueObj_le_monolithicEFObj`,
  `monolithicEFFeasibleSet_nonempty_iff`, `bddBelow_monolithicEFObj_iff_bddBelow_efValueObj`,
  `sInf_efValueObj_eq_sInf_monolithicEFObj`, `isMinOn_efValueObj_of_isMinOn_monolithicEFObj`,
  `isMinOn_monolithicEFObj_of_isMinOn_efValueObj`,
  `isMinOn_monolithicEFObj_fiber_of_forall_isMinOn`,
  `forall_isMinOn_of_isMinOn_monolithicEFObj_fiber`.
- Linear growth of extensive-form variables and constraints in the scenario count $K$
  (`02_prelim.tex` line 57): `efTotalVariables`, `efTotalConstraints`, `efTotalVariables_succ`,
  `efTotalConstraints_succ`.
-/

@[expose] public section

open Optimization

namespace Papers.arxiv_2205_12006

open scoped ENNReal

/-! ### 1. Two-stage stochastic recourse model, value function, and expectation objective -/

/-- A two-stage stochastic program with recourse over first-stage dimension `n`, uncertainty space
`Ξ`, and second-stage decision carrier `Y`, modeling
$\min_{x \in \mathcal{X}} \{ c^\top x + \mathbb{E}_\xi[Q(x, \xi)] \}$ with recourse subproblem
$Q(x, \xi) = \inf_{y \in \mathcal{Y}(x, \xi)} F(y, \xi)$. Keeping the second-stage decision carrier
`Y` unconstrained represents continuous linear (LP), mixed-integer (MIP), and nonlinear (NLP)
second-stage recourse problems uniformly. -/
@[ext]
structure TwoStageRecourseModel (n : ℕ) (Ξ Y : Type*) where
  /-- First-stage objective coefficient vector $c \in \mathbb{R}^n$. -/
  firstStageCost : Fin n → ℝ
  /-- First-stage feasible set $\mathcal{X} \subseteq \mathbb{R}^n$. -/
  firstStageFeasible : Set (Fin n → ℝ)
  /-- Scenario-specific second-stage feasible set $\mathcal{Y}(x, \xi) \subseteq Y$ given
  first-stage decision $x \in \mathbb{R}^n$ and scenario realization $\xi \in \Xi$. -/
  secondStageFeasible : (Fin n → ℝ) → Ξ → Set Y
  /-- Second-stage recourse cost $F(y, \xi) \in \mathbb{R}$ for recourse decision $y \in Y$ under
  realization $\xi \in \Xi$. -/
  secondStageCost : Y → Ξ → ℝ

namespace TwoStageRecourseModel

section ValueAndExpectation

variable {n : ℕ} {Ξ Y : Type*}

/-- Optimal second-stage recourse value function
$Q(x, \xi) = \inf \{ F(y, \xi) : y \in \mathcal{Y}(x, \xi) \}$ for first-stage decision
`x : Fin n → ℝ` and realization `ξ : Ξ`. -/
noncomputable def recourseValue (P : TwoStageRecourseModel n Ξ Y) (x : Fin n → ℝ) (ξ : Ξ) : ℝ :=
  sInf ((fun y ↦ P.secondStageCost y ξ) '' P.secondStageFeasible x ξ)

lemma recourseValue_def (P : TwoStageRecourseModel n Ξ Y) (x : Fin n → ℝ) (ξ : Ξ) :
    P.recourseValue x ξ = sInf ((fun y ↦ P.secondStageCost y ξ) '' P.secondStageFeasible x ξ) :=
  rfl

@[simp, grind =]
lemma recourseValue_apply (P : TwoStageRecourseModel n Ξ Y) (x : Fin n → ℝ) (ξ : Ξ) :
    P.recourseValue x ξ = sInf ((fun y ↦ P.secondStageCost y ξ) '' P.secondStageFeasible x ξ) :=
  rfl

/-- When the second-stage cost on $\mathcal{Y}(x, \xi)$ is bounded below, every feasible recourse
decision $y \in \mathcal{Y}(x, \xi)$ satisfies $Q(x, \xi) \le F(y, \xi)$. -/
theorem recourseValue_le {P : TwoStageRecourseModel n Ξ Y} {x : Fin n → ℝ} {ξ : Ξ} {y : Y}
    (hBdd : BddBelow ((fun y' ↦ P.secondStageCost y' ξ) '' P.secondStageFeasible x ξ))
    (hy : y ∈ P.secondStageFeasible x ξ) :
    P.recourseValue x ξ ≤ P.secondStageCost y ξ :=
  csInf_le hBdd ⟨y, hy, rfl⟩

/-- If $\mathcal{Y}(x, \xi)$ is nonempty and $m \le F(y, \xi)$ for every feasible recourse decision
$y \in \mathcal{Y}(x, \xi)$, then $m \le Q(x, \xi)$. -/
theorem le_recourseValue {P : TwoStageRecourseModel n Ξ Y} {x : Fin n → ℝ} {ξ : Ξ} {m : ℝ}
    (hNe : (P.secondStageFeasible x ξ).Nonempty)
    (hLe : ∀ y ∈ P.secondStageFeasible x ξ, m ≤ P.secondStageCost y ξ) :
    m ≤ P.recourseValue x ξ :=
  le_csInf (hNe.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hLe y hy)

/-- If $y \in \mathcal{Y}(x, \xi)$ minimizes $y' \mapsto F(y', \xi)$ on $\mathcal{Y}(x, \xi)$, then
$Q(x, \xi) = F(y, \xi)$. -/
theorem recourseValue_eq_of_isMinOn {P : TwoStageRecourseModel n Ξ Y} {x : Fin n → ℝ} {ξ : Ξ}
    {y : Y} (hy : y ∈ P.secondStageFeasible x ξ)
    (hMin : IsMinOn (fun y' ↦ P.secondStageCost y' ξ) (P.secondStageFeasible x ξ) y) :
    P.recourseValue x ξ = P.secondStageCost y ξ :=
  sInf_eq_value_of_isMinOn hMin hy

/-- Identification of $Q(x, \xi)$ with `Optimization.infimalValue` over the joint graph
$\{(x', y) \mid y \in \mathcal{Y}(x', \xi)\}$. -/
theorem recourseValue_eq_infimalValue (P : TwoStageRecourseModel n Ξ Y) (x : Fin n → ℝ) (ξ : Ξ) :
    P.recourseValue x ξ =
      infimalValue {p : (Fin n → ℝ) × Y | p.2 ∈ P.secondStageFeasible p.1 ξ}
        (fun p ↦ P.secondStageCost p.2 ξ) x := by
  simp only [recourseValue_apply, infimalValue_apply]
  rfl

/-- In a real vector space second-stage carrier `Y`, if the joint feasibility graph
$\{(x, y) \mid y \in \mathcal{Y}(x, \xi)\}$ is convex, $(x, y) \mapsto F(y, \xi)$ is convex on that
graph, and all nonempty scenario fibers are bounded below, then $x \mapsto Q(x, \xi)$ is convex on
the projected feasible domain $\{x \mid (\mathcal{Y}(x, \xi)).\mathrm{Nonempty}\}$. -/
theorem convexOn_recourseValue {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {P : TwoStageRecourseModel n Ξ Y} {ξ : Ξ}
    (hGraph : Convex ℝ {p : (Fin n → ℝ) × Y | p.2 ∈ P.secondStageFeasible p.1 ξ})
    (hCost : ConvexOn ℝ {p : (Fin n → ℝ) × Y | p.2 ∈ P.secondStageFeasible p.1 ξ}
      (fun p ↦ P.secondStageCost p.2 ξ))
    (hBdd : ∀ x, (P.secondStageFeasible x ξ).Nonempty →
      BddBelow ((fun y ↦ P.secondStageCost y ξ) '' P.secondStageFeasible x ξ)) :
    ConvexOn ℝ (Prod.fst '' {p : (Fin n → ℝ) × Y | p.2 ∈ P.secondStageFeasible p.1 ξ})
      (fun x ↦ P.recourseValue x ξ) := by
  have hEq : (fun x ↦ P.recourseValue x ξ) =
      infimalValue {p : (Fin n → ℝ) × Y | p.2 ∈ P.secondStageFeasible p.1 ξ}
        (fun p ↦ P.secondStageCost p.2 ξ) := by
    funext x
    exact P.recourseValue_eq_infimalValue x ξ
  rw [hEq]
  refine convexOn_infimalValue hGraph hCost ?_
  rintro x ⟨⟨x', y⟩, hy, rfl⟩
  exact hBdd x' ⟨y, hy⟩

/-- Expected second-stage recourse value $\mathbb{E}_\xi[Q(x, \xi)] = \int Q(x, \xi)\,d\mathbb{P}$
under scenario distribution `ℙ`. -/
noncomputable def expectedRecourse (P : TwoStageRecourseModel n Ξ Y) {mΞ : MeasurableSpace Ξ}
    (ℙ : MeasureTheory.Measure Ξ) (x : Fin n → ℝ) : ℝ :=
  ∫ ξ, P.recourseValue x ξ ∂ℙ

lemma expectedRecourse_def (P : TwoStageRecourseModel n Ξ Y) {mΞ : MeasurableSpace Ξ}
    (ℙ : MeasureTheory.Measure Ξ) (x : Fin n → ℝ) :
    P.expectedRecourse ℙ x = ∫ ξ, P.recourseValue x ξ ∂ℙ :=
  rfl

@[simp, grind =]
lemma expectedRecourse_apply (P : TwoStageRecourseModel n Ξ Y) {mΞ : MeasurableSpace Ξ}
    (ℙ : MeasureTheory.Measure Ξ) (x : Fin n → ℝ) :
    P.expectedRecourse ℙ x = ∫ ξ, P.recourseValue x ξ ∂ℙ :=
  rfl

/-- Expected two-stage stochastic objective $c^\top x + \mathbb{E}_\xi[Q(x, \xi)]$ under scenario
distribution `ℙ`. -/
noncomputable def expectedObjective (P : TwoStageRecourseModel n Ξ Y) {mΞ : MeasurableSpace Ξ}
    (ℙ : MeasureTheory.Measure Ξ) (x : Fin n → ℝ) : ℝ :=
  P.firstStageCost ⬝ᵥ x + P.expectedRecourse ℙ x

lemma expectedObjective_def (P : TwoStageRecourseModel n Ξ Y) {mΞ : MeasurableSpace Ξ}
    (ℙ : MeasureTheory.Measure Ξ) (x : Fin n → ℝ) :
    P.expectedObjective ℙ x = P.firstStageCost ⬝ᵥ x + P.expectedRecourse ℙ x :=
  rfl

@[simp, grind =]
lemma expectedObjective_apply (P : TwoStageRecourseModel n Ξ Y) {mΞ : MeasurableSpace Ξ}
    (ℙ : MeasureTheory.Measure Ξ) (x : Fin n → ℝ) :
    P.expectedObjective ℙ x = P.firstStageCost ⬝ᵥ x + P.expectedRecourse ℙ x :=
  rfl

end ValueAndExpectation

end TwoStageRecourseModel

/-! ### 2. Discrete scenario measure and value-function extensive form `EF(K)` -/

section DiscreteScenarios

/-- Finite-scenario discrete measure $\sum_{k=1}^K p_k \delta_{\xi_k}$ on `Ξ` with scenario weights
`p : Fin K → ℝ` and scenario realizations `ξ : Fin K → Ξ`. -/
noncomputable def discreteScenarioMeasure {K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) : MeasureTheory.Measure Ξ :=
  ∑ k : Fin K, ENNReal.ofReal (p k) • MeasureTheory.Measure.dirac (ξ k)

lemma discreteScenarioMeasure_def {K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) :
    discreteScenarioMeasure p ξ =
      ∑ k : Fin K, ENNReal.ofReal (p k) • MeasureTheory.Measure.dirac (ξ k) :=
  rfl

@[simp, grind =]
lemma discreteScenarioMeasure_apply_measurableSet {K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) {s : Set Ξ} (hs : MeasurableSet s) :
    discreteScenarioMeasure p ξ s =
      ∑ k : Fin K, ENNReal.ofReal (p k) * s.indicator 1 (ξ k) := by
  simp [discreteScenarioMeasure_def, MeasureTheory.Measure.dirac_apply' _ hs]

/-- When scenario weights `p : Fin K → ℝ` are nonnegative and sum to `1`,
`discreteScenarioMeasure p ξ` is a probability measure on `Ξ`. -/
theorem isProbabilityMeasure_discreteScenarioMeasure {K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {p : Fin K → ℝ} (ξ : Fin K → Ξ) (hp : ∀ k : Fin K, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1) :
    MeasureTheory.IsProbabilityMeasure (discreteScenarioMeasure p ξ) := by
  refine ⟨?_⟩
  rw [discreteScenarioMeasure_apply_measurableSet p ξ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hp k, hsum, ENNReal.ofReal_one]

/-- Relabeling scenario indices by any permutation `π : Equiv.Perm (Fin K)` leaves
`discreteScenarioMeasure` unchanged. -/
theorem discreteScenarioMeasure_comp_perm {K : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (π : Equiv.Perm (Fin K)) :
    discreteScenarioMeasure (p ∘ π) (ξ ∘ π) = discreteScenarioMeasure p ξ := by
  rw [discreteScenarioMeasure_def, discreteScenarioMeasure_def]
  exact Equiv.sum_comp π fun k ↦ ENNReal.ofReal (p k) • MeasureTheory.Measure.dirac (ξ k)

end DiscreteScenarios

section EFValueForm

variable {n K : ℕ} {Ξ Y : Type*}

/-- Finite-scenario weighted recourse $\sum_{k=1}^K p_k Q(x, \xi_k)$ of a two-stage recourse model,
defined via `Optimization.weightedRecourse`. -/
noncomputable def TwoStageRecourseModel.efRecourse (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (x : Fin n → ℝ) : ℝ :=
  weightedRecourse p (fun k x' ↦ P.recourseValue x' (ξ k)) x

lemma TwoStageRecourseModel.efRecourse_def (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (x : Fin n → ℝ) :
    P.efRecourse p ξ x = weightedRecourse p (fun k x' ↦ P.recourseValue x' (ξ k)) x :=
  rfl

@[simp, grind =]
lemma TwoStageRecourseModel.efRecourse_apply (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (x : Fin n → ℝ) :
    P.efRecourse p ξ x = ∑ k : Fin K, p k * P.recourseValue x (ξ k) := by
  rw [TwoStageRecourseModel.efRecourse_def, weightedRecourse_apply]

/-- Value-function extensive-form objective
$c^\top x + \sum_{k=1}^K p_k Q(x, \xi_k)$ for $K$ scenarios. -/
noncomputable def TwoStageRecourseModel.efValueObj (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (x : Fin n → ℝ) : ℝ :=
  P.firstStageCost ⬝ᵥ x + P.efRecourse p ξ x

lemma TwoStageRecourseModel.efValueObj_def (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (x : Fin n → ℝ) :
    P.efValueObj p ξ x = P.firstStageCost ⬝ᵥ x + P.efRecourse p ξ x :=
  rfl

@[simp, grind =]
lemma TwoStageRecourseModel.efValueObj_apply (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (x : Fin n → ℝ) :
    P.efValueObj p ξ x = P.firstStageCost ⬝ᵥ x + P.efRecourse p ξ x :=
  rfl

/-- If the first-stage feasible set is convex, scenario weights are nonnegative, and each scenario
recourse function $x \mapsto Q(x, \xi_k)$ is convex on $\mathcal{X}$, then the finite-scenario
recourse `P.efRecourse p ξ` is convex on $\mathcal{X}$. -/
theorem convexOn_efRecourse {P : TwoStageRecourseModel n Ξ Y} {p : Fin K → ℝ} {ξ : Fin K → Ξ}
    (hConvX : Convex ℝ P.firstStageFeasible) (hp : ∀ k : Fin K, 0 ≤ p k)
    (hConvQ : ∀ k : Fin K, ConvexOn ℝ P.firstStageFeasible (fun x ↦ P.recourseValue x (ξ k))) :
    ConvexOn ℝ P.firstStageFeasible (P.efRecourse p ξ) :=
  convexOn_weightedRecourse hConvX hp hConvQ

/-- On any measurable space where singletons are measurable (including $\mathbb{R}^d$ and discrete
spaces), the Bochner expected recourse under `discreteScenarioMeasure p ξ` with nonnegative weights
equals the finite-scenario recourse $\sum_{k=1}^K p_k Q(x, \xi_k)$, without requiring Borel
measurability of the infimal value function $\xi \mapsto Q(x, \xi)$. -/
theorem expectedRecourse_discreteScenarioMeasure [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    (P : TwoStageRecourseModel n Ξ Y) {p : Fin K → ℝ} (ξ : Fin K → Ξ) (x : Fin n → ℝ)
    (hp : ∀ k : Fin K, 0 ≤ p k) :
    P.expectedRecourse (discreteScenarioMeasure p ξ) x = P.efRecourse p ξ x := by
  rw [TwoStageRecourseModel.expectedRecourse_def, discreteScenarioMeasure_def,
    MeasureTheory.integral_finsetSum_measure, TwoStageRecourseModel.efRecourse_apply]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (hp k), smul_eq_mul]
  · intro k _
    exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Under `discreteScenarioMeasure p ξ` with nonnegative weights on a measurable-singleton scenario
space, the expected two-stage objective equals the extensive-form objective `P.efValueObj p ξ x`. -/
theorem expectedObjective_discreteScenarioMeasure [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    (P : TwoStageRecourseModel n Ξ Y) {p : Fin K → ℝ} (ξ : Fin K → Ξ) (x : Fin n → ℝ)
    (hp : ∀ k : Fin K, 0 ≤ p k) :
    P.expectedObjective (discreteScenarioMeasure p ξ) x = P.efValueObj p ξ x := by
  rw [TwoStageRecourseModel.expectedObjective_def, TwoStageRecourseModel.efValueObj_def,
    expectedRecourse_discreteScenarioMeasure P ξ x hp]

/-- On an arbitrary measurable space `Ξ` (without assuming measurable singletons), if
$\xi \mapsto Q(x, \xi)$ is measurable and scenario weights are nonnegative, the expected recourse
under `discreteScenarioMeasure p ξ` equals `P.efRecourse p ξ x`. -/
theorem expectedRecourse_discreteScenarioMeasure_of_measurable [MeasurableSpace Ξ]
    (P : TwoStageRecourseModel n Ξ Y) {p : Fin K → ℝ} (ξ : Fin K → Ξ) (x : Fin n → ℝ)
    (hMeas : Measurable (P.recourseValue x)) (hp : ∀ k : Fin K, 0 ≤ p k) :
    P.expectedRecourse (discreteScenarioMeasure p ξ) x = P.efRecourse p ξ x := by
  rw [TwoStageRecourseModel.expectedRecourse_def, discreteScenarioMeasure_def,
    MeasureTheory.integral_finsetSum_measure, TwoStageRecourseModel.efRecourse_apply]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac' _ _ hMeas.stronglyMeasurable,
      ENNReal.toReal_ofReal (hp k), smul_eq_mul]
  · intro k _
    exact (MeasureTheory.integrable_dirac' hMeas.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top

/-- On an arbitrary measurable space `Ξ`, if $\xi \mapsto Q(x, \xi)$ is measurable and scenario
weights are nonnegative, the expected objective under `discreteScenarioMeasure p ξ` equals
`P.efValueObj p ξ x`. -/
theorem expectedObjective_discreteScenarioMeasure_of_measurable [MeasurableSpace Ξ]
    (P : TwoStageRecourseModel n Ξ Y) {p : Fin K → ℝ} (ξ : Fin K → Ξ) (x : Fin n → ℝ)
    (hMeas : Measurable (P.recourseValue x)) (hp : ∀ k : Fin K, 0 ≤ p k) :
    P.expectedObjective (discreteScenarioMeasure p ξ) x = P.efValueObj p ξ x := by
  rw [TwoStageRecourseModel.expectedObjective_def, TwoStageRecourseModel.efValueObj_def,
    expectedRecourse_discreteScenarioMeasure_of_measurable P ξ x hMeas hp]

/-- Permutation invariance of the finite-scenario recourse functional under simultaneous relabeling
of scenario probabilities and realizations by `π : Equiv.Perm (Fin K)`. -/
theorem efRecourse_comp_perm (P : TwoStageRecourseModel n Ξ Y) (p : Fin K → ℝ) (ξ : Fin K → Ξ)
    (π : Equiv.Perm (Fin K)) (x : Fin n → ℝ) :
    P.efRecourse (p ∘ π) (ξ ∘ π) x = P.efRecourse p ξ x := by
  simp only [TwoStageRecourseModel.efRecourse_apply, Function.comp_apply]
  exact Equiv.sum_comp π fun k ↦ p k * P.recourseValue x (ξ k)

/-- Permutation invariance of the value-function extensive-form objective under simultaneous
relabeling of scenario probabilities and realizations by `π : Equiv.Perm (Fin K)`. -/
theorem efValueObj_comp_perm (P : TwoStageRecourseModel n Ξ Y) (p : Fin K → ℝ) (ξ : Fin K → Ξ)
    (π : Equiv.Perm (Fin K)) (x : Fin n → ℝ) :
    P.efValueObj (p ∘ π) (ξ ∘ π) x = P.efValueObj p ξ x := by
  rw [TwoStageRecourseModel.efValueObj_def, TwoStageRecourseModel.efValueObj_def,
    efRecourse_comp_perm]

end EFValueForm

/-! ### 3. Monolithic extensive form `EF(K)`, reformulation equivalence, and linear size growth -/

section MonolithicEF

variable {n K : ℕ} {Ξ Y : Type*}

/-- Joint feasibility predicate for the monolithic extensive form $\mathrm{EF}(K)$: first-stage
feasibility $x \in \mathcal{X}$ together with scenario-wise recourse feasibility
$y_k \in \mathcal{Y}(x, \xi_k)$ for all $k \in \{1, \ldots, K\}$. -/
def TwoStageRecourseModel.IsMonolithicEFFeasible (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Fin K → Ξ) (xy : (Fin n → ℝ) × (Fin K → Y)) : Prop :=
  xy.1 ∈ P.firstStageFeasible ∧ ∀ k : Fin K, xy.2 k ∈ P.secondStageFeasible xy.1 (ξ k)

lemma TwoStageRecourseModel.isMonolithicEFFeasible_def (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Fin K → Ξ) (xy : (Fin n → ℝ) × (Fin K → Y)) :
    P.IsMonolithicEFFeasible ξ xy =
      (xy.1 ∈ P.firstStageFeasible ∧ ∀ k : Fin K, xy.2 k ∈ P.secondStageFeasible xy.1 (ξ k)) :=
  rfl

@[simp, grind =]
lemma TwoStageRecourseModel.isMonolithicEFFeasible_iff {P : TwoStageRecourseModel n Ξ Y}
    {ξ : Fin K → Ξ} {xy : (Fin n → ℝ) × (Fin K → Y)} :
    P.IsMonolithicEFFeasible ξ xy ↔
      xy.1 ∈ P.firstStageFeasible ∧ ∀ k : Fin K, xy.2 k ∈ P.secondStageFeasible xy.1 (ξ k) :=
  Iff.rfl

/-- Feasible set of the monolithic extensive form $\mathrm{EF}(K)$ in
$(\mathrm{Fin}\,n \to \mathbb{R}) \times (\mathrm{Fin}\,K \to Y)$. -/
def TwoStageRecourseModel.monolithicEFFeasibleSet (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Fin K → Ξ) : Set ((Fin n → ℝ) × (Fin K → Y)) :=
  {xy | P.IsMonolithicEFFeasible ξ xy}

lemma TwoStageRecourseModel.monolithicEFFeasibleSet_def (P : TwoStageRecourseModel n Ξ Y)
    (ξ : Fin K → Ξ) :
    P.monolithicEFFeasibleSet ξ = {xy | P.IsMonolithicEFFeasible ξ xy} :=
  rfl

@[simp, grind =]
lemma TwoStageRecourseModel.mem_monolithicEFFeasibleSet_iff {P : TwoStageRecourseModel n Ξ Y}
    {ξ : Fin K → Ξ} {xy : (Fin n → ℝ) × (Fin K → Y)} :
    xy ∈ P.monolithicEFFeasibleSet ξ ↔ P.IsMonolithicEFFeasible ξ xy :=
  Iff.rfl

/-- Monolithic extensive-form objective
$c^\top x + \sum_{k=1}^K p_k F(y_k, \xi_k)$ evaluated at $(x, y)$. -/
def TwoStageRecourseModel.monolithicEFObj (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (xy : (Fin n → ℝ) × (Fin K → Y)) : ℝ :=
  P.firstStageCost ⬝ᵥ xy.1 + ∑ k : Fin K, p k * P.secondStageCost (xy.2 k) (ξ k)

lemma TwoStageRecourseModel.monolithicEFObj_def (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (xy : (Fin n → ℝ) × (Fin K → Y)) :
    P.monolithicEFObj p ξ xy =
      P.firstStageCost ⬝ᵥ xy.1 + ∑ k : Fin K, p k * P.secondStageCost (xy.2 k) (ξ k) :=
  rfl

@[simp, grind =]
lemma TwoStageRecourseModel.monolithicEFObj_apply (P : TwoStageRecourseModel n Ξ Y)
    (p : Fin K → ℝ) (ξ : Fin K → Ξ) (xy : (Fin n → ℝ) × (Fin K → Y)) :
    P.monolithicEFObj p ξ xy =
      P.firstStageCost ⬝ᵥ xy.1 + ∑ k : Fin K, p k * P.secondStageCost (xy.2 k) (ξ k) :=
  rfl

/-- For any monolithic-feasible pair $(x, y)$ with nonnegative scenario weights and bounded-below
scenario fibers at $x$, the value-function extensive objective at $x$ underestimates the monolithic
objective at $(x, y)$. -/
theorem efValueObj_le_monolithicEFObj {P : TwoStageRecourseModel n Ξ Y} {p : Fin K → ℝ}
    {ξ : Fin K → Ξ} {xy : (Fin n → ℝ) × (Fin K → Y)}
    (hFeas : P.IsMonolithicEFFeasible ξ xy) (hp : ∀ k : Fin K, 0 ≤ p k)
    (hBdd : ∀ k : Fin K,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible xy.1 (ξ k))) :
    P.efValueObj p ξ xy.1 ≤ P.monolithicEFObj p ξ xy := by
  simp only [TwoStageRecourseModel.efValueObj_apply, TwoStageRecourseModel.efRecourse_apply,
    TwoStageRecourseModel.monolithicEFObj_apply]
  exact add_le_add (le_refl _)
    (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (P.recourseValue_le (hBdd k) (hFeas.2 k)) (hp k))

/-- Under relatively complete recourse ($\mathcal{Y}(x, \xi_k) \ne \emptyset$ for all
$x \in \mathcal{X}$ and $k$), the monolithic extensive feasible set is nonempty if and only if the
first-stage feasible set $\mathcal{X}$ is nonempty. -/
theorem monolithicEFFeasibleSet_nonempty_iff {P : TwoStageRecourseModel n Ξ Y} {ξ : Fin K → Ξ}
    (hRec : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty) :
    (P.monolithicEFFeasibleSet ξ).Nonempty ↔ P.firstStageFeasible.Nonempty := by
  constructor
  · rintro ⟨xy, hxy⟩
    exact ⟨xy.1, hxy.1⟩
  · rintro ⟨x, hx⟩
    choose y hy using fun k ↦ hRec x hx k
    exact ⟨(x, y), hx, hy⟩

/-- Given a feasible first-stage decision $x \in \mathcal{X}$, nonnegative scenario weights,
nonempty scenario fibers at $x$, and $\varepsilon > 0$, there exists a scenario recourse tuple `y`
such that $(x, y)$ is monolithic-feasible and its monolithic objective is within $\varepsilon$ of
`P.efValueObj p ξ x`. -/
private lemma exists_monolithicEFObj_le_efValueObj_add_pos {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {x : Fin n → ℝ} {ε : ℝ}
    (hx : x ∈ P.firstStageFeasible) (hp : ∀ k : Fin K, 0 ≤ p k)
    (hRecX : ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty) (hε : 0 < ε) :
    ∃ y : Fin K → Y, P.IsMonolithicEFFeasible ξ (x, y) ∧
      P.monolithicEFObj p ξ (x, y) ≤ P.efValueObj p ξ x + ε := by
  let S : ℝ := ∑ k : Fin K, p k
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hp k
  have hDen_pos : 0 < S + 1 := by linarith
  let δ : ℝ := ε / (S + 1)
  have hδ_pos : 0 < δ := div_pos hε hDen_pos
  have hChoice : ∀ k : Fin K, ∃ yk ∈ P.secondStageFeasible x (ξ k),
      P.secondStageCost yk (ξ k) < P.recourseValue x (ξ k) + δ := by
    intro k
    obtain ⟨_, ⟨yk, hyk, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt ((hRecX k).image (fun y ↦ P.secondStageCost y (ξ k)))
        (lt_add_of_pos_right _ hδ_pos)
    exact ⟨yk, hyk, hlt⟩
  choose y hyMem hyLt using hChoice
  refine ⟨y, ⟨hx, hyMem⟩, ?_⟩
  have hSumLe : ∑ k : Fin K, p k * P.secondStageCost (y k) (ξ k) ≤
      (∑ k : Fin K, p k * P.recourseValue x (ξ k)) + S * δ := by
    calc
      ∑ k : Fin K, p k * P.secondStageCost (y k) (ξ k)
        ≤ ∑ k : Fin K, p k * (P.recourseValue x (ξ k) + δ) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hyLt k).le (hp k)
      _ = (∑ k : Fin K, p k * P.recourseValue x (ξ k)) + S * δ := by
          simp only [S, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have hSlack : S * δ ≤ ε := by
    have hMul : S * (ε / (S + 1)) ≤ (S + 1) * (ε / (S + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
    rwa [mul_div_cancel₀ ε hDen_pos.ne'] at hMul
  simp only [TwoStageRecourseModel.monolithicEFObj_apply, TwoStageRecourseModel.efValueObj_apply,
    TwoStageRecourseModel.efRecourse_apply]
  linarith

/-- Under nonnegative scenario weights, relatively complete recourse, and bounded-below scenario
fibers on $\mathcal{X}$, the monolithic extensive objective is bounded below on its feasible set if
and only if the value-function extensive objective is bounded below on $\mathcal{X}$. -/
theorem bddBelow_monolithicEFObj_iff_bddBelow_efValueObj {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} (hp : ∀ k : Fin K, 0 ≤ p k)
    (hRec : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty)
    (hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k))) :
    BddBelow (P.monolithicEFObj p ξ '' P.monolithicEFFeasibleSet ξ) ↔
      BddBelow (P.efValueObj p ξ '' P.firstStageFeasible) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hFeas, hLe⟩ := exists_monolithicEFObj_le_efValueObj_add_pos hx hp (hRec x hx) hε
    exact le_trans (hm ⟨(x, y), hFeas, rfl⟩) hLe
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨xy, hxy, rfl⟩
    exact le_trans (hm ⟨xy.1, hxy.1, rfl⟩)
      (efValueObj_le_monolithicEFObj hxy hp (hBddFiber xy.1 hxy.1))

/-- Exact optimal-value equivalence between the value-function extensive form and the monolithic
extensive form $\mathrm{EF}(K)$ under nonemptiness of $\mathcal{X}$, nonnegative scenario weights,
relatively complete recourse, bounded-below scenario fibers, and boundedness below of the
extensive-form objective. -/
theorem sInf_efValueObj_eq_sInf_monolithicEFObj {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ}
    (hNe : P.firstStageFeasible.Nonempty) (hp : ∀ k : Fin K, 0 ≤ p k)
    (hRec : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty)
    (hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k)))
    (hBdd : BddBelow (P.efValueObj p ξ '' P.firstStageFeasible)) :
    sInf (P.efValueObj p ξ '' P.firstStageFeasible) =
      sInf (P.monolithicEFObj p ξ '' P.monolithicEFFeasibleSet ξ) := by
  have hNeMono : (P.monolithicEFFeasibleSet ξ).Nonempty :=
    (monolithicEFFeasibleSet_nonempty_iff hRec).mpr hNe
  have hBddMono : BddBelow (P.monolithicEFObj p ξ '' P.monolithicEFFeasibleSet ξ) :=
    (bddBelow_monolithicEFObj_iff_bddBelow_efValueObj hp hRec hBddFiber).mpr hBdd
  refine le_antisymm ?_ ?_
  · refine le_csInf (hNeMono.image _) ?_
    rintro _ ⟨xy, hxy, rfl⟩
    exact le_trans (csInf_le hBdd ⟨xy.1, hxy.1, rfl⟩)
      (efValueObj_le_monolithicEFObj hxy hp (hBddFiber xy.1 hxy.1))
  · refine le_csInf (hNe.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hFeas, hLe⟩ := exists_monolithicEFObj_le_efValueObj_add_pos hx hp (hRec x hx) hε
    exact le_trans (csInf_le hBddMono ⟨(x, y), hFeas, rfl⟩) hLe

/-- Every global minimizer $(x, y)$ of the monolithic extensive form $\mathrm{EF}(K)$ projects to a
global minimizer $x$ of `P.efValueObj p ξ` on $\mathcal{X}$ with equal objective value, and for
every scenario $k$ with positive probability $p_k > 0$, $y_k$ minimizes $F(\cdot, \xi_k)$ over
$\mathcal{Y}(x, \xi_k)$ and attains $Q(x, \xi_k)$. -/
theorem isMinOn_efValueObj_of_isMinOn_monolithicEFObj {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {xy : (Fin n → ℝ) × (Fin K → Y)}
    (hFeas : xy ∈ P.monolithicEFFeasibleSet ξ)
    (hMin : IsMinOn (P.monolithicEFObj p ξ) (P.monolithicEFFeasibleSet ξ) xy)
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hRec : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K, (P.secondStageFeasible x (ξ k)).Nonempty)
    (hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin K,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k))) :
    IsMinOn (P.efValueObj p ξ) P.firstStageFeasible xy.1 ∧
      P.efValueObj p ξ xy.1 = P.monolithicEFObj p ξ xy ∧
      ∀ k : Fin K, 0 < p k →
        IsMinOn (fun y ↦ P.secondStageCost y (ξ k)) (P.secondStageFeasible xy.1 (ξ k)) (xy.2 k) ∧
          P.secondStageCost (xy.2 k) (ξ k) = P.recourseValue xy.1 (ξ k) := by
  have hMonoLe : ∀ x ∈ P.firstStageFeasible, P.monolithicEFObj p ξ xy ≤ P.efValueObj p ξ x := by
    intro x hx
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyFeas, hyLe⟩ := exists_monolithicEFObj_le_efValueObj_add_pos hx hp (hRec x hx) hε
    exact le_trans (hMin hyFeas) hyLe
  have hObjEq : P.efValueObj p ξ xy.1 = P.monolithicEFObj p ξ xy :=
    le_antisymm (efValueObj_le_monolithicEFObj hFeas hp (hBddFiber xy.1 hFeas.1))
      (hMonoLe xy.1 hFeas.1)
  have hMinX : IsMinOn (P.efValueObj p ξ) P.firstStageFeasible xy.1 := by
    intro x hx
    exact hObjEq.trans_le (hMonoLe x hx)
  refine ⟨hMinX, hObjEq, fun k hpk ↦ ?_⟩
  have hDiffZero :
      ∑ j : Fin K, p j * (P.secondStageCost (xy.2 j) (ξ j) - P.recourseValue xy.1 (ξ j)) = 0 := by
    have hSub : P.monolithicEFObj p ξ xy - P.efValueObj p ξ xy.1 = 0 :=
      sub_eq_zero.mpr hObjEq.symm
    simp only [TwoStageRecourseModel.monolithicEFObj_apply,
      TwoStageRecourseModel.efValueObj_apply, TwoStageRecourseModel.efRecourse_apply] at hSub
    have hAlg :
        (P.firstStageCost ⬝ᵥ xy.1 + ∑ j : Fin K, p j * P.secondStageCost (xy.2 j) (ξ j)) -
          (P.firstStageCost ⬝ᵥ xy.1 + ∑ j : Fin K, p j * P.recourseValue xy.1 (ξ j)) =
          ∑ j : Fin K, p j * (P.secondStageCost (xy.2 j) (ξ j) - P.recourseValue xy.1 (ξ j)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
    rwa [hAlg] at hSub
  have hTermNonneg : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      0 ≤ p j * (P.secondStageCost (xy.2 j) (ξ j) - P.recourseValue xy.1 (ξ j)) := by
    intro j _
    exact mul_nonneg (hp j)
      (sub_nonneg.mpr (P.recourseValue_le (hBddFiber xy.1 hFeas.1 j) (hFeas.2 j)))
  have hkZero :=
    (Finset.sum_eq_zero_iff_of_nonneg hTermNonneg).mp hDiffZero k (Finset.mem_univ k)
  have hkEq : P.secondStageCost (xy.2 k) (ξ k) = P.recourseValue xy.1 (ξ k) := by
    rcases mul_eq_zero.mp hkZero with hp0 | hsub0
    · exact absurd hp0 hpk.ne'
    · exact sub_eq_zero.mp hsub0
  refine ⟨fun y hy ↦ ?_, hkEq⟩
  dsimp only
  rw [hkEq]
  exact P.recourseValue_le (hBddFiber xy.1 hFeas.1 k) hy

/-- When $y_k \in \mathcal{Y}(x, \xi_k)$ minimizes $F(\cdot, \xi_k)$ on $\mathcal{Y}(x, \xi_k)$ for
every scenario $k$, the monolithic objective at $(x, y)$ coincides with `P.efValueObj p ξ x`. -/
theorem monolithicEFObj_eq_efValueObj_of_forall_isMinOn {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {x : Fin n → ℝ} {y : Fin K → Y}
    (hy : ∀ k : Fin K, y k ∈ P.secondStageFeasible x (ξ k))
    (hMinY : ∀ k : Fin K,
      IsMinOn (fun y' ↦ P.secondStageCost y' (ξ k)) (P.secondStageFeasible x (ξ k)) (y k)) :
    P.monolithicEFObj p ξ (x, y) = P.efValueObj p ξ x := by
  simp only [TwoStageRecourseModel.monolithicEFObj_apply, TwoStageRecourseModel.efValueObj_apply,
    TwoStageRecourseModel.efRecourse_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [P.recourseValue_eq_of_isMinOn (hy k) (hMinY k)]

/-- Converse minimizer lifting: if $x \in \mathcal{X}$ minimizes `P.efValueObj p ξ` on
$\mathcal{X}$, scenario weights are nonnegative, scenario fibers on $\mathcal{X}$ are bounded below,
and each $y_k \in \mathcal{Y}(x, \xi_k)$ minimizes $F(\cdot, \xi_k)$ on $\mathcal{Y}(x, \xi_k)$,
then $(x, y)$ is monolithic-feasible, globally minimizes `P.monolithicEFObj p ξ` on
`P.monolithicEFFeasibleSet ξ`, and attains objective value `P.efValueObj p ξ x`. -/
theorem isMinOn_monolithicEFObj_of_isMinOn_efValueObj {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {x : Fin n → ℝ} {y : Fin K → Y}
    (hx : x ∈ P.firstStageFeasible)
    (hMinX : IsMinOn (P.efValueObj p ξ) P.firstStageFeasible x)
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hy : ∀ k : Fin K, y k ∈ P.secondStageFeasible x (ξ k))
    (hMinY : ∀ k : Fin K,
      IsMinOn (fun y' ↦ P.secondStageCost y' (ξ k)) (P.secondStageFeasible x (ξ k)) (y k))
    (hBddFiber : ∀ x' ∈ P.firstStageFeasible, ∀ k : Fin K,
      BddBelow ((fun y' ↦ P.secondStageCost y' (ξ k)) '' P.secondStageFeasible x' (ξ k))) :
    (x, y) ∈ P.monolithicEFFeasibleSet ξ ∧
      IsMinOn (P.monolithicEFObj p ξ) (P.monolithicEFFeasibleSet ξ) (x, y) ∧
      P.monolithicEFObj p ξ (x, y) = P.efValueObj p ξ x := by
  have hFeas : (x, y) ∈ P.monolithicEFFeasibleSet ξ := ⟨hx, hy⟩
  have hObjEq : P.monolithicEFObj p ξ (x, y) = P.efValueObj p ξ x :=
    monolithicEFObj_eq_efValueObj_of_forall_isMinOn hy hMinY
  refine ⟨hFeas, fun xy' hxy' ↦ ?_, hObjEq⟩
  dsimp only
  calc
    P.monolithicEFObj p ξ (x, y) = P.efValueObj p ξ x := hObjEq
    _ ≤ P.efValueObj p ξ xy'.1 := hMinX hxy'.1
    _ ≤ P.monolithicEFObj p ξ xy' :=
      efValueObj_le_monolithicEFObj hxy' hp (hBddFiber xy'.1 hxy'.1)

/-- Scenario-wise recourse decoupling for a fixed first-stage decision $x$: if scenario weights are
nonnegative and $y_k$ minimizes $F(\cdot, \xi_k)$ over $\mathcal{Y}(x, \xi_k)$ independently for
each scenario $k$, then $y$ minimizes `y' ↦ P.monolithicEFObj p ξ (x, y')` over the joint recourse
product $\{y' \mid \forall k,\, y'_k \in \mathcal{Y}(x, \xi_k)\}$. -/
theorem isMinOn_monolithicEFObj_fiber_of_forall_isMinOn {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {x : Fin n → ℝ} {y : Fin K → Y}
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hMinY : ∀ k : Fin K,
      IsMinOn (fun y' ↦ P.secondStageCost y' (ξ k)) (P.secondStageFeasible x (ξ k)) (y k)) :
    IsMinOn (fun y' : Fin K → Y ↦ P.monolithicEFObj p ξ (x, y'))
      {y' : Fin K → Y | ∀ k : Fin K, y' k ∈ P.secondStageFeasible x (ξ k)} y := by
  refine isMinOn_iff.mpr fun y' hy' ↦ ?_
  simp only [TwoStageRecourseModel.monolithicEFObj_apply]
  exact add_le_add (le_refl _)
    (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (isMinOn_iff.mp (hMinY k) (y' k) (hy' k)) (hp k))

/-- Converse scenario-wise decoupling for a fixed first-stage decision $x$: if $y$ is feasible on
every scenario fiber $\mathcal{Y}(x, \xi_k)$ and minimizes `y' ↦ P.monolithicEFObj p ξ (x, y')` over
the joint recourse product, then for every scenario $k$ with $p_k > 0$, $y_k$ minimizes
$F(\cdot, \xi_k)$ over $\mathcal{Y}(x, \xi_k)$. -/
theorem forall_isMinOn_of_isMinOn_monolithicEFObj_fiber {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {x : Fin n → ℝ} {y : Fin K → Y}
    (hy : ∀ k : Fin K, y k ∈ P.secondStageFeasible x (ξ k))
    (hMin : IsMinOn (fun y' : Fin K → Y ↦ P.monolithicEFObj p ξ (x, y'))
      {y' : Fin K → Y | ∀ k : Fin K, y' k ∈ P.secondStageFeasible x (ξ k)} y)
    {k : Fin K} (hpk : 0 < p k) :
    IsMinOn (fun y₀ ↦ P.secondStageCost y₀ (ξ k)) (P.secondStageFeasible x (ξ k)) (y k) := by
  classical
  refine isMinOn_iff.mpr fun y₀ hy₀ ↦ ?_
  let y' : Fin K → Y := Function.update y k y₀
  have hy' : ∀ j : Fin K, y' j ∈ P.secondStageFeasible x (ξ j) := by
    intro j
    by_cases hjk : j = k
    · subst hjk; simpa [y'] using hy₀
    · simpa [y', hjk] using hy j
  have hIneq := isMinOn_iff.mp hMin y' hy'
  simp only [TwoStageRecourseModel.monolithicEFObj_apply] at hIneq
  have hSumDiff :
      (∑ j : Fin K, p j * P.secondStageCost (y' j) (ξ j)) -
        (∑ j : Fin K, p j * P.secondStageCost (y j) (ξ j)) =
        p k * (P.secondStageCost y₀ (ξ k) - P.secondStageCost (y k) (ξ k)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [y', mul_sub]
    · intro j _ hjk
      simp [y', hjk]
    · intro hkUniv
      exact absurd (Finset.mem_univ k) hkUniv
  have hNonneg : 0 ≤ p k * (P.secondStageCost y₀ (ξ k) - P.secondStageCost (y k) (ξ k)) := by
    linarith
  have hSubNonneg : 0 ≤ P.secondStageCost y₀ (ξ k) - P.secondStageCost (y k) (ξ k) :=
    nonneg_of_mul_nonneg_right hNonneg hpk
  linarith

end MonolithicEF

section LinearSizeScaling

/-- Total decision variable count $n + K n_2$ of the monolithic extensive form $\mathrm{EF}(K)$
with $n$ first-stage variables and $n_2$ second-stage variables per scenario, defined via
`LinearProgramming.twoStageExtVars`. -/
def efTotalVariables (n n₂ K : ℕ) : ℕ :=
  LinearProgramming.twoStageExtVars (Fin K) (Fin n) (fun _ ↦ Fin n₂)

lemma efTotalVariables_def (n n₂ K : ℕ) :
    efTotalVariables n n₂ K =
      LinearProgramming.twoStageExtVars (Fin K) (Fin n) (fun _ ↦ Fin n₂) :=
  rfl

@[simp, grind =]
theorem efTotalVariables_apply (n n₂ K : ℕ) :
    efTotalVariables n n₂ K = n + K * n₂ := by
  rw [efTotalVariables_def, LinearProgramming.twoStageExtVars_const]
  simp

/-- Adding one scenario increases the extensive-form variable count by exactly $n_2$. -/
theorem efTotalVariables_succ (n n₂ K : ℕ) :
    efTotalVariables n n₂ (K + 1) = efTotalVariables n n₂ K + n₂ := by
  simp only [efTotalVariables_apply]
  ring

/-- Total constraint count $m_1 + K m_2$ of the monolithic extensive form $\mathrm{EF}(K)$ with
$m_1$ first-stage constraints and $m_2$ second-stage constraints per scenario, defined via
`LinearProgramming.twoStageExtConstraints`. -/
def efTotalConstraints (m₁ m₂ K : ℕ) : ℕ :=
  LinearProgramming.twoStageExtConstraints (Fin K) (Fin m₁) (fun _ ↦ Fin m₂)

lemma efTotalConstraints_def (m₁ m₂ K : ℕ) :
    efTotalConstraints m₁ m₂ K =
      LinearProgramming.twoStageExtConstraints (Fin K) (Fin m₁) (fun _ ↦ Fin m₂) :=
  rfl

@[simp, grind =]
theorem efTotalConstraints_apply (m₁ m₂ K : ℕ) :
    efTotalConstraints m₁ m₂ K = m₁ + K * m₂ := by
  rw [efTotalConstraints_def, LinearProgramming.twoStageExtConstraints_const]
  simp

/-- Adding one scenario increases the extensive-form constraint count by exactly $m_2$. -/
theorem efTotalConstraints_succ (m₁ m₂ K : ℕ) :
    efTotalConstraints m₁ m₂ (K + 1) = efTotalConstraints m₁ m₂ K + m₂ := by
  simp only [efTotalConstraints_apply]
  ring

end LinearSizeScaling

/-! ### 4. Concrete mixed-integer two-stage recourse instantiation -/

section ConcreteMixedIntegerWitness

/-- Concrete two-dimensional continuous-first-stage, binary-second-stage investment recourse model
on $[0, 5]^2$ with vector scenarios in $\mathbb{R}^2$: first-stage investment $x \in [0, 5]^2$ has
unit linear cost, and in scenario $\xi \in \mathbb{R}^2$ binary recourse actions
$y \in (\mathrm{Fin}\,2 \to \mathrm{Bool})$ earn reward $-3$ per active project subject to
$2 \cdot \mathbf{1}_{y_i} \le x_i + \xi_i$. -/
def binaryRecourseInvestmentExample : TwoStageRecourseModel 2 (Fin 2 → ℝ) (Fin 2 → Bool) where
  firstStageCost := fun _ ↦ 1
  firstStageFeasible := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5}
  secondStageFeasible x ξ :=
    {y | ∀ i : Fin 2, (if y i then (2 : ℝ) else 0) ≤ x i + ξ i}
  secondStageCost y _ := ∑ i : Fin 2, if y i then (-3 : ℝ) else 0

/-- Joint intended-domain non-vacuity and extensive-form equivalence for
`binaryRecourseInvestmentExample` on $K = 2$ equiprobable scenarios in $\mathbb{R}^2$: the discrete
scenario measure is a probability measure, the Bochner expected objective equals `efValueObj`, and
the value-function and monolithic extensive forms have identical finite optimal values. -/
theorem binaryRecourseInvestmentExample_ef_equiv :
    let P := binaryRecourseInvestmentExample
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ξ : Fin 2 → Fin 2 → ℝ := fun k i ↦ if k = i then 1 else 2
    MeasureTheory.IsProbabilityMeasure (discreteScenarioMeasure p ξ) ∧
      (∀ x, P.expectedObjective (discreteScenarioMeasure p ξ) x = P.efValueObj p ξ x) ∧
      (P.monolithicEFFeasibleSet ξ).Nonempty ∧
      sInf (P.efValueObj p ξ '' P.firstStageFeasible) =
        sInf (P.monolithicEFObj p ξ '' P.monolithicEFFeasibleSet ξ) := by
  intro P p ξ
  have hp : ∀ k : Fin 2, 0 ≤ p k := fun _ ↦ by norm_num [p]
  have hsum : ∑ k : Fin 2, p k = 1 := by simp [p]
  have hNe : P.firstStageFeasible.Nonempty :=
    ⟨0, fun _ ↦ ⟨le_refl 0, by norm_num⟩⟩
  have hξ_nonneg : ∀ (k i : Fin 2), 0 ≤ ξ k i := by
    intro k i
    dsimp [ξ]
    split_ifs <;> norm_num
  have hRec :
      ∀ x ∈ P.firstStageFeasible, ∀ k : Fin 2, (P.secondStageFeasible x (ξ k)).Nonempty := by
    intro x hx k
    refine ⟨fun _ ↦ false, fun i ↦ ?_⟩
    have hx0 : 0 ≤ x i := (hx i).1
    have hξ0 : 0 ≤ ξ k i := hξ_nonneg k i
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  have hBddFiber : ∀ x ∈ P.firstStageFeasible, ∀ k : Fin 2,
      BddBelow ((fun y ↦ P.secondStageCost y (ξ k)) '' P.secondStageFeasible x (ξ k)) := by
    intro x _ k
    exact ((Set.toFinite (P.secondStageFeasible x (ξ k))).image _).bddBelow
  have hBddEF : BddBelow (P.efValueObj p ξ '' P.firstStageFeasible) := by
    refine ⟨-6, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x 0 := (hx 0).1
    have hx1 : 0 ≤ x 1 := (hx 1).1
    have hRecGe : ∀ k : Fin 2, -6 ≤ P.recourseValue x (ξ k) := by
      intro k
      refine P.le_recourseValue (hRec x hx k) fun y _ ↦ ?_
      have h0 : (-3 : ℝ) ≤ (if y 0 then (-3 : ℝ) else 0) := by split_ifs <;> norm_num
      have h1 : (-3 : ℝ) ≤ (if y 1 then (-3 : ℝ) else 0) := by split_ifs <;> norm_num
      simp only [P, binaryRecourseInvestmentExample, Fin.sum_univ_two]
      linarith
    have hq0 := hRecGe 0
    have hq1 := hRecGe 1
    have hCost : P.firstStageCost ⬝ᵥ x = x 0 + x 1 := by
      simp [P, binaryRecourseInvestmentExample, dotProduct, Fin.sum_univ_two]
    simp only [TwoStageRecourseModel.efValueObj_apply, TwoStageRecourseModel.efRecourse_apply,
      hCost, p, Fin.sum_univ_two]
    linarith
  refine ⟨isProbabilityMeasure_discreteScenarioMeasure ξ hp hsum,
    fun x ↦ expectedObjective_discreteScenarioMeasure P ξ x hp,
    (monolithicEFFeasibleSet_nonempty_iff hRec).mpr hNe,
    sInf_efValueObj_eq_sInf_monolithicEFObj hNe hp hRec hBddFiber hBddEF⟩

end ConcreteMixedIntegerWitness

end Papers.arxiv_2205_12006
