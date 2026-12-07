module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Baichuan Mo, Haris N.
   Koutsopoulos, Shenhao Wang, Jinhua Zhao, "Transit Frequency Setting Problem with Demand
   Uncertainty", arXiv:2204.12666 (v2), https://arxiv.org/abs/2204.12666. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Symmetric
public import Papers.arxiv_2204_12666.NominalAndStochastic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Budgeted Uncertainty Set, Adaptive Robust TFSP `(RO')`, and Robust Counterpart `(RC)`

Formalization of Section 3.4 of `arXiv:2204.12666v2`:

1. **Budgeted demand uncertainty set `\mathcal{U}(\Gamma)`** (`eq:budget_set`):
   `zetaUncertaintySet` (in scaled deviations `\zeta_t^{o,d}`),
   `demandUncertaintySet` (in realized demand `u_t^{o,d}`), equivalence with the normalized
   ratio characterization when `0 < \sigma_t^{o,d}`, and isomorphism with
   `PaperLib.Optimization.symmBudgetPolytope F 1 \Gamma`.
2. **Non-adaptive robust TFSP `(RO)`** (`eq:robust_model`):
   `TransitLine.IsNonAdaptiveRobustFeasible` and `TransitLine.nonAdaptiveRobust_infeasible_of_pos`,
   proving that non-adaptive equality constraints force infeasibility whenever `0 < \Gamma` and
   some flow has `\sigma_t^{o,d} \ne 0`.
3. **Adaptive robust TFSP `(RO')`** (`eq:robust_model_2`): `TransitLine.adaptiveScenarioObj`,
   `TransitLine.IsAdaptiveRobustFeasible`, `TransitLine.adaptiveRobustOptVal`, guaranteed
   feasibility, lower boundedness, and exact reduction to `(P)` when `\Gamma = 0`.
4. **Lemma 1 (`lemma:budget_RC`) and Robust Counterpart `(RC)`** (`eq:robust_counterpart`):
   exact MILP reformulation `TransitLine.IsRepairedRobustCounterpartFeasible` and proof of exact
   equivalence with `(RO')` (`TransitLine.adaptiveRobustFeasible_iff_repairedRobustCounterpart` and
   `TransitLine.adaptiveRobustOptVal_eq_repairedRobustCounterpartOptVal`), together with formal
   counterexamples to the multiplier-placement typos in printed `(13c)--(13d)` and `(13g)`.

## Main declarations

- `Papers.«arxiv-2204.12666».zetaUncertaintySet`,
  `Papers.«arxiv-2204.12666».demandUncertaintySet`,
  `Papers.«arxiv-2204.12666».demandUncertaintySet_eq_div_of_pos`.
- `Papers.«arxiv-2204.12666».TransitLine.IsNonAdaptiveRobustFeasible`,
  `Papers.«arxiv-2204.12666».TransitLine.nonAdaptiveRobust_infeasible_of_pos`.
- `Papers.«arxiv-2204.12666».TransitLine.adaptiveScenarioObj`,
  `Papers.«arxiv-2204.12666».TransitLine.IsAdaptiveRobustFeasible`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustOptVal`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustTFSP_feasible_of_nonneg`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustTFSP_bddBelow`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustOptVal_eq_nominal_of_budget_zero`.
- `Papers.«arxiv-2204.12666».TransitLine.lemma1_budget_rc`,
  `Papers.«arxiv-2204.12666».TransitLine.IsRepairedRobustCounterpartFeasible`,
  `Papers.«arxiv-2204.12666».TransitLine.repairedRobustCounterpartOptVal`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustFeasible_iff_repairedRobustCounterpart`,
  `Papers.«arxiv-2204.12666».TransitLine.adaptiveRobustOptVal_eq_repairedRobustCounterpartOptVal`.
- `Papers.«arxiv-2204.12666».TransitLine.IsPrintedRobustCounterpartFeasible`,
  `Papers.«arxiv-2204.12666».printedRC_looser_than_adaptiveRobust_of_gt_one`,
  `Papers.«arxiv-2204.12666».printedRC_infeasible_at_zero_budget_counterexample`.

## Source correspondence

Corresponds to Section 3.4 (`\label{eq:budget_set}`, `\label{eq:robust_model}`,
`\label{eq:reformulation_eta}`, `\label{eq:robust_model_2}`, `\label{lemma:budget_RC}`,
`\label{eq:robust_counterpart}`) of `main.tex`
(`arXiv:2204.12666v2`).

## Formalization notes

See `README.md#formalization-notes` for details on:
1. Lemma 1 (missing decision vector `x` on `\bar{a}^T x`).
2. Printed `(13c)--(13d)` (spurious factor `\Gamma` multiplying `\nu^2`) and printed `(13g)`
   (omitted factor `\Gamma` multiplying `\nu^{o,d,t,4}`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2204_12666

/-! ### Budgeted uncertainty sets `𝒰(Γ)` -/

section UncertaintySets

variable {numStops horizon : ℕ}

/-- Scaled deviation uncertainty set
`\mathcal{U}(\Gamma) = \{\zeta : \|\zeta\|_\infty \le 1, \|\zeta\|_1 \le \Gamma\}`
restricted to passenger flows `f \in F` (`eq:budget_set`). -/
def zetaUncertaintySet (F : Finset (PassengerFlow numStops horizon)) (Γ : ℝ) :
    Set (PassengerFlow numStops horizon → ℝ) :=
  {ζ | (∀ f ∈ F, |ζ f| ≤ 1) ∧ ∑ f ∈ F, |ζ f| ≤ Γ}

lemma zetaUncertaintySet_def (F : Finset (PassengerFlow numStops horizon)) (Γ : ℝ) :
    zetaUncertaintySet F Γ = {ζ | (∀ f ∈ F, |ζ f| ≤ 1) ∧ ∑ f ∈ F, |ζ f| ≤ Γ} := rfl

@[simp, grind =]
lemma mem_zetaUncertaintySet_iff {F : Finset (PassengerFlow numStops horizon)} {Γ : ℝ}
    {ζ : PassengerFlow numStops horizon → ℝ} :
    ζ ∈ zetaUncertaintySet F Γ ↔ (∀ f ∈ F, |ζ f| ≤ 1) ∧ ∑ f ∈ F, |ζ f| ≤ Γ := Iff.rfl

/-- For `0 ≤ Γ`, the zero deviation vector belongs to `zetaUncertaintySet F Γ`. -/
lemma zero_mem_zetaUncertaintySet (F : Finset (PassengerFlow numStops horizon))
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    (0 : PassengerFlow numStops horizon → ℝ) ∈ zetaUncertaintySet F Γ := by
  simp [mem_zetaUncertaintySet_iff, hΓ]

/-- `zetaUncertaintySet F Γ` is antitone in `F`: enlarging `F` imposes additional norm bounds. -/
lemma zetaUncertaintySet_anti_flows {F₁ F₂ : Finset (PassengerFlow numStops horizon)}
    (hsub : F₂ ⊆ F₁) (Γ : ℝ) :
    zetaUncertaintySet F₁ Γ ⊆ zetaUncertaintySet F₂ Γ := by
  intro ζ ⟨hinf, hl1⟩
  refine ⟨fun f hf ↦ hinf f (hsub hf), ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ abs_nonneg (ζ f)).trans hl1

/-- Extending a deviation vector in `zetaUncertaintySet F₂ Γ` by `0` outside `F₂` produces an
element of `zetaUncertaintySet F₁ Γ` whenever `F₂ ⊆ F₁`. -/
lemma extend_zero_mem_zetaUncertaintySet {F₁ F₂ : Finset (PassengerFlow numStops horizon)}
    (hsub : F₂ ⊆ F₁) {Γ : ℝ} {ζ : PassengerFlow numStops horizon → ℝ}
    (hζ : ζ ∈ zetaUncertaintySet F₂ Γ) :
    (fun f ↦ if f ∈ F₂ then ζ f else 0) ∈ zetaUncertaintySet F₁ Γ := by
  classical
  refine ⟨fun f _ ↦ ?_, ?_⟩
  · by_cases hf : f ∈ F₂
    · simp [hf, hζ.1 f hf]
    · simp [hf]
  · calc ∑ f ∈ F₁, |(fun f ↦ if f ∈ F₂ then ζ f else 0) f|
        = ∑ f ∈ F₂, |(fun f ↦ if f ∈ F₂ then ζ f else 0) f| := by
            refine (Finset.sum_subset hsub fun f _ hf ↦ ?_).symm
            simp [hf]
      _ = ∑ f ∈ F₂, |ζ f| := Finset.sum_congr rfl fun f hf ↦ by simp [hf]
      _ ≤ Γ := hζ.2

/-- Exact equivalence between `zetaUncertaintySet F Γ` and the symmetric budgeted polytope
`PaperLib.Optimization.symmBudgetPolytope F 1 Γ` on the subtype `↥F`. -/
lemma mem_zetaUncertaintySet_iff_symmBudgetPolytope
    {F : Finset (PassengerFlow numStops horizon)} {Γ : ℝ}
    {ζ : PassengerFlow numStops horizon → ℝ} :
    ζ ∈ zetaUncertaintySet F Γ ↔
      (fun f : F ↦ ζ f) ∈ PaperLib.Optimization.symmBudgetPolytope F 1 Γ := by
  rw [mem_zetaUncertaintySet_iff, PaperLib.Optimization.mem_symmBudgetPolytope_iff,
    Subtype.forall, Finset.sum_coe_sort F (fun f ↦ |ζ f|)]

/-- Demand uncertainty set `\mathcal{U}(\Gamma)` (`eq:budget_set`) centered at historical mean
`\mu` with standard deviations `\sigma`. -/
def demandUncertaintySet (F : Finset (PassengerFlow numStops horizon))
    (μ σ : PassengerFlow numStops horizon → ℝ) (Γ : ℝ) :
    Set (PassengerFlow numStops horizon → ℝ) :=
  {u | ∃ ζ ∈ zetaUncertaintySet F Γ, ∀ f ∈ F, u f = μ f + σ f * ζ f}

@[simp, grind =]
lemma mem_demandUncertaintySet_iff {F : Finset (PassengerFlow numStops horizon)}
    {μ σ u : PassengerFlow numStops horizon → ℝ} {Γ : ℝ} :
    u ∈ demandUncertaintySet F μ σ Γ ↔
      ∃ ζ ∈ zetaUncertaintySet F Γ, ∀ f ∈ F, u f = μ f + σ f * ζ f := Iff.rfl

/-- When every `\sigma_t^{o, d} > 0` on `F`, `demandUncertaintySet F μ σ Γ` coincides with the
normalized deviation set
`\{u : |(u_f - \mu_f)/\sigma_f| \le 1, \sum_{f \in F} |(u_f - \mu_f)/\sigma_f| \le \Gamma\}`
(`eq:budget_set`). -/
theorem demandUncertaintySet_eq_div_of_pos (F : Finset (PassengerFlow numStops horizon))
    (μ σ : PassengerFlow numStops horizon → ℝ) (hσ : ∀ f ∈ F, 0 < σ f) (Γ : ℝ) :
    demandUncertaintySet F μ σ Γ =
      {u | (∀ f ∈ F, |(u f - μ f) / σ f| ≤ 1) ∧ ∑ f ∈ F, |(u f - μ f) / σ f| ≤ Γ} := by
  ext u
  simp only [mem_demandUncertaintySet_iff, mem_zetaUncertaintySet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ζ, ⟨h1, h2⟩, hu⟩
    have hdiv : ∀ f ∈ F, (u f - μ f) / σ f = ζ f := fun f hf ↦ by
      rw [hu f hf, add_sub_cancel_left, mul_div_cancel_left₀ _ (hσ f hf).ne']
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · rw [hdiv f hf]; exact h1 f hf
    · calc ∑ f ∈ F, |(u f - μ f) / σ f|
          = ∑ f ∈ F, |ζ f| := Finset.sum_congr rfl fun f hf ↦ by rw [hdiv f hf]
        _ ≤ Γ := h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun f ↦ (u f - μ f) / σ f, ⟨h1, h2⟩, fun f hf ↦ ?_⟩
    rw [mul_div_cancel₀ _ (hσ f hf).ne', add_sub_cancel]

end UncertaintySets

namespace TransitLine

/-! ### Non-adaptive robust TFSP `(RO)` (`eq:robust_model`) -/

/-- Feasibility predicate for the non-adaptive robust TFSP `(RO)` (`eq:robust_model`), requiring a
single static slack vector `\eta` to satisfy the equality constraint `(10b)` for every realization
`\zeta \in \mathcal{U}(\Gamma)`. -/
def IsNonAdaptiveRobustFeasible (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (∀ ζ ∈ zetaUncertaintySet F Γ, ∀ f ∈ F,
    net.servedFlow boarding f = μ f + σ f * ζ f - unsatisfied f) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
  (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v) ∧
  (∀ f ∈ F, 0 ≤ unsatisfied f)

/-- Optimal objective value of `(RO)` (`eq:robust_model`). -/
noncomputable def nonAdaptiveRobustOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ) : ℝ :=
  sInf ({val : ℝ | ∃ x boarding unsatisfied,
    net.IsNonAdaptiveRobustFeasible F budget maxPatterns μ σ Γ x boarding unsatisfied ∧
    val = net.nominalObj F gamma penaltyM boarding unsatisfied} : Set ℝ)

/-- Whenever the uncertainty budget `0 < \Gamma` and at least one flow `f_0 \in F` has nonzero
standard deviation `\sigma_{f_0} \ne 0`, the non-adaptive robust formulation `(RO)` is infeasible
because the equality constraint `(10b)` forces a single static `\eta_{f_0}` to match both positive
and negative demand perturbations `\mu_{f_0} \pm \sigma_{f_0} \min(1, \Gamma)`. -/
theorem nonAdaptiveRobust_infeasible_of_pos (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ} (hΓ : 0 < Γ)
    {f₀ : PassengerFlow net.numStops net.horizon} (hf₀ : f₀ ∈ F) (hσ : σ f₀ ≠ 0) :
    ¬ ∃ x boarding unsatisfied,
      net.IsNonAdaptiveRobustFeasible F budget maxPatterns μ σ Γ x boarding unsatisfied := by
  classical
  rintro ⟨x, boarding, unsatisfied, hfeas⟩
  let δ : ℝ := min 1 Γ
  have hδ_pos : 0 < δ := lt_min zero_lt_one hΓ
  have hδ_le_one : δ ≤ 1 := min_le_left 1 Γ
  have hδ_le_Γ : δ ≤ Γ := min_le_right 1 Γ
  let ζPlus : PassengerFlow net.numStops net.horizon → ℝ := fun f ↦ if f = f₀ then δ else 0
  let ζMinus : PassengerFlow net.numStops net.horizon → ℝ := fun f ↦ if f = f₀ then -δ else 0
  have hPlus : ζPlus ∈ zetaUncertaintySet F Γ := by
    refine ⟨fun f _ ↦ ?_, ?_⟩
    · by_cases hf : f = f₀ <;> simp [ζPlus, hf, abs_of_pos hδ_pos, hδ_le_one]
    · calc ∑ f ∈ F, |ζPlus f|
          = ∑ f ∈ F, (if f = f₀ then δ else 0) :=
              Finset.sum_congr rfl fun f _ ↦ by
                by_cases hf : f = f₀ <;> simp [ζPlus, hf, abs_of_pos hδ_pos]
        _ = δ := by simp [hf₀]
        _ ≤ Γ := hδ_le_Γ
  have hMinus : ζMinus ∈ zetaUncertaintySet F Γ := by
    refine ⟨fun f _ ↦ ?_, ?_⟩
    · by_cases hf : f = f₀ <;> simp [ζMinus, hf, abs_of_pos hδ_pos, hδ_le_one]
    · calc ∑ f ∈ F, |ζMinus f|
          = ∑ f ∈ F, (if f = f₀ then δ else 0) :=
              Finset.sum_congr rfl fun f _ ↦ by
                by_cases hf : f = f₀ <;> simp [ζMinus, hf, abs_of_pos hδ_pos]
        _ = δ := by simp [hf₀]
        _ ≤ Γ := hδ_le_Γ
  have eq1 := hfeas.2.1 ζPlus hPlus f₀ hf₀
  have eq2 := hfeas.2.1 ζMinus hMinus f₀ hf₀
  simp only [ζPlus, ζMinus, ↓reduceIte] at eq1 eq2
  have hzero : 2 * (σ f₀ * δ) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h2 | hprod
  · norm_num at h2
  · rcases mul_eq_zero.mp hprod with hσ0 | hδ0
    · exact hσ hσ0
    · exact hδ_pos.ne' hδ0

/-! ### Adaptive robust TFSP `(RO')` (`eq:robust_model_2`) -/

/-- Scenario objective value for the adaptive robust TFSP `(RO')` (`eq:robust_model_2`, `(12b)`)
under perturbation `\zeta`, obtained by substituting `\eta_t^{o,d}(\zeta) = \mu_t^{o,d} +
\sigma_t^{o,d} \zeta_t^{o,d} - \mathrm{servedFlow}(\lambda, f)` (`eq:reformulation_eta`) into
`nominalObj`. -/
def adaptiveScenarioObj (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (ζ : PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  net.nominalObj F gamma penaltyM boarding
    (fun f ↦ μ f + σ f * ζ f - net.servedFlow boarding f)

lemma adaptiveScenarioObj_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (ζ : PassengerFlow net.numStops net.horizon → ℝ) :
    net.adaptiveScenarioObj F gamma penaltyM μ σ boarding ζ =
      net.nominalObj F gamma penaltyM boarding
        (fun f ↦ μ f + σ f * ζ f - net.servedFlow boarding f) := rfl

/-- Expanded form of `adaptiveScenarioObj` matching constraint `(12b)` (`eq:robust_model_2`) term by
term. -/
theorem adaptiveScenarioObj_eq (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (ζ : PassengerFlow net.numStops net.horizon → ℝ) :
    net.adaptiveScenarioObj F gamma penaltyM μ σ boarding ζ =
      ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
        ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
          (net.waitTime f.period τ f.origin f.dest p v +
            gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v +
      penaltyM * ∑ f ∈ F, (μ f + σ f * ζ f) -
      penaltyM * ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
        ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period, boarding f τ p v := by
  rw [adaptiveScenarioObj, nominalObj_def]
  simp_rw [servedFlow_def, Finset.sum_sub_distrib, mul_sub]
  ring

/-- Epigraph feasibility predicate for the adaptive robust TFSP `(RO')`
(`eq:robust_model_2`, `(12b)--(12e)`). -/
def IsAdaptiveRobustFeasible (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (α : ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (∀ ζ ∈ zetaUncertaintySet F Γ,
    net.adaptiveScenarioObj F gamma penaltyM μ σ boarding ζ ≤ α) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
  (∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, net.servedFlow boarding f ≤ μ f + σ f * ζ f) ∧
  (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)

lemma isAdaptiveRobustFeasible_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (α : ℝ) :
    net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ Γ x boarding α =
      (net.IsFeasibleSchedule budget maxPatterns x ∧
       (∀ ζ ∈ zetaUncertaintySet F Γ,
         net.adaptiveScenarioObj F gamma penaltyM μ σ boarding ζ ≤ α) ∧
       (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
         net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
       (∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, net.servedFlow boarding f ≤ μ f + σ f * ζ f) ∧
       (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)) := rfl

/-- Optimal objective value `Z_{RO'}^*(F)` of the adaptive robust TFSP `(RO')`
(`eq:robust_model_2`). -/
noncomputable def adaptiveRobustOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ) : ℝ :=
  sInf ({α : ℝ | ∃ x boarding,
    net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ Γ x boarding α} :
    Set ℝ)

lemma adaptiveRobustOptVal_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ) :
    net.adaptiveRobustOptVal F budget maxPatterns gamma penaltyM μ σ Γ =
      sInf ({α : ℝ | ∃ x boarding,
        net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ Γ x boarding α} :
        Set ℝ) := rfl

/-- Under nonnegative budget and nonnegative realized demands throughout `\mathcal{U}(\Gamma)`,
`(RO')` is always feasible (with `x = 0`, `\lambda = 0`, and explicit worst-case penalty
epigraph bound). -/
theorem adaptiveRobustTFSP_feasible_of_nonneg (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) {budget : ℝ} (hB : 0 ≤ budget)
    (maxPatterns : ℕ) (gamma : ℝ) {penaltyM : ℝ} (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ}
    (hd : ∀ f ∈ F, ∀ ζ ∈ zetaUncertaintySet F Γ, 0 ≤ μ f + σ f * ζ f) :
    net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ Γ
      0 0 (penaltyM * ∑ f ∈ F, (μ f + |σ f|)) := by
  refine ⟨net.zero_isFeasibleSchedule hB maxPatterns, fun ζ hζ ↦ ?_, fun p v s _ τ ↦ ?_,
    fun f hf ζ hζ ↦ ?_, fun _ _ _ _ _ ↦ le_rfl⟩
  · rw [adaptiveScenarioObj, nominalObj_def]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, servedFlow_def, sub_zero,
      zero_add]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f hf ↦ ?_) hM
    have h1 : σ f * ζ f ≤ |σ f * ζ f| := le_abs_self _
    have h2 : |σ f * ζ f| ≤ |σ f| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg (σ f)) (hζ.1 f hf)
    linarith
  · simp [vehicleLoad_def]
  · simp only [servedFlow_def, Pi.zero_apply, Finset.sum_const_zero]
    exact hd f hf ζ hζ

/-- Under physical parameter nonnegativity and `0 \le \Gamma`, every feasible objective value
`\alpha` of `(RO')` is nonnegative, so the feasible objective set is bounded below. -/
theorem adaptiveRobustTFSP_bddBelow {net : TransitLine} (hphys : net.IsPhysical)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    BddBelow {α : ℝ | ∃ x boarding,
      net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ Γ x boarding α} := by
  refine ⟨0, ?_⟩
  rintro α ⟨x, boarding, hfeas⟩
  have h0 : (0 : PassengerFlow net.numStops net.horizon → ℝ) ∈ zetaUncertaintySet F Γ :=
    zero_mem_zetaUncertaintySet F hΓ
  have hobj0 : 0 ≤ net.adaptiveScenarioObj F gamma penaltyM μ σ boarding 0 := by
    rw [adaptiveScenarioObj]
    refine nominalObj_nonneg hphys F hγ hM hfeas.2.2.2.2 fun f hf ↦ ?_
    have hcons0 := hfeas.2.2.2.1 f hf 0 h0
    have h0f : (0 : PassengerFlow net.numStops net.horizon → ℝ) f = 0 := rfl
    rw [h0f, mul_zero, add_zero] at hcons0 ⊢
    linarith
  exact hobj0.trans (hfeas.2.1 0 h0)

/-- When `\Gamma = 0`, `(RO')` reduces identically to the nominal TFSP `(P)` with demand matrix
`\mu` (Section 4.3). -/
theorem adaptiveRobustOptVal_eq_nominal_of_budget_zero {net : TransitLine} (hphys : net.IsPhysical)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (μ σ : PassengerFlow net.numStops net.horizon → ℝ) :
    net.adaptiveRobustOptVal F budget maxPatterns gamma penaltyM μ σ 0 =
      net.nominalOptVal F budget maxPatterns gamma penaltyM μ := by
  have hzeta0 : ∀ ζ ∈ zetaUncertaintySet F 0, ∀ f ∈ F, ζ f = 0 := by
    rintro ζ ⟨_, hsum⟩ f hf
    have hsum0 : ∑ g ∈ F, |ζ g| = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun g _ ↦ abs_nonneg (ζ g))
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ abs_nonneg (ζ g)).mp
      hsum0 f hf)
  have h0_mem : (0 : PassengerFlow net.numStops net.horizon → ℝ) ∈ zetaUncertaintySet F 0 :=
    zero_mem_zetaUncertaintySet F le_rfl
  rw [adaptiveRobustOptVal, nominalOptVal_def]
  let S_ro : Set ℝ := {α : ℝ | ∃ x boarding,
    net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ 0 x boarding α}
  let S_nom : Set ℝ := {val : ℝ | ∃ x boarding unsatisfied,
    net.IsNominalFeasible F budget maxPatterns μ x boarding unsatisfied ∧
    val = net.nominalObj F gamma penaltyM boarding unsatisfied}
  change sInf S_ro = sInf S_nom
  by_cases hne : S_nom.Nonempty
  · have hS_ro_bdd : BddBelow S_ro :=
      net.adaptiveRobustTFSP_bddBelow hphys F budget maxPatterns hγ hM μ σ le_rfl
    have hS_nom_bdd : BddBelow S_nom :=
      net.nominalTFSP_bddBelow hphys F budget maxPatterns hγ hM μ
    refine le_antisymm ?_ ?_
    · refine le_csInf hne ?_
      rintro val ⟨x, boarding, unsatisfied, hfeas, rfl⟩
      refine csInf_le hS_ro_bdd ⟨x, boarding, ⟨hfeas.1, fun ζ hζ ↦ ?_, hfeas.2.2.1,
        fun f hf ζ hζ ↦ ?_, hfeas.2.2.2.1⟩⟩
      · rw [adaptiveScenarioObj, nominalObj_def, nominalObj_def]
        refine le_of_eq ?_
        congr 1
        refine mul_eq_mul_left_iff.mpr (Or.inl (Finset.sum_congr rfl fun f hf ↦ ?_))
        rw [hzeta0 ζ hζ f hf, hfeas.2.1 f hf]
        ring
      · rw [hzeta0 ζ hζ f hf, mul_zero, add_zero, hfeas.2.1 f hf]
        linarith [hfeas.2.2.2.2 f hf]
    · have hS_ro_ne : S_ro.Nonempty := by
        obtain ⟨val, x, boarding, unsatisfied, hfeas, _⟩ := hne
        refine ⟨net.nominalObj F gamma penaltyM boarding unsatisfied, x, boarding,
          ⟨hfeas.1, fun ζ hζ ↦ ?_, hfeas.2.2.1, fun f hf ζ hζ ↦ ?_, hfeas.2.2.2.1⟩⟩
        · rw [adaptiveScenarioObj, nominalObj_def, nominalObj_def]
          refine le_of_eq ?_
          congr 1
          refine mul_eq_mul_left_iff.mpr (Or.inl (Finset.sum_congr rfl fun f hf ↦ ?_))
          rw [hzeta0 ζ hζ f hf, hfeas.2.1 f hf]
          ring
        · rw [hzeta0 ζ hζ f hf, mul_zero, add_zero, hfeas.2.1 f hf]
          linarith [hfeas.2.2.2.2 f hf]
      refine le_csInf hS_ro_ne ?_
      rintro α ⟨x, boarding, hfeas⟩
      let unsatisfied : PassengerFlow net.numStops net.horizon → ℝ :=
        fun f ↦ μ f - net.servedFlow boarding f
      have hnom : net.IsNominalFeasible F budget maxPatterns μ x boarding unsatisfied := by
        refine ⟨hfeas.1, fun f _ ↦ by simp [unsatisfied], hfeas.2.2.1, hfeas.2.2.2.2,
          fun f hf ↦ ?_⟩
        have hcons0 := hfeas.2.2.2.1 f hf 0 h0_mem
        simp only [Pi.zero_apply, mul_zero, add_zero] at hcons0
        linarith [show unsatisfied f = μ f - net.servedFlow boarding f from rfl]
      have hval_le : net.nominalObj F gamma penaltyM boarding unsatisfied ≤ α := by
        have h0le := hfeas.2.1 0 h0_mem
        rw [adaptiveScenarioObj] at h0le
        simpa [unsatisfied] using h0le
      exact (csInf_le hS_nom_bdd ⟨x, boarding, unsatisfied, hnom, rfl⟩).trans hval_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hro_empty : S_ro = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro α ⟨x, boarding, hfeas⟩
      let unsatisfied : PassengerFlow net.numStops net.horizon → ℝ :=
        fun f ↦ μ f - net.servedFlow boarding f
      have hnom : net.IsNominalFeasible F budget maxPatterns μ x boarding unsatisfied := by
        refine ⟨hfeas.1, fun f _ ↦ by simp [unsatisfied], hfeas.2.2.1, hfeas.2.2.2.2,
          fun f hf ↦ ?_⟩
        have hcons0 := hfeas.2.2.2.1 f hf 0 h0_mem
        simp only [Pi.zero_apply, mul_zero, add_zero] at hcons0
        linarith [show unsatisfied f = μ f - net.servedFlow boarding f from rfl]
      have hmem : net.nominalObj F gamma penaltyM boarding unsatisfied ∈ S_nom :=
        ⟨x, boarding, unsatisfied, hnom, rfl⟩
      rw [hne] at hmem
      exact hmem
    rw [hne, hro_empty]

/-! ### Lemma 1 (`lemma:budget_RC`) and Repaired Robust Counterpart `(RC)` -/

/-- **Lemma 1 (`lemma:budget_RC`)** (Bertsimas et al., 2020; corrected missing decision vector `x`
on `\bar{a}^T x` in `eq:robust_counterpart`): for `0 \le \rho` and `0 \le \Gamma`, the uncertain
linear constraint `(\bar{a} + P z)^T x \le b` holds for all `z` with `\|z\|_\infty \le \rho` and
`\|z\|_1 \le \Gamma` if and only if there exists `y` such that
`\bar{a}^T x + \rho \|y\|_1 + \Gamma \|P^T x - y\|_\infty \le b`. -/
theorem lemma1_budget_rc {n ι : Type*} [Fintype n] [Fintype ι] {ρ Γ : ℝ}
    (hρ : 0 ≤ ρ) (hΓ : 0 ≤ Γ) (aBar x : n → ℝ) (P : Matrix n ι ℝ) (b : ℝ) :
    (∀ z ∈ PaperLib.Optimization.symmBudgetPolytope ι ρ Γ, (aBar + P *ᵥ z) ⬝ᵥ x ≤ b) ↔
      ∃ y : ι → ℝ, aBar ⬝ᵥ x + ρ * (∑ i, |y i|) + Γ * ‖Pᵀ *ᵥ x - y‖ ≤ b :=
  PaperLib.Optimization.forall_symmBudget_matrix_le_iff hρ hΓ aBar x P b

/-- **Erratum counterexample for missing `\boldsymbol{x}` in printed Lemma 1 (`lemma:budget_RC`,
line 383)**: on `n = Fin 1`, `\iota = Fin 1` with `\bar{a} = (1)`, `P = 0`, `\rho = 1`,
`\Gamma = 1`, `x = (0)`, and `b = 0`, the robust linear constraint `(\bar{a} + P z)^T x \le b`
holds for all `z \in \mathcal{U}(1, 1)`, whereas the printed formula omitting `x` in `\bar{a}^T x`
yields `\bar{a}_0 + \rho \|y\|_1 + \Gamma \|P^T x - y\|_\infty \ge 1 > 0` for every `y`. -/
theorem lemma1_missing_x_counterexample :
    let aBar : Fin 1 → ℝ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x : Fin 1 → ℝ := 0
    (∀ z ∈ PaperLib.Optimization.symmBudgetPolytope (Fin 1) 1 1, (aBar + P *ᵥ z) ⬝ᵥ x ≤ 0) ∧
    ¬ ∃ y : Fin 1 → ℝ, aBar 0 + 1 * (∑ i, |y i|) + 1 * ‖Pᵀ *ᵥ x - y‖ ≤ 0 := by
  dsimp only
  refine ⟨fun z _ ↦ by simp, ?_⟩
  rintro ⟨y, hy⟩
  have h1 : 0 ≤ ∑ i : Fin 1, |y i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (y i)
  have h2 : 0 ≤ ‖(0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ *ᵥ (0 : Fin 1 → ℝ) - y‖ := norm_nonneg _
  linarith

/-- Repaired deterministic MILP robust counterpart `(RC)` (`eq:robust_counterpart`) of `(RO')`,
fixing both multiplier-placement typos in printed `(13c)--(13d)` (removing the spurious factor
`\Gamma` on `\nu^2`) and `(13g)` (restoring `\Gamma` in front of `\nu^{o,d,t,4}`) as well as the
symmetric sign bound `|\sigma_t^{o,d}| \le \nu_{o,d,t}^{o,d,t,3} + \nu^{o,d,t,4}` in `(13h)`. -/
def IsRepairedRobustCounterpartFeasible (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (ν₁ : PassengerFlow net.numStops net.horizon → ℝ)
    (ν₂ : ℝ)
    (ν₃ : PassengerFlow net.numStops net.horizon →
      PassengerFlow net.numStops net.horizon → ℝ)
    (ν₄ : PassengerFlow net.numStops net.horizon → ℝ)
    (α : ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (net.nominalObj F gamma penaltyM boarding (fun f ↦ μ f - net.servedFlow boarding f) +
    ∑ f ∈ F, ν₁ f + Γ * ν₂ ≤ α) ∧
  (∀ f ∈ F, penaltyM * σ f ≤ ν₁ f + ν₂) ∧
  (∀ f ∈ F, -(penaltyM * σ f) ≤ ν₁ f + ν₂) ∧
  (∀ f ∈ F, 0 ≤ ν₁ f) ∧
  0 ≤ ν₂ ∧
  (∀ f ∈ F, ∑ f' ∈ F, ν₃ f f' + Γ * ν₄ f ≤ μ f - net.servedFlow boarding f) ∧
  (∀ f ∈ F, σ f ≤ ν₃ f f + ν₄ f ∧ -σ f ≤ ν₃ f f + ν₄ f) ∧
  (∀ f ∈ F, ∀ f' ∈ F, f' ≠ f → 0 ≤ ν₃ f f' + ν₄ f) ∧
  (∀ f ∈ F, ∀ f' ∈ F, 0 ≤ ν₃ f f') ∧
  (∀ f ∈ F, 0 ≤ ν₄ f) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
  (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)

/-- Optimal objective value of the repaired deterministic MILP robust counterpart `(RC)`. -/
noncomputable def repairedRobustCounterpartOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ) : ℝ :=
  sInf ({α : ℝ | ∃ x boarding ν₁ ν₂ ν₃ ν₄,
    net.IsRepairedRobustCounterpartFeasible F budget maxPatterns gamma penaltyM μ σ Γ
      x boarding ν₁ ν₂ ν₃ ν₄ α} : Set ℝ)

private lemma forall_zeta_linear_le_iff_dual_finset
    {numStops horizon : ℕ} (F : Finset (PassengerFlow numStops horizon))
    {Γ : ℝ} (hΓ : 0 ≤ Γ) (a₀ : ℝ) (p : PassengerFlow numStops horizon → ℝ) (b : ℝ) :
    (∀ ζ ∈ zetaUncertaintySet F Γ, a₀ + ∑ f ∈ F, p f * ζ f ≤ b) ↔
      ∃ (ν₁ : PassengerFlow numStops horizon → ℝ) (ν₂ : ℝ),
        (∀ f ∈ F, 0 ≤ ν₁ f) ∧ 0 ≤ ν₂ ∧
        (∀ f ∈ F, p f ≤ ν₁ f + ν₂) ∧ (∀ f ∈ F, -p f ≤ ν₁ f + ν₂) ∧
        a₀ + ∑ f ∈ F, ν₁ f + Γ * ν₂ ≤ b := by
  classical
  have h1 : (∀ ζ ∈ zetaUncertaintySet F Γ, a₀ + ∑ f ∈ F, p f * ζ f ≤ b) ↔
      (∀ z ∈ PaperLib.Optimization.symmBudgetPolytope F 1 Γ,
        a₀ + ∑ f : F, p f.1 * z f ≤ b) := by
    constructor
    · intro h z hz
      let ζ : PassengerFlow numStops horizon → ℝ := fun f ↦ if hf : f ∈ F then z ⟨f, hf⟩ else 0
      have hζ : ζ ∈ zetaUncertaintySet F Γ := by
        rw [mem_zetaUncertaintySet_iff_symmBudgetPolytope]
        have hsub : (fun f : F ↦ ζ f) = z := funext fun ⟨f, hf⟩ ↦ by simp [ζ, hf]
        rwa [hsub]
      have hle := h ζ hζ
      have hsum : ∑ f ∈ F, p f * ζ f = ∑ f : F, p f.1 * z f := by
        rw [← Finset.sum_coe_sort F (fun f ↦ p f * ζ f)]
        refine Finset.sum_congr rfl fun ⟨f, hf⟩ _ ↦ by simp [ζ, hf]
      linarith
    · intro h ζ hζ
      rw [mem_zetaUncertaintySet_iff_symmBudgetPolytope] at hζ
      have hle := h (fun f : F ↦ ζ f) hζ
      have hsum : ∑ f ∈ F, p f * ζ f = ∑ f : F, p f.1 * (fun g : F ↦ ζ g) f := by
        rw [← Finset.sum_coe_sort F (fun f ↦ p f * ζ f)]
      linarith
  rw [h1, PaperLib.Optimization.forall_symmBudget_linear_le_iff_nonneg_dual zero_le_one hΓ a₀
    (fun f : F ↦ p f.1) b]
  simp only [one_mul]
  constructor
  · rintro ⟨ν₁', ν₂, hν₁', hν₂, hpos, hneg, hbound⟩
    refine ⟨fun f ↦ if hf : f ∈ F then ν₁' ⟨f, hf⟩ else 0, ν₂,
      fun f hf ↦ by simp [hf, hν₁' ⟨f, hf⟩], hν₂,
      fun f hf ↦ by simp [hf, hpos ⟨f, hf⟩],
      fun f hf ↦ by simp [hf, hneg ⟨f, hf⟩], ?_⟩
    have hsum : ∑ f ∈ F, (if hf : f ∈ F then ν₁' ⟨f, hf⟩ else 0) = ∑ f : F, ν₁' f := by
      rw [← Finset.sum_coe_sort F]
      refine Finset.sum_congr rfl fun ⟨f, hf⟩ _ ↦ by simp [hf]
    linarith
  · rintro ⟨ν₁, ν₂, hν₁, hν₂, hpos, hneg, hbound⟩
    refine ⟨fun f : F ↦ ν₁ f.1, ν₂, fun f ↦ hν₁ f.1 f.2, hν₂,
      fun f ↦ hpos f.1 f.2, fun f ↦ hneg f.1 f.2, ?_⟩
    have hsum : ∑ f : F, ν₁ f.1 = ∑ f ∈ F, ν₁ f :=
      Finset.sum_coe_sort F ν₁
    linarith

/-- **Exact equivalence between adaptive `(RO')` (`eq:robust_model_2`) and repaired `(RC)`
(`eq:robust_counterpart`)**: for any `0 \le \Gamma`, `(x, \lambda, \alpha)` is feasible for `(RO')`
if and only if there exist nonnegative dual variables `(\nu_1, \nu_2, \nu_3, \nu_4)` satisfying
`(RC_repaired)`. -/
theorem adaptiveRobustFeasible_iff_repairedRobustCounterpart (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (α : ℝ) :
    net.IsAdaptiveRobustFeasible F budget maxPatterns gamma penaltyM μ σ Γ x boarding α ↔
      ∃ ν₁ ν₂ ν₃ ν₄,
        net.IsRepairedRobustCounterpartFeasible F budget maxPatterns gamma penaltyM μ σ Γ
          x boarding ν₁ ν₂ ν₃ ν₄ α := by
  classical
  let a₀ : ℝ :=
    net.nominalObj F gamma penaltyM boarding (fun f ↦ μ f - net.servedFlow boarding f)
  have hobj_rw : ∀ ζ : PassengerFlow net.numStops net.horizon → ℝ,
      net.adaptiveScenarioObj F gamma penaltyM μ σ boarding ζ =
        a₀ + ∑ f ∈ F, (penaltyM * σ f) * ζ f := fun ζ ↦ by
    simp only [a₀, adaptiveScenarioObj, nominalObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ by ring
  have hcons_rw : ∀ f ∈ F, ∀ ζ : PassengerFlow net.numStops net.horizon → ℝ,
      (net.servedFlow boarding f ≤ μ f + σ f * ζ f) ↔
        (net.servedFlow boarding f - μ f +
          ∑ f' ∈ F, (if f' = f then -σ f else 0) * ζ f' ≤ 0) := fun f hf ζ ↦ by
    have hsum : ∑ f' ∈ F, (if f' = f then -σ f else 0) * ζ f' = -σ f * ζ f := by
      calc ∑ f' ∈ F, (if f' = f then -σ f else 0) * ζ f'
          = ∑ f' ∈ F, (if f' = f then -σ f * ζ f else 0) :=
              Finset.sum_congr rfl fun f' _ ↦ by
                by_cases hff : f' = f <;> simp [hff]
        _ = -σ f * ζ f := by simp [hf]
    rw [hsum]
    constructor <;> intro h <;> linarith
  have hcons_dual : ∀ f ∈ F,
      (∀ ζ ∈ zetaUncertaintySet F Γ, net.servedFlow boarding f ≤ μ f + σ f * ζ f) ↔
        ∃ (ν₃f : PassengerFlow net.numStops net.horizon → ℝ) (ν₄f : ℝ),
          (∀ f' ∈ F, 0 ≤ ν₃f f') ∧ 0 ≤ ν₄f ∧
          (σ f ≤ ν₃f f + ν₄f ∧ -σ f ≤ ν₃f f + ν₄f) ∧
          (∀ f' ∈ F, f' ≠ f → 0 ≤ ν₃f f' + ν₄f) ∧
          ∑ f' ∈ F, ν₃f f' + Γ * ν₄f ≤ μ f - net.servedFlow boarding f := by
    intro f hf
    simp_rw [hcons_rw f hf]
    rw [forall_zeta_linear_le_iff_dual_finset F hΓ]
    refine exists₂_congr fun ν₃f ν₄f ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun ⟨hpos, hneg, hbound⟩ ↦ ⟨⟨?_, ?_⟩, fun f' hf' hne ↦ ?_, by linarith⟩,
      fun ⟨⟨hσ1, hσ2⟩, hoff, hbound⟩ ↦ ⟨fun f' hf' ↦ ?_, fun f' hf' ↦ ?_, by linarith⟩⟩
    · simpa using hneg f hf
    · simpa using hpos f hf
    · simpa [hne] using hpos f' hf'
    · by_cases hff : f' = f
      · subst hff; simp [hσ2]
      · simp [hff, hoff f' hf' hff]
    · by_cases hff : f' = f
      · subst hff; simp [hσ1]
      · simp [hff, hoff f' hf' hff]
  rw [isAdaptiveRobustFeasible_def]
  simp_rw [hobj_rw, forall_zeta_linear_le_iff_dual_finset F hΓ a₀ (fun f ↦ penaltyM * σ f) α]
  constructor
  · rintro ⟨hx, ⟨ν₁, ν₂, hν₁, hν₂, hpos, hneg, halpha⟩, hcap, hcons, hnonneg⟩
    have hskolem : ∀ f : PassengerFlow net.numStops net.horizon,
        ∃ (ν₃f : PassengerFlow net.numStops net.horizon → ℝ) (ν₄f : ℝ),
          f ∈ F →
            (∀ f' ∈ F, 0 ≤ ν₃f f') ∧ 0 ≤ ν₄f ∧
            (σ f ≤ ν₃f f + ν₄f ∧ -σ f ≤ ν₃f f + ν₄f) ∧
            (∀ f' ∈ F, f' ≠ f → 0 ≤ ν₃f f' + ν₄f) ∧
            ∑ f' ∈ F, ν₃f f' + Γ * ν₄f ≤ μ f - net.servedFlow boarding f := by
      intro f
      by_cases hf : f ∈ F
      · obtain ⟨ν₃f, ν₄f, h3⟩ := (hcons_dual f hf).mp (hcons f hf)
        exact ⟨ν₃f, ν₄f, fun _ ↦ h3⟩
      · exact ⟨0, 0, fun hf' ↦ (hf hf').elim⟩
    choose ν₃ ν₄ h34 using hskolem
    refine ⟨ν₁, ν₂, ν₃, ν₄, hx, halpha, hpos, hneg, hν₁, hν₂,
      fun f hf ↦ (h34 f hf).2.2.2.2,
      fun f hf ↦ (h34 f hf).2.2.1,
      fun f hf ↦ (h34 f hf).2.2.2.1,
      fun f hf ↦ (h34 f hf).1,
      fun f hf ↦ (h34 f hf).2.1,
      hcap, hnonneg⟩
  · rintro ⟨ν₁, ν₂, ν₃, ν₄, hx, halpha, hpos, hneg, hν₁, hν₂, hg, hh, hi, hj, hk, hcap, hnonneg⟩
    refine ⟨hx, ⟨ν₁, ν₂, hν₁, hν₂, hpos, hneg, halpha⟩, hcap, fun f hf ↦ ?_, hnonneg⟩
    exact (hcons_dual f hf).mpr ⟨ν₃ f, ν₄ f, hj f hf, hk f hf, hh f hf, hi f hf, hg f hf⟩

/-- Exact equality of optimal objective values between `(RO')` and the repaired deterministic
MILP robust counterpart `(RC)`. -/
theorem adaptiveRobustOptVal_eq_repairedRobustCounterpartOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    net.adaptiveRobustOptVal F budget maxPatterns gamma penaltyM μ σ Γ =
      net.repairedRobustCounterpartOptVal F budget maxPatterns gamma penaltyM μ σ Γ := by
  rw [adaptiveRobustOptVal, repairedRobustCounterpartOptVal]
  congr 1
  ext α
  simp only [Set.mem_ofPred_eq]
  simp_rw [net.adaptiveRobustFeasible_iff_repairedRobustCounterpart F budget maxPatterns
    gamma penaltyM μ σ hΓ]

/-! ### Printed `(RC)` (`eq:robust_counterpart`) and Errata Counterexamples -/

/-- Exact feasibility predicate of the printed robust counterpart `(RC)` in `eq:robust_counterpart`
(lines 393--405 of `main.tex`), which erroneously places `\Gamma` in front of `\nu^2` in
`(13c)--(13d)` and omits `\Gamma` in front of `\nu^{o,d,t,4}` in `(13g)`. -/
def IsPrintedRobustCounterpartFeasible (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (ν₁ : PassengerFlow net.numStops net.horizon → ℝ)
    (ν₂ : ℝ)
    (ν₃ : PassengerFlow net.numStops net.horizon →
      PassengerFlow net.numStops net.horizon → ℝ)
    (ν₄ : PassengerFlow net.numStops net.horizon → ℝ)
    (α : ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (net.nominalObj F gamma penaltyM boarding (fun f ↦ μ f - net.servedFlow boarding f) +
    ∑ f ∈ F, ν₁ f + Γ * ν₂ ≤ α) ∧
  (∀ f ∈ F, ν₁ f + Γ * ν₂ ≥ penaltyM * σ f) ∧
  (∀ f ∈ F, ν₁ f + Γ * ν₂ ≥ -(penaltyM * σ f)) ∧
  (∀ f ∈ F, 0 ≤ ν₁ f) ∧
  0 ≤ ν₂ ∧
  (∀ f ∈ F, ∑ f' ∈ F, ν₃ f f' + ν₄ f ≤ μ f - net.servedFlow boarding f) ∧
  (∀ f ∈ F, ν₃ f f + ν₄ f ≥ σ f) ∧
  (∀ f ∈ F, ∀ f' ∈ F, f' ≠ f → ν₃ f f' + ν₄ f ≥ 0) ∧
  (∀ f ∈ F, ∀ f' ∈ F, 0 ≤ ν₃ f f') ∧
  (∀ f ∈ F, 0 ≤ ν₄ f) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
  (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)

/-- Optimal objective value of the printed robust counterpart `(RC)`. -/
noncomputable def printedRobustCounterpartOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (μ σ : PassengerFlow net.numStops net.horizon → ℝ) (Γ : ℝ) : ℝ :=
  sInf ({α : ℝ | ∃ x boarding ν₁ ν₂ ν₃ ν₄,
    net.IsPrintedRobustCounterpartFeasible F budget maxPatterns gamma penaltyM μ σ Γ
      x boarding ν₁ ν₂ ν₃ ν₄ α} : Set ℝ)

/-- Concrete 2-stop, 1-period physical transit network used in counterexamples to printed `(RC)`
(`eq:robust_counterpart`). -/
@[reducible] def errataDemoTransitLine : TransitLine where
  numStops := 2
  horizon := 1
  Pattern := Unit
  Vehicle := Unit
  patternStops := fun _ ↦ {0, 1}
  seatedCap := fun _ ↦ 10
  maxCap := fun _ ↦ 20
  operatingCost := fun _ _ ↦ 1
  waitTime := fun _ _ _ _ _ _ ↦ 10
  inVehicleTime := fun _ _ _ ↦ 2
  segmentTime := fun _ _ ↦ 2
  earliestDep := fun _ _ _ _ ↦ 1
  latestArr := fun _ _ _ _ ↦ 1

/-- `errataDemoTransitLine` satisfies all physical nonnegativity conditions. -/
lemma errataDemoTransitLine_isPhysical : errataDemoTransitLine.IsPhysical := by
  refine ⟨fun _ ↦ by dsimp [errataDemoTransitLine]; norm_num,
    fun _ _ ↦ by dsimp [errataDemoTransitLine]; norm_num,
    fun _ _ _ _ _ _ ↦ by dsimp [errataDemoTransitLine]; norm_num,
    fun _ _ _ ↦ by dsimp [errataDemoTransitLine]; norm_num,
    fun _ _ ↦ by dsimp [errataDemoTransitLine]; norm_num⟩

/-- **Erratum counterexample for printed `(13c)--(13d)` (`\Gamma = 2`)**: on a physical 2-stop,
2-flow transit network with positive mean demand `\mu = 5`, positive standard deviation
`\sigma = 1`, penalty `M = 10`, and budget `\Gamma = 2`, `(x = 0, \lambda = 0, \alpha = 110)` is
feasible for printed `(RC)` (`eq:robust_counterpart`) yet infeasible for `(RO')`
(`eq:robust_model_2`), and `printedRobustCounterpartOptVal ≤ 110 < 120 ≤ adaptiveRobustOptVal`. -/
theorem printedRC_looser_than_adaptiveRobust_of_gt_one :
    let f₀ : PassengerFlow 2 1 := ⟨0, 1, 0⟩
    let f₁ : PassengerFlow 2 1 := ⟨1, 1, 0⟩
    let F : Finset (PassengerFlow 2 1) := {f₀, f₁}
    let μ : PassengerFlow 2 1 → ℝ := fun _ ↦ 5
    let σ : PassengerFlow 2 1 → ℝ := fun _ ↦ 1
    errataDemoTransitLine.IsPhysical ∧
    (∃ ν₁ ν₂ ν₃ ν₄,
      errataDemoTransitLine.IsPrintedRobustCounterpartFeasible
        F 1 1 1 10 μ σ 2 0 0 ν₁ ν₂ ν₃ ν₄ 110) ∧
    ¬ errataDemoTransitLine.IsAdaptiveRobustFeasible F 1 1 1 10 μ σ 2 0 0 110 ∧
    errataDemoTransitLine.printedRobustCounterpartOptVal F 1 1 1 10 μ σ 2 ≤ 110 ∧
    120 ≤ errataDemoTransitLine.adaptiveRobustOptVal F 1 1 1 10 μ σ 2 := by
  dsimp only
  let f₀ : PassengerFlow 2 1 := ⟨0, 1, 0⟩
  let f₁ : PassengerFlow 2 1 := ⟨1, 1, 0⟩
  have hf₀₁ : f₀ ≠ f₁ := by decide
  let F : Finset (PassengerFlow 2 1) := {f₀, f₁}
  let μ : PassengerFlow 2 1 → ℝ := fun _ ↦ 5
  let σ : PassengerFlow 2 1 → ℝ := fun _ ↦ 1
  have hphys : errataDemoTransitLine.IsPhysical := errataDemoTransitLine_isPhysical
  have hcard : F.card = 2 := Finset.card_pair hf₀₁
  have hsum_const : ∀ c : ℝ, ∑ _f ∈ F, c = 2 * c := fun c ↦ by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    norm_num
  have hrc_feas :
      errataDemoTransitLine.IsPrintedRobustCounterpartFeasible F 1 1 1 10 μ σ 2
        0 0 (fun _ ↦ 0) 5 (fun _ _ ↦ 0) (fun _ ↦ 1) 110 := by
    refine ⟨errataDemoTransitLine.zero_isFeasibleSchedule (by norm_num) 1, ?_,
      fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl, by norm_num,
      fun f _ ↦ ?_, fun _ _ ↦ by norm_num, fun _ _ _ _ _ ↦ by norm_num,
      fun _ _ _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, fun p v s _ τ ↦ ?_,
      fun _ _ _ _ _ ↦ le_rfl⟩
    · rw [nominalObj_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, servedFlow_def, sub_zero,
        zero_add, μ]
      rw [hsum_const 5]
      norm_num
    · simp only [servedFlow_def, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      norm_num [μ]
    · simp [vehicleLoad_def]
  have hζ_mem : (fun _ : PassengerFlow 2 1 ↦ (1 : ℝ)) ∈ zetaUncertaintySet F 2 := by
    refine ⟨fun _ _ ↦ by norm_num, ?_⟩
    simp only [abs_one]
    rw [hsum_const 1]
    norm_num
  have hro_not_feas :
      ¬ errataDemoTransitLine.IsAdaptiveRobustFeasible F 1 1 1 10 μ σ 2 0 0 110 := by
    intro hfeas
    have hle := hfeas.2.1 (fun _ ↦ 1) hζ_mem
    rw [adaptiveScenarioObj, nominalObj_def] at hle
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, servedFlow_def, sub_zero,
      zero_add, mul_one] at hle
    have h6 : ∑ f ∈ F, (μ f + σ f) = 12 := by
      have heq : ∑ f ∈ F, (μ f + σ f) = ∑ _f ∈ F, (6 : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by norm_num [μ, σ]
      rw [heq, hsum_const 6]
      norm_num
    linarith
  have hrc_bdd : BddBelow {α : ℝ | ∃ x boarding ν₁ ν₂ ν₃ ν₄,
      errataDemoTransitLine.IsPrintedRobustCounterpartFeasible F 1 1 1 10 μ σ 2
        x boarding ν₁ ν₂ ν₃ ν₄ α} := by
    refine ⟨0, ?_⟩
    rintro α ⟨x, boarding, ν₁, ν₂, ν₃, ν₄, hfeas⟩
    have hnom : 0 ≤ errataDemoTransitLine.nominalObj F 1 10 boarding
        (fun f ↦ μ f - errataDemoTransitLine.servedFlow boarding f) := by
      refine nominalObj_nonneg hphys F (by norm_num) (by norm_num) hfeas.2.2.2.2.2.2.2.2.2.2.2.2
        fun f hf ↦ ?_
      have hg := hfeas.2.2.2.2.2.2.1 f hf
      have h3 : 0 ≤ ∑ f' ∈ F, ν₃ f f' :=
        Finset.sum_nonneg fun f' hf' ↦ hfeas.2.2.2.2.2.2.2.2.2.1 f hf f' hf'
      have h4 : 0 ≤ ν₄ f := hfeas.2.2.2.2.2.2.2.2.2.2.1 f hf
      linarith
    have h1 : 0 ≤ ∑ f ∈ F, ν₁ f := Finset.sum_nonneg fun f hf ↦ hfeas.2.2.2.2.1 f hf
    have h2 : 0 ≤ 2 * ν₂ := mul_nonneg (by norm_num) hfeas.2.2.2.2.2.1
    linarith [hfeas.2.1]
  have hrc_le : errataDemoTransitLine.printedRobustCounterpartOptVal F 1 1 1 10 μ σ 2 ≤ 110 :=
    csInf_le hrc_bdd ⟨0, 0, fun _ ↦ 0, 5, fun _ _ ↦ 0, fun _ ↦ 1, hrc_feas⟩
  have hro_ne : ({α : ℝ | ∃ x boarding,
      errataDemoTransitLine.IsAdaptiveRobustFeasible F 1 1 1 10 μ σ 2
        x boarding α} : Set ℝ).Nonempty :=
    ⟨_, ⟨0, 0, errataDemoTransitLine.adaptiveRobustTFSP_feasible_of_nonneg F (by norm_num) 1 1
      (by norm_num) μ σ (fun f hf ζ hζ ↦ by
        have h1 : -1 ≤ ζ f := (abs_le.mp (hζ.1 f hf)).1
        linarith [show μ f = 5 from rfl, show σ f = 1 from rfl])⟩⟩
  have hro_ge : 120 ≤ errataDemoTransitLine.adaptiveRobustOptVal F 1 1 1 10 μ σ 2 := by
    refine le_csInf hro_ne ?_
    rintro α ⟨x, boarding, hfeas⟩
    have hle := hfeas.2.1 (fun _ ↦ 1) hζ_mem
    have hrewrite : errataDemoTransitLine.adaptiveScenarioObj F 1 10 μ σ boarding (fun _ ↦ 1) =
        ∑ f ∈ F, ∑ v : errataDemoTransitLine.Vehicle,
          ∑ p ∈ errataDemoTransitLine.patternsServing f.origin f.dest,
            ∑ τ ∈ errataDemoTransitLine.eligibleDepartures f.origin f.dest p f.period,
              ((errataDemoTransitLine.waitTime f.period τ f.origin f.dest p v +
                (1 : ℝ) * errataDemoTransitLine.inVehicleTime f.origin f.dest p) - 10) *
                boarding f τ p v +
        10 * ∑ f ∈ F, (μ f + σ f * (1 : ℝ)) := by
      rw [adaptiveScenarioObj_eq]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    have hj_nonneg : 0 ≤ ∑ f ∈ F, ∑ v : errataDemoTransitLine.Vehicle,
        ∑ p ∈ errataDemoTransitLine.patternsServing f.origin f.dest,
          ∑ τ ∈ errataDemoTransitLine.eligibleDepartures f.origin f.dest p f.period,
            ((errataDemoTransitLine.waitTime f.period τ f.origin f.dest p v +
              (1 : ℝ) * errataDemoTransitLine.inVehicleTime f.origin f.dest p) - 10) *
              boarding f τ p v := by
      refine Finset.sum_nonneg fun f hf ↦ Finset.sum_nonneg fun v _ ↦
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun τ _ ↦ ?_
      have hw : errataDemoTransitLine.waitTime f.period τ f.origin f.dest p v = 10 := rfl
      have hφ : errataDemoTransitLine.inVehicleTime f.origin f.dest p = 2 := rfl
      have hb : 0 ≤ boarding f τ p v := hfeas.2.2.2.2 f hf τ p v
      nlinarith
    have hdem : 10 * ∑ f ∈ F, (μ f + σ f * (1 : ℝ)) = 120 := by
      have heq : ∑ f ∈ F, (μ f + σ f * (1 : ℝ)) = ∑ _f ∈ F, (6 : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by norm_num [μ, σ]
      rw [heq, hsum_const 6]
      norm_num
    linarith
  exact ⟨hphys, ⟨_, _, _, _, hrc_feas⟩, hro_not_feas, hrc_le, hro_ge⟩

/-- **Erratum counterexample for printed `(13g)` (`\Gamma = 0`)**: on a physical 1-flow transit
network with positive mean demand `\mu = 1/2`, positive standard deviation `\sigma = 1`, and
budget `\Gamma = 0`, `(RO')` is feasible whereas printed `(RC)` is completely infeasible because
printed `(13g)` omits `\Gamma` in front of `\nu^{o,d,t,4}` (`\nu_3 + \nu_4 \le 1/2` conflicts
with `\nu_3 + \nu_4 \ge 1`). -/
theorem printedRC_infeasible_at_zero_budget_counterexample :
    let f₀ : PassengerFlow 2 1 := ⟨0, 1, 0⟩
    let F : Finset (PassengerFlow 2 1) := {f₀}
    let μ : PassengerFlow 2 1 → ℝ := fun _ ↦ 1 / 2
    let σ : PassengerFlow 2 1 → ℝ := fun _ ↦ 1
    errataDemoTransitLine.IsPhysical ∧
    (∃ x boarding α,
      errataDemoTransitLine.IsAdaptiveRobustFeasible F 1 1 1 10 μ σ 0 x boarding α) ∧
    ¬ ∃ x boarding ν₁ ν₂ ν₃ ν₄ α,
      errataDemoTransitLine.IsPrintedRobustCounterpartFeasible
        F 1 1 1 10 μ σ 0 x boarding ν₁ ν₂ ν₃ ν₄ α := by
  dsimp only
  let f₀ : PassengerFlow 2 1 := ⟨0, 1, 0⟩
  let F : Finset (PassengerFlow 2 1) := {f₀}
  let μ : PassengerFlow 2 1 → ℝ := fun _ ↦ 1 / 2
  let σ : PassengerFlow 2 1 → ℝ := fun _ ↦ 1
  have hphys : errataDemoTransitLine.IsPhysical := errataDemoTransitLine_isPhysical
  have hf₀ : f₀ ∈ F := Finset.mem_singleton_self f₀
  refine ⟨hphys, ⟨0, 0, _, errataDemoTransitLine.adaptiveRobustTFSP_feasible_of_nonneg
    F (by norm_num) 1 (gamma := 1) (by norm_num) μ σ (fun f hf ζ hζ ↦ ?_)⟩, ?_⟩
  · have hsum0 : ∑ g ∈ F, |ζ g| = 0 :=
      le_antisymm hζ.2 (Finset.sum_nonneg fun g _ ↦ abs_nonneg (ζ g))
    have hζ0 : ζ f = 0 := abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦ abs_nonneg (ζ g)).mp hsum0 f hf)
    rw [hζ0, mul_zero, add_zero]
    norm_num [μ]
  · rintro ⟨x, boarding, ν₁, ν₂, ν₃, ν₄, α, hfeas⟩
    have hg : ν₃ f₀ f₀ + ν₄ f₀ ≤ 1 / 2 - errataDemoTransitLine.servedFlow boarding f₀ := by
      simpa [F, μ] using hfeas.2.2.2.2.2.2.1 f₀ hf₀
    have hh : (1 : ℝ) ≤ ν₃ f₀ f₀ + ν₄ f₀ := by
      simpa [σ] using hfeas.2.2.2.2.2.2.2.1 f₀ hf₀
    have hserved : 0 ≤ errataDemoTransitLine.servedFlow boarding f₀ :=
      errataDemoTransitLine.servedFlow_nonneg (hfeas.2.2.2.2.2.2.2.2.2.2.2.2 f₀ hf₀)
    linarith

end TransitLine

end Papers.arxiv_2204_12666
