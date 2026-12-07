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

public import Papers.arxiv_2204_12666.Network
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nominal, Crowding-Extended, and Stochastic TFSP Formulations

Formalization of Sections 3.1, 3.2, 3.3, and Proposition 1 (Section 3.5) of `arXiv:2204.12666v2`:

1. **Vehicle load and flow conservation**: `TransitLine.vehicleLoad` (`eq:load_function`) and
   `TransitLine.servedFlow` (`eq:flow_conservation`).
2. **Nominal TFSP `(P)`** (`eq:basic_ILP`): `TransitLine.nominalObj`,
   `TransitLine.IsNominalFeasible`, `TransitLine.nominalOptVal`, guaranteed feasibility under
   nonnegative demand, and lower boundedness.
3. **Crowding-extended TFSP `(P-C)`** (`eq:crowding_ILP`): `TransitLine.crowdingObj`,
   `TransitLine.IsCrowdingFeasible`, `TransitLine.crowdingOptVal`, guaranteed feasibility, and
   exact equivalence with `(P)` when `ω = 0`.
4. **Stochastic TFSP `(SP)`** (`eq:ILP_SP`): `TransitLine.stochasticObj`,
   `TransitLine.IsStochasticFeasible`, `TransitLine.stochasticOptVal`, and guaranteed
   feasibility.
5. **Sparsity-based dimensionality reduction (Proposition 1, `prop:sparsity`)**: exact
   equivalence between solving `(P)`, `(P-C)`, or `(SP)` over `F` and over the positive-demand
   subsets `{f ∈ F | 0 < demand f}`.

## Main declarations

- `Papers.«arxiv-2204.12666».TransitLine.vehicleLoad`,
  `Papers.«arxiv-2204.12666».TransitLine.servedFlow`.
- `Papers.«arxiv-2204.12666».TransitLine.nominalObj`,
  `Papers.«arxiv-2204.12666».TransitLine.IsNominalFeasible`,
  `Papers.«arxiv-2204.12666».TransitLine.nominalOptVal`,
  `Papers.«arxiv-2204.12666».TransitLine.nominalTFSP_feasible_of_nonneg`,
  `Papers.«arxiv-2204.12666».TransitLine.nominalTFSP_bddBelow`.
- `Papers.«arxiv-2204.12666».TransitLine.crowdingObj`,
  `Papers.«arxiv-2204.12666».TransitLine.IsCrowdingFeasible`,
  `Papers.«arxiv-2204.12666».TransitLine.crowdingOptVal`,
  `Papers.«arxiv-2204.12666».TransitLine.crowdingOptVal_eq_nominalOptVal_of_omega_zero`.
- `Papers.«arxiv-2204.12666».TransitLine.stochasticObj`,
  `Papers.«arxiv-2204.12666».TransitLine.IsStochasticFeasible`,
  `Papers.«arxiv-2204.12666».TransitLine.stochasticOptVal`.
- `Papers.«arxiv-2204.12666».TransitLine.posFlowSet`,
  `Papers.«arxiv-2204.12666».TransitLine.nominalOptVal_eq_posFlowSet`,
  `Papers.«arxiv-2204.12666».TransitLine.crowdingOptVal_eq_posFlowSet`,
  `Papers.«arxiv-2204.12666».TransitLine.stochasticOptVal_eq_posFlowSet`.

## Source correspondence

Corresponds to Sections 3.1--3.3 and Proposition 1 (`\label{eq:load_function}`,
`\label{eq:flow_conservation}`, `\label{eq:basic_ILP}`, `\label{eq:crowding_ILP}`,
`\label{eq:ILP_SP}`, `\label{prop:sparsity}`) of `main.tex`
(`arXiv:2204.12666v2`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12666

namespace TransitLine

/-! ### Vehicle load and flow conservation -/

/-- Vehicle load `L_τ^{p, v, s}` (`eq:load_function`) on vehicle type `v` operating pattern `p`
and departing at period `τ` immediately after visiting stop `s`, summed over flows `f ∈ F`. -/
def vehicleLoad (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (p : net.Pattern) (v : net.Vehicle) (s : Fin net.numStops) (τ : Fin net.horizon) : ℝ :=
  ∑ f ∈ net.eligibleFlows F p s τ, boarding f τ p v

lemma vehicleLoad_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (p : net.Pattern) (v : net.Vehicle) (s : Fin net.numStops) (τ : Fin net.horizon) :
    net.vehicleLoad F boarding p v s τ =
      ∑ f ∈ net.eligibleFlows F p s τ, boarding f τ p v := rfl

/-- Vehicle load is nonnegative whenever all boarding variables on `F` are nonnegative. -/
lemma vehicleLoad_nonneg {net : TransitLine}
    {F : Finset (PassengerFlow net.numStops net.horizon)}
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    (hb : ∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)
    (p : net.Pattern) (v : net.Vehicle) (s : Fin net.numStops) (τ : Fin net.horizon) :
    0 ≤ net.vehicleLoad F boarding p v s τ :=
  Finset.sum_nonneg fun f hf ↦ hb f (mem_eligibleFlows_iff.mp hf).1 τ p v

/-- Restricting `vehicleLoad` to a subset `F' ⊆ F` preserves load when `boarding` vanishes on
`F \ F'`. -/
lemma vehicleLoad_eq_of_subset_of_zero {net : TransitLine}
    {F F' : Finset (PassengerFlow net.numStops net.horizon)} (hsub : F' ⊆ F)
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    (hzero : ∀ f ∈ F, f ∉ F' → ∀ τ p v, boarding f τ p v = 0)
    (p : net.Pattern) (v : net.Vehicle) (s : Fin net.numStops) (τ : Fin net.horizon) :
    net.vehicleLoad F boarding p v s τ = net.vehicleLoad F' boarding p v s τ := by
  classical
  rw [vehicleLoad_def, vehicleLoad_def]
  have hsub_el : net.eligibleFlows F' p s τ ⊆ net.eligibleFlows F p s τ := by
    intro f hf
    rw [mem_eligibleFlows_iff] at hf ⊢
    exact ⟨hsub hf.1, hf.2⟩
  refine (Finset.sum_subset hsub_el fun f hfF hfF' ↦ ?_).symm
  rw [mem_eligibleFlows_iff] at hfF hfF'
  have hnot : f ∉ F' := fun hf' ↦ hfF' ⟨hf', hfF.2⟩
  exact hzero f hfF.1 hnot τ p v

/-- Vehicle load is monotone with respect to inclusion of the passenger flow set when `boarding`
is nonnegative. -/
lemma vehicleLoad_mono_subset {net : TransitLine}
    {F' F : Finset (PassengerFlow net.numStops net.horizon)} (hsub : F' ⊆ F)
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    (hb : ∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)
    (p : net.Pattern) (v : net.Vehicle) (s : Fin net.numStops) (τ : Fin net.horizon) :
    net.vehicleLoad F' boarding p v s τ ≤ net.vehicleLoad F boarding p v s τ := by
  rw [vehicleLoad_def, vehicleLoad_def]
  have hsub_el : net.eligibleFlows F' p s τ ⊆ net.eligibleFlows F p s τ := by
    intro f hf
    rw [mem_eligibleFlows_iff] at hf ⊢
    exact ⟨hsub hf.1, hf.2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub_el fun f hf _ ↦
    hb f (mem_eligibleFlows_iff.mp hf).1 τ p v

/-- Total boarding volume `∑_{v, p ∈ 𝒫^{o, d}, τ ≥ τ_t^{o, d, p}} λ_{t, τ}^{o, d, p, v}`
for passenger flow `f = (o, d, t)` (`eq:flow_conservation`). -/
def servedFlow (net : TransitLine)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (f : PassengerFlow net.numStops net.horizon) : ℝ :=
  ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
    ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period, boarding f τ p v

lemma servedFlow_def (net : TransitLine)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (f : PassengerFlow net.numStops net.horizon) :
    net.servedFlow boarding f =
      ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
        ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period, boarding f τ p v := rfl

/-- Total served boarding volume is nonnegative whenever all boarding variables are nonnegative. -/
lemma servedFlow_nonneg {net : TransitLine}
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    {f : PassengerFlow net.numStops net.horizon}
    (hb : ∀ τ p v, 0 ≤ boarding f τ p v) :
    0 ≤ net.servedFlow boarding f :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun τ _ ↦ hb τ _ _

/-! ### Nominal TFSP `(P)` -/

/-- Objective function of the nominal TFSP `(P)` (`eq:basic_ILP`a): total generalized journey cost
plus unsatisfied-demand penalty `M * ∑_{f ∈ F} η_f`. -/
def nominalObj (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
    ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
      (net.waitTime f.period τ f.origin f.dest p v +
        gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v +
  penaltyM * ∑ f ∈ F, unsatisfied f

lemma nominalObj_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ) :
    net.nominalObj F gamma penaltyM boarding unsatisfied =
      ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
        ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
          (net.waitTime f.period τ f.origin f.dest p v +
            gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v +
      penaltyM * ∑ f ∈ F, unsatisfied f := rfl

/-- Feasibility predicate for the nominal TFSP `(P)` (`eq:basic_ILP`). -/
def IsNominalFeasible (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (demand : PassengerFlow net.numStops net.horizon → ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (∀ f ∈ F, net.servedFlow boarding f = demand f - unsatisfied f) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
  (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v) ∧
  (∀ f ∈ F, 0 ≤ unsatisfied f)

lemma isNominalFeasible_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (demand : PassengerFlow net.numStops net.horizon → ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ) :
    net.IsNominalFeasible F budget maxPatterns demand x boarding unsatisfied =
      (net.IsFeasibleSchedule budget maxPatterns x ∧
       (∀ f ∈ F, net.servedFlow boarding f = demand f - unsatisfied f) ∧
       (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
         net.vehicleLoad F boarding p v s τ ≤ net.maxCap v * x τ p v) ∧
       (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v) ∧
       (∀ f ∈ F, 0 ≤ unsatisfied f)) := rfl

/-- Optimal objective value `Z_P^*(F)` of the nominal TFSP `(P)`. -/
noncomputable def nominalOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (demand : PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  sInf ({val : ℝ | ∃ x boarding unsatisfied,
    net.IsNominalFeasible F budget maxPatterns demand x boarding unsatisfied ∧
    val = net.nominalObj F gamma penaltyM boarding unsatisfied} : Set ℝ)

lemma nominalOptVal_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (demand : PassengerFlow net.numStops net.horizon → ℝ) :
    net.nominalOptVal F budget maxPatterns gamma penaltyM demand =
      sInf ({val : ℝ | ∃ x boarding unsatisfied,
        net.IsNominalFeasible F budget maxPatterns demand x boarding unsatisfied ∧
        val = net.nominalObj F gamma penaltyM boarding unsatisfied} : Set ℝ) := rfl

/-- The slack vector `η = demand` with zero dispatch and zero boarding is always feasible for `(P)`
whenever `0 ≤ budget` and `∀ f ∈ F, 0 ≤ demand f`. -/
theorem nominalTFSP_feasible_of_nonneg (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) {budget : ℝ} (hB : 0 ≤ budget)
    (maxPatterns : ℕ) {demand : PassengerFlow net.numStops net.horizon → ℝ}
    (hd : ∀ f ∈ F, 0 ≤ demand f) :
    net.IsNominalFeasible F budget maxPatterns demand 0 0 demand := by
  refine ⟨net.zero_isFeasibleSchedule hB maxPatterns, fun f _ ↦ ?_, fun p v s _ τ ↦ ?_,
    fun _ _ _ _ _ ↦ le_rfl, hd⟩
  · simp [servedFlow_def]
  · simp [vehicleLoad_def]

/-- Under physical parameter nonnegativity, the objective of `(P)` is nonnegative on feasible
boarding and unsatisfied-demand variables. -/
lemma nominalObj_nonneg {net : TransitLine} (hphys : net.IsPhysical)
    (F : Finset (PassengerFlow net.numStops net.horizon)) {gamma penaltyM : ℝ}
    (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    {unsatisfied : PassengerFlow net.numStops net.horizon → ℝ}
    (hb : ∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v) (hη : ∀ f ∈ F, 0 ≤ unsatisfied f) :
    0 ≤ net.nominalObj F gamma penaltyM boarding unsatisfied := by
  obtain ⟨_, _, hw, hφ, _⟩ := (isPhysical_iff net).mp hphys
  rw [nominalObj_def]
  refine add_nonneg (Finset.sum_nonneg fun f hf ↦ Finset.sum_nonneg fun v _ ↦
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun τ _ ↦ ?_)
    (mul_nonneg hM (Finset.sum_nonneg hη))
  exact mul_nonneg (add_nonneg (hw f.period τ f.origin f.dest p v)
    (mul_nonneg hγ (hφ f.origin f.dest p))) (hb f hf τ p v)

/-- The feasible objective set of `(P)` is bounded below under physical parameter nonnegativity. -/
theorem nominalTFSP_bddBelow {net : TransitLine} (hphys : net.IsPhysical)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    {gamma penaltyM : ℝ} (hγ : 0 ≤ gamma) (hM : 0 ≤ penaltyM)
    (demand : PassengerFlow net.numStops net.horizon → ℝ) :
    BddBelow {val : ℝ | ∃ x boarding unsatisfied,
      net.IsNominalFeasible F budget maxPatterns demand x boarding unsatisfied ∧
      val = net.nominalObj F gamma penaltyM boarding unsatisfied} := by
  refine ⟨0, ?_⟩
  rintro val ⟨x, boarding, unsatisfied, hfeas, rfl⟩
  exact nominalObj_nonneg hphys F hγ hM hfeas.2.2.2.1 hfeas.2.2.2.2

/-! ### Crowding-extended TFSP `(P-C)` -/

/-- Objective function of the crowding-extended TFSP `(P-C)` (`eq:crowding_ILP`a). -/
def crowdingObj (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM omega : ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ)
    (crowded : Fin net.horizon → net.Pattern → net.Vehicle → Fin net.numStops → ℝ) : ℝ :=
  net.nominalObj F gamma penaltyM boarding unsatisfied +
  omega * ∑ p : net.Pattern, ∑ v : net.Vehicle, ∑ s ∈ net.patternStops p, ∑ τ : Fin net.horizon,
    crowded τ p v s * net.segmentTime p s

lemma crowdingObj_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM omega : ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ)
    (crowded : Fin net.horizon → net.Pattern → net.Vehicle → Fin net.numStops → ℝ) :
    net.crowdingObj F gamma penaltyM omega boarding unsatisfied crowded =
      net.nominalObj F gamma penaltyM boarding unsatisfied +
      omega * ∑ p : net.Pattern, ∑ v : net.Vehicle, ∑ s ∈ net.patternStops p,
        ∑ τ : Fin net.horizon, crowded τ p v s * net.segmentTime p s := rfl

/-- Feasibility predicate for the crowding-extended TFSP `(P-C)` (`eq:crowding_ILP`). -/
def IsCrowdingFeasible (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (demand : PassengerFlow net.numStops net.horizon → ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ)
    (crowded : Fin net.horizon → net.Pattern → net.Vehicle → Fin net.numStops → ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (∀ f ∈ F, net.servedFlow boarding f = demand f - unsatisfied f) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    net.vehicleLoad F boarding p v s τ ≤
      net.seatedCap v * x τ p v + (net.maxCap v - net.seatedCap v) * crowded τ p v s) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    crowded τ p v s ≤ x τ p v) ∧
  (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
    crowded τ p v s = 0 ∨ crowded τ p v s = 1) ∧
  (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v) ∧
  (∀ f ∈ F, 0 ≤ unsatisfied f)

lemma isCrowdingFeasible_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (demand : PassengerFlow net.numStops net.horizon → ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ)
    (crowded : Fin net.horizon → net.Pattern → net.Vehicle → Fin net.numStops → ℝ) :
    net.IsCrowdingFeasible F budget maxPatterns demand x boarding unsatisfied crowded =
      (net.IsFeasibleSchedule budget maxPatterns x ∧
       (∀ f ∈ F, net.servedFlow boarding f = demand f - unsatisfied f) ∧
       (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
         net.vehicleLoad F boarding p v s τ ≤
           net.seatedCap v * x τ p v + (net.maxCap v - net.seatedCap v) * crowded τ p v s) ∧
       (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
         crowded τ p v s ≤ x τ p v) ∧
       (∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p, ∀ τ : Fin net.horizon,
         crowded τ p v s = 0 ∨ crowded τ p v s = 1) ∧
       (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v) ∧
       (∀ f ∈ F, 0 ≤ unsatisfied f)) := rfl

/-- Optimal objective value `Z_{P-C}^*(F)` of the crowding-extended TFSP `(P-C)`. -/
noncomputable def crowdingOptVal (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM omega : ℝ) (demand : PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  sInf ({val : ℝ | ∃ x boarding unsatisfied crowded,
    net.IsCrowdingFeasible F budget maxPatterns demand x boarding unsatisfied crowded ∧
    val = net.crowdingObj F gamma penaltyM omega boarding unsatisfied crowded} : Set ℝ)

/-- `(P-C)` is always feasible whenever `0 ≤ budget` and `∀ f ∈ F, 0 ≤ demand f`. -/
theorem crowdingTFSP_feasible_of_nonneg (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) {budget : ℝ} (hB : 0 ≤ budget)
    (maxPatterns : ℕ) {demand : PassengerFlow net.numStops net.horizon → ℝ}
    (hd : ∀ f ∈ F, 0 ≤ demand f) :
    net.IsCrowdingFeasible F budget maxPatterns demand 0 0 demand 0 := by
  refine ⟨net.zero_isFeasibleSchedule hB maxPatterns, fun f _ ↦ ?_, fun p v s _ τ ↦ ?_,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ Or.inl rfl, fun _ _ _ _ _ ↦ le_rfl, hd⟩
  · simp [servedFlow_def]
  · simp [vehicleLoad_def]

/-- When the crowding penalty weight `ω = 0` and `C_v ≤ \bar{C}_v`, the crowding-extended model
`(P-C)` reduces identically to the nominal model `(P)`. -/
theorem crowdingOptVal_eq_nominalOptVal_of_omega_zero (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (demand : PassengerFlow net.numStops net.horizon → ℝ)
    (hcap : ∀ v, net.seatedCap v ≤ net.maxCap v) :
    net.crowdingOptVal F budget maxPatterns gamma penaltyM 0 demand =
      net.nominalOptVal F budget maxPatterns gamma penaltyM demand := by
  rw [crowdingOptVal, nominalOptVal]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq, crowdingObj_def, zero_mul, add_zero]
  constructor
  · rintro ⟨x, boarding, unsatisfied, crowded, hfeas, rfl⟩
    refine ⟨x, boarding, unsatisfied, ⟨hfeas.1, hfeas.2.1, fun p v s hs τ ↦ ?_,
      hfeas.2.2.2.2.2.1, hfeas.2.2.2.2.2.2⟩, rfl⟩
    have hload := hfeas.2.2.1 p v s hs τ
    have hzx := hfeas.2.2.2.1 p v s hs τ
    have hdiff : 0 ≤ net.maxCap v - net.seatedCap v := sub_nonneg.mpr (hcap v)
    calc net.vehicleLoad F boarding p v s τ
        ≤ net.seatedCap v * x τ p v + (net.maxCap v - net.seatedCap v) * crowded τ p v s := hload
      _ ≤ net.seatedCap v * x τ p v + (net.maxCap v - net.seatedCap v) * x τ p v :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hzx hdiff)
      _ = net.maxCap v * x τ p v := by ring
  · rintro ⟨x, boarding, unsatisfied, hfeas, rfl⟩
    refine ⟨x, boarding, unsatisfied, fun τ p v _ ↦ x τ p v,
      ⟨hfeas.1, hfeas.2.1, fun p v s hs τ ↦ ?_, fun _ _ _ _ _ ↦ le_rfl,
        fun p v s _ τ ↦ hfeas.1.1 τ p v, hfeas.2.2.2.1, hfeas.2.2.2.2⟩, rfl⟩
    have hload := hfeas.2.2.1 p v s hs τ
    calc net.vehicleLoad F boarding p v s τ
        ≤ net.maxCap v * x τ p v := hload
      _ = net.seatedCap v * x τ p v + (net.maxCap v - net.seatedCap v) * x τ p v := by ring

/-! ### Stochastic programming TFSP `(SP)` -/

/-- Objective function of the two-stage stochastic TFSP `(SP)` (`eq:ILP_SP`a): expected generalized
journey time and unsatisfied-demand penalty across demand scenarios `e ∈ ℰ`. -/
def stochasticObj (net : TransitLine) {Scenario : Type} [Fintype Scenario]
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (prob : Scenario → ℝ)
    (boarding : Scenario → PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : Scenario → PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  ∑ e : Scenario, prob e * net.nominalObj F gamma penaltyM (boarding e) (unsatisfied e)

lemma stochasticObj_def (net : TransitLine) {Scenario : Type} [Fintype Scenario]
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    (prob : Scenario → ℝ)
    (boarding : Scenario → PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : Scenario → PassengerFlow net.numStops net.horizon → ℝ) :
    net.stochasticObj F gamma penaltyM prob boarding unsatisfied =
      ∑ e : Scenario, prob e * net.nominalObj F gamma penaltyM (boarding e) (unsatisfied e) := rfl

/-- Feasibility predicate for the stochastic TFSP `(SP)` (`eq:ILP_SP`b--f). -/
def IsStochasticFeasible (net : TransitLine) {Scenario : Type}
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (scenarioDemand : Scenario → PassengerFlow net.numStops net.horizon → ℝ)
    (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (boarding : Scenario → PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : Scenario → PassengerFlow net.numStops net.horizon → ℝ) : Prop :=
  net.IsFeasibleSchedule budget maxPatterns x ∧
  (∀ e : Scenario, ∀ f ∈ F, net.servedFlow (boarding e) f = scenarioDemand e f - unsatisfied e f) ∧
  (∀ e : Scenario, ∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p,
    ∀ τ : Fin net.horizon, net.vehicleLoad F (boarding e) p v s τ ≤ net.maxCap v * x τ p v) ∧
  (∀ e : Scenario, ∀ f ∈ F, ∀ τ p v, 0 ≤ boarding e f τ p v) ∧
  (∀ e : Scenario, ∀ f ∈ F, 0 ≤ unsatisfied e f)

/-- Optimal objective value `Z_{SP}^*(F)` of the stochastic TFSP `(SP)`. -/
noncomputable def stochasticOptVal (net : TransitLine) {Scenario : Type} [Fintype Scenario]
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (prob : Scenario → ℝ)
    (scenarioDemand : Scenario → PassengerFlow net.numStops net.horizon → ℝ) : ℝ :=
  sInf ({val : ℝ | ∃ x boarding unsatisfied,
    net.IsStochasticFeasible F budget maxPatterns scenarioDemand x boarding unsatisfied ∧
    val = net.stochasticObj F gamma penaltyM prob boarding unsatisfied} : Set ℝ)

/-- `(SP)` is always feasible whenever `0 ≤ budget` and all scenario demands are nonnegative. -/
theorem stochasticTFSP_feasible_of_nonneg (net : TransitLine) {Scenario : Type}
    (F : Finset (PassengerFlow net.numStops net.horizon)) {budget : ℝ} (hB : 0 ≤ budget)
    (maxPatterns : ℕ)
    {scenarioDemand : Scenario → PassengerFlow net.numStops net.horizon → ℝ}
    (hd : ∀ e : Scenario, ∀ f ∈ F, 0 ≤ scenarioDemand e f) :
    net.IsStochasticFeasible F budget maxPatterns scenarioDemand 0 0 scenarioDemand := by
  refine ⟨net.zero_isFeasibleSchedule hB maxPatterns, fun e f _ ↦ ?_,
    fun e p v s _ τ ↦ ?_, fun _ _ _ _ _ _ ↦ le_rfl, hd⟩
  · simp [servedFlow_def]
  · simp [vehicleLoad_def]

/-! ### Proposition 1 (`prop:sparsity`): Sparsity-Based Dimensionality Reduction -/

/-- Positive-demand passenger flow subset `\bar{\mathcal{F}} = \{(o, d, t) \in \mathcal{F} :
u_t^{o, d} > 0\}` (`prop:sparsity`). -/
noncomputable def posFlowSet (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (demand : PassengerFlow net.numStops net.horizon → ℝ) :
    Finset (PassengerFlow net.numStops net.horizon) :=
  F.filter fun f ↦ 0 < demand f

lemma posFlowSet_def (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (demand : PassengerFlow net.numStops net.horizon → ℝ) :
    net.posFlowSet F demand = F.filter fun f ↦ 0 < demand f := rfl

@[simp, grind =]
lemma mem_posFlowSet_iff {net : TransitLine}
    {F : Finset (PassengerFlow net.numStops net.horizon)}
    {demand : PassengerFlow net.numStops net.horizon → ℝ}
    {f : PassengerFlow net.numStops net.horizon} :
    f ∈ net.posFlowSet F demand ↔ f ∈ F ∧ 0 < demand f := by
  simp [posFlowSet_def]

/-- The positive-demand passenger flow set `posFlowSet F demand` is a subset of `F`. -/
lemma posFlowSet_subset (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon))
    (demand : PassengerFlow net.numStops net.horizon → ℝ) :
    net.posFlowSet F demand ⊆ F :=
  Finset.filter_subset _ _

private lemma forced_zero_of_nonpos_demand {net : TransitLine}
    {demand : PassengerFlow net.numStops net.horizon → ℝ}
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    {unsatisfied : PassengerFlow net.numStops net.horizon → ℝ}
    {f : PassengerFlow net.numStops net.horizon}
    (hd0 : demand f ≤ 0)
    (hcons : net.servedFlow boarding f = demand f - unsatisfied f)
    (hb : ∀ τ p v, 0 ≤ boarding f τ p v)
    (hη : 0 ≤ unsatisfied f) :
    unsatisfied f = 0 ∧
      ∀ v : net.Vehicle, ∀ p ∈ net.patternsServing f.origin f.dest,
        ∀ τ ∈ net.eligibleDepartures f.origin f.dest p f.period, boarding f τ p v = 0 := by
  have hserved_nonneg : 0 ≤ net.servedFlow boarding f := net.servedFlow_nonneg hb
  have hserved_zero : net.servedFlow boarding f = 0 := by linarith
  have hη_zero : unsatisfied f = 0 := by linarith
  refine ⟨hη_zero, fun v p hp τ hτ ↦ ?_⟩
  rw [servedFlow_def] at hserved_zero
  have hv := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦
    Finset.sum_nonneg fun p' _ ↦ Finset.sum_nonneg fun τ' _ ↦ hb τ' p' v').mp
    hserved_zero v (Finset.mem_univ v)
  have hp' := (Finset.sum_eq_zero_iff_of_nonneg fun p' _ ↦
    Finset.sum_nonneg fun τ' _ ↦ hb τ' p' v).mp hv p hp
  exact (Finset.sum_eq_zero_iff_of_nonneg fun τ' _ ↦ hb τ' p v).mp hp' τ hτ

private lemma nominalObj_eq_posFlowSet_of_feasible {net : TransitLine}
    (F : Finset (PassengerFlow net.numStops net.horizon)) (gamma penaltyM : ℝ)
    {demand : PassengerFlow net.numStops net.horizon → ℝ}
    {boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ}
    {unsatisfied : PassengerFlow net.numStops net.horizon → ℝ}
    (hcons : ∀ f ∈ F, net.servedFlow boarding f = demand f - unsatisfied f)
    (hb : ∀ f ∈ F, ∀ τ p v, 0 ≤ boarding f τ p v)
    (hη : ∀ f ∈ F, 0 ≤ unsatisfied f) :
    net.nominalObj F gamma penaltyM boarding unsatisfied =
      net.nominalObj (net.posFlowSet F demand) gamma penaltyM boarding unsatisfied := by
  classical
  rw [nominalObj_def, nominalObj_def]
  have h1 :
      ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
        ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
          (net.waitTime f.period τ f.origin f.dest p v +
            gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v =
      ∑ f ∈ net.posFlowSet F demand, ∑ v : net.Vehicle,
        ∑ p ∈ net.patternsServing f.origin f.dest,
          ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
            (net.waitTime f.period τ f.origin f.dest p v +
              gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v := by
    refine (Finset.sum_subset (net.posFlowSet_subset F demand) fun f hfF hfpos ↦ ?_).symm
    have hd0 : demand f ≤ 0 := by
      by_contra hlt
      exact hfpos (mem_posFlowSet_iff.mpr ⟨hfF, not_le.mp hlt⟩)
    have hzero := (forced_zero_of_nonpos_demand hd0 (hcons f hfF) (hb f hfF) (hη f hfF)).2
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun p hp ↦
      Finset.sum_eq_zero fun τ hτ ↦ mul_eq_zero_of_right _ (hzero v p hp τ hτ)
  have h2 : ∑ f ∈ F, unsatisfied f = ∑ f ∈ net.posFlowSet F demand, unsatisfied f := by
    refine (Finset.sum_subset (net.posFlowSet_subset F demand) fun f hfF hfpos ↦ ?_).symm
    have hd0 : demand f ≤ 0 := by
      by_contra hlt
      exact hfpos (mem_posFlowSet_iff.mpr ⟨hfF, not_le.mp hlt⟩)
    exact (forced_zero_of_nonpos_demand hd0 (hcons f hfF) (hb f hfF) (hη f hfF)).1
  rw [h1, h2]

private lemma extend_zero_off_subset_nominal {net : TransitLine}
    {F F' : Finset (PassengerFlow net.numStops net.horizon)} (hsub : F' ⊆ F)
    (gamma penaltyM : ℝ)
    (demand : PassengerFlow net.numStops net.horizon → ℝ)
    (hzero_dem : ∀ f ∈ F, f ∉ F' → demand f = 0)
    (boarding : PassengerFlow net.numStops net.horizon →
      Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
    (unsatisfied : PassengerFlow net.numStops net.horizon → ℝ)
    (hcons : ∀ f ∈ F', net.servedFlow boarding f = demand f - unsatisfied f)
    (hb : ∀ f ∈ F', ∀ τ p v, 0 ≤ boarding f τ p v)
    (hη : ∀ f ∈ F', 0 ≤ unsatisfied f) :
    let boarding' : PassengerFlow net.numStops net.horizon →
        Fin net.horizon → net.Pattern → net.Vehicle → ℝ :=
      fun f τ p v ↦ if f ∈ F' then boarding f τ p v else 0
    let unsatisfied' : PassengerFlow net.numStops net.horizon → ℝ :=
      fun f ↦ if f ∈ F' then unsatisfied f else 0
    (∀ f ∈ F, net.servedFlow boarding' f = demand f - unsatisfied' f) ∧
    (∀ p v s τ, net.vehicleLoad F boarding' p v s τ = net.vehicleLoad F' boarding p v s τ) ∧
    (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding' f τ p v) ∧
    (∀ f ∈ F, 0 ≤ unsatisfied' f) ∧
    net.nominalObj F gamma penaltyM boarding' unsatisfied' =
      net.nominalObj F' gamma penaltyM boarding unsatisfied := by
  classical
  intro boarding' unsatisfied'
  have hcons' : ∀ f ∈ F, net.servedFlow boarding' f = demand f - unsatisfied' f := by
    intro f hfF
    by_cases hf' : f ∈ F'
    · simp only [boarding', unsatisfied', hf', ↓reduceIte, servedFlow_def]
      exact hcons f hf'
    · simp only [boarding', unsatisfied', hf', ↓reduceIte, servedFlow_def, Finset.sum_const_zero]
      rw [hzero_dem f hfF hf', sub_zero]
  have hload' : ∀ p v s τ,
      net.vehicleLoad F boarding' p v s τ = net.vehicleLoad F' boarding p v s τ := by
    intro p v s τ
    have h1 : net.vehicleLoad F boarding' p v s τ = net.vehicleLoad F' boarding' p v s τ :=
      net.vehicleLoad_eq_of_subset_of_zero hsub (fun f _ hf' τ' p' v' ↦ by simp [boarding', hf'])
        p v s τ
    rw [h1, vehicleLoad_def, vehicleLoad_def]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    simp [boarding', (mem_eligibleFlows_iff.mp hf).1]
  have hb' : ∀ f ∈ F, ∀ τ p v, 0 ≤ boarding' f τ p v := by
    intro f _ τ p v
    by_cases hf' : f ∈ F' <;> simp [boarding', hf', hb]
  have hη' : ∀ f ∈ F, 0 ≤ unsatisfied' f := by
    intro f _
    by_cases hf' : f ∈ F' <;> simp [unsatisfied', hf', hη]
  have hobj' : net.nominalObj F gamma penaltyM boarding' unsatisfied' =
      net.nominalObj F' gamma penaltyM boarding unsatisfied := by
    rw [nominalObj_def, nominalObj_def]
    have hs1 :
        ∑ f ∈ F, ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
          ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
            (net.waitTime f.period τ f.origin f.dest p v +
              gamma * net.inVehicleTime f.origin f.dest p) * boarding' f τ p v =
        ∑ f ∈ F', ∑ v : net.Vehicle, ∑ p ∈ net.patternsServing f.origin f.dest,
          ∑ τ ∈ net.eligibleDepartures f.origin f.dest p f.period,
            (net.waitTime f.period τ f.origin f.dest p v +
              gamma * net.inVehicleTime f.origin f.dest p) * boarding f τ p v := by
      rw [← Finset.sum_subset hsub fun f _ hf' ↦ by simp [boarding', hf']]
      refine Finset.sum_congr rfl fun f hf' ↦ ?_
      simp [boarding', hf']
    have hs2 : ∑ f ∈ F, unsatisfied' f = ∑ f ∈ F', unsatisfied f := by
      rw [← Finset.sum_subset hsub fun f _ hf' ↦ by simp [unsatisfied', hf']]
      refine Finset.sum_congr rfl fun f hf' ↦ ?_
      simp [unsatisfied', hf']
    rw [hs1, hs2]
  exact ⟨hcons', hload', hb', hη', hobj'⟩

/-- **Proposition 1 (`prop:sparsity`) for the nominal TFSP `(P)`**: under nonnegative demand,
solving `(P)` on `F` yields the exact same optimal objective value as solving `(P)` on the
positive-demand subset `\bar{\mathcal{F}} = \{(o, d, t) \in \mathcal{F} : u_t^{o, d} > 0\}`. -/
theorem nominalOptVal_eq_posFlowSet (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) {demand : PassengerFlow net.numStops net.horizon → ℝ}
    (hd : ∀ f ∈ F, 0 ≤ demand f) :
    net.nominalOptVal F budget maxPatterns gamma penaltyM demand =
      net.nominalOptVal (net.posFlowSet F demand) budget maxPatterns gamma penaltyM demand := by
  rw [nominalOptVal, nominalOptVal]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, boarding, unsatisfied, hfeas, rfl⟩
    refine ⟨x, boarding, unsatisfied, ⟨hfeas.1, fun f hf ↦ hfeas.2.1 f (posFlowSet_subset _ _ _ hf),
      fun p v s hs τ ↦ (net.vehicleLoad_mono_subset (posFlowSet_subset _ _ _) hfeas.2.2.2.1
        p v s τ).trans (hfeas.2.2.1 p v s hs τ),
      fun f hf ↦ hfeas.2.2.2.1 f (posFlowSet_subset _ _ _ hf),
      fun f hf ↦ hfeas.2.2.2.2 f (posFlowSet_subset _ _ _ hf)⟩, ?_⟩
    exact nominalObj_eq_posFlowSet_of_feasible F gamma penaltyM hfeas.2.1
      hfeas.2.2.2.1 hfeas.2.2.2.2
  · rintro ⟨x, boarding, unsatisfied, hfeas, rfl⟩
    have hzero_dem : ∀ f ∈ F, f ∉ net.posFlowSet F demand → demand f = 0 := fun f hfF hfpos ↦ by
      have hle : demand f ≤ 0 := by
        by_contra hgt
        exact hfpos (mem_posFlowSet_iff.mpr ⟨hfF, not_le.mp hgt⟩)
      exact le_antisymm hle (hd f hfF)
    obtain ⟨hcons', hload', hb', hη', hobj'⟩ :=
      extend_zero_off_subset_nominal (net.posFlowSet_subset F demand) gamma penaltyM demand
        hzero_dem boarding unsatisfied hfeas.2.1 hfeas.2.2.2.1 hfeas.2.2.2.2
    refine ⟨x, _, _, ⟨hfeas.1, hcons', fun p v s hs τ ↦ ?_, hb', hη'⟩, hobj'.symm⟩
    rw [hload' p v s τ]
    exact hfeas.2.2.1 p v s hs τ

/-- **Proposition 1 (`prop:sparsity`) for the crowding-extended TFSP `(P-C)`**: under nonnegative
demand, solving `(P-C)` on `F` yields the exact same optimal objective value as solving `(P-C)` on
`\bar{\mathcal{F}} = \{(o, d, t) \in \mathcal{F} : u_t^{o, d} > 0\}`. -/
theorem crowdingOptVal_eq_posFlowSet (net : TransitLine)
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM omega : ℝ) {demand : PassengerFlow net.numStops net.horizon → ℝ}
    (hd : ∀ f ∈ F, 0 ≤ demand f) :
    net.crowdingOptVal F budget maxPatterns gamma penaltyM omega demand =
      net.crowdingOptVal (net.posFlowSet F demand) budget maxPatterns gamma penaltyM omega
        demand := by
  rw [crowdingOptVal, crowdingOptVal]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, boarding, unsatisfied, crowded, hfeas, rfl⟩
    refine ⟨x, boarding, unsatisfied, crowded, ⟨hfeas.1,
      fun f hf ↦ hfeas.2.1 f (posFlowSet_subset _ _ _ hf),
      fun p v s hs τ ↦ (net.vehicleLoad_mono_subset (posFlowSet_subset _ _ _)
        hfeas.2.2.2.2.2.1 p v s τ).trans (hfeas.2.2.1 p v s hs τ),
      hfeas.2.2.2.1, hfeas.2.2.2.2.1,
      fun f hf ↦ hfeas.2.2.2.2.2.1 f (posFlowSet_subset _ _ _ hf),
      fun f hf ↦ hfeas.2.2.2.2.2.2 f (posFlowSet_subset _ _ _ hf)⟩, ?_⟩
    rw [crowdingObj_def, crowdingObj_def,
      nominalObj_eq_posFlowSet_of_feasible F gamma penaltyM hfeas.2.1
        hfeas.2.2.2.2.2.1 hfeas.2.2.2.2.2.2]
  · rintro ⟨x, boarding, unsatisfied, crowded, hfeas, rfl⟩
    have hzero_dem : ∀ f ∈ F, f ∉ net.posFlowSet F demand → demand f = 0 := fun f hfF hfpos ↦ by
      have hle : demand f ≤ 0 := by
        by_contra hgt
        exact hfpos (mem_posFlowSet_iff.mpr ⟨hfF, not_le.mp hgt⟩)
      exact le_antisymm hle (hd f hfF)
    obtain ⟨hcons', hload', hb', hη', hobj'⟩ :=
      extend_zero_off_subset_nominal (net.posFlowSet_subset F demand) gamma penaltyM demand
        hzero_dem boarding unsatisfied hfeas.2.1 hfeas.2.2.2.2.2.1 hfeas.2.2.2.2.2.2
    refine ⟨x, _, _, crowded, ⟨hfeas.1, hcons', fun p v s hs τ ↦ ?_, hfeas.2.2.2.1,
      hfeas.2.2.2.2.1, hb', hη'⟩, ?_⟩
    · rw [hload' p v s τ]
      exact hfeas.2.2.1 p v s hs τ
    · rw [crowdingObj_def, crowdingObj_def, hobj']

/-- Scenario-wise sparsity equivalence for the stochastic TFSP `(SP)`: under nonnegative scenario
demands, restricting each scenario `e` to `\bar{\mathcal{F}}_e = \{f \in F : u_{t, e}^{o, d} > 0\}`
preserves the exact optimal objective value. -/
theorem stochasticOptVal_eq_posFlowSet (net : TransitLine) {Scenario : Type} [Fintype Scenario]
    (F : Finset (PassengerFlow net.numStops net.horizon)) (budget : ℝ) (maxPatterns : ℕ)
    (gamma penaltyM : ℝ) (prob : Scenario → ℝ)
    {scenarioDemand : Scenario → PassengerFlow net.numStops net.horizon → ℝ}
    (hd : ∀ e : Scenario, ∀ f ∈ F, 0 ≤ scenarioDemand e f) :
    net.stochasticOptVal F budget maxPatterns gamma penaltyM prob scenarioDemand =
      sInf ({val : ℝ | ∃ (x : Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
        (boarding : Scenario → PassengerFlow net.numStops net.horizon →
          Fin net.horizon → net.Pattern → net.Vehicle → ℝ)
        (unsatisfied : Scenario → PassengerFlow net.numStops net.horizon → ℝ),
        (net.IsFeasibleSchedule budget maxPatterns x ∧
         (∀ e : Scenario, ∀ f ∈ net.posFlowSet F (scenarioDemand e),
           net.servedFlow (boarding e) f = scenarioDemand e f - unsatisfied e f) ∧
         (∀ e : Scenario, ∀ p : net.Pattern, ∀ v : net.Vehicle, ∀ s ∈ net.patternStops p,
           ∀ τ : Fin net.horizon,
             net.vehicleLoad (net.posFlowSet F (scenarioDemand e)) (boarding e) p v s τ ≤
               net.maxCap v * x τ p v) ∧
         (∀ e : Scenario, ∀ f ∈ net.posFlowSet F (scenarioDemand e),
           ∀ τ p v, 0 ≤ boarding e f τ p v) ∧
         (∀ e : Scenario, ∀ f ∈ net.posFlowSet F (scenarioDemand e), 0 ≤ unsatisfied e f)) ∧
        val = ∑ e : Scenario, prob e * net.nominalObj (net.posFlowSet F (scenarioDemand e))
          gamma penaltyM (boarding e) (unsatisfied e)} : Set ℝ) := by
  classical
  rw [stochasticOptVal]
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq, IsStochasticFeasible, stochasticObj_def]
  constructor
  · rintro ⟨x, boarding, unsatisfied, ⟨hx, hcons, hcap, hb, hη⟩, rfl⟩
    refine ⟨x, boarding, unsatisfied, ⟨hx,
      fun e f hf ↦ hcons e f (posFlowSet_subset _ _ _ hf),
      fun e p v s hs τ ↦ (net.vehicleLoad_mono_subset (posFlowSet_subset _ _ _)
        (hb e) p v s τ).trans (hcap e p v s hs τ),
      fun e f hf ↦ hb e f (posFlowSet_subset _ _ _ hf),
      fun e f hf ↦ hη e f (posFlowSet_subset _ _ _ hf)⟩, ?_⟩
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [nominalObj_eq_posFlowSet_of_feasible F gamma penaltyM (hcons e) (hb e) (hη e)]
  · rintro ⟨x, boarding, unsatisfied, ⟨hx, hcons, hcap, hb, hη⟩, rfl⟩
    let boarding' : Scenario → PassengerFlow net.numStops net.horizon →
        Fin net.horizon → net.Pattern → net.Vehicle → ℝ :=
      fun e f τ p v ↦ if f ∈ net.posFlowSet F (scenarioDemand e) then boarding e f τ p v else 0
    let unsatisfied' : Scenario → PassengerFlow net.numStops net.horizon → ℝ :=
      fun e f ↦ if f ∈ net.posFlowSet F (scenarioDemand e) then unsatisfied e f else 0
    have hscen : ∀ e : Scenario,
        (∀ f ∈ F, net.servedFlow (boarding' e) f = scenarioDemand e f - unsatisfied' e f) ∧
        (∀ p v s τ, net.vehicleLoad F (boarding' e) p v s τ =
          net.vehicleLoad (net.posFlowSet F (scenarioDemand e)) (boarding e) p v s τ) ∧
        (∀ f ∈ F, ∀ τ p v, 0 ≤ boarding' e f τ p v) ∧
        (∀ f ∈ F, 0 ≤ unsatisfied' e f) ∧
        net.nominalObj F gamma penaltyM (boarding' e) (unsatisfied' e) =
          net.nominalObj (net.posFlowSet F (scenarioDemand e)) gamma penaltyM
            (boarding e) (unsatisfied e) := by
      intro e
      have hzero_dem : ∀ f ∈ F, f ∉ net.posFlowSet F (scenarioDemand e) →
          scenarioDemand e f = 0 := fun f hfF hfpos ↦ by
        have hle : scenarioDemand e f ≤ 0 := by
          by_contra hgt
          exact hfpos (mem_posFlowSet_iff.mpr ⟨hfF, not_le.mp hgt⟩)
        exact le_antisymm hle (hd e f hfF)
      exact extend_zero_off_subset_nominal (net.posFlowSet_subset F (scenarioDemand e))
        gamma penaltyM (scenarioDemand e) hzero_dem (boarding e) (unsatisfied e)
        (hcons e) (hb e) (hη e)
    refine ⟨x, boarding', unsatisfied', ⟨hx,
      fun e ↦ (hscen e).1,
      fun e p v s hs τ ↦ by rw [(hscen e).2.1 p v s τ]; exact hcap e p v s hs τ,
      fun e ↦ (hscen e).2.2.1,
      fun e ↦ (hscen e).2.2.2.1⟩, ?_⟩
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [(hscen e).2.2.2.2]

end TransitLine

end Papers.arxiv_2204_12666
