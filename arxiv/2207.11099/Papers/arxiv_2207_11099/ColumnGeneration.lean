module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvin Drent, Poulad Moradi, Joachim Arts,
   "Efficient Emission Reduction Through Dynamic Supply Mode Selection", arXiv:2207.11099,
   https://arxiv.org/abs/2207.11099, DOI: https://doi.org/10.1016/j.ejor.2023.06.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11099.SteadyState
public import PaperLib.Optimization.LinearProgramming.ColumnGeneration

/-!
# Dynamic Supply Mode Selection: Master LP, Column Generation, and Extreme-Point Fractionality

Formalizes the multi-product decision problem `(P)`, the Dantzig–Wolfe multiple-choice master
linear program `(MP)`, the restricted master problem `(RMP)`, the column-generation subproblem
`(SP(j))` reduced-cost equivalence and one-dimensional base-stock search reduction, the LP
relaxation lower bound `C^{LB}_P ≤ C_P`, the integer upper bound `C_P ≤ C^{UB}_P`, and the
single-fractional-product extreme-point bound from Sections 3.3, 4.1, 4.2, and 5.1 of Melvin Drent,
Poulad Moradi, and Joachim Arts, "Efficient Emission Reduction Through Dynamic Supply Mode
Selection" (`arXiv:2207.11099`).

## Main declarations
- `DualIndexPolicy`, `AssortmentPolicy`, `assortmentCost`, `assortmentEmission`,
  `IsAssortmentFeasible`, `IsAssortmentOptimal`: single-product dual-index policies
  `(S_{j,f}, Δ_j) ∈ ℝ × ℝ≥0`, multi-product assortment policies, and Problem `(P)`.
- `isPureMasterFeasible_iff_isAssortmentFeasible`, `pureMasterObj_eq_assortmentCost`,
  `isPureMasterOptimal_iff_isAssortmentOptimal`, `masterLowerBound_le_assortmentCost`,
  `masterLowerBound_le_optimalCost`: Master Problem `(MP)` embedding and the LP relaxation lower
  bound `C^{LB}_P ≤ C_P`.
- `reducedCost_unit_eq`, `reducedCost_eq_subproblemObj`, `subproblem_nonneg_of_optimalBaseStock`,
  `reducedCost_nonneg_of_optimalBaseStock`: exact identification of `(MP)` reduced costs with the
  subproblem objective `(SP(j))` and reduction of pricing to a one-dimensional search over
  `Δ_j ≥ 0` via Lemma 2.
- `exists_rmpOptimal_and_dual`, `isMasterOptimal_of_nonneg_reducedCost`,
  `isMasterOptimal_of_optimalBaseStock_nonneg`, `exists_neg_reducedCost_policy_of_lt`,
  `exists_isAssortmentOptimal_of_isMasterOptimal_binary`,
  `exists_isAssortmentOptimal_of_binary_rmpOptimal`, `optimalCost_le_integerUpperBound`:
  `(RMP)` strong duality, column-generation global optimality and improvement certificates, exact
  recovery when `(RMP)` solves integrally (`C^{LB}_P = C_P`), and the integer upper bound
  `C_P ≤ C^{UB}_P`.
- `exists_extremePoint_rmpOptimal`, `card_fractionalProducts_le_one`, `eq_of_isFractionalProduct`,
  `card_activePolicies_le_two`, `binary_of_strict_emission_slack`,
  `isBinaryMasterSol_rmpToMaster_of_strict_emission_slack`: extreme-point optimal attainment,
  the Section 5.1 bound showing at most one product has a fractional policy combination in an
  extreme-point solution to `(MP)`/`(RMP)`, at most two active policies per product, and binary
  exactness under strict emission slack.

## Source correspondence
- `main.tex`, Section 3.3, Equation (2), and
  Problem `(P)` (lines 388–411): `DualIndexPolicy`, `AssortmentPolicy`, `assortmentCost`,
  `assortmentEmission`, `IsAssortmentFeasible`, `IsAssortmentOptimal`.
- `main.tex`, Section 4.1, Master Problem `(MP)` (lines 437–446), and
  LP relaxation lower bound `C^{LB}_P ≤ C_P` (line 446):
  `isPureMasterFeasible_iff_isAssortmentFeasible`, `pureMasterObj_eq_assortmentCost`,
  `isPureMasterOptimal_iff_isAssortmentOptimal`, `masterLowerBound_le_assortmentCost`,
  `masterLowerBound_le_optimalCost`.
- `main.tex`, Section 4.1–4.2,
  Subproblem `(SP(j))` (lines 451–455), and one-dimensional search over `Δ_j` (line 496):
  `reducedCost_unit_eq`, `reducedCost_eq_subproblemObj`, `subproblem_nonneg_of_optimalBaseStock`,
  `reducedCost_nonneg_of_optimalBaseStock`.
- `main.tex`, Section 4.1, `(RMP)` column-generation optimality,
  column improvement, binary exactness, and integer upper bound `C^{UB}_P` (lines 448–463):
  `exists_rmpOptimal_and_dual`, `isMasterOptimal_of_nonneg_reducedCost`,
  `isMasterOptimal_of_optimalBaseStock_nonneg`, `exists_neg_reducedCost_policy_of_lt`,
  `exists_isAssortmentOptimal_of_isMasterOptimal_binary`,
  `exists_isAssortmentOptimal_of_binary_rmpOptimal`, `optimalCost_le_integerUpperBound`.
- `main.tex`, Section 5.1, extreme-point fractionality bound ("at
  most 1 product for which the optimal solution to Problem `(MP)` is fractional", lines 756–757):
  `exists_extremePoint_rmpOptimal`, `card_fractionalProducts_le_one`, `eq_of_isFractionalProduct`,
  `card_activePolicies_le_two`, `binary_of_strict_emission_slack`,
  `isBinaryMasterSol_rmpToMaster_of_strict_emission_slack`.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2207_11099

open LinearProgramming.MultipleChoice
open scoped NNReal

public section

/-! ### 1. Policy Space and Decision Problem `(P)` (Section 3.3, Lines 388–411) -/

/-- Single-product dual-index control policy `(S_{j,f}, Δ_j) ∈ ℝ × ℝ≥0` specified by the fast-mode
base-stock level `S_{j,f} : ℝ` and nonnegative base-stock difference `Δ_j = S_{j,s} - S_{j,f}`. -/
@[expose] def DualIndexPolicy : Type := ℝ × ℝ≥0

theorem DualIndexPolicy_def : DualIndexPolicy = (ℝ × ℝ≥0) := rfl

/-- Multi-product dual-index control policy `(S_f, Δ)` assigning a `DualIndexPolicy` to each
product `j : J`. -/
abbrev AssortmentPolicy (J : Type*) := J → DualIndexPolicy

theorem AssortmentPolicy_def (J : Type*) : AssortmentPolicy J = (J → DualIndexPolicy) := rfl

/-- Total long-run average cost `C(S_f, Δ) = ∑_{j ∈ J} C_j(S_{j,f}, Δ_j)` across the assortment
(Equation (2)). -/
def assortmentCost {J : Type*} [Fintype J] (c : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) : ℝ :=
  ∑ j, c j (π j)

theorem assortmentCost_def {J : Type*} [Fintype J] (c : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) :
    assortmentCost c π = ∑ j, c j (π j) := by
  unfold assortmentCost; rfl

@[simp] theorem assortmentCost_apply {J : Type*} [Fintype J] (c : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) :
    assortmentCost c π = ∑ j, c j (π j) :=
  assortmentCost_def c π

/-- Total long-run average carbon emissions `E(S_f, Δ) = ∑_{j ∈ J} E_j(S_{j,f}, Δ_j)` across the
assortment (line 400). -/
def assortmentEmission {J : Type*} [Fintype J] (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) : ℝ :=
  ∑ j, e j (π j)

theorem assortmentEmission_def {J : Type*} [Fintype J] (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) :
    assortmentEmission e π = ∑ j, e j (π j) := by
  unfold assortmentEmission; rfl

@[simp] theorem assortmentEmission_apply {J : Type*} [Fintype J] (e : J → DualIndexPolicy → ℝ)
    (π : AssortmentPolicy J) :
    assortmentEmission e π = ∑ j, e j (π j) :=
  assortmentEmission_def e π

/-- Feasibility for Problem `(P)` (lines 406–410): total assortment emissions do not exceed the
emission cap `E^{max}`. -/
def IsAssortmentFeasible {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) : Prop :=
  assortmentEmission e π ≤ spec.emissionCap

theorem isAssortmentFeasible_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsAssortmentFeasible spec e π = (assortmentEmission e π ≤ spec.emissionCap) :=
  IsAssortmentFeasible.eq_1 spec e π

@[simp] theorem isAssortmentFeasible_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsAssortmentFeasible spec e π ↔ assortmentEmission e π ≤ spec.emissionCap := by
  rw [isAssortmentFeasible_def spec]

theorem IsAssortmentFeasible.assortmentEmission_le {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {spec : AssortmentSpec J} {e : J → DualIndexPolicy → ℝ}
    {π : AssortmentPolicy J} (hπ : IsAssortmentFeasible spec e π) :
    assortmentEmission e π ≤ spec.emissionCap :=
  (isAssortmentFeasible_iff spec e π).mp hπ

/-- Global optimality for Problem `(P)` (lines 406–411): `π` is emission-feasible and minimizes
total expected cost `assortmentCost c` over all emission-feasible assortment policies. -/
def IsAssortmentOptimal {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (c e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) : Prop :=
  IsAssortmentFeasible spec e π ∧
    ∀ π', IsAssortmentFeasible spec e π' → assortmentCost c π ≤ assortmentCost c π'

theorem isAssortmentOptimal_def {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (c e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsAssortmentOptimal spec c e π =
      (IsAssortmentFeasible spec e π ∧
        ∀ π', IsAssortmentFeasible spec e π' → assortmentCost c π ≤ assortmentCost c π') :=
  IsAssortmentOptimal.eq_1 spec c e π

@[simp] theorem isAssortmentOptimal_iff {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (spec : AssortmentSpec J) (c e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsAssortmentOptimal spec c e π ↔
      IsAssortmentFeasible spec e π ∧
        ∀ π', IsAssortmentFeasible spec e π' → assortmentCost c π ≤ assortmentCost c π' := by
  rw [isAssortmentOptimal_def spec]

theorem IsAssortmentOptimal.isAssortmentFeasible {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {spec : AssortmentSpec J} {c e : J → DualIndexPolicy → ℝ}
    {π : AssortmentPolicy J} (hπ : IsAssortmentOptimal spec c e π) :
    IsAssortmentFeasible spec e π :=
  ((isAssortmentOptimal_iff spec c e π).mp hπ).1

theorem IsAssortmentOptimal.le_assortmentCost {J : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] {spec : AssortmentSpec J} {c e : J → DualIndexPolicy → ℝ}
    {π π' : AssortmentPolicy J} (hπ : IsAssortmentOptimal spec c e π)
    (hπ' : IsAssortmentFeasible spec e π') :
    assortmentCost c π ≤ assortmentCost c π' :=
  ((isAssortmentOptimal_iff spec c e π).mp hπ).2 π' hπ'

/-! ### 2. Master Problem `(MP)` and LP Relaxation Lower Bound `C^{LB}_P ≤ C_P` (Lines 437–446) -/

section MasterLP

/-- Pure-policy objective in `LinearProgramming` coincides with `assortmentCost`. -/
@[simp] theorem pureMasterObj_eq_assortmentCost {J : Type*} [Fintype J]
    (c : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    pureMasterObj c π = assortmentCost c π := by
  rw [pureMasterObj_def, assortmentCost_apply]

/-- Evaluating the master LP objective on `pureToMaster π` recovers
`assortmentCost c π`. -/
theorem masterObj_pureToMaster_eq_assortmentCost {J : Type*} [Fintype J]
    (c : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    masterObj c (pureToMaster π) = assortmentCost c π := by
  rw [masterObj_pureToMaster, pureMasterObj_eq_assortmentCost]

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Pure-policy feasibility in `LinearProgramming` with single resource `m = Unit` coincides
with `IsAssortmentFeasible` for Problem `(P)`. -/
theorem isPureMasterFeasible_iff_isAssortmentFeasible (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsPureMasterFeasible
        (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) π ↔
      IsAssortmentFeasible spec e π := by
  rw [isPureMasterFeasible_iff, isAssortmentFeasible_iff,
    assortmentEmission_apply]
  exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

/-- Pure-policy global optimality in `LinearProgramming` coincides with `IsAssortmentOptimal`. -/
theorem isPureMasterOptimal_iff_isAssortmentOptimal (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsPureMasterOptimal c
        (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) π ↔
      IsAssortmentOptimal spec c e π := by
  rw [isPureMasterOptimal_iff, isAssortmentOptimal_iff]
  refine and_congr (isPureMasterFeasible_iff_isAssortmentFeasible spec e π) ?_
  simp only [isPureMasterFeasible_iff_isAssortmentFeasible, pureMasterObj_eq_assortmentCost]

/-- Embedding an assortment policy `π` via `pureToMaster` is `(MP)`-feasible
if and only if `π` is emission-feasible for Problem `(P)`. -/
theorem isMasterFeasible_pureToMaster_iff_isAssortmentFeasible (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) (π : AssortmentPolicy J) :
    IsMasterFeasible
        (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap)
        (pureToMaster π) ↔
      IsAssortmentFeasible spec e π := by
  rw [isMasterFeasible_pureToMaster_iff,
    isPureMasterFeasible_iff_isAssortmentFeasible spec]

/-- **LP relaxation lower bound (against any feasible policy, line 446)**: any optimal solution
`x` of Master Problem `(MP)` lower-bounds the cost `assortmentCost c π` of
every emission-feasible assortment policy `π`. -/
theorem masterLowerBound_le_assortmentCost (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {x : J → DualIndexPolicy →₀ ℝ}
    (hx : IsMasterOptimal c
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) x)
    {π : AssortmentPolicy J} (hπ : IsAssortmentFeasible spec e π) :
    masterObj c x ≤ assortmentCost c π := by
  rw [← pureMasterObj_eq_assortmentCost]
  exact hx.le_pureMasterObj ((isPureMasterFeasible_iff_isAssortmentFeasible spec e π).mpr hπ)

/-- **LP relaxation lower bound (`C^{LB}_P ≤ C_P`, line 446)**: the optimal objective value
`C^{LB}_P` of Master Problem `(MP)` lower-bounds the optimal cost `C_P` of Problem `(P)`. -/
theorem masterLowerBound_le_optimalCost (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {x : J → DualIndexPolicy →₀ ℝ}
    (hx : IsMasterOptimal c
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) x)
    {πStar : AssortmentPolicy J} (hπStar : IsAssortmentOptimal spec c e πStar) :
    masterObj c x ≤ assortmentCost c πStar :=
  masterLowerBound_le_assortmentCost spec c e hx hπStar.isAssortmentFeasible

end MasterLP

/-! ### 3. Subproblem `(SP(j))` Reduced Cost and 1D Search Reduction (Lines 451–496) -/

/-- Explicit reduced-cost formula `c j k - η * e j k - υ j` for a single linking emission
constraint (`m = Unit`) with dual multiplier `η : ℝ` and convexity multipliers `υ : J → ℝ`. -/
theorem reducedCost_unit_eq {J : Type*} (c e : J → DualIndexPolicy → ℝ)
    (η : ℝ) (υ : J → ℝ) (j : J) (k : DualIndexPolicy) :
    reducedCost c (fun i pol (_ : Unit) ↦ e i pol) (fun _ ↦ η) υ j k =
      c j k - η * e j k - υ j := by
  simp only [reducedCost_def, dotProduct, Finset.univ_unique,
    Finset.sum_singleton]
  ring

/-- **Subproblem `(SP(j))` reduced-cost equivalence (lines 451–457)**: when single-product cost
`c` and emissions `e` are evaluated via `productCost` and `productEmission` using the
`Δ_j`-dependent stationary overshoot `O j Δ_j` and order rates `q_f j Δ_j, q_s j Δ_j`
(Lemma 1), the `(MP)` reduced cost of policy `k = (S_{j,f}, Δ_j)`
equals
`subproblemObj P (D_lead j) (O j k.2) (spec.product j) η (υ j) k.1 (q_f j k.2) (q_s j k.2)`. -/
theorem reducedCost_eq_subproblemObj {J Ω : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (spec : AssortmentSpec J)
    (D_lead : J → Ω → ℝ) (O : J → ℝ≥0 → Ω → ℝ) (q_f q_s : J → ℝ≥0 → ℝ)
    (η : ℝ) (υ : J → ℝ) (j : J) (k : DualIndexPolicy) :
    reducedCost
        (fun i (pol : DualIndexPolicy) ↦
          productCost P (D_lead i) (O i pol.2) (spec.product i) pol.1
            (q_f i pol.2) (q_s i pol.2))
        (fun i (pol : DualIndexPolicy) (_ : Unit) ↦
          productEmission (spec.product i) (q_f i pol.2) (q_s i pol.2))
        (fun _ ↦ η) υ j k =
      subproblemObj P (D_lead j) (O j k.2) (spec.product j) η (υ j) k.1
        (q_f j k.2) (q_s j k.2) := by
  rw [reducedCost_unit_eq, subproblemObj_def _ _ _ (spec.product j)]

/-- **One-dimensional search reduction for `(SP(j))` (Section 4.2, line 496)**: by Lemma 2, if
the subproblem objective `subproblemObj` evaluated at the closed-form
Newsvendor quantile `optimalBaseStockFast P (fun ω ↦ D_lead ω - O Δ ω) p` is nonnegative for every
`Δ : ℝ≥0`, then `subproblemObj` is nonnegative across *all* two-dimensional dual-index policies
`(S_f, Δ) : DualIndexPolicy`. -/
theorem subproblem_nonneg_of_optimalBaseStock {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {D_lead : Ω → ℝ} {O : ℝ≥0 → Ω → ℝ}
    (hLO : ∀ Δ : ℝ≥0, MeasureTheory.Integrable (fun ω ↦ D_lead ω - O Δ ω) P)
    (p : ProductSpec) (q_f q_s : ℝ≥0 → ℝ) (η υ : ℝ)
    (h1d : ∀ Δ : ℝ≥0,
      0 ≤ subproblemObj P D_lead (O Δ) p η υ
        (optimalBaseStockFast P (fun ω ↦ D_lead ω - O Δ ω) p) (q_f Δ) (q_s Δ))
    (k : DualIndexPolicy) :
    0 ≤ subproblemObj P D_lead (O k.2) p η υ k.1 (q_f k.2) (q_s k.2) := by
  have hmin := isMinOn_subproblemObj_optimalBaseStockFast (hLO k.2) p η υ (q_f k.2) (q_s k.2)
    (Set.mem_univ k.1)
  exact (h1d k.2).trans hmin

/-- Assortment-wide pricing certificate from the 1D search over `Δ_j ≥ 0`: if for every product
`j : J` and `Δ : ℝ≥0` the subproblem objective `(SP(j))` at `optimalBaseStockFast` is nonnegative,
then every policy `k : DualIndexPolicy` of every product `j : J` has nonnegative reduced cost. -/
theorem reducedCost_nonneg_of_optimalBaseStock {J Ω : Type*} [Fintype J] [DecidableEq J]
    [Nonempty J] [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (spec : AssortmentSpec J) {D_lead : J → Ω → ℝ} {O : J → ℝ≥0 → Ω → ℝ}
    (hLO : ∀ (j : J) (Δ : ℝ≥0), MeasureTheory.Integrable (fun ω ↦ D_lead j ω - O j Δ ω) P)
    (q_f q_s : J → ℝ≥0 → ℝ) (η : ℝ) (υ : J → ℝ)
    (h1d : ∀ (j : J) (Δ : ℝ≥0),
      0 ≤ subproblemObj P (D_lead j) (O j Δ) (spec.product j) η (υ j)
        (optimalBaseStockFast P (fun ω ↦ D_lead j ω - O j Δ ω) (spec.product j))
        (q_f j Δ) (q_s j Δ))
    (j : J) (k : DualIndexPolicy) :
    0 ≤ reducedCost
        (fun i (pol : DualIndexPolicy) ↦
          productCost P (D_lead i) (O i pol.2) (spec.product i) pol.1
            (q_f i pol.2) (q_s i pol.2))
        (fun i (pol : DualIndexPolicy) (_ : Unit) ↦
          productEmission (spec.product i) (q_f i pol.2) (q_s i pol.2))
        (fun _ ↦ η) υ j k := by
  rw [reducedCost_eq_subproblemObj]
  exact subproblem_nonneg_of_optimalBaseStock (hLO j) (spec.product j) (q_f j) (q_s j) η (υ j)
    (h1d j) k

/-! ### 4. Column Generation Optimality, Improvement, and Integer Upper Bound (Lines 448–463) -/

section ColumnGenerationCertificates

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- **Restricted master strong duality (lines 449–458)**: whenever `(RMP)` over finite policy
subsets `S : J → Finset DualIndexPolicy` is feasible, there exist an optimal `(RMP)` solution
`wStar` and dual multipliers `η ≤ 0` (for the linking emission constraint) and
`υ : J → ℝ` (for the block convexity constraints) with nonnegative reduced costs on
`S` and zero duality gap. -/
theorem exists_rmpOptimal_and_dual (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) (S : J → Finset DualIndexPolicy)
    (hfeas : (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).Nonempty) :
    ∃ (wStar : ∀ j, S j → ℝ) (η : ℝ) (υ : J → ℝ),
      IsRestrictedMasterOptimal c
        (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S wStar ∧
      η ≤ 0 ∧
      (∀ (j : J) (k : S j),
        0 ≤ reducedCost c
          (fun i pol (_ : Unit) ↦ e i pol) (fun _ ↦ η) υ j k.1) ∧
      rmpObj c S wStar =
        masterDualObj (fun _ : Unit ↦ spec.emissionCap) (fun _ : Unit ↦ η) υ := by
  obtain ⟨wStar, ηVec, υ, hwStar, hηVec, hrc, hEq⟩ :=
    exists_rmpOptimal_and_dual_of_feasible c hfeas
  have hηEq : (fun _ : Unit ↦ ηVec ()) = ηVec := funext fun () ↦ rfl
  refine ⟨wStar, ηVec (), υ, hwStar, hηVec (), ?_, ?_⟩
  · intro j k
    simpa only [hηEq] using hrc j k
  · simpa only [hηEq] using hEq

/-- **Column-generation global `(MP)` optimality certificate (lines 461–462)**: when an `(RMP)`
optimal solution `wStar` has dual multipliers `η ≤ 0` and `υ : J → ℝ` with zero duality gap and
every dual-index policy `k : DualIndexPolicy` has nonnegative reduced cost,
`rmpToMaster S wStar` is globally optimal for Master Problem `(MP)`. -/
theorem isMasterOptimal_of_nonneg_reducedCost (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {wStar : ∀ j, S j → ℝ} {η : ℝ} {υ : J → ℝ}
    (hwStar : IsRestrictedMasterOptimal c
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S wStar)
    (hη : η ≤ 0)
    (hEq : rmpObj c S wStar =
      masterDualObj (fun _ : Unit ↦ spec.emissionCap) (fun _ : Unit ↦ η) υ)
    (hrc : ∀ (j : J) (k : DualIndexPolicy),
      0 ≤ reducedCost c
        (fun i pol (_ : Unit) ↦ e i pol) (fun _ ↦ η) υ j k) :
    IsMasterOptimal c
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap)
      (rmpToMaster S wStar) :=
  isMasterOptimal_rmpToMaster_of_nonneg_reducedCost (b := fun _ ↦ spec.emissionCap)
    hwStar.isRestrictedMasterFeasible (fun _ ↦ hη) hEq hrc

/-- **Combined column-generation stopping certificate via 1D `(SP(j))` search (lines 461, 496)**:
if `(RMP)` optimum `wStar` has duals `η ≤ 0` and `υ : J → ℝ` with zero duality gap and for every
product `j : J` and `Δ : ℝ≥0` the subproblem objective `(SP(j))` evaluated at
`optimalBaseStockFast` is nonnegative, then `rmpToMaster S wStar` is globally
optimal for `(MP)`. -/
theorem isMasterOptimal_of_optimalBaseStock_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (spec : AssortmentSpec J) {D_lead : J → Ω → ℝ} {O : J → ℝ≥0 → Ω → ℝ}
    (hLO : ∀ (j : J) (Δ : ℝ≥0), MeasureTheory.Integrable (fun ω ↦ D_lead j ω - O j Δ ω) P)
    (q_f q_s : J → ℝ≥0 → ℝ) {S : J → Finset DualIndexPolicy}
    {wStar : ∀ j, S j → ℝ} {η : ℝ} {υ : J → ℝ}
    (hwStar : IsRestrictedMasterOptimal
      (fun i (pol : DualIndexPolicy) ↦
        productCost P (D_lead i) (O i pol.2) (spec.product i) pol.1 (q_f i pol.2) (q_s i pol.2))
      (fun i (pol : DualIndexPolicy) (_ : Unit) ↦
        productEmission (spec.product i) (q_f i pol.2) (q_s i pol.2))
      (fun _ ↦ spec.emissionCap) S wStar)
    (hη : η ≤ 0)
    (hEq : rmpObj
        (fun i (pol : DualIndexPolicy) ↦
          productCost P (D_lead i) (O i pol.2) (spec.product i) pol.1 (q_f i pol.2) (q_s i pol.2))
        S wStar =
      masterDualObj (fun _ : Unit ↦ spec.emissionCap) (fun _ : Unit ↦ η) υ)
    (h1d : ∀ (j : J) (Δ : ℝ≥0),
      0 ≤ subproblemObj P (D_lead j) (O j Δ) (spec.product j) η (υ j)
        (optimalBaseStockFast P (fun ω ↦ D_lead j ω - O j Δ ω) (spec.product j))
        (q_f j Δ) (q_s j Δ)) :
    IsMasterOptimal
      (fun i (pol : DualIndexPolicy) ↦
        productCost P (D_lead i) (O i pol.2) (spec.product i) pol.1 (q_f i pol.2) (q_s i pol.2))
      (fun i (pol : DualIndexPolicy) (_ : Unit) ↦
        productEmission (spec.product i) (q_f i pol.2) (q_s i pol.2))
      (fun _ ↦ spec.emissionCap)
      (rmpToMaster S wStar) :=
  isMasterOptimal_of_nonneg_reducedCost spec _ _ hwStar hη hEq
    (reducedCost_nonneg_of_optimalBaseStock spec hLO q_f q_s η υ h1d)

/-- **Column-generation pricing improvement necessity (lines 450, 459)**: if some `(MP)`-feasible
solution `x` achieves strictly lower cost `masterObj c x < rmpObj c S wStar`,
then there exist a product `j : J` and a dual-index policy `k : DualIndexPolicy` with strictly
negative reduced cost. -/
theorem exists_neg_reducedCost_policy_of_lt (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {wStar : ∀ j, S j → ℝ} {η : ℝ} {υ : J → ℝ} {x : J → DualIndexPolicy →₀ ℝ}
    (hη : η ≤ 0)
    (hEq : rmpObj c S wStar =
      masterDualObj (fun _ : Unit ↦ spec.emissionCap) (fun _ : Unit ↦ η) υ)
    (hx : IsMasterFeasible
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) x)
    (hlt : masterObj c x < rmpObj c S wStar) :
    ∃ (j : J) (k : DualIndexPolicy),
      reducedCost c
        (fun i pol (_ : Unit) ↦ e i pol) (fun _ ↦ η) υ j k < 0 :=
  exists_reducedCost_lt_zero_of_lt (b := fun _ ↦ spec.emissionCap) (fun _ ↦ hη) hEq hx hlt

/-- **Binary exactness from `(MP)` optimality (line 462)**: if
`rmpToMaster S wStar` is globally optimal for `(MP)` and takes binary
(`{0, 1}`) values, then it extracts an exact global optimum `πStar : AssortmentPolicy J` of
Problem `(P)` attaining `C^{LB}_P = C_P`. -/
theorem exists_isAssortmentOptimal_of_isMasterOptimal_binary (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {wStar : ∀ j, S j → ℝ}
    (hx : IsMasterOptimal c
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap)
      (rmpToMaster S wStar))
    (hbin : IsBinaryMasterSol (rmpToMaster S wStar)) :
    ∃ πStar : AssortmentPolicy J,
      rmpToMaster S wStar = pureToMaster πStar ∧
      IsAssortmentOptimal spec c e πStar ∧
      assortmentCost c πStar = rmpObj c S wStar := by
  obtain ⟨πStar, hEq, hPureOpt, hObj⟩ := hx.exists_isPureMasterOptimal hbin
  rw [isPureMasterOptimal_iff_isAssortmentOptimal] at hPureOpt
  rw [pureMasterObj_eq_assortmentCost, masterObj_rmpToMaster] at hObj
  exact ⟨πStar, hEq, hPureOpt, hObj⟩

/-- **Binary exactness at `(RMP)` termination (line 462)**: if `(RMP)` optimum `wStar` satisfies
the nonnegative reduced-cost stopping criterion and is binary
(`IsBinaryMasterSol (rmpToMaster S wStar)`), then it yields
an exact global optimum `πStar` of Problem `(P)` with `C^{LB}_P = C_P`. -/
theorem exists_isAssortmentOptimal_of_binary_rmpOptimal (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {wStar : ∀ j, S j → ℝ} {η : ℝ} {υ : J → ℝ}
    (hwStar : IsRestrictedMasterOptimal c
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S wStar)
    (hη : η ≤ 0)
    (hEq : rmpObj c S wStar =
      masterDualObj (fun _ : Unit ↦ spec.emissionCap) (fun _ : Unit ↦ η) υ)
    (hrc : ∀ (j : J) (k : DualIndexPolicy),
      0 ≤ reducedCost c
        (fun i pol (_ : Unit) ↦ e i pol) (fun _ ↦ η) υ j k)
    (hbin : IsBinaryMasterSol (rmpToMaster S wStar)) :
    ∃ πStar : AssortmentPolicy J,
      rmpToMaster S wStar = pureToMaster πStar ∧
      IsAssortmentOptimal spec c e πStar ∧
      assortmentCost c πStar = rmpObj c S wStar :=
  exists_isAssortmentOptimal_of_isMasterOptimal_binary spec c e
    (isMasterOptimal_of_nonneg_reducedCost spec c e hwStar hη hEq hrc) hbin

/-- **Integer upper bound `C^{LB}_P ≤ C_P ≤ C^{UB}_P` (line 462)**: any binary feasible solution
`wInt` of the integer restricted master problem extracts an emission-feasible assortment policy
`πUB : AssortmentPolicy J` with cost `C^{UB}_P = assortmentCost c πUB = rmpObj c S wInt` that
upper-bounds the optimal cost `C_P` of Problem `(P)` (and hence also the LP lower bound
`C^{LB}_P`). -/
theorem optimalCost_le_integerUpperBound (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {wInt : ∀ j, S j → ℝ}
    (hwInt : IsRestrictedMasterFeasible
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S wInt)
    (hbin : IsBinaryMasterSol (rmpToMaster S wInt)) :
    ∃ πUB : AssortmentPolicy J,
      rmpToMaster S wInt = pureToMaster πUB ∧
      IsAssortmentFeasible spec e πUB ∧
      assortmentCost c πUB = rmpObj c S wInt ∧
      (∀ πStar : AssortmentPolicy J, IsAssortmentOptimal spec c e πStar →
        assortmentCost c πStar ≤ assortmentCost c πUB) ∧
      (∀ x : J → DualIndexPolicy →₀ ℝ,
        IsMasterOptimal c
          (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) x →
        masterObj c x ≤ assortmentCost c πUB) := by
  obtain ⟨πUB, hEq, hPureFeas, hObj⟩ :=
    exists_pureToMaster_of_isBinaryMasterSol c hwInt.to_isMasterFeasible hbin
  have hFeas : IsAssortmentFeasible spec e πUB :=
    (isPureMasterFeasible_iff_isAssortmentFeasible spec e πUB).mp hPureFeas
  rw [pureMasterObj_eq_assortmentCost, masterObj_rmpToMaster] at hObj
  exact ⟨πUB, hEq, hFeas, hObj,
    fun πStar hπStar ↦ hπStar.le_assortmentCost hFeas,
    fun x hx ↦ masterLowerBound_le_assortmentCost spec c e hx hFeas⟩

end ColumnGenerationCertificates

/-! ### 5. Single-Fractional-Product Extreme-Point Bound (Section 5.1, Lines 756–757) -/

section ExtremePointFractionality

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- **Extreme-point optimal attainment for `(RMP)`**: whenever `(RMP)` over finite policy subsets
`S : J → Finset DualIndexPolicy` is feasible, there exists an extreme-point solution `wStar` of
`rmpFeasibleSet` that is optimal for `(RMP)`. -/
theorem exists_extremePoint_rmpOptimal (spec : AssortmentSpec J)
    (c e : J → DualIndexPolicy → ℝ) (S : J → Finset DualIndexPolicy)
    (hfeas : (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).Nonempty) :
    ∃ wStar ∈ (rmpFeasibleSet
        (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).extremePoints ℝ,
      IsRestrictedMasterOptimal c
        (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S wStar :=
  exists_mem_extremePoints_isRestrictedMasterOptimal c (b := fun _ ↦ spec.emissionCap) hfeas

/-- **At most 1 fractional product (Section 5.1, lines 756–757)**: because `(MP)`/`(RMP)` has
`|J| + 1` constraints (`|J|` block convexity constraints plus `1` linking
emission constraint), any extreme-point solution `w` has at most `1`
product `j : J` whose policy weights are fractional. -/
theorem card_fractionalProducts_le_one (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {w : ∀ j, S j → ℝ} [DecidablePred (IsFractionalBlock w)]
    (hw : w ∈ (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).extremePoints ℝ) :
    (Finset.univ.filter (IsFractionalBlock w)).card ≤ 1 :=
  card_fractionalBlocks_le_one_unique (b := fun _ ↦ spec.emissionCap) hw

/-- **Uniqueness of the fractional product (Section 5.1, lines 756–757)**: at any extreme-point
solution `w` of `(RMP)`, any two fractional products `j₁, j₂ : J` must coincide (`j₁ = j₂`). -/
theorem eq_of_isFractionalProduct (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).extremePoints ℝ)
    {j₁ j₂ : J} (hj₁ : IsFractionalBlock w j₁)
    (hj₂ : IsFractionalBlock w j₂) :
    j₁ = j₂ :=
  eq_of_isFractionalBlock_of_card_le_one (b := fun _ ↦ spec.emissionCap) hw (by simp) hj₁ hj₂

/-- **At most 2 active policies per product**: at any extreme-point solution `w` of `(RMP)`, every
product `j : J` assigns nonzero weight to at most `2` policies in `S j`. -/
theorem card_activePolicies_le_two (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).extremePoints ℝ)
    (j : J) :
    (Finset.univ.filter fun k : S j ↦ w j k ≠ 0).card ≤ 2 :=
  card_support_block_le_two_unique (b := fun _ ↦ spec.emissionCap) hw j

/-- **Binary policy choice under strict emission slack**: if the emission constraint
in `(RMP)` is strictly slack at an extreme-point solution `w`, then
every product `j : J` has a binary (`{0, 1}`) policy choice (`w j k = 0 ∨ w j k = 1`). -/
theorem binary_of_strict_emission_slack (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).extremePoints ℝ)
    (hslack : rmpResource
      (fun j k (_ : Unit) ↦ e j k) S w default < spec.emissionCap)
    (j : J) (k : S j) :
    w j k = 0 ∨ w j k = 1 :=
  binary_of_mem_extremePoints_of_strict_slack_unique
    (b := fun _ ↦ spec.emissionCap) hw hslack j k

private lemma finsupp_finset_sum_apply {α β : Type*} (s : Finset β)
    (g : β → α →₀ ℝ) (a : α) :
    (∑ b ∈ s, g b) a = ∑ b ∈ s, g b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb _ => simp [Finset.sum_insert hb]

/-- Under strict emission slack at an extreme-point solution `w` of `(RMP)`, the lifted master
vector `rmpToMaster S w` is binary (`IsBinaryMasterSol`). -/
theorem isBinaryMasterSol_rmpToMaster_of_strict_emission_slack (spec : AssortmentSpec J)
    (e : J → DualIndexPolicy → ℝ) {S : J → Finset DualIndexPolicy}
    {w : ∀ j, S j → ℝ}
    (hw : w ∈ (rmpFeasibleSet
      (fun j k (_ : Unit) ↦ e j k) (fun _ ↦ spec.emissionCap) S).extremePoints ℝ)
    (hslack : rmpResource
      (fun j k (_ : Unit) ↦ e j k) S w default < spec.emissionCap) :
    IsBinaryMasterSol (rmpToMaster S w) := by
  classical
  rw [isBinaryMasterSol_iff]
  intro j k₀
  by_cases hk₀ : k₀ ∈ S j
  · have hval : rmpToMaster S w j k₀ = w j ⟨k₀, hk₀⟩ := by
      rw [rmpToMaster_def, finsupp_finset_sum_apply,
        Finset.sum_eq_single ⟨k₀, hk₀⟩]
      · simp
      · intro k' _ hk'
        exact Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hk'.symm)
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    rw [hval]
    exact binary_of_strict_emission_slack spec e hw hslack j ⟨k₀, hk₀⟩
  · left
    rw [rmpToMaster_def, finsupp_finset_sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne fun hEq ↦ hk₀ (hEq ▸ k.2)

end ExtremePointFractionality

end

end Papers.arxiv_2207_11099
