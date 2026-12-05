module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2205_06132.EconomicProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries, Unbinding-Budget Equivalences, and Worked Examples (Sections 3 & 4.1)

Formalization of the assignment linear program (`eqn:assignment_lp`), Proposition 1
(`prop:unbinding_equivalences`, Bikhchandani & Mamer 1997), and Examples 1–4 of Batziou, Bichler,
and Fichtl, *Assignment Markets with Budget Constraints* (`arXiv:2205.06132`).

## Main definitions

* `Papers.arxiv_2205_06132.IsAssignmentLPPrimalFeasible`,
  `Papers.arxiv_2205_06132.AssignmentMarket.assignmentLPPrimalObj`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsAssignmentLPPrimalOpt`: primal linear program
  (`eqn:assignment_lp`, `main.tex:258-263`).
* `Papers.arxiv_2205_06132.AssignmentMarket.IsAssignmentLPDualFeasible`,
  `Papers.arxiv_2205_06132.assignmentLPDualObj`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsAssignmentLPDualOpt`: dual linear program to
  (`eqn:assignment_lp`).
* `Papers.arxiv_2205_06132.indicatorMatrix`: binary matrix `x_{ij} = 1 ↔ μ(i) = some j`
  corresponding to an assignment `μ`.
* `Papers.arxiv_2205_06132.example1Market`, `Papers.arxiv_2205_06132.example3Market`,
  `Papers.arxiv_2205_06132.example4Market`: the concrete markets of Examples 1, 3, and 4.

## Main results

* `Papers.arxiv_2205_06132.AssignmentMarket.assignmentLP_weak_duality`: weak duality for LP (1).
* `Papers.arxiv_2205_06132.AssignmentMarket.unbinding_equivalences_tfae`:
  Proposition 1 (`prop:unbinding_equivalences`, `main.tex:300-308`), proving the four-way
  equivalence among core outcomes, competitive equilibria, primal-dual LP optima, and
  welfare-maximizing core outcomes when budgets are non-binding (`b^i > v_i(j)`).
* `Papers.arxiv_2205_06132.example1_core_not_ce_and_different_welfare`: Example 1
  (`main.tex:311-313`).
* `Papers.arxiv_2205_06132.AssignmentMarket.example2_equal_budgets_not_genpos`: Example 2
  (`main.tex:366-368`).
* `Papers.arxiv_2205_06132.example3_auction_trace`: Example 3 (`main.tex:483-510`).
* `Papers.arxiv_2205_06132.example4_step3_two_outcomes`: Example 4 (`main.tex:514-529`).
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

universe u v

/-! ### Assignment Linear Program (`eqn:assignment_lp`, `main.tex:258-263`) -/

/-- Primal feasibility for the assignment linear program (`eqn:assignment_lp`):
`x ≥ 0`, `∑_i x_{ij} ≤ 1` for every real item `j`, and `∑_j x_{ij} ≤ 1` for every bidder `i`. -/
@[expose] def IsAssignmentLPPrimalFeasible {B : Type u} {S : Type v} [Fintype B] [Fintype S]
    (x : B → S → ℝ) : Prop :=
  (∀ i : B, ∀ j : S, 0 ≤ x i j) ∧
  (∀ j : S, ∑ i : B, x i j ≤ 1) ∧
  (∀ i : B, ∑ j : S, x i j ≤ 1)

/-- Dual objective `∑_j p_j + ∑_i π_i` of the assignment linear program (`eqn:assignment_lp`). -/
@[expose] def assignmentLPDualObj {B : Type u} {S : Type v} [Fintype B] [Fintype S]
    (pS : S → ℝ) (π : B → ℝ) : ℝ :=
  ∑ j : S, pS j + ∑ i : B, π i

/-- Indicator matrix `x_{ij} = 1 ↔ μ(i) = some j` associated with an assignment `μ`
(`main.tex:264`). -/
noncomputable def indicatorMatrix {B : Type u} {S : Type v} (μ : B → Option S)
    (i : B) (j : S) : ℝ := by
  classical
  exact if μ i = some j then 1 else 0

theorem indicatorMatrix_eq_one {B : Type u} {S : Type v} {μ : B → Option S} {i : B} {j : S}
    (h : μ i = some j) : indicatorMatrix μ i j = 1 := by
  classical
  simp only [indicatorMatrix, h, ↓reduceIte]

theorem indicatorMatrix_eq_zero {B : Type u} {S : Type v} {μ : B → Option S} {i : B} {j : S}
    (h : μ i ≠ some j) : indicatorMatrix μ i j = 0 := by
  classical
  simp only [indicatorMatrix, h, ↓reduceIte]

theorem isAssignmentLPPrimalFeasible_indicatorMatrix {B : Type u} {S : Type v}
    [Fintype B] [Fintype S] {μ : B → Option S} (hμ : AssignmentMarket.IsAssignment μ) :
    IsAssignmentLPPrimalFeasible (indicatorMatrix μ) := by
  classical
  refine ⟨fun i j => ?_, fun j => ?_, fun i => ?_⟩
  · unfold indicatorMatrix
    split_ifs <;> norm_num
  · by_cases hex : ∃ i₀ : B, μ i₀ = some j
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsum : ∑ i : B, indicatorMatrix μ i j = 1 := by
        rw [Finset.sum_eq_single i₀]
        · exact indicatorMatrix_eq_one hi₀
        · intro i _ hne
          exact indicatorMatrix_eq_zero fun h => hne (hμ i i₀ j h hi₀)
        · intro h
          exact False.elim (h (Finset.mem_univ i₀))
      linarith
    · push Not at hex
      have hsum : ∑ i : B, indicatorMatrix μ i j = 0 :=
        Finset.sum_eq_zero fun i _ => indicatorMatrix_eq_zero (hex i)
      linarith
  · cases h : μ i with
    | none =>
      have hsum : ∑ j : S, indicatorMatrix μ i j = 0 :=
        Finset.sum_eq_zero fun j _ => indicatorMatrix_eq_zero (by simp [h])
      linarith
    | some j₀ =>
      have hsum : ∑ j : S, indicatorMatrix μ i j = 1 := by
        rw [Finset.sum_eq_single j₀]
        · exact indicatorMatrix_eq_one h
        · intro j _ hne
          exact indicatorMatrix_eq_zero (by simp [h, hne.symm])
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j₀))
      linarith

namespace AssignmentMarket

variable {B : Type u} {S : Type v}

/-- Primal objective `∑_i ∑_j x_{ij} v_i(j)` of the assignment LP (`eqn:assignment_lp`). -/
@[expose] def assignmentLPPrimalObj [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (x : B → S → ℝ) : ℝ :=
  ∑ i : B, ∑ j : S, x i j * (M.val i j : ℝ)

/-- Primal optimality for the assignment linear program (`eqn:assignment_lp`). -/
@[expose] def IsAssignmentLPPrimalOpt [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (x : B → S → ℝ) : Prop :=
  IsAssignmentLPPrimalFeasible x ∧
    ∀ y : B → S → ℝ, IsAssignmentLPPrimalFeasible y →
      M.assignmentLPPrimalObj y ≤ M.assignmentLPPrimalObj x

/-- Dual feasibility for the assignment linear program (`eqn:assignment_lp`):
`p_j ≥ 0`, `π_i ≥ 0`, and `p_j + π_i ≥ v_i(j)` for all `i, j`. -/
@[expose] def IsAssignmentLPDualFeasible (M : AssignmentMarket B S)
    (pS : S → ℝ) (π : B → ℝ) : Prop :=
  (∀ j : S, 0 ≤ pS j) ∧
  (∀ i : B, 0 ≤ π i) ∧
  (∀ i : B, ∀ j : S, (M.val i j : ℝ) ≤ pS j + π i)

/-- Dual optimality for the assignment linear program (`eqn:assignment_lp`). -/
@[expose] def IsAssignmentLPDualOpt [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (pS : S → ℝ) (π : B → ℝ) : Prop :=
  M.IsAssignmentLPDualFeasible pS π ∧
    ∀ (pS' : S → ℝ) (π' : B → ℝ), M.IsAssignmentLPDualFeasible pS' π' →
      assignmentLPDualObj pS π ≤ assignmentLPDualObj pS' π'

theorem assignmentLPPrimalObj_indicatorMatrix [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (μ : B → Option S) :
    M.assignmentLPPrimalObj (indicatorMatrix μ) = ∑ i : B, (M.itemVal i (μ i) : ℝ) := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : μ i with
  | none =>
    simp only [itemVal_none, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [indicatorMatrix_eq_zero (by simp [h]), zero_mul]
  | some j₀ =>
    simp only [itemVal_some]
    rw [Finset.sum_eq_single j₀]
    · rw [indicatorMatrix_eq_one h, one_mul]
    · intro j _ hne
      rw [indicatorMatrix_eq_zero (by simp [h, hne.symm]), zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))

theorem assignmentLPPrimalObj_indicatorMatrix_eq_socialWelfare [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) (hr : ∀ j : S, M.reserve j = 0) (μ : B → Option S) :
    M.assignmentLPPrimalObj (indicatorMatrix μ) = (M.socialWelfare μ : ℝ) := by
  rw [M.assignmentLPPrimalObj_indicatorMatrix μ, M.socialWelfare_eq_sum_val hr μ]
  simp [Int.cast_sum]

/-- Weak duality for the assignment linear program (`eqn:assignment_lp`): the primal objective of
any feasible `x` is at most the dual objective of any feasible `(pS, π)`. -/
theorem assignmentLP_weak_duality [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {x : B → S → ℝ} {pS : S → ℝ} {π : B → ℝ}
    (hx : IsAssignmentLPPrimalFeasible x) (hd : M.IsAssignmentLPDualFeasible pS π) :
    M.assignmentLPPrimalObj x ≤ assignmentLPDualObj pS π := by
  have h1 : M.assignmentLPPrimalObj x ≤
      ∑ i : B, ∑ j : S, x i j * (pS j + π i) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hd.2.2 i j) (hx.1 i j)
  have hsplit : ∑ i : B, ∑ j : S, x i j * (pS j + π i) =
      (∑ j : S, pS j * ∑ i : B, x i j) + (∑ i : B, π i * ∑ j : S, x i j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : ∑ j : S, pS j * ∑ i : B, x i j ≤ ∑ j : S, pS j := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc pS j * ∑ i : B, x i j ≤ pS j * 1 := mul_le_mul_of_nonneg_left (hx.2.1 j) (hd.1 j)
      _ = pS j := mul_one _
  have h3 : ∑ i : B, π i * ∑ j : S, x i j ≤ ∑ i : B, π i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc π i * ∑ j : S, x i j ≤ π i * 1 := mul_le_mul_of_nonneg_left (hx.2.2 i) (hd.2.1 i)
      _ = π i := mul_one _
  unfold assignmentLPDualObj
  linarith

/-- Helper: for any outcome `(μ, p)` of a zero-reserve market, the sum of real item prices equals
the sum of prices paid by all bidders. -/
private theorem sum_price_some_eq_sum_price_assign [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) (hr : ∀ j : S, M.reserve j = 0)
    {μ : B → Option S} {p : Option S → ℝ} (ho : M.IsOutcome μ p) :
    ∑ j : S, p (some j) = ∑ i : B, p (μ i) := by
  classical
  have hL : ∑ j : S, p (some j) = ∑ j : S, ∑ i : B, indicatorMatrix μ i j * p (some j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hex : ∃ i₀ : B, μ i₀ = some j
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · rw [indicatorMatrix_eq_one hi₀, one_mul]
      · intro i _ hne
        rw [indicatorMatrix_eq_zero (fun h => hne (ho.isAssignment i i₀ j h hi₀)), zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    · push Not at hex
      have hp0 : p (some j) = 0 := by
        rw [ho.unsold_price j hex, hr j, Nat.cast_zero]
      rw [hp0]
      symm
      exact Finset.sum_eq_zero fun i _ => by rw [indicatorMatrix_eq_zero (hex i), zero_mul]
  have hR : ∑ i : B, p (μ i) = ∑ i : B, ∑ j : S, indicatorMatrix μ i j * p (some j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : μ i with
    | none =>
      rw [ho.isPriceVector.price_none]
      symm
      exact Finset.sum_eq_zero fun j _ => by
        rw [indicatorMatrix_eq_zero (by simp [h]), zero_mul]
    | some j₀ =>
      rw [Finset.sum_eq_single j₀]
      · rw [indicatorMatrix_eq_one h, one_mul]
      · intro j _ hne
        rw [indicatorMatrix_eq_zero (by simp [h, hne.symm]), zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ j₀))
  rw [hL, hR, Finset.sum_comm]

/-- Core outcomes are competitive equilibria whenever budgets are non-binding (`b^i > v_i(j)`). -/
theorem isCompetitiveEquilibrium_of_isCoreOutcome_of_unbinding (M : AssignmentMarket B S)
    (hb : ∀ i : B, ∀ j : S, M.val i j < M.budget i)
    {μ : B → Option S} {p : Option S → ℝ} (hc : M.IsCoreOutcome μ p) :
    M.IsCompetitiveEquilibrium μ p := by
  refine ⟨hc.isOutcome, fun i => ⟨hc.isOutcome.budget_feasible i, fun k hk => ?_⟩⟩
  rcases lt_or_eq_of_le hk with hlt | heq
  · exact hc.le_of_lt_budget hlt
  · cases k with
    | none =>
      exfalso
      have hpos : (0 : ℝ) < M.budget i := Nat.cast_pos.mpr (M.budget_pos i)
      rw [hc.isOutcome.isPriceVector.price_none] at heq
      linarith
    | some j =>
      rw [M.utility_le_utility_iff_of_le hk (hc.isOutcome.budget_feasible i)]
      have hvb : (M.val i j : ℝ) < M.budget i := Nat.cast_lt.mpr (hb i j)
      have hir := hc.buyer_ir i
      simp only [itemVal_some]
      linarith

/-- Any competitive equilibrium in a zero-reserve, non-binding market yields primal and dual
optimal solutions to LP (1) (`eqn:assignment_lp`) with zero duality gap. -/
theorem assignmentLP_opt_of_isCompetitiveEquilibrium [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) (hr : ∀ j : S, M.reserve j = 0)
    (hb : ∀ i : B, ∀ j : S, M.val i j < M.budget i)
    {μ : B → Option S} {p : Option S → ℝ} (hce : M.IsCompetitiveEquilibrium μ p) :
    M.IsAssignmentLPPrimalOpt (indicatorMatrix μ) ∧
      ∃ π : B → ℝ, M.IsAssignmentLPDualOpt (fun j => p (some j)) π := by
  let pS : S → ℝ := fun j => p (some j)
  let π : B → ℝ := fun i => (M.itemVal i (μ i) : ℝ) - p (μ i)
  have hPfeas : IsAssignmentLPPrimalFeasible (indicatorMatrix μ) :=
    isAssignmentLPPrimalFeasible_indicatorMatrix hce.isOutcome.isAssignment
  have hDfeas : M.IsAssignmentLPDualFeasible pS π := by
    refine ⟨fun j => hce.isOutcome.isPriceVector.nonneg (some j),
      fun i => sub_nonneg.mpr (hce.isCoreOutcome.buyer_ir i), fun i j => ?_⟩
    by_cases haff : p (some j) ≤ M.budget i
    · have hle := (hce.mem_demand i).2 (some j) haff
      rw [M.utility_le_utility_iff_of_le haff (hce.isOutcome.budget_feasible i)] at hle
      simp only [itemVal_some] at hle
      simp only [pS, π]
      linarith
    · push Not at haff
      have hvb : (M.val i j : ℝ) < M.budget i := Nat.cast_lt.mpr (hb i j)
      have hπ : 0 ≤ π i := sub_nonneg.mpr (hce.isCoreOutcome.buyer_ir i)
      simp only [pS]
      linarith
  have hgap : M.assignmentLPPrimalObj (indicatorMatrix μ) = assignmentLPDualObj pS π := by
    rw [M.assignmentLPPrimalObj_indicatorMatrix μ]
    unfold assignmentLPDualObj
    have hsum := M.sum_price_some_eq_sum_price_assign hr hce.isOutcome
    have hπsum : ∑ i : B, π i = ∑ i : B, (M.itemVal i (μ i) : ℝ) - ∑ i : B, p (μ i) := by
      simp only [π, Finset.sum_sub_distrib]
    change ∑ i : B, (M.itemVal i (μ i) : ℝ) = ∑ j : S, p (some j) + ∑ i : B, π i
    linarith
  refine ⟨⟨hPfeas, fun y hy => ?_⟩, π, ⟨hDfeas, fun pS' π' hd' => ?_⟩⟩
  · rw [hgap]
    exact M.assignmentLP_weak_duality hy hDfeas
  · rw [← hgap]
    exact M.assignmentLP_weak_duality hPfeas hd'

/-- **Proposition 1 (`prop:unbinding_equivalences`, `main.tex:300-308`, Bikhchandani & Mamer
1997)**: in a zero-reserve market with non-binding budgets (`b^i > v_i(j)` for all `i, j`), for
any outcome `(μ, p)`, the following four statements are equivalent:
1. `(μ, p)` is a core outcome;
2. `(μ, p)` is a competitive equilibrium;
3. `indicatorMatrix μ` solves primal LP (1) and `p` is part of an optimal dual solution;
4. `(μ, p)` is a welfare-maximizing core outcome. -/
theorem unbinding_equivalences_tfae [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0)
    (hb : ∀ i : B, ∀ j : S, M.val i j < M.budget i)
    {μ : B → Option S} {p : Option S → ℝ} (ho : M.IsOutcome μ p) :
    List.TFAE
      [ M.IsCoreOutcome μ p,
        M.IsCompetitiveEquilibrium μ p,
        M.IsAssignmentLPPrimalOpt (indicatorMatrix μ) ∧
          ∃ π : B → ℝ, M.IsAssignmentLPDualOpt (fun j => p (some j)) π,
        M.IsWelfareMaxCoreOutcome μ p ] := by
  tfae_have 4 → 1 := fun h => h.1
  tfae_have 1 → 2 := M.isCompetitiveEquilibrium_of_isCoreOutcome_of_unbinding hb
  tfae_have 2 → 3 := M.assignmentLP_opt_of_isCompetitiveEquilibrium hr hb
  tfae_have 3 → 4 := by
    rintro ⟨hPopt, π, hDopt⟩
    obtain ⟨ν₀, q₀, hc₀⟩ := M.exists_coreOutcome hr
    have hce₀ := M.isCompetitiveEquilibrium_of_isCoreOutcome_of_unbinding hb hc₀
    let π₀ : B → ℝ := fun i => (M.itemVal i (ν₀ i) : ℝ) - q₀ (ν₀ i)
    have hDfeas₀ : M.IsAssignmentLPDualFeasible (fun j => q₀ (some j)) π₀ := by
      refine ⟨fun j => hc₀.isOutcome.isPriceVector.nonneg (some j),
        fun i => sub_nonneg.mpr (hc₀.buyer_ir i), fun i j => ?_⟩
      by_cases haff : q₀ (some j) ≤ M.budget i
      · have hle := (hce₀.mem_demand i).2 (some j) haff
        rw [M.utility_le_utility_iff_of_le haff (hc₀.isOutcome.budget_feasible i)] at hle
        simp only [itemVal_some] at hle
        simp only [π₀]
        linarith
      · push Not at haff
        have hvb : (M.val i j : ℝ) < M.budget i := Nat.cast_lt.mpr (hb i j)
        have hπ0 : 0 ≤ π₀ i := sub_nonneg.mpr (hc₀.buyer_ir i)
        linarith
    have hgap₀ : M.assignmentLPPrimalObj (indicatorMatrix ν₀) =
        assignmentLPDualObj (fun j => q₀ (some j)) π₀ := by
      rw [M.assignmentLPPrimalObj_indicatorMatrix ν₀]
      unfold assignmentLPDualObj
      have hsum := M.sum_price_some_eq_sum_price_assign hr hc₀.isOutcome
      have hπsum : ∑ i : B, π₀ i = ∑ i : B, (M.itemVal i (ν₀ i) : ℝ) - ∑ i : B, q₀ (ν₀ i) := by
        simp only [π₀, Finset.sum_sub_distrib]
      linarith
    have hPge : M.assignmentLPPrimalObj (indicatorMatrix ν₀) ≤
        M.assignmentLPPrimalObj (indicatorMatrix μ) :=
      hPopt.2 _ (isAssignmentLPPrimalFeasible_indicatorMatrix hc₀.isOutcome.isAssignment)
    have hDle : assignmentLPDualObj (fun j => p (some j)) π ≤
        assignmentLPDualObj (fun j => q₀ (some j)) π₀ :=
      hDopt.2 _ _ hDfeas₀
    have hweak : M.assignmentLPPrimalObj (indicatorMatrix μ) ≤
        assignmentLPDualObj (fun j => p (some j)) π :=
      M.assignmentLP_weak_duality hPopt.1 hDopt.1
    have hgap : M.assignmentLPPrimalObj (indicatorMatrix μ) =
        assignmentLPDualObj (fun j => p (some j)) π := by linarith
    have hsum_eq := M.sum_price_some_eq_sum_price_assign hr ho
    have hdiff_nonneg : ∀ i : B, 0 ≤ p (μ i) + π i - (M.itemVal i (μ i) : ℝ) := by
      intro i
      cases h : μ i with
      | none =>
        have := hDopt.1.2.1 i
        simp only [ho.isPriceVector.price_none, itemVal_none, Nat.cast_zero, zero_add, sub_zero]
        exact this
      | some j =>
        have := hDopt.1.2.2 i j
        simp only [itemVal_some]
        linarith
    have hdiff_sum : ∑ i : B, (p (μ i) + π i - (M.itemVal i (μ i) : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [M.assignmentLPPrimalObj_indicatorMatrix μ] at hgap
      unfold assignmentLPDualObj at hgap
      linarith
    have hπ_eq : ∀ i : B, π i = (M.itemVal i (μ i) : ℝ) - p (μ i) := by
      intro i
      have hzero : p (μ i) + π i - (M.itemVal i (μ i) : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hdiff_nonneg i').mp hdiff_sum i
          (Finset.mem_univ i)
      linarith
    have hCore : M.IsCoreOutcome μ p := by
      refine ⟨ho, fun i k ⟨hutil, hlt⟩ => ?_⟩
      rw [M.utility_lt_utility_iff_of_le (ho.budget_feasible i) (le_of_lt hlt)] at hutil
      cases k with
      | none =>
        have hπ0 := hDopt.1.2.1 i
        have hi := hπ_eq i
        simp only [itemVal_none, Nat.cast_zero, ho.isPriceVector.price_none, sub_self] at hutil
        linarith
      | some j =>
        have hdual := hDopt.1.2.2 i j
        have hi := hπ_eq i
        simp only [itemVal_some] at hutil
        linarith
    refine ⟨hCore, fun ν q hν => ?_⟩
    have hle : M.assignmentLPPrimalObj (indicatorMatrix ν) ≤
        M.assignmentLPPrimalObj (indicatorMatrix μ) :=
      hPopt.2 _ (isAssignmentLPPrimalFeasible_indicatorMatrix hν.isOutcome.isAssignment)
    rw [M.assignmentLPPrimalObj_indicatorMatrix_eq_socialWelfare hr ν,
        M.assignmentLPPrimalObj_indicatorMatrix_eq_socialWelfare hr μ] at hle
    exact Int.cast_le.mp hle
  tfae_finish

/-! ### Example 2 (`main.tex:366-368`): Equal Budgets Violate General Position -/

/-- **Example 2 (`main.tex:366-368`)**: if there is at least one real good and two distinct
bidders have equal budgets (`b^{i₁} = b^{i₂}`), then the market is not in general position. -/
theorem example2_equal_budgets_not_genpos (M : AssignmentMarket B S) [Nonempty S]
    {i₁ i₂ : B} (hne : i₁ ≠ i₂) (hbeq : M.budget i₁ = M.budget i₂) :
    ¬ M.IsGeneralPosition := by
  intro hgp
  obtain ⟨j⟩ := ‹Nonempty S›
  let w₁ : AltWalk B S i₁ := .maxPrice i₁ j
  let w₂ : AltWalk B S i₁ := .step i₁ j (.maxPrice i₂ j)
  have hend : w₁.endEdge ≠ w₂.endEdge := by
    simp only [w₁, w₂, AltWalk.endEdge_maxPrice, AltWalk.endEdge_step, ne_eq,
      EndEdge.maxPrice.injEq, not_and]
    intro h _
    exact hne h
  have hw : M.altWalkWeight w₁ = M.altWalkWeight w₂ := by
    simp only [w₁, w₂, altWalkWeight_maxPrice, altWalkWeight_step, hbeq]
    omega
  exact hgp i₁ w₁ w₂ hend hw

/-- Integer characterization of `restrictedDemandSet` at integer prices `priceReal p`. -/
private theorem mem_restrictedDemandSet_priceReal [Fintype S] (M : AssignmentMarket B S)
    {i : B} {p : Option S → ℕ} {R : Finset (Option S)} {j : Option S} :
    j ∈ M.restrictedDemandSet i (priceReal p) R ↔
      j ∈ R ∧ p j ≤ M.budget i ∧
      ∀ k ∈ R, p k ≤ M.budget i →
        (M.itemVal i k : ℤ) - (p k : ℤ) ≤ (M.itemVal i j : ℤ) - (p j : ℤ) := by
  rw [M.mem_restrictedDemandSet]
  refine and_congr_right fun _ => ?_
  have hbud : priceReal p j ≤ M.budget i ↔ p j ≤ M.budget i := by
    simp only [priceReal_apply, Nat.cast_le]
  rw [hbud]
  refine and_congr_right fun hj => forall₂_congr fun k _ => ?_
  have hkbud : priceReal p k ≤ M.budget i ↔ p k ≤ M.budget i := by
    simp only [priceReal_apply, Nat.cast_le]
  rw [hkbud]
  refine imp_congr_right fun hk => ?_
  rw [M.utility_le_utility_iff_of_le (Nat.cast_le.mpr hk) (Nat.cast_le.mpr hj)]
  simp only [priceReal_apply]
  exact_mod_cast Iff.rfl

end AssignmentMarket

/-! ### Example 1 (`main.tex:311-313`): Binding Budgets Break Core/CE/Welfare Equivalence -/

/-- The 2-bidder, 1-item market of Example 1 (`main.tex:311-313`): `v_1(A) = 6`, `v_2(A) = 10`,
and `b^1 = b^2 = 1`. -/
def example1Market : AssignmentMarket (Fin 2) (Fin 1) where
  val
    | ⟨0, _⟩, ⟨0, _⟩ => 6
    | ⟨1, _⟩, ⟨0, _⟩ => 10
  budget _ := 1
  budget_pos _ := by decide
  reserve _ := 0

/-- **Example 1 (`main.tex:311-313`)**: with binding budgets, core outcomes need not be
competitive equilibria, distinct core outcomes achieve different social welfares (`6` vs `10`),
and any dual-optimal price for the unconstrained LP lies in `[6, 10]`, exceeding bidder budgets. -/
theorem example1_core_not_ce_and_different_welfare :
    let p : Option (Fin 1) → ℝ := fun j => if j = none then 0 else 1
    let μ₁ : Fin 2 → Option (Fin 1) := fun i => if i = 0 then some 0 else none
    let μ₂ : Fin 2 → Option (Fin 1) := fun i => if i = 1 then some 0 else none
    example1Market.IsCoreOutcome μ₁ p ∧
    example1Market.IsCoreOutcome μ₂ p ∧
    ¬ example1Market.IsCompetitiveEquilibrium μ₁ p ∧
    ¬ example1Market.IsCompetitiveEquilibrium μ₂ p ∧
    example1Market.socialWelfare μ₁ = 6 ∧
    example1Market.socialWelfare μ₂ = 10 ∧
    ¬ example1Market.IsWelfareMaxCoreOutcome μ₁ p ∧
    example1Market.IsWelfareMaxCoreOutcome μ₂ p ∧
    (∀ (pS : Fin 1 → ℝ) (π : Fin 2 → ℝ),
      example1Market.IsAssignmentLPDualOpt pS π → 6 ≤ pS 0 ∧ pS 0 ≤ 10) := by
  intro p μ₁ μ₂
  have hpv : example1Market.IsPriceVector p := by
    refine ⟨by simp [p], fun j => ?_⟩
    fin_cases j
    simp [example1Market, p]
  have hCore₁ : example1Market.IsCoreOutcome μ₁ p := by
    refine ⟨⟨?_, hpv, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ j h1 h2
      fin_cases i₁ <;> fin_cases i₂ <;> simp [μ₁] at h1 h2 ⊢
    · intro i
      fin_cases i <;> simp [example1Market, μ₁, p]
    · intro j hunm
      fin_cases j
      exact False.elim (hunm 0 (by simp [μ₁]))
    · intro i j ⟨hutil, hlt⟩
      fin_cases i <;> cases j with
      | none =>
        rw [example1Market.utility_lt_utility_iff_of_le (by simp [example1Market, μ₁, p])
          (le_of_lt hlt)] at hutil
        norm_num [example1Market, μ₁, p] at hutil
      | some s =>
        fin_cases s
        norm_num [example1Market, p] at hlt
  have hCore₂ : example1Market.IsCoreOutcome μ₂ p := by
    refine ⟨⟨?_, hpv, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ j h1 h2
      fin_cases i₁ <;> fin_cases i₂ <;> simp [μ₂] at h1 h2 ⊢
    · intro i
      fin_cases i <;> simp [example1Market, μ₂, p]
    · intro j hunm
      fin_cases j
      exact False.elim (hunm 1 (by simp [μ₂]))
    · intro i j ⟨hutil, hlt⟩
      fin_cases i <;> cases j with
      | none =>
        rw [example1Market.utility_lt_utility_iff_of_le (by simp [example1Market, μ₂, p])
          (le_of_lt hlt)] at hutil
        norm_num [example1Market, μ₂, p] at hutil
      | some s =>
        fin_cases s
        norm_num [example1Market, p] at hlt
  have hNotCE₁ : ¬ example1Market.IsCompetitiveEquilibrium μ₁ p := by
    intro hce
    have hle := (hce.mem_demand 1).2 (some 0) (by simp [example1Market, p])
    rw [example1Market.utility_le_utility_iff_of_le (by simp [example1Market, p])
      (by simp [example1Market, μ₁, p])] at hle
    norm_num [example1Market, μ₁, p] at hle
  have hNotCE₂ : ¬ example1Market.IsCompetitiveEquilibrium μ₂ p := by
    intro hce
    have hle := (hce.mem_demand 0).2 (some 0) (by simp [example1Market, p])
    rw [example1Market.utility_le_utility_iff_of_le (by simp [example1Market, p])
      (by simp [example1Market, μ₂, p])] at hle
    norm_num [example1Market, μ₂, p] at hle
  have hW₁ : example1Market.socialWelfare μ₁ = 6 := by decide
  have hW₂ : example1Market.socialWelfare μ₂ = 10 := by decide
  have hNotWMax₁ : ¬ example1Market.IsWelfareMaxCoreOutcome μ₁ p := by
    intro hmax
    have hle := hmax.2 μ₂ p hCore₂
    omega
  have hWMax₂ : example1Market.IsWelfareMaxCoreOutcome μ₂ p := by
    refine ⟨hCore₂, fun ν q hν => ?_⟩
    have hassign := hν.isOutcome.isAssignment
    rw [example1Market.socialWelfare_eq_sum_val (fun _ => rfl) ν, hW₂]
    simp only [Fin.sum_univ_two]
    cases h0 : ν 0 with
    | none =>
      cases h1 : ν 1 with
      | none => simp [example1Market]
      | some j1 =>
        fin_cases j1
        simp [example1Market]
    | some j0 =>
      fin_cases j0
      cases h1 : ν 1 with
      | none => simp [example1Market]
      | some j1 =>
        fin_cases j1
        exact absurd (hassign 0 1 0 h0 h1) (by decide)
  have hDual : ∀ (pS : Fin 1 → ℝ) (π : Fin 2 → ℝ),
      example1Market.IsAssignmentLPDualOpt pS π → 6 ≤ pS 0 ∧ pS 0 ≤ 10 := by
    intro pS π hopt
    have hfeas10 : example1Market.IsAssignmentLPDualFeasible (fun _ => 6)
        (fun i => if i = 0 then 0 else 4) := by
      refine ⟨fun _ => by norm_num, fun i => by fin_cases i <;> norm_num, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> norm_num [example1Market]
    have hle10 : assignmentLPDualObj pS π ≤ 10 := by
      have h := hopt.2 _ _ hfeas10
      simp only [assignmentLPDualObj, Fin.sum_univ_one, Fin.sum_univ_two] at h ⊢
      norm_num at h
      linarith
    have hge10 : 10 ≤ assignmentLPDualObj pS π := by
      have h := example1Market.assignmentLP_weak_duality
        (isAssignmentLPPrimalFeasible_indicatorMatrix hCore₂.isOutcome.isAssignment) hopt.1
      rw [example1Market.assignmentLPPrimalObj_indicatorMatrix_eq_socialWelfare (fun _ => rfl) μ₂,
        hW₂] at h
      simpa using h
    have hsum10 : pS 0 + π 0 + π 1 = 10 := by
      simp only [assignmentLPDualObj, Fin.sum_univ_one, Fin.sum_univ_two] at hle10 hge10
      linarith
    have h0 := hopt.1.2.2 0 0
    have h1 := hopt.1.2.2 1 0
    have hπ0 := hopt.1.2.1 0
    have hπ1 := hopt.1.2.1 1
    simp only [example1Market, Nat.cast_ofNat] at h0 h1
    constructor <;> linarith
  exact ⟨hCore₁, hCore₂, hNotCE₁, hNotCE₂, hW₁, hW₂, hNotWMax₁, hWMax₂, hDual⟩

/-! ### Example 3 (`main.tex:483-510`): Four-Iteration Trace of Algorithm 1 -/

/-- The 3-bidder, 2-item market of Example 3 (`main.tex:483-493`). -/
def example3Market : AssignmentMarket (Fin 3) (Fin 2) where
  val
    | ⟨0, _⟩, ⟨0, _⟩ => 10
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 10
    | ⟨2, _⟩, ⟨0, _⟩ => 10
    | ⟨2, _⟩, ⟨1, _⟩ => 10
  budget
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 10
  budget_pos i := by fin_cases i <;> decide
  reserve _ := 0

/-- Helper: if `D_0 = {A}`, `D_1 = {B}`, `D_2 = {A, B}`, then `{A, B}` is minimally
overdemanded. -/
private theorem minOver_AB_of_pattern (M : AssignmentMarket (Fin 3) (Fin 2))
    (st : AuctionState (Fin 3) (Fin 2))
    (hD : ∀ i j, j ∈ M.restrictedDemandSet i (priceReal st.price) (st.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨
      (i = 2 ∧ (j = some 0 ∨ j = some 1))) :
    M.IsMinimallyOverdemanded (priceReal st.price) st.restr {some 0, some 1} := by
  let O : Finset (Option (Fin 2)) := {some 0, some 1}
  have hexcl : M.exclusiveDemanders (priceReal st.price) st.restr O = Finset.univ := by
    ext i
    simp only [M.mem_exclusiveDemanders, Finset.mem_univ, iff_true]
    intro j hj
    rw [hD] at hj
    rcases hj with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ <;> simp [O]
  refine ⟨⟨by simp, by rw [hexcl]; decide⟩, fun T hTO hT => ?_⟩
  have hcardT : T.card < O.card := Finset.card_lt_card hTO
  have hO2 : O.card = 2 := by decide
  have h2not : (2 : Fin 3) ∉ M.exclusiveDemanders (priceReal st.price) st.restr T := by
    intro h2
    rw [M.mem_exclusiveDemanders] at h2
    have h0 : some (0 : Fin 2) ∈ T := h2 ((hD 2 (some 0)).mpr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
    have h1 : some (1 : Fin 2) ∈ T := h2 ((hD 2 (some 1)).mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
    have hsub : O ⊆ T := by
      intro x hx
      simp only [O, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact absurd (Finset.card_le_card hsub) (by omega)
  let E := M.exclusiveDemanders (priceReal st.price) st.restr T
  have hsub : E.image (fun i : Fin 3 => if i = 0 then some (0 : Fin 2) else some 1) ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i
    · simpa using (M.mem_exclusiveDemanders.mp hi) ((hD 0 (some 0)).mpr (Or.inl ⟨rfl, rfl⟩))
    · simpa using (M.mem_exclusiveDemanders.mp hi)
        ((hD 1 (some 1)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact False.elim (h2not hi)
  have hinj : Set.InjOn (fun i : Fin 3 => if i = 0 then some (0 : Fin 2) else some 1) E := by
    intro a ha b hb hab
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · rfl
    · simp at hab
    · exact False.elim (h2not hb)
    · simp at hab
    · rfl
    · exact False.elim (h2not hb)
    · exact False.elim (h2not ha)
    · exact False.elim (h2not ha)
    · rfl
  have hcard_le : E.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  exact absurd hT.2 (not_lt_of_ge hcard_le)

/-- Helper: if `D_0 = {0}`, `D_1 = {B}`, `D_2 = {A, B}`, then no set is overdemanded. -/
private theorem noOver_of_drop0 (M : AssignmentMarket (Fin 3) (Fin 2))
    (st : AuctionState (Fin 3) (Fin 2))
    (hD : ∀ i j, j ∈ M.restrictedDemandSet i (priceReal st.price) (st.restr i) ↔
      (i = 0 ∧ j = none) ∨ (i = 1 ∧ j = some 1) ∨
      (i = 2 ∧ (j = some 0 ∨ j = some 1))) :
    ∀ T : Finset (Option (Fin 2)), ¬ M.IsOverdemanded (priceReal st.price) st.restr T := by
  intro T hT
  have h0not : (0 : Fin 3) ∉ M.exclusiveDemanders (priceReal st.price) st.restr T := fun h0 =>
    hT.1 ((M.mem_exclusiveDemanders.mp h0) ((hD 0 none).mpr (Or.inl ⟨rfl, rfl⟩)))
  let E := M.exclusiveDemanders (priceReal st.price) st.restr T
  have hsub : E.image (fun i : Fin 3 => if i = 1 then some (1 : Fin 2) else some 0) ⊆ T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i
    · exact False.elim (h0not hi)
    · simpa using (M.mem_exclusiveDemanders.mp hi)
        ((hD 1 (some 1)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · simpa using (M.mem_exclusiveDemanders.mp hi)
        ((hD 2 (some 0)).mpr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
  have hinj : Set.InjOn (fun i : Fin 3 => if i = 1 then some (1 : Fin 2) else some 0) E := by
    intro a ha b hb hab
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
    · rfl
    · exact False.elim (h0not ha)
    · exact False.elim (h0not ha)
    · exact False.elim (h0not hb)
    · rfl
    · simp at hab
    · exact False.elim (h0not hb)
    · simp at hab
    · rfl
  have hle : E.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  exact absurd hT.2 (not_lt_of_ge hle)

/-- **Example 3 (`main.tex:483-510`)**: explicit 4-iteration trace of Algorithm 1 on
`example3Market` with `O¹ = O² = {A, B}`, `I³ = {1}`, `J_1³ = {A}`, terminating at `p⁴ = (1, 1)`
with core outcome `μ = (0, B, A)`. -/
theorem example3_auction_trace :
    let O : Finset (Option (Fin 2)) := {some 0, some 1}
    let st1 : AuctionState (Fin 3) (Fin 2) := AssignmentMarket.initState
    let st2 := AssignmentMarket.step4 st1 O
    let st3 := AssignmentMarket.step4 st2 O
    let st4 := example3Market.step3 st3 0
    let μ : Fin 3 → Option (Fin 2) := fun | 0 => none | 1 => some 1 | 2 => some 0
    example3Market.AuctionTrace st4 ∧
    example3Market.step3Bidders st3 = {0} ∧
    example3Market.droppedItems st3 0 = {some 0} ∧
    example3Market.IsTerminal st4 ∧
    (∀ i : Fin 3, μ i ∈ example3Market.restrictedDemandSet i (priceReal st4.price)
      (st4.restr i)) ∧
    example3Market.IsCoreOutcome μ (priceReal st4.price) := by
  intro O st1 st2 st3 st4 μ
  let p1 : Option (Fin 2) → ℕ := fun _ => 0
  let p2 : Option (Fin 2) → ℕ := fun | none => 0 | some _ => 1
  let p3 : Option (Fin 2) → ℕ := fun | none => 0 | some _ => 2
  have hp1 : st1.price = p1 := by funext j; exact AssignmentMarket.initState_price j
  have hp2 : st2.price = p2 := by
    funext j; rcases j with _ | s
    · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [O]), hp1]
    · fin_cases s <;>
      · rw [AssignmentMarket.step4_price_of_mem _ (by simp [O]), hp1]
  have hp3 : st3.price = p3 := by
    funext j; rcases j with _ | s
    · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [O]), hp2]
    · fin_cases s <;>
      · rw [AssignmentMarket.step4_price_of_mem _ (by simp [O]), hp2]
  have hR1 : ∀ i, st1.restr i = Finset.univ := fun i =>
    Finset.eq_univ_iff_forall.mpr fun j => AssignmentMarket.mem_initState_restr i j
  have hR2 : ∀ i, st2.restr i = Finset.univ := fun i => by
    rw [AssignmentMarket.step4_restr]; exact hR1 i
  have hR3 : ∀ i, st3.restr i = Finset.univ := fun i => by
    rw [AssignmentMarket.step4_restr]; exact hR2 i
  have hD1 : ∀ i j, j ∈ example3Market.restrictedDemandSet i (priceReal st1.price) (st1.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j; rw [hp1, hR1, example3Market.mem_restrictedDemandSet_priceReal]
    revert i j; decide
  have hD2 : ∀ i j, j ∈ example3Market.restrictedDemandSet i (priceReal st2.price) (st2.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j; rw [hp2, hR2, example3Market.mem_restrictedDemandSet_priceReal]
    revert i j; decide
  have hD3 : ∀ i j, j ∈ example3Market.restrictedDemandSet i (priceReal st3.price) (st3.restr i) ↔
      (i = 0 ∧ j = none) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j; rw [hp3, hR3, example3Market.mem_restrictedDemandSet_priceReal]
    revert i j; decide
  have hI1 : example3Market.step3Bidders st1 = ∅ := by
    ext i; simp [example3Market.mem_step3Bidders, st1]
  have hI2 : example3Market.step3Bidders st2 = ∅ := by
    ext i
    simp only [example3Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
    intro _ _ ⟨j, hj⟩
    rw [example3Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr] at hj
    exact hj.2 ((hD2 i j).mpr ((hD1 i j).mp hj.1))
  have hJ3 : example3Market.droppedItems st3 0 = {some 0} := by
    ext j
    rw [example3Market.mem_droppedItems, Finset.mem_singleton, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr, hD2, hD3]
    rcases j with _ | s
    · simp
    · fin_cases s <;> simp
  have hI3 : example3Market.step3Bidders st3 = {0} := by
    ext i
    rw [example3Market.mem_step3Bidders, Finset.mem_singleton, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr, AssignmentMarket.step4_prevOver,
      AssignmentMarket.step4_stepNum]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp only [iff_true]
      refine ⟨Nat.succ_ne_zero _, fun j hj => ?_, some 0, by rw [hJ3]; simp⟩
      rw [hD2] at hj
      rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp [O]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · simp only [Fin.reduceEq, iff_false]
      rintro ⟨_, _, ⟨j, hj⟩⟩
      rw [example3Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
        AssignmentMarket.step4_prevRestr, hD2, hD3] at hj
      simp only [Fin.reduceEq, false_and, true_and, false_or] at hj
      exact hj.2 hj.1
    · simp only [Fin.reduceEq, iff_false]
      rintro ⟨_, _, ⟨j, hj⟩⟩
      rw [example3Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
        AssignmentMarket.step4_prevRestr, hD2, hD3] at hj
      simp only [Fin.reduceEq, false_and, true_and, false_or] at hj
      exact hj.2 hj.1
  have htr3 : example3Market.AuctionTrace st3 :=
    .step4 (.step4 .init hI1 (minOver_AB_of_pattern example3Market st1 hD1))
      hI2 (minOver_AB_of_pattern example3Market st2 hD2)
  have htr4 : example3Market.AuctionTrace st4 := .step3 htr3 (by rw [hI3]; simp)
  have hR4_0 : st4.restr 0 = {none, some 1} := by
    ext j
    rw [example3Market.mem_step3_restr_self, hR3, hJ3]
    rcases j with _ | s
    · simp
    · fin_cases s <;> simp
  have hp4_eq : st4.price = st2.price := by
    rw [example3Market.step3_price, AssignmentMarket.step4_prevPrice]
  have hD4 : ∀ i j, j ∈ example3Market.restrictedDemandSet i (priceReal st4.price) (st4.restr i) ↔
      (i = 0 ∧ j = none) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rw [hp4_eq, hp2, hR4_0, example3Market.mem_restrictedDemandSet_priceReal]
      revert j; decide
    · have hR : st4.restr 1 = st2.restr 1 := by
        rw [example3Market.step3_restr_of_ne st3 (by decide), AssignmentMarket.step4_restr]
      rw [hR, hp4_eq, hD2]; simp
    · have hR : st4.restr 2 = st2.restr 2 := by
        rw [example3Market.step3_restr_of_ne st3 (by decide), AssignmentMarket.step4_restr]
      rw [hR, hp4_eq, hD2]; simp
  have hI4 : example3Market.step3Bidders st4 = ∅ := by
    ext i
    simp only [example3Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
    intro _ hsub ⟨j, hj⟩
    rw [example3Market.step3_prevOver] at hsub
    exact Finset.notMem_empty j (hsub (example3Market.mem_droppedItems.mp hj).1)
  have hTerm4 : example3Market.IsTerminal st4 :=
    ⟨hI4, noOver_of_drop0 example3Market st4 hD4⟩
  have hμDem : ∀ i : Fin 3,
      μ i ∈ example3Market.restrictedDemandSet i (priceReal st4.price) (st4.restr i) := by
    intro i; rw [hD4]; fin_cases i <;> simp [μ]
  have hOut : example3Market.IsOutcome μ (priceReal st4.price) := by
    refine ⟨?_, ⟨by simp [hp4_eq, hp2, p2], fun _ => by simp [example3Market]⟩,
      fun i => (example3Market.mem_restrictedDemandSet.mp (hμDem i)).2.1, fun j hunm => ?_⟩
    · intro i₁ i₂ s h₁ h₂; revert i₁ i₂ s h₁ h₂; decide
    · fin_cases j
      · exact False.elim (hunm 2 rfl)
      · exact False.elim (hunm 1 rfl)
  have hCore : example3Market.IsCoreOutcome μ (priceReal st4.price) :=
    (example3Market.isCoreOutcome_iff_exists_restricted hOut).mpr
      ⟨st4.restr, fun i => ⟨htr4.strictBudgetSet_subset_restr i, hμDem i⟩⟩
  exact ⟨htr4, hI3, hJ3, hTerm4, hμDem, hCore⟩

/-! ### Example 4 (`main.tex:514-529`): Branching in Step 3 Yields Different Welfares -/

/-- The 3-bidder, 2-item market of Example 4 (`main.tex:514-524`). -/
def example4Market : AssignmentMarket (Fin 3) (Fin 2) where
  val
    | ⟨0, _⟩, ⟨0, _⟩ => 10
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 11
    | ⟨2, _⟩, ⟨0, _⟩ => 5
    | ⟨2, _⟩, ⟨1, _⟩ => 3
  budget
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 10
  budget_pos i := by fin_cases i <;> decide
  reserve _ := 0

/-- **Example 4 (`main.tex:514-529`)**: `example4Market` is not in general position despite
distinct valuations and budgets; Algorithm 1 reaches `p⁵ = (4, 2)` with `I⁵ = {1, 2}`,
`J_1⁵ = {A}`, `J_2⁵ = {B}`, and the two Step-3 choices lead to two core outcomes at `p = (3, 1)`
with social welfares `16` and `13`. -/
theorem example4_step3_two_outcomes :
    let OA : Finset (Option (Fin 2)) := {some 0}
    let OAB : Finset (Option (Fin 2)) := {some 0, some 1}
    let st1 : AuctionState (Fin 3) (Fin 2) := AssignmentMarket.initState
    let st2 := AssignmentMarket.step4 st1 OA
    let st3 := AssignmentMarket.step4 st2 OA
    let st4 := AssignmentMarket.step4 st3 OAB
    let st5 := AssignmentMarket.step4 st4 OAB
    let st6A := example4Market.step3 st5 0
    let st6B := example4Market.step3 st5 1
    let μA : Fin 3 → Option (Fin 2) := fun | 0 => none | 1 => some 1 | 2 => some 0
    let μB : Fin 3 → Option (Fin 2) := fun | 0 => some 0 | 1 => none | 2 => some 1
    ¬ example4Market.IsGeneralPosition ∧
    example4Market.AuctionTrace st6A ∧
    example4Market.AuctionTrace st6B ∧
    example4Market.step3Bidders st5 = {0, 1} ∧
    example4Market.droppedItems st5 0 = {some 0} ∧
    example4Market.droppedItems st5 1 = {some 1} ∧
    example4Market.IsTerminal st6A ∧
    example4Market.IsTerminal st6B ∧
    example4Market.IsCoreOutcome μA (priceReal st6A.price) ∧
    example4Market.IsCoreOutcome μB (priceReal st6B.price) ∧
    example4Market.socialWelfare μA = 16 ∧
    example4Market.socialWelfare μB = 13 := by
  intro OA OAB st1 st2 st3 st4 st5 st6A st6B μA μB
  have hNotGP : ¬ example4Market.IsGeneralPosition := by
    intro hgp
    let w₁ : AltWalk (Fin 3) (Fin 2) 2 := .step 2 0 (.maxPrice 0 0)
    let w₂ : AltWalk (Fin 3) (Fin 2) 2 := .step 2 1 (.maxPrice 1 1)
    have hend : w₁.endEdge ≠ w₂.endEdge := by
      simp [w₁, w₂]
    have hw : example4Market.altWalkWeight w₁ = example4Market.altWalkWeight w₂ := by
      simp [w₁, w₂, example4Market]
    exact hgp 2 w₁ w₂ hend hw
  let p1 : Option (Fin 2) → ℕ := fun _ => 0
  let p2 : Option (Fin 2) → ℕ := fun | none => 0 | some ⟨0, _⟩ => 1 | some ⟨1, _⟩ => 0
  let p3 : Option (Fin 2) → ℕ := fun | none => 0 | some ⟨0, _⟩ => 2 | some ⟨1, _⟩ => 0
  let p4 : Option (Fin 2) → ℕ := fun | none => 0 | some ⟨0, _⟩ => 3 | some ⟨1, _⟩ => 1
  let p5 : Option (Fin 2) → ℕ := fun | none => 0 | some ⟨0, _⟩ => 4 | some ⟨1, _⟩ => 2
  have hp1 : st1.price = p1 := by funext j; exact AssignmentMarket.initState_price j
  have hp2 : st2.price = p2 := by
    funext j; rcases j with _ | s
    · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [OA]), hp1]
    · fin_cases s
      · rw [AssignmentMarket.step4_price_of_mem _ (by simp [OA]), hp1]
      · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [OA]), hp1]
  have hp3 : st3.price = p3 := by
    funext j; rcases j with _ | s
    · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [OA]), hp2]
    · fin_cases s
      · rw [AssignmentMarket.step4_price_of_mem _ (by simp [OA]), hp2]
      · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [OA]), hp2]
  have hp4 : st4.price = p4 := by
    funext j; rcases j with _ | s
    · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [OAB]), hp3]
    · fin_cases s <;>
      · rw [AssignmentMarket.step4_price_of_mem _ (by simp [OAB]), hp3]
  have hp5 : st5.price = p5 := by
    funext j; rcases j with _ | s
    · rw [AssignmentMarket.step4_price_of_notMem _ (by simp [OAB]), hp4]
    · fin_cases s <;>
      · rw [AssignmentMarket.step4_price_of_mem _ (by simp [OAB]), hp4]
  have hR1 : ∀ i, st1.restr i = Finset.univ := fun i =>
    Finset.eq_univ_iff_forall.mpr fun j => AssignmentMarket.mem_initState_restr i j
  have hR2 : ∀ i, st2.restr i = Finset.univ := fun i => by
    rw [AssignmentMarket.step4_restr]; exact hR1 i
  have hR3 : ∀ i, st3.restr i = Finset.univ := fun i => by
    rw [AssignmentMarket.step4_restr]; exact hR2 i
  have hR4 : ∀ i, st4.restr i = Finset.univ := fun i => by
    rw [AssignmentMarket.step4_restr]; exact hR3 i
  have hR5 : ∀ i, st5.restr i = Finset.univ := fun i => by
    rw [AssignmentMarket.step4_restr]; exact hR4 i
  have hD1 : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st1.price) (st1.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ j = some 0) := by
    intro i j; rw [hp1, hR1, example4Market.mem_restrictedDemandSet_priceReal]; revert i j; decide
  have hD2 : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st2.price) (st2.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ j = some 0) := by
    intro i j; rw [hp2, hR2, example4Market.mem_restrictedDemandSet_priceReal]; revert i j; decide
  have hD3 : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st3.price) (st3.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j; rw [hp3, hR3, example4Market.mem_restrictedDemandSet_priceReal]; revert i j; decide
  have hD4 : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st4.price) (st4.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j; rw [hp4, hR4, example4Market.mem_restrictedDemandSet_priceReal]; revert i j; decide
  have hD5 : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st5.price) (st5.restr i) ↔
      (i = 0 ∧ j = none) ∨ (i = 1 ∧ j = none) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j; rw [hp5, hR5, example4Market.mem_restrictedDemandSet_priceReal]; revert i j; decide
  have hMinOA : ∀ (st : AuctionState (Fin 3) (Fin 2)),
      (∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st.price) (st.restr i) ↔
        (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ j = some 0)) →
      example4Market.IsMinimallyOverdemanded (priceReal st.price) st.restr OA := by
    intro st hD
    have hE : example4Market.exclusiveDemanders (priceReal st.price) st.restr OA = {0, 2} := by
      ext i
      simp only [example4Market.mem_exclusiveDemanders, Finset.mem_insert, Finset.mem_singleton]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · simp only [true_or, iff_true]
        intro j hj; rw [hD] at hj
        rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp [OA]
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · simp only [Fin.reduceEq, or_self, iff_false]
        intro h
        exact absurd (h ((hD 1 (some 1)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) (by simp [OA])
      · simp only [or_true, iff_true]
        intro j hj; rw [hD] at hj
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · simp [OA]
    refine ⟨⟨by simp [OA], by rw [hE]; decide⟩, fun T hTO hT => ?_⟩
    have hcard0 : T.card = 0 := by
      have hlt := Finset.card_lt_card hTO
      have h1 : OA.card = 1 := by decide
      omega
    rw [Finset.card_eq_zero] at hcard0
    subst hcard0
    have h0 : (example4Market.exclusiveDemanders (priceReal st.price) st.restr ∅).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      fin_cases i
      · exact Finset.notMem_empty _ ((example4Market.mem_exclusiveDemanders.mp hi)
          ((hD 0 (some 0)).mpr (Or.inl ⟨rfl, rfl⟩)))
      · exact Finset.notMem_empty _ ((example4Market.mem_exclusiveDemanders.mp hi)
          ((hD 1 (some 1)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Finset.notMem_empty _ ((example4Market.mem_exclusiveDemanders.mp hi)
          ((hD 2 (some 0)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    have := hT.2
    simp [h0] at this
  have hI1 : example4Market.step3Bidders st1 = ∅ := by
    ext i; simp [example4Market.mem_step3Bidders, st1]
  have hI2 : example4Market.step3Bidders st2 = ∅ := by
    ext i
    simp only [example4Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
    intro _ _ ⟨j, hj⟩
    rw [example4Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr] at hj
    exact hj.2 ((hD2 i j).mpr ((hD1 i j).mp hj.1))
  have hI3 : example4Market.step3Bidders st3 = ∅ := by
    ext i
    simp only [example4Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
    intro _ _ ⟨j, hj⟩
    rw [example4Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr] at hj
    have h1 := (hD2 i j).mp hj.1
    apply hj.2
    rw [hD3]
    rcases h1 with h | h | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hI4 : example4Market.step3Bidders st4 = ∅ := by
    ext i
    simp only [example4Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
    intro _ _ ⟨j, hj⟩
    rw [example4Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr] at hj
    exact hj.2 ((hD4 i j).mpr ((hD3 i j).mp hj.1))
  have hJ5_0 : example4Market.droppedItems st5 0 = {some 0} := by
    ext j
    rw [example4Market.mem_droppedItems, Finset.mem_singleton, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr, hD4, hD5]
    rcases j with _ | s
    · simp
    · fin_cases s <;> simp
  have hJ5_1 : example4Market.droppedItems st5 1 = {some 1} := by
    ext j
    rw [example4Market.mem_droppedItems, Finset.mem_singleton, AssignmentMarket.step4_prevPrice,
      AssignmentMarket.step4_prevRestr, hD4, hD5]
    rcases j with _ | s
    · simp
    · fin_cases s <;> simp
  have hI5 : example4Market.step3Bidders st5 = {0, 1} := by
    ext i
    rw [example4Market.mem_step3Bidders, Finset.mem_insert, Finset.mem_singleton,
      AssignmentMarket.step4_prevPrice, AssignmentMarket.step4_prevRestr,
      AssignmentMarket.step4_prevOver, AssignmentMarket.step4_stepNum]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · simp only [true_or, iff_true]
      refine ⟨Nat.succ_ne_zero _, fun j hj => ?_, some 0, by rw [hJ5_0]; simp⟩
      rw [hD4] at hj
      rcases hj with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · simp [OAB]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · simp only [or_true, iff_true]
      refine ⟨Nat.succ_ne_zero _, fun j hj => ?_, some 1, by rw [hJ5_1]; simp⟩
      rw [hD4] at hj
      rcases hj with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · simp [OAB]
      · exact absurd h (by decide)
    · simp only [Fin.reduceEq, or_self, iff_false]
      rintro ⟨_, _, ⟨j, hj⟩⟩
      rw [example4Market.mem_droppedItems, AssignmentMarket.step4_prevPrice,
        AssignmentMarket.step4_prevRestr, hD4, hD5] at hj
      simp only [Fin.reduceEq, false_and, true_and, false_or] at hj
      exact hj.2 hj.1
  have htr5 : example4Market.AuctionTrace st5 :=
    .step4 (.step4 (.step4 (.step4 .init hI1 (hMinOA st1 hD1)) hI2 (hMinOA st2 hD2))
      hI3 (minOver_AB_of_pattern example4Market st3 hD3))
      hI4 (minOver_AB_of_pattern example4Market st4 hD4)
  have htr6A : example4Market.AuctionTrace st6A := .step3 htr5 (by rw [hI5]; simp)
  have htr6B : example4Market.AuctionTrace st6B := .step3 htr5 (by rw [hI5]; simp)
  have hR6A_0 : st6A.restr 0 = {none, some 1} := by
    ext j
    rw [example4Market.mem_step3_restr_self, hR5, hJ5_0]
    rcases j with _ | s
    · simp
    · fin_cases s <;> simp
  have hp6A : st6A.price = st4.price := by
    rw [example4Market.step3_price, AssignmentMarket.step4_prevPrice]
  have hp6B : st6B.price = st4.price := by
    rw [example4Market.step3_price, AssignmentMarket.step4_prevPrice]
  have hD6A : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st6A.price)
      (st6A.restr i) ↔
      (i = 0 ∧ j = none) ∨ (i = 1 ∧ j = some 1) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rw [hp6A, hp4, hR6A_0, example4Market.mem_restrictedDemandSet_priceReal]
      revert j; decide
    · have hR : st6A.restr 1 = st4.restr 1 := by
        rw [example4Market.step3_restr_of_ne st5 (by decide), AssignmentMarket.step4_restr]
      rw [hR, hp6A, hD4]; simp
    · have hR : st6A.restr 2 = st4.restr 2 := by
        rw [example4Market.step3_restr_of_ne st5 (by decide), AssignmentMarket.step4_restr]
      rw [hR, hp6A, hD4]; simp
  have hR6B_1 : st6B.restr 1 = {none, some 0} := by
    ext j
    rw [example4Market.mem_step3_restr_self, hR5, hJ5_1]
    rcases j with _ | s
    · simp
    · fin_cases s <;> simp
  have hD6B : ∀ i j, j ∈ example4Market.restrictedDemandSet i (priceReal st6B.price)
      (st6B.restr i) ↔
      (i = 0 ∧ j = some 0) ∨ (i = 1 ∧ j = none) ∨ (i = 2 ∧ (j = some 0 ∨ j = some 1)) := by
    intro i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · have hR : st6B.restr 0 = st4.restr 0 := by
        rw [example4Market.step3_restr_of_ne st5 (by decide), AssignmentMarket.step4_restr]
      rw [hR, hp6B, hD4]; simp
    · rw [hp6B, hp4, hR6B_1, example4Market.mem_restrictedDemandSet_priceReal]
      revert j; decide
    · have hR : st6B.restr 2 = st4.restr 2 := by
        rw [example4Market.step3_restr_of_ne st5 (by decide), AssignmentMarket.step4_restr]
      rw [hR, hp6B, hD4]; simp
  have hTerm6A : example4Market.IsTerminal st6A := by
    refine ⟨?_, noOver_of_drop0 example4Market st6A hD6A⟩
    ext i
    simp only [example4Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
    intro _ hsub ⟨j, hj⟩
    rw [example4Market.step3_prevOver] at hsub
    exact Finset.notMem_empty j (hsub (example4Market.mem_droppedItems.mp hj).1)
  have hTerm6B : example4Market.IsTerminal st6B := by
    refine ⟨?_, fun T hT => ?_⟩
    · ext i
      simp only [example4Market.mem_step3Bidders, Finset.notMem_empty, iff_false, not_and]
      intro _ hsub ⟨j, hj⟩
      rw [example4Market.step3_prevOver] at hsub
      exact Finset.notMem_empty j (hsub (example4Market.mem_droppedItems.mp hj).1)
    · have h1not : (1 : Fin 3) ∉ example4Market.exclusiveDemanders (priceReal st6B.price)
          st6B.restr T := fun h1 =>
        hT.1 ((example4Market.mem_exclusiveDemanders.mp h1)
          ((hD6B 1 none).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      let E := example4Market.exclusiveDemanders (priceReal st6B.price) st6B.restr T
      have hsub : E.image (fun i : Fin 3 => if i = 0 then some (0 : Fin 2) else some 1) ⊆ T := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        fin_cases i
        · simpa using (example4Market.mem_exclusiveDemanders.mp hi)
            ((hD6B 0 (some 0)).mpr (Or.inl ⟨rfl, rfl⟩))
        · exact False.elim (h1not hi)
        · simpa using (example4Market.mem_exclusiveDemanders.mp hi)
            ((hD6B 2 (some 1)).mpr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
      have hinj : Set.InjOn (fun i : Fin 3 => if i = 0 then some (0 : Fin 2) else some 1) E := by
        intro a ha b hb hab
        have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
        have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
        · rfl
        · exact False.elim (h1not hb)
        · simp at hab
        · exact False.elim (h1not ha)
        · rfl
        · exact False.elim (h1not ha)
        · simp at hab
        · exact False.elim (h1not hb)
        · rfl
      have hle : E.card ≤ T.card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      exact absurd hT.2 (not_lt_of_ge hle)
  have hμADem : ∀ i : Fin 3,
      μA i ∈ example4Market.restrictedDemandSet i (priceReal st6A.price) (st6A.restr i) := by
    intro i; rw [hD6A]; fin_cases i <;> simp [μA]
  have hμBDem : ∀ i : Fin 3,
      μB i ∈ example4Market.restrictedDemandSet i (priceReal st6B.price) (st6B.restr i) := by
    intro i; rw [hD6B]; fin_cases i <;> simp [μB]
  have hCoreA : example4Market.IsCoreOutcome μA (priceReal st6A.price) := by
    have hOut : example4Market.IsOutcome μA (priceReal st6A.price) := by
      refine ⟨?_, ⟨by simp [hp6A, hp4, p4], fun _ => by simp [example4Market]⟩,
        fun i => (example4Market.mem_restrictedDemandSet.mp (hμADem i)).2.1, fun j hunm => ?_⟩
      · intro i₁ i₂ s h₁ h₂; revert i₁ i₂ s h₁ h₂; decide
      · fin_cases j
        · exact False.elim (hunm 2 rfl)
        · exact False.elim (hunm 1 rfl)
    exact (example4Market.isCoreOutcome_iff_exists_restricted hOut).mpr
      ⟨st6A.restr, fun i => ⟨htr6A.strictBudgetSet_subset_restr i, hμADem i⟩⟩
  have hCoreB : example4Market.IsCoreOutcome μB (priceReal st6B.price) := by
    have hOut : example4Market.IsOutcome μB (priceReal st6B.price) := by
      refine ⟨?_, ⟨by simp [hp6B, hp4, p4], fun _ => by simp [example4Market]⟩,
        fun i => (example4Market.mem_restrictedDemandSet.mp (hμBDem i)).2.1, fun j hunm => ?_⟩
      · intro i₁ i₂ s h₁ h₂; revert i₁ i₂ s h₁ h₂; decide
      · fin_cases j
        · exact False.elim (hunm 0 rfl)
        · exact False.elim (hunm 2 rfl)
    exact (example4Market.isCoreOutcome_iff_exists_restricted hOut).mpr
      ⟨st6B.restr, fun i => ⟨htr6B.strictBudgetSet_subset_restr i, hμBDem i⟩⟩
  have hWA : example4Market.socialWelfare μA = 16 := by decide
  have hWB : example4Market.socialWelfare μB = 13 := by decide
  exact ⟨hNotGP, htr6A, htr6B, hI5, hJ5_0, hJ5_1, hTerm6A, hTerm6B, hCoreA, hCoreB, hWA, hWB⟩

end Papers.arxiv_2205_06132
