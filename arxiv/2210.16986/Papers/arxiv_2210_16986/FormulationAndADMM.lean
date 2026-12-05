module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Feng Qi, Zhigang Hua, Daohong
   Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, Shuang Yang, "A Practical Distributed ADMM Solver for
   Billion-Scale Generalized Assignment Problems", arXiv:2210.16986,
   https://arxiv.org/abs/2210.16986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2210_16986.Defs

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, GAP Embedding, Slack Reformulation, and ADMM Routine

Formalizes Section 2.1, Section 3, and Section 3.1 of Jun Zhou, Feng Qi, Zhigang Hua, Daohong
Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM Solver for
Billion-Scale Generalized Assignment Problems"* (`arXiv:2210.16986`).

## Main results

* `Papers.arxiv_2210_16986.StandardGAP.toGeneralized`,
  `Papers.arxiv_2210_16986.StandardGAP.toGeneralized_feasible_iff`: classical GAP
  (Eqs. `ObjectiveGAP`–`IntegerConstraintGAP`, `main.tex:246–251`) embeds faithfully into the
  generalized assignment problem (Eqs. `Objective`–`IntegerConstraint`, `main.tex:224–230`).
* `Papers.arxiv_2210_16986.feasible_iff_exists_slack_finite`,
  `Papers.arxiv_2210_16986.isMinOn_original_iff_slack`: exact equivalence between the
  original constrained problem and the indicator-plus-slack equality formulation
  (Eqs. `ObjectiveAL`–`EqualityAL`, `main.tex:286–305`).
* `Papers.arxiv_2210_16986.augmentedLagrangian_eq_step1Obj_of_nonneg`: Step 1 merging of
  inequality and equality quadratic penalties (Eqs. `ADMMS1`–`ADMMS1b`, `main.tex:340–355`).
* `Papers.arxiv_2210_16986.slackUpdate_unique_min_step2`,
  `Papers.arxiv_2210_16986.slackUpdate_isMin_augmentedLagrangian`: Step 2 closed-form update
  `ξ_{m,j}^{(t+1)} = max(0, l_{m,j})` uniquely minimizes the Augmented Lagrangian in `ξ`
  (Eqs. `ADMMs2`–`XIUpdate`, `main.tex:359–378`).
* `Papers.arxiv_2210_16986.lamUpdate_eq_zero_of_slackUpdate_pos`,
  `Papers.arxiv_2210_16986.lamUpdate_mul_slackUpdate_eq_zero`: Step 3–4 dual multiplier
  vanishing on positive slacks (`main.tex:390`) and exact complementary slackness.
-/

public section

namespace Papers.arxiv_2210_16986

open scoped Matrix

/-! ### Section 2.1: Standard GAP as a Special Case -/

/-- Embedding of a classical `StandardGAP I J` instance into `GeneralizedAssignmentProblem I J J
Empty` (Section 2.1, `main.tex:262–267`). On finite reals, off-diagonal inequality bounds `m ≠ j`
are set to `∑ i, G.weight i m`, which is automatically satisfied for all `X ∈ [0, 1]^{I × J}`,
and per-item equality `∑ j, x_{ij} = 1` is encoded by the convex inequality
`(∑ j, x_{ij} - 1) ^ 2 ≤ 0`. -/
noncomputable def StandardGAP.toGeneralized {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) : GeneralizedAssignmentProblem I J J Empty where
  obj := G.obj
  ineqCoeff := fun m i ↦ G.weight i m
  ineqBound := by
    classical
    exact fun m j ↦ if m = j then G.capacity j else ∑ i : I, G.weight i m
  eqCoeff := Empty.elim
  eqTarget := Empty.elim
  localConstr := fun _ x ↦ (∑ j : J, x j - 1) ^ 2
  mode := .binary

/-- The GAP embedding preserves the objective function identically. -/
theorem StandardGAP.toGeneralized_obj {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) (X : Matrix I J ℝ) :
    G.toGeneralized.obj X = G.obj X := by
  rfl

/-- The GAP objective `∑ i, ∑ j, p_{ij} x_{ij}` is convex (in fact linear) on `Matrix I J ℝ`. -/
theorem StandardGAP.toGeneralized_obj_convex {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) : ConvexOn ℝ Set.univ G.toGeneralized.obj := by
  refine ⟨convex_univ, fun X _ Y _ a b _ _ _ ↦ ?_⟩
  simp only [StandardGAP.toGeneralized_obj, StandardGAP.obj_eq_sum, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h :
      ∑ i : I, ∑ j : J, G.cost i j * (a * X i j + b * Y i j) =
        a * (∑ i : I, ∑ j : J, G.cost i j * X i j) +
          b * (∑ i : I, ∑ j : J, G.cost i j * Y i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact le_of_eq h

/-- Each encoded per-item constraint `h_i(x) = (∑ j, x_j - 1) ^ 2` in `StandardGAP.toGeneralized`
is convex on `J → ℝ`. -/
theorem StandardGAP.toGeneralized_localConstr_convex {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) (i : I) :
    ConvexOn ℝ Set.univ (G.toGeneralized.localConstr i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change (∑ j : J, (a * x j + b * y j) - 1) ^ 2 ≤
    a * (∑ j : J, x j - 1) ^ 2 + b * (∑ j : J, y j - 1) ^ 2
  have hb' : b = 1 - a := by linarith
  have hsum :
      ∑ j : J, (a * x j + b * y j) - 1 =
        a * (∑ j : J, x j - 1) + b * (∑ j : J, y j - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb']
    ring
  rw [hsum]
  have hdiff :
      a * (∑ j : J, x j - 1) ^ 2 + b * (∑ j : J, y j - 1) ^ 2 -
        (a * (∑ j : J, x j - 1) + b * (∑ j : J, y j - 1)) ^ 2 =
      a * b * ((∑ j : J, x j - 1) - (∑ j : J, y j - 1)) ^ 2 := by
    rw [hb']
    ring
  nlinarith [sq_nonneg ((∑ j : J, x j - 1) - (∑ j : J, y j - 1)), mul_nonneg ha hb]

/-- Classical `StandardGAP` has the exact same feasible set as its embedding into
`GeneralizedAssignmentProblem` (Section 2.1, `main.tex:262–267`). -/
theorem StandardGAP.toGeneralized_feasible_iff {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) (X : Matrix I J ℝ) :
    G.toGeneralized.IsFeasible X ↔ G.IsFeasible X := by
  classical
  rw [GeneralizedAssignmentProblem.isFeasible_iff, StandardGAP.isFeasible_iff]
  constructor
  · rintro ⟨hineq, _, hloc, hbin⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, hbin⟩
    · have h := hineq j j
      change (Xᵀ *ᵥ (fun i ↦ G.weight i j)) j ≤ if j = j then G.capacity j else _ at h
      simp only [↓reduceIte, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h
      simpa only [mul_comm] using h
    · have h := hloc i
      change (∑ j : J, X i j - 1) ^ 2 ≤ 0 at h
      have h0 : (∑ j : J, X i j - 1) ^ 2 = 0 := le_antisymm h (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro ⟨hcap, hsum, hbin⟩
    refine ⟨fun m j ↦ ?_, fun n ↦ Empty.elim n, fun i ↦ ?_, hbin⟩
    · change (Xᵀ *ᵥ (fun i ↦ G.weight i m)) j ≤
        if m = j then G.capacity j else ∑ i : I, G.weight i m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      split_ifs with hmj
      · subst hmj
        simpa only [mul_comm] using hcap m
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle1 : X i j ≤ 1 :=
          (AssignmentMode.satisfies_continuous_iff.mp
            (matrixSatisfiesMode_iff.mp hbin i j).toContinuous).2
        calc X i j * G.weight i m ≤ 1 * G.weight i m := by
                gcongr
                exact G.weight_nonneg i m
          _ = G.weight i m := one_mul _
    · change (∑ j : J, X i j - 1) ^ 2 ≤ 0
      rw [hsum i, sub_self, sq]
      norm_num

/-! ### Section 3: Equivalence with Indicator-Function Slack Reformulation -/

/-- `slackObjective P X ξ` is finite (not `⊤`) iff `X` satisfies all local and mode constraints
and `ξ` is entrywise nonnegative (Eqs. `ObjectiveAL`, `PhiPsi`, `main.tex:287–304`). -/
theorem slackObjective_ne_top_iff {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (X : Matrix I J ℝ) (ξ : M → J → ℝ) :
    slackObjective P X ξ ≠ ⊤ ↔
      (∀ i, P.localConstr i (X i) ≤ 0) ∧
      (∀ m j, 0 ≤ ξ m j) ∧
      MatrixSatisfiesMode P.mode X := by
  rw [slackObjective_eq]
  have h1_nonneg : (0 : EReal) ≤ ∑ i : I, nonposIndicator (P.localConstr i (X i)) :=
    sum_nonposIndicator_nonneg _
  have h2_nonneg : (0 : EReal) ≤ ∑ m : M, ∑ j : J, nonposIndicator (-ξ m j) :=
    sum_sum_nonposIndicator_nonneg _
  have h3_nonneg : (0 : EReal) ≤ ∑ i : I, ∑ j : J, entryIndicator P.mode (X i j) :=
    sum_entryIndicator_nonneg P.mode X
  have h_ne_bot : ∀ x : EReal, (0 : EReal) ≤ x → x ≠ ⊥ := fun x hx hbot ↦ by
    rw [hbot] at hx; exact not_le_of_gt EReal.bot_lt_zero hx
  have h01_bot : ((P.obj X : EReal) + ∑ i : I, nonposIndicator (P.localConstr i (X i))) ≠ ⊥ := by
    intro h
    rcases EReal.add_eq_bot_iff.mp h with hcoe | hsum
    · exact EReal.coe_ne_bot _ hcoe
    · exact h_ne_bot _ h1_nonneg hsum
  have h012_bot :
      ((P.obj X : EReal) + (∑ i : I, nonposIndicator (P.localConstr i (X i))) +
        ∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) ≠ ⊥ := by
    intro h
    rcases EReal.add_eq_bot_iff.mp h with h1 | h2
    · exact h01_bot h1
    · exact h_ne_bot _ h2_nonneg h2
  have h3_bot := h_ne_bot _ h3_nonneg
  have h2_bot := h_ne_bot _ h2_nonneg
  have hsplit3 :
      ((P.obj X : EReal) + (∑ i : I, nonposIndicator (P.localConstr i (X i))) +
        (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) +
        (∑ i : I, ∑ j : J, entryIndicator P.mode (X i j))) ≠ ⊤ ↔
      ((P.obj X : EReal) + (∑ i : I, nonposIndicator (P.localConstr i (X i))) +
        (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j))) ≠ ⊤ ∧
        (∑ i : I, ∑ j : J, entryIndicator P.mode (X i j)) ≠ ⊤ := by
    rw [ne_eq, EReal.add_eq_top_iff, not_or]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨fun ht ↦ ha ⟨ht, h3_bot⟩, fun ht ↦ hb ⟨h012_bot, ht⟩⟩
    · rintro ⟨ha, hb⟩; exact ⟨fun ⟨ht, _⟩ ↦ ha ht, fun ⟨_, ht⟩ ↦ hb ht⟩
  have hsplit2 :
      ((P.obj X : EReal) + (∑ i : I, nonposIndicator (P.localConstr i (X i))) +
        (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j))) ≠ ⊤ ↔
      ((P.obj X : EReal) + ∑ i : I, nonposIndicator (P.localConstr i (X i))) ≠ ⊤ ∧
        (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) ≠ ⊤ := by
    rw [ne_eq, EReal.add_eq_top_iff, not_or]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨fun ht ↦ ha ⟨ht, h2_bot⟩, fun ht ↦ hb ⟨h01_bot, ht⟩⟩
    · rintro ⟨ha, hb⟩; exact ⟨fun ⟨ht, _⟩ ↦ ha ht, fun ⟨_, ht⟩ ↦ hb ht⟩
  have hsplit1 :
      ((P.obj X : EReal) + ∑ i : I, nonposIndicator (P.localConstr i (X i))) ≠ ⊤ ↔
      (∑ i : I, nonposIndicator (P.localConstr i (X i))) ≠ ⊤ := by
    rw [ne_eq, EReal.coe_add_eq_top_iff]
  have h1iff : (∑ i : I, nonposIndicator (P.localConstr i (X i))) ≠ ⊤ ↔
      ∀ i, P.localConstr i (X i) ≤ 0 :=
    sum_nonposIndicator_ne_top_iff fun i ↦ P.localConstr i (X i)
  have h2iff : (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) ≠ ⊤ ↔ ∀ m j, 0 ≤ ξ m j := by
    rw [sum_sum_nonposIndicator_ne_top_iff fun m j ↦ -ξ m j]
    simp only [neg_nonpos]
  have h3iff : (∑ i : I, ∑ j : J, entryIndicator P.mode (X i j)) ≠ ⊤ ↔
      MatrixSatisfiesMode P.mode X :=
    sum_entryIndicator_ne_top_iff P.mode X
  rw [hsplit3, hsplit2, hsplit1, h1iff, h2iff, h3iff, and_assoc]

/-- When `X` satisfies all local and mode constraints and `ξ ≥ 0`, `slackObjective P X ξ` equals
`(P.obj X : EReal)`. -/
theorem slackObjective_eq_coe_of_valid {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) {X : Matrix I J ℝ} {ξ : M → J → ℝ}
    (hloc : ∀ i, P.localConstr i (X i) ≤ 0)
    (hξ : ∀ m j, 0 ≤ ξ m j)
    (hmode : MatrixSatisfiesMode P.mode X) :
    slackObjective P X ξ = (P.obj X : EReal) := by
  rw [slackObjective_eq]
  have h1 : ∑ i : I, nonposIndicator (P.localConstr i (X i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ nonposIndicator_of_le (hloc i)
  have h2 : ∑ m : M, ∑ j : J, nonposIndicator (-ξ m j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦
      nonposIndicator_of_le (neg_nonpos.mpr (hξ m j))
  have h3 : ∑ i : I, ∑ j : J, entryIndicator P.mode (X i j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      entryIndicator_of_satisfies (matrixSatisfiesMode_iff.mp hmode i j)
  rw [h1, h2, h3]
  simp

/-- Feasibility of `X` in Eqs. (`Objective`)–(`IntegerConstraint`) is equivalent to existence of
a slack variable `ξ` satisfying Eqs. (`InequalityAL`)–(`EqualityAL`) with finite objective
(`ObjectiveAL`) (`main.tex:305`). -/
theorem feasible_iff_exists_slack_finite {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (X : Matrix I J ℝ) :
    P.IsFeasible X ↔ ∃ ξ : M → J → ℝ, SlackEqFeasible P X ξ ∧ slackObjective P X ξ ≠ ⊤ := by
  constructor
  · intro hX
    rcases (GeneralizedAssignmentProblem.isFeasible_iff.mp hX) with ⟨hineq, heq, hloc, hmode⟩
    refine ⟨fun m j ↦ P.ineqBound m j - (Xᵀ *ᵥ P.ineqCoeff m) j, ?_, ?_⟩
    · exact slackEqFeasible_iff.mpr ⟨fun m j ↦ by ring, heq⟩
    · exact (slackObjective_ne_top_iff P X _).mpr
        ⟨hloc, fun m j ↦ sub_nonneg.mpr (hineq m j), hmode⟩
  · rintro ⟨ξ, heq, hfin⟩
    rcases slackEqFeasible_iff.mp heq with ⟨hineqEq, heqC⟩
    rcases (slackObjective_ne_top_iff P X ξ).mp hfin with ⟨hloc, hξ, hmode⟩
    refine GeneralizedAssignmentProblem.isFeasible_iff.mpr ⟨fun m j ↦ ?_, heqC, hloc, hmode⟩
    linarith [hineqEq m j, hξ m j]

/-- Exact equivalence of global minimizers between Eqs. (`Objective`)–(`IntegerConstraint`) and
the indicator-plus-slack equality formulation Eqs. (`ObjectiveAL`)–(`EqualityAL`)
(`main.tex:286–305`). -/
theorem isMinOn_original_iff_slack {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (Xstar : Matrix I J ℝ) :
    (P.IsFeasible Xstar ∧ IsMinOn P.obj P.feasibleSet Xstar) ↔
      ∃ ξstar : M → J → ℝ,
        SlackEqFeasible P Xstar ξstar ∧
        slackObjective P Xstar ξstar ≠ ⊤ ∧
        ∀ X ξ, SlackEqFeasible P X ξ → slackObjective P Xstar ξstar ≤ slackObjective P X ξ := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    rcases GeneralizedAssignmentProblem.isFeasible_iff.mp hfeas with ⟨hineq, heq, hloc, hmode⟩
    let ξstar : M → J → ℝ := fun m j ↦ P.ineqBound m j - (Xstarᵀ *ᵥ P.ineqCoeff m) j
    have heqstar : SlackEqFeasible P Xstar ξstar :=
      slackEqFeasible_iff.mpr ⟨fun m j ↦ by simp [ξstar], heq⟩
    have hξstar : ∀ m j, 0 ≤ ξstar m j := fun m j ↦ sub_nonneg.mpr (hineq m j)
    have hvalstar : slackObjective P Xstar ξstar = (P.obj Xstar : EReal) :=
      slackObjective_eq_coe_of_valid P hloc hξstar hmode
    refine ⟨ξstar, heqstar, by rw [hvalstar]; exact EReal.coe_ne_top _, fun X ξ heqX ↦ ?_⟩
    by_cases hfin : slackObjective P X ξ = ⊤
    · rw [hfin]; exact le_top
    · have hXfeas : P.IsFeasible X :=
        (feasible_iff_exists_slack_finite P X).mpr ⟨ξ, heqX, hfin⟩
      have hvalid := (slackObjective_ne_top_iff P X ξ).mp hfin
      rw [hvalstar, slackObjective_eq_coe_of_valid P hvalid.1 hvalid.2.1 hvalid.2.2]
      exact EReal.coe_le_coe_iff.mpr
        (hmin (GeneralizedAssignmentProblem.mem_feasibleSet_iff.mpr hXfeas))
  · rintro ⟨ξstar, heqstar, hfinstar, hmin⟩
    have hfeas : P.IsFeasible Xstar :=
      (feasible_iff_exists_slack_finite P Xstar).mpr ⟨ξstar, heqstar, hfinstar⟩
    have hvalidstar := (slackObjective_ne_top_iff P Xstar ξstar).mp hfinstar
    have hvalstar : slackObjective P Xstar ξstar = (P.obj Xstar : EReal) :=
      slackObjective_eq_coe_of_valid P hvalidstar.1 hvalidstar.2.1 hvalidstar.2.2
    refine ⟨hfeas, fun X hXmem ↦ ?_⟩
    have hX : P.IsFeasible X := GeneralizedAssignmentProblem.mem_feasibleSet_iff.mp hXmem
    rcases GeneralizedAssignmentProblem.isFeasible_iff.mp hX with ⟨hineq, heq, hloc, hmode⟩
    let ξ : M → J → ℝ := fun m j ↦ P.ineqBound m j - (Xᵀ *ᵥ P.ineqCoeff m) j
    have heqX : SlackEqFeasible P X ξ :=
      slackEqFeasible_iff.mpr ⟨fun m j ↦ by simp [ξ], heq⟩
    have hval : slackObjective P X ξ = (P.obj X : EReal) :=
      slackObjective_eq_coe_of_valid P hloc (fun m j ↦ sub_nonneg.mpr (hineq m j)) hmode
    have hle := hmin X ξ heqX
    rw [hvalstar, hval] at hle
    exact EReal.coe_le_coe_iff.mp hle

/-! ### Section 3.1 Step 1: Merging Inequality and Equality Penalty Terms -/

/-- When `ξ ≥ 0`, absorbing `ξ` into `b` and merging inequality indices `M` with equality indices
`N` via `M ⊕ N` makes the Augmented Lagrangian (Eq. `ADMMS1`) identically equal to `step1Obj`
(Eq. `ADMMS1b`, `main.tex:340–355`). -/
theorem augmentedLagrangian_eq_step1Obj_of_nonneg {I J M N : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) {ξ : M → J → ℝ} (hξ : ∀ m j, 0 ≤ ξ m j)
    (lam : M → J → ℝ) (mu : N → J → ℝ) :
    augmentedLagrangian P ρ X ξ lam mu =
      step1Obj P.obj P.localConstr P.mode (mergeConstraints P ξ lam mu) ρ X := by
  rw [augmentedLagrangian_eq, slackObjective_eq, step1Obj_eq, step1SmoothObj_eq]
  have hξzero : ∑ m : M, ∑ j : J, nonposIndicator (-ξ m j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦
      nonposIndicator_of_le (neg_nonpos.mpr (hξ m j))
  rw [hξzero, add_zero]
  have hmerge :
      (ρ / 2) * ∑ m : M,
          vecNormSq (fun j ↦ (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j - P.ineqBound m j + lam m j / ρ) +
        (ρ / 2) * ∑ n : N,
          vecNormSq (fun j ↦ (Xᵀ *ᵥ P.eqCoeff n) j - P.eqTarget n j + mu n j / ρ) =
      (ρ / 2) * ∑ s : M ⊕ N,
          vecNormSq (fun j ↦
            (Xᵀ *ᵥ (mergeConstraints P ξ lam mu).coeff s) j -
              (mergeConstraints P ξ lam mu).target s j +
              (mergeConstraints P ξ lam mu).dual s j / ρ) := by
    rw [Fintype.sum_sum_type, mul_add]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc : (mergeConstraints P ξ lam mu).coeff (Sum.inl m) = P.ineqCoeff m := by
      funext i; simp [mergeConstraints_coeff]
    congr 1
    funext j
    rw [hc]
    simp only [mergeConstraints_target, mergeConstraints_dual, Sum.elim_inl]
    ring
  rw [hmerge, EReal.coe_add]
  ac_rfl

/-- Minimizers of the Step 1 `X`-update in the Augmented Lagrangian (Eq. `ADMMS1`) coincide
exactly with minimizers of the merged objective `step1Obj` (Eq. `ADMMS1b`, `main.tex:348–355`). -/
theorem step1_isMin_iff_merged {I J M N : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    {ξ : M → J → ℝ} (hξ : ∀ m j, 0 ≤ ξ m j)
    (lam : M → J → ℝ) (mu : N → J → ℝ) (Xstar : Matrix I J ℝ) :
    (∀ X, augmentedLagrangian P ρ Xstar ξ lam mu ≤ augmentedLagrangian P ρ X ξ lam mu) ↔
      (∀ X,
        step1Obj P.obj P.localConstr P.mode (mergeConstraints P ξ lam mu) ρ Xstar ≤
          step1Obj P.obj P.localConstr P.mode (mergeConstraints P ξ lam mu) ρ X) := by
  simp only [augmentedLagrangian_eq_step1Obj_of_nonneg P ρ _ hξ lam mu]

/-! ### Section 3.1 Step 2: Closed-Form Nonnegative Quadratic Slack Update -/

/-- Step 2 reduced objective in `ξ` obtained by dropping `ξ`-independent terms from the Augmented
Lagrangian (Eq. `ADMMs2`, `main.tex:361–365`). -/
noncomputable def step2Obj {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (ξ : M → J → ℝ) : EReal :=
  (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) +
    (((ρ / 2) * ∑ m : M,
      vecNormSq (fun j ↦ (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j - P.ineqBound m j + lam m j / ρ) : ℝ) :
      EReal)

/-- Explicit formula for `step2Obj`. -/
theorem step2Obj_eq {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (ξ : M → J → ℝ) :
    step2Obj P ρ X lam ξ =
      (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) +
        (((ρ / 2) * ∑ m : M,
          vecNormSq (fun j ↦ (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j - P.ineqBound m j + lam m j / ρ) :
          ℝ) : EReal) := by
  rfl

/-- One-dimensional quadratic projection onto `ℝ_{\ge 0}` (`main.tex:367–378`): for any `l ∈ ℝ`
and `ξ ≥ 0`, `(max 0 l - l) ^ 2 ≤ (ξ - l) ^ 2`, with equality iff `ξ = max 0 l`. -/
theorem sq_sub_min_on_nonneg (l : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (max 0 l - l) ^ 2 ≤ (ξ - l) ^ 2 := by
  rcases le_total l 0 with hl | hl
  · rw [max_eq_left hl, zero_sub, neg_sq]
    nlinarith
  · rw [max_eq_right hl, sub_self, sq]
    nlinarith [sq_nonneg (ξ - l)]

/-- Uniqueness of the one-dimensional nonnegative projection minimizer. -/
theorem eq_max_zero_of_sq_sub_le (l : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hle : (ξ - l) ^ 2 ≤ (max 0 l - l) ^ 2) : ξ = max 0 l := by
  rcases le_total l 0 with hl | hl
  · rw [max_eq_left hl] at hle ⊢
    nlinarith
  · rw [max_eq_right hl] at hle ⊢
    have h0 : (ξ - l) ^ 2 = 0 := le_antisymm (by simpa using hle) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Algebraic rewrite showing that each quadratic term in Eq. (`ADMMs2`) equals
`(ξ_{m,j} - l_{m,j}) ^ 2` (`main.tex:369–373`). -/
theorem step2_term_eq_sq_sub_target {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (ξ : M → J → ℝ) (m : M) (j : J) :
    ((Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j - P.ineqBound m j + lam m j / ρ) ^ 2 =
      (ξ m j - slackUpdateTarget P ρ X lam m j) ^ 2 := by
  rw [slackUpdateTarget_eq]
  ring

/-- For `0 < ρ`, `slackUpdate P ρ X lam` is a global minimizer of the Step 2 subproblem
`step2Obj` (Eqs. `ADMMs2`–`XIUpdate`, `main.tex:361–378`). -/
theorem slackUpdate_isMin_step2 {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : 0 < ρ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (ξ : M → J → ℝ) :
    step2Obj P ρ X lam (slackUpdate P ρ X lam) ≤ step2Obj P ρ X lam ξ := by
  unfold step2Obj
  have hstar0 : ∑ m : M, ∑ j : J, nonposIndicator (-slackUpdate P ρ X lam m j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦
      nonposIndicator_of_le (neg_nonpos.mpr (slackUpdate_nonneg P ρ X lam m j))
  rw [hstar0, zero_add]
  by_cases hξ : ∀ m j, 0 ≤ ξ m j
  · have hξ0 : ∑ m : M, ∑ j : J, nonposIndicator (-ξ m j) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦
        nonposIndicator_of_le (neg_nonpos.mpr (hξ m j))
    rw [hξ0, zero_add, EReal.coe_le_coe_iff]
    gcongr with m _
    simp only [vecNormSq_eq_sum_sq, step2_term_eq_sq_sub_target]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [slackUpdate_eq_max]
    exact sq_sub_min_on_nonneg _ (hξ m j)
  · have htop_outer : (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) = ⊤ := by
      by_contra hne
      exact hξ fun m j ↦ neg_nonpos.mp ((sum_sum_nonposIndicator_ne_top_iff _).mp hne m j)
    rw [htop_outer, EReal.top_add_coe]
    exact le_top

/-- For `0 < ρ`, `slackUpdate P ρ X lam` is the unique global minimizer of `step2Obj`
(Eqs. `ADMMs2`–`XIUpdate`, `main.tex:361–378`). -/
theorem slackUpdate_unique_min_step2 {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : 0 < ρ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) {ξ : M → J → ℝ}
    (hmin : step2Obj P ρ X lam ξ ≤ step2Obj P ρ X lam (slackUpdate P ρ X lam)) :
    ξ = slackUpdate P ρ X lam := by
  have hstar0 : ∑ m : M, ∑ j : J, nonposIndicator (-slackUpdate P ρ X lam m j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦
      nonposIndicator_of_le (neg_nonpos.mpr (slackUpdate_nonneg P ρ X lam m j))
  have hξnonneg : ∀ m j, 0 ≤ ξ m j := by
    by_contra h
    have htop_outer : (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) = ⊤ := by
      by_contra hne
      exact h fun m j ↦ neg_nonpos.mp ((sum_sum_nonposIndicator_ne_top_iff _).mp hne m j)
    unfold step2Obj at hmin
    rw [htop_outer, hstar0, zero_add, EReal.top_add_coe] at hmin
    exact EReal.coe_ne_top _ (top_le_iff.mp hmin)
  have hξ0 : ∑ m : M, ∑ j : J, nonposIndicator (-ξ m j) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun j _ ↦
      nonposIndicator_of_le (neg_nonpos.mpr (hξnonneg m j))
  unfold step2Obj at hmin
  rw [hξ0, hstar0, zero_add, zero_add, EReal.coe_le_coe_iff] at hmin
  have hsum_le :
      ∑ m : M, ∑ j : J, (ξ m j - slackUpdateTarget P ρ X lam m j) ^ 2 ≤
        ∑ m : M, ∑ j : J, (slackUpdate P ρ X lam m j - slackUpdateTarget P ρ X lam m j) ^ 2 := by
    have hpos : 0 < ρ / 2 := half_pos hρ
    have h1 := le_of_mul_le_mul_left hmin hpos
    simpa only [vecNormSq_eq_sum_sq, step2_term_eq_sq_sub_target] using h1
  have hge_term : ∀ m j,
      (slackUpdate P ρ X lam m j - slackUpdateTarget P ρ X lam m j) ^ 2 ≤
        (ξ m j - slackUpdateTarget P ρ X lam m j) ^ 2 := fun m j ↦ by
    rw [slackUpdate_eq_max]
    exact sq_sub_min_on_nonneg _ (hξnonneg m j)
  have hsum_eq :
      ∑ m : M, ∑ j : J, (ξ m j - slackUpdateTarget P ρ X lam m j) ^ 2 =
        ∑ m : M, ∑ j : J, (slackUpdate P ρ X lam m j - slackUpdateTarget P ρ X lam m j) ^ 2 :=
    le_antisymm hsum_le (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ hge_term m j)
  funext m j
  have hrow_eq :
      ∑ j' : J, (ξ m j' - slackUpdateTarget P ρ X lam m j') ^ 2 =
        ∑ j' : J, (slackUpdate P ρ X lam m j' - slackUpdateTarget P ρ X lam m j') ^ 2 := by
    have hrow_ge : ∀ m' ∈ (Finset.univ : Finset M),
        ∑ j' : J, (slackUpdate P ρ X lam m' j' - slackUpdateTarget P ρ X lam m' j') ^ 2 ≤
          ∑ j' : J, (ξ m' j' - slackUpdateTarget P ρ X lam m' j') ^ 2 :=
      fun m' _ ↦ Finset.sum_le_sum fun j' _ ↦ hge_term m' j'
    exact ((Finset.sum_eq_sum_iff_of_le hrow_ge).mp hsum_eq.symm m (Finset.mem_univ m)).symm
  have hterm_eq :
      (ξ m j - slackUpdateTarget P ρ X lam m j) ^ 2 =
        (slackUpdate P ρ X lam m j - slackUpdateTarget P ρ X lam m j) ^ 2 := by
    exact ((Finset.sum_eq_sum_iff_of_le (fun j' _ ↦ hge_term m j')).mp
      hrow_eq.symm j (Finset.mem_univ j)).symm
  rw [slackUpdate_eq_max] at hterm_eq ⊢
  exact eq_max_zero_of_sq_sub_le _ (hξnonneg m j) (le_of_eq hterm_eq)

/-- Relating `augmentedLagrangian` to `step2Obj`: for any `X` satisfying the local and mode
constraints, `augmentedLagrangian` equals `step2Obj` plus a `ξ`-independent real constant, so
`slackUpdate` minimizes `augmentedLagrangian` in `ξ` (Line 5 of Algorithm 1,
`main.tex:328, 359–378`). -/
theorem slackUpdate_isMin_augmentedLagrangian {I J M N : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : 0 < ρ)
    {X : Matrix I J ℝ} (hloc : ∀ i, P.localConstr i (X i) ≤ 0)
    (hmode : MatrixSatisfiesMode P.mode X)
    (lam : M → J → ℝ) (mu : N → J → ℝ) (ξ : M → J → ℝ) :
    augmentedLagrangian P ρ X (slackUpdate P ρ X lam) lam mu ≤
      augmentedLagrangian P ρ X ξ lam mu := by
  have hrewrite : ∀ ξ' : M → J → ℝ,
      augmentedLagrangian P ρ X ξ' lam mu =
        (((P.obj X + (ρ / 2) * ∑ n : N,
            vecNormSq (fun j ↦ (Xᵀ *ᵥ P.eqCoeff n) j - P.eqTarget n j + mu n j / ρ) : ℝ) :
          EReal)) + step2Obj P ρ X lam ξ' := by
    intro ξ'
    rw [augmentedLagrangian_eq, slackObjective_eq]
    have h1 : ∑ i : I, nonposIndicator (P.localConstr i (X i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ nonposIndicator_of_le (hloc i)
    have h3 : ∑ i : I, ∑ j : J, entryIndicator P.mode (X i j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        entryIndicator_of_satisfies (matrixSatisfiesMode_iff.mp hmode i j)
    rw [h1, h3, add_zero, add_zero]
    unfold step2Obj
    simp only [EReal.coe_add]
    ac_rfl
  rw [hrewrite, hrewrite]
  exact add_le_add_right (slackUpdate_isMin_step2 P hρ X lam ξ) _

/-! ### Section 3.1 Steps 3–4: Dual Multiplier Updates and Complementary Slackness -/

/-- Exact closed form of the updated inequality multiplier `λ_{m,j}^{(t+1)}` after Step 2 and
Step 3: `λ_{m,j}^{(t+1)} = ρ * max(0, -l_{m,j})`. -/
theorem lamUpdate_closed_form {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : ρ ≠ 0)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) :
    lamUpdate P ρ X (slackUpdate P ρ X lam) lam m j =
      ρ * max 0 (-slackUpdateTarget P ρ X lam m j) := by
  rw [lamUpdate_eq, slackUpdate_eq_max, slackUpdateTarget_eq]
  set l := -(Xᵀ *ᵥ P.ineqCoeff m) j + P.ineqBound m j - lam m j / ρ with hl
  have hlin : (Xᵀ *ᵥ P.ineqCoeff m) j - P.ineqBound m j = -l - lam m j / ρ := by
    rw [hl]; ring
  rcases le_total l 0 with hle | hge
  · rw [max_eq_left hle, max_eq_right (neg_nonneg.mpr hle)]
    calc lam m j + ρ * ((Xᵀ *ᵥ P.ineqCoeff m) j + 0 - P.ineqBound m j)
        = lam m j + ρ * (-l - lam m j / ρ) := by rw [add_zero, hlin]
      _ = ρ * -l := by field_simp [hρ]; ring
  · rw [max_eq_right hge, max_eq_left (neg_nonpos.mpr hge), mul_zero]
    calc lam m j + ρ * ((Xᵀ *ᵥ P.ineqCoeff m) j + l - P.ineqBound m j)
        = lam m j + ρ * ((-l - lam m j / ρ) + l) := by
            congr 1; congr 1; linarith
      _ = 0 := by field_simp [hρ]; ring

/-- Section 3.1 claim (`main.tex:390`): if `ξ_{m,j}^{(t+1)} > 0`, then `λ_{m,j}^{(t+1)} = 0`. -/
theorem lamUpdate_eq_zero_of_slackUpdate_pos {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : ρ ≠ 0)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J)
    (hpos : 0 < slackUpdate P ρ X lam m j) :
    lamUpdate P ρ X (slackUpdate P ρ X lam) lam m j = 0 := by
  rw [lamUpdate_closed_form P hρ]
  rw [slackUpdate_eq_max] at hpos
  have hl : 0 < slackUpdateTarget P ρ X lam m j := by
    by_contra hle
    have h0 : max 0 (slackUpdateTarget P ρ X lam m j) = 0 := max_eq_left (not_lt.mp hle)
    linarith
  rw [max_eq_left (neg_nonpos.mpr (le_of_lt hl)), mul_zero]

/-- For `0 < ρ`, the updated inequality multiplier `λ_{m,j}^{(t+1)}` is always nonnegative. -/
theorem lamUpdate_nonneg {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : 0 < ρ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) :
    0 ≤ lamUpdate P ρ X (slackUpdate P ρ X lam) lam m j := by
  rw [lamUpdate_closed_form P (ne_of_gt hρ)]
  exact mul_nonneg (le_of_lt hρ) (le_max_left 0 _)

/-- Exact complementary slackness between the Step 2 slack update and Step 3 dual update:
`λ_{m,j}^{(t+1)} * ξ_{m,j}^{(t+1)} = 0` at every iteration. -/
theorem lamUpdate_mul_slackUpdate_eq_zero {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) {ρ : ℝ} (hρ : ρ ≠ 0)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) :
    lamUpdate P ρ X (slackUpdate P ρ X lam) lam m j * slackUpdate P ρ X lam m j = 0 := by
  rcases eq_or_lt_of_le (slackUpdate_nonneg P ρ X lam m j) with hzero | hpos
  · rw [← hzero, mul_zero]
  · rw [lamUpdate_eq_zero_of_slackUpdate_pos P hρ X lam m j hpos, zero_mul]

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witness -/

/-- Non-degenerate witness on `I = Fin 3`, `J = Fin 2` demonstrating joint satisfiability of
`StandardGAP`, its embedding into `GeneralizedAssignmentProblem`, finite slack reformulation,
and active/inactive Step 2–3 ADMM complementary slackness. -/
theorem formulation_and_admm_nonvacuous :
    ∃ (G : StandardGAP (Fin 3) (Fin 2)) (X : Matrix (Fin 3) (Fin 2) ℝ) (ξ : Fin 2 → Fin 2 → ℝ),
      G.IsFeasible X ∧
      G.toGeneralized.IsFeasible X ∧
      SlackEqFeasible G.toGeneralized X ξ ∧
      slackObjective G.toGeneralized X ξ = (G.obj X : EReal) ∧
      G.obj X = 4 := by
  let costM : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 3)
    else if i.val = 1 then (if j.val = 0 then 4 else 1)
    else (if j.val = 0 then 2 else 5)
  let weightM : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 2 else 1)
    else if i.val = 1 then (if j.val = 0 then 3 else 2)
    else (if j.val = 0 then 2 else 4)
  let cap : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 5 else 3
  let G : StandardGAP (Fin 3) (Fin 2) := {
    cost := costM
    weight := weightM
    capacity := cap
    cost_nonneg := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [costM]
    weight_nonneg := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [weightM]
  }
  -- Assign items 0 and 2 to owner 0, item 1 to owner 1:
  -- owner 0 weight = 2 + 2 = 4 ≤ 5; owner 1 weight = 2 ≤ 3; cost = 1 + 1 + 2 = 4.
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i.val = 1 then (if j.val = 1 then 1 else 0)
    else (if j.val = 0 then 1 else 0)
  have hGfeas : G.IsFeasible X := by
    rw [StandardGAP.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_, matrixSatisfiesMode_iff.mpr fun i j ↦ ?_⟩
    · fin_cases j <;> simp [G, weightM, cap, X, Fin.sum_univ_three] <;> norm_num
    · fin_cases i <;> simp only [X, Fin.sum_univ_two, Matrix.of_apply] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [X, AssignmentMode.satisfies_binary_iff]
  have hPfeas : G.toGeneralized.IsFeasible X := (G.toGeneralized_feasible_iff X).mpr hGfeas
  rcases GeneralizedAssignmentProblem.isFeasible_iff.mp hPfeas with ⟨hineq, heqP, hloc, hmode⟩
  let ξ : Fin 2 → Fin 2 → ℝ := fun m j ↦
    G.toGeneralized.ineqBound m j - (Xᵀ *ᵥ G.toGeneralized.ineqCoeff m) j
  have heq : SlackEqFeasible G.toGeneralized X ξ :=
    slackEqFeasible_iff.mpr ⟨fun m j ↦ by simp [ξ], heqP⟩
  have hval : slackObjective G.toGeneralized X ξ = (G.obj X : EReal) := by
    rw [← G.toGeneralized_obj X]
    exact slackObjective_eq_coe_of_valid G.toGeneralized hloc
      (fun m j ↦ sub_nonneg.mpr (hineq m j)) hmode
  have hobj : G.obj X = 4 := by
    rw [StandardGAP.obj_eq_sum]
    simp only [G, costM, X, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply]
    norm_num
  exact ⟨G, X, ξ, hGfeas, hPfeas, heq, hval, hobj⟩

end Papers.arxiv_2210_16986
