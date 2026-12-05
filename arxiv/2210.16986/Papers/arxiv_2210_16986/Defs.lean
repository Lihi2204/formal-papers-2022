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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Distributed Bregman ADMM on Generalized Assignment Problems

Formalizes the core mathematical structures and definitions from Jun Zhou, Feng Qi, Zhigang Hua,
Daohong Jian, Ziqi Liu, Hua Wu, Xingwen Zhang, and Shuang Yang, *"A Practical Distributed ADMM
Solver for Billion-Scale Generalized Assignment Problems"* (`arXiv:2210.16986`, Section 1.1,
Section 2.1, Section 3, and Section 3.1).

## Main definitions

* `Papers.arxiv_2210_16986.AssignmentMode`: binary (`{0, 1}`) vs. continuous (`[0, 1]`)
  decision-variable constraints (Eq. `IntegerConstraint`, `main.tex:229`).
* `Papers.arxiv_2210_16986.GeneralizedAssignmentProblem`: the generalized constrained
  assignment problem (Eqs. `Objective`–`IntegerConstraint`, `main.tex:224–230`).
* `Papers.arxiv_2210_16986.StandardGAP`: the classical Generalized Assignment Problem
  (Eqs. `ObjectiveGAP`–`IntegerConstraintGAP`, `main.tex:246–251`).
* `Papers.arxiv_2210_16986.nonposIndicator`, `Papers.arxiv_2210_16986.entryIndicator`:
  extended-real indicator functions `Φ` and `Ψ` (Eq. `PhiPsi`, `main.tex:293–303`).
* `Papers.arxiv_2210_16986.augmentedLagrangian`: the Augmented Lagrangian `L(X, ξ, λ, μ)`
  (Eq. `AugLag`, `main.tex:307–313`).
* `Papers.arxiv_2210_16986.ADMMState`, `Papers.arxiv_2210_16986.MergedConstraints`:
  state record for Algorithm 1 (`alg:ADMMAlgo`, `main.tex:320–334`) and merged linear
  constraints for Step 1 (Eq. `ADMMS1b`, `main.tex:349–355`).
-/

public section

namespace Papers.arxiv_2210_16986

open scoped Matrix

/-- Decision-variable integrality mode in Eq. (`IntegerConstraint`), `main.tex:229`:
either binary (`x_{i,j} ∈ {0, 1}`) or continuous relaxation (`0 ≤ x_{i,j} ≤ 1`). -/
inductive AssignmentMode : Type
  | binary
  | continuous
  deriving DecidableEq, Repr

/-- Entrywise domain constraint corresponding to `AssignmentMode` (Eq. `IntegerConstraint`,
`main.tex:229`). -/
def AssignmentMode.Satisfies : AssignmentMode → ℝ → Prop
  | .binary, x => x = 0 ∨ x = 1
  | .continuous, x => 0 ≤ x ∧ x ≤ 1

/-- Characterization of binary entry feasibility `x ∈ {0, 1}`. -/
theorem AssignmentMode.satisfies_binary_iff {x : ℝ} :
    AssignmentMode.binary.Satisfies x ↔ x = 0 ∨ x = 1 := by
  rfl

/-- Characterization of continuous-relaxation entry feasibility `0 ≤ x ≤ 1`. -/
theorem AssignmentMode.satisfies_continuous_iff {x : ℝ} :
    AssignmentMode.continuous.Satisfies x ↔ 0 ≤ x ∧ x ≤ 1 := by
  rfl

/-- Binary feasibility implies continuous-relaxation feasibility (`{0, 1} ⊆ [0, 1]`). -/
theorem AssignmentMode.Satisfies.toContinuous {x : ℝ}
    (hx : AssignmentMode.binary.Satisfies x) : AssignmentMode.continuous.Satisfies x := by
  rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

/-- Predicate stating that every entry of `X` satisfies the chosen `AssignmentMode`. -/
def MatrixSatisfiesMode {I J : Type*} (mode : AssignmentMode) (X : Matrix I J ℝ) : Prop :=
  ∀ i j, mode.Satisfies (X i j)

/-- Entrywise characterization of `MatrixSatisfiesMode`. -/
theorem matrixSatisfiesMode_iff {I J : Type*} {mode : AssignmentMode} {X : Matrix I J ℝ} :
    MatrixSatisfiesMode mode X ↔ ∀ i j, mode.Satisfies (X i j) := by
  rfl

/-- The continuous box `[0, 1]^{I × J}` on `Matrix I J ℝ`. -/
def unitBox (I J : Type*) : Set (Matrix I J ℝ) :=
  {X | ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1}

/-- Membership characterization for `unitBox`. -/
theorem mem_unitBox_iff {I J : Type*} {X : Matrix I J ℝ} :
    X ∈ unitBox I J ↔ ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1 := by
  rfl

/-- The nonnegative orthant `ℝ_{\ge 0}^{I × J}` on `Matrix I J ℝ`. -/
def nonnegMatrices (I J : Type*) : Set (Matrix I J ℝ) :=
  {X | ∀ i j, 0 ≤ X i j}

/-- Membership characterization for `nonnegMatrices`. -/
theorem mem_nonnegMatrices_iff {I J : Type*} {X : Matrix I J ℝ} :
    X ∈ nonnegMatrices I J ↔ ∀ i j, 0 ≤ X i j := by
  rfl

/-- The sub-simplex `{x ∈ ℝ^J | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}` used in Section 3.3
(`main.tex:447–448`). -/
def subSimplex (J : Type*) [Fintype J] : Set (J → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

/-- Membership characterization for `subSimplex`. -/
theorem mem_subSimplex_iff {J : Type*} [Fintype J] {x : J → ℝ} :
    x ∈ subSimplex J ↔ (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1 := by
  rfl

/-- The continuous box `[0, 1]^{I × J}` is convex. -/
theorem convex_unitBox (I J : Type*) : Convex ℝ (unitBox I J) := by
  intro X hX Y hY a b ha hb hab i j
  constructor
  · exact add_nonneg (mul_nonneg ha (hX i j).1) (mul_nonneg hb (hY i j).1)
  · calc a * X i j + b * Y i j ≤ a * 1 + b * 1 := by
          gcongr
          · exact (hX i j).2
          · exact (hY i j).2
      _ = 1 := by linarith

/-- The nonnegative orthant `ℝ_{\ge 0}^{I × J}` is convex. -/
theorem convex_nonnegMatrices (I J : Type*) : Convex ℝ (nonnegMatrices I J) := by
  intro X hX Y hY a b ha hb _ i j
  exact add_nonneg (mul_nonneg ha (hX i j)) (mul_nonneg hb (hY i j))

/-- The sub-simplex `{x ≥ 0 | ∑ j, x j ≤ 1}` is convex. -/
theorem convex_subSimplex (J : Type*) [Fintype J] : Convex ℝ (subSimplex J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  calc ∑ j, (a * x j + b * y j)
      = a * ∑ j, x j + b * ∑ j, y j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hx.2
          · exact hy.2
    _ = 1 := by linarith

/-- Every vector in `subSimplex J` has all coordinates in `[0, 1]`. -/
theorem mem_subSimplex_le_one {J : Type*} [Fintype J] {x : J → ℝ}
    (hx : x ∈ subSimplex J) (j : J) : x j ≤ 1 := by
  have hle : x j ≤ ∑ k, x k :=
    Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ j)
  exact hle.trans hx.2

/-- Generalized constrained assignment problem (Eqs. `Objective`–`IntegerConstraint`,
`main.tex:224–230`): assign items `I` to owners `J` subject to `M` feature inequality constraints
`Xᵀ u_m ≤ b_m`, `N` feature equality constraints `Xᵀ v_n = c_n`, per-item constraints
`h_i(x_i) ≤ 0`, and entrywise domain constraints (`mode`). -/
structure GeneralizedAssignmentProblem (I J M N : Type*) where
  /-- Objective function `f : ℝ^{I × J} → ℝ` (Eq. `Objective`). -/
  obj : Matrix I J ℝ → ℝ
  /-- Inequality constraint item-feature vectors `u_m ∈ ℝ^I` (Eq. `Inequality`). -/
  ineqCoeff : M → I → ℝ
  /-- Inequality constraint owner bounds `b_m ∈ ℝ^J` (Eq. `Inequality`). -/
  ineqBound : M → J → ℝ
  /-- Equality constraint item-feature vectors `v_n ∈ ℝ^I` (Eq. `Equality`). -/
  eqCoeff : N → I → ℝ
  /-- Equality constraint owner targets `c_n ∈ ℝ^J` (Eq. `Equality`). -/
  eqTarget : N → J → ℝ
  /-- Per-item local constraint functions `h_i : ℝ^J → ℝ` (Eq. `LocalConstraint`). -/
  localConstr : I → (J → ℝ) → ℝ
  /-- Integrality mode: binary `{0, 1}` or continuous `[0, 1]` (Eq. `IntegerConstraint`). -/
  mode : AssignmentMode

/-- Feasibility predicate for `GeneralizedAssignmentProblem` (Eqs. `Inequality`–`IntegerConstraint`,
`main.tex:226–229`). -/
def GeneralizedAssignmentProblem.IsFeasible {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (X : Matrix I J ℝ) : Prop :=
  (∀ m j, (Xᵀ *ᵥ P.ineqCoeff m) j ≤ P.ineqBound m j) ∧
  (∀ n j, (Xᵀ *ᵥ P.eqCoeff n) j = P.eqTarget n j) ∧
  (∀ i, P.localConstr i (X i) ≤ 0) ∧
  MatrixSatisfiesMode P.mode X

/-- Characterization of feasibility for `GeneralizedAssignmentProblem`. -/
theorem GeneralizedAssignmentProblem.isFeasible_iff {I J M N : Type*} [Fintype I]
    {P : GeneralizedAssignmentProblem I J M N} {X : Matrix I J ℝ} :
    P.IsFeasible X ↔
      (∀ m j, (Xᵀ *ᵥ P.ineqCoeff m) j ≤ P.ineqBound m j) ∧
      (∀ n j, (Xᵀ *ᵥ P.eqCoeff n) j = P.eqTarget n j) ∧
      (∀ i, P.localConstr i (X i) ≤ 0) ∧
      MatrixSatisfiesMode P.mode X := by
  rfl

/-- Feasible set of a `GeneralizedAssignmentProblem`. -/
def GeneralizedAssignmentProblem.feasibleSet {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) : Set (Matrix I J ℝ) :=
  {X | P.IsFeasible X}

/-- Membership characterization for `GeneralizedAssignmentProblem.feasibleSet`. -/
theorem GeneralizedAssignmentProblem.mem_feasibleSet_iff {I J M N : Type*} [Fintype I]
    {P : GeneralizedAssignmentProblem I J M N} {X : Matrix I J ℝ} :
    X ∈ P.feasibleSet ↔ P.IsFeasible X := by
  rfl

/-- Continuous relaxation of a `GeneralizedAssignmentProblem`, replacing binary constraints with
`0 ≤ X i j ≤ 1`. -/
@[expose, simps]
def GeneralizedAssignmentProblem.relax {I J M N : Type*}
    (P : GeneralizedAssignmentProblem I J M N) : GeneralizedAssignmentProblem I J M N :=
  { P with mode := .continuous }

/-- Any binary-feasible solution is feasible for the continuous relaxation. -/
theorem GeneralizedAssignmentProblem.IsFeasible.toRelax {I J M N : Type*} [Fintype I]
    {P : GeneralizedAssignmentProblem I J M N} {X : Matrix I J ℝ}
    (hX : P.IsFeasible X) : P.relax.IsFeasible X := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun i j ↦ ?_⟩
  cases hmode : P.mode with
  | binary =>
      have h := hX.2.2.2 i j
      rw [hmode] at h
      exact h.toContinuous
  | continuous =>
      have h := hX.2.2.2 i j
      rw [hmode] at h
      exact h

/-- Classical Generalized Assignment Problem (Eqs. `ObjectiveGAP`–`IntegerConstraintGAP`,
`main.tex:246–252`): minimize `∑ i, ∑ j, cost i j * X i j` subject to owner capacities
`∑ i, weight i j * X i j ≤ capacity j`, assignment constraints `∑ j, X i j = 1`, and
`X i j ∈ {0, 1}`. -/
structure StandardGAP (I J : Type*) where
  /-- Assignment cost matrix `p_{ij} ≥ 0` (Eq. `ObjectiveGAP`). -/
  cost : Matrix I J ℝ
  /-- Capacity consumption matrix `q_{ij} ≥ 0` (Eq. `InequalityGAP`). -/
  weight : Matrix I J ℝ
  /-- Owner capacity vector `r_j` (Eq. `InequalityGAP`). -/
  capacity : J → ℝ
  /-- Nonnegativity of assignment costs (`main.tex:252`). -/
  cost_nonneg : ∀ i j, 0 ≤ cost i j
  /-- Nonnegativity of capacity consumptions (`main.tex:252`). -/
  weight_nonneg : ∀ i j, 0 ≤ weight i j

/-- Linear objective `∑ i, ∑ j, p_{ij} x_{ij}` of `StandardGAP` (Eq. `ObjectiveGAP`). -/
def StandardGAP.obj {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) (X : Matrix I J ℝ) : ℝ :=
  ∑ i, ∑ j, G.cost i j * X i j

/-- Explicit sum formula for `StandardGAP.obj`. -/
theorem StandardGAP.obj_eq_sum {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) (X : Matrix I J ℝ) :
    G.obj X = ∑ i, ∑ j, G.cost i j * X i j := by
  rfl

/-- Feasibility predicate for `StandardGAP` (Eqs. `InequalityGAP`–`IntegerConstraintGAP`). -/
def StandardGAP.IsFeasible {I J : Type*} [Fintype I] [Fintype J]
    (G : StandardGAP I J) (X : Matrix I J ℝ) : Prop :=
  (∀ j, ∑ i, G.weight i j * X i j ≤ G.capacity j) ∧
  (∀ i, ∑ j, X i j = 1) ∧
  MatrixSatisfiesMode .binary X

/-- Characterization of feasibility for `StandardGAP`. -/
theorem StandardGAP.isFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    {G : StandardGAP I J} {X : Matrix I J ℝ} :
    G.IsFeasible X ↔
      (∀ j, ∑ i, G.weight i j * X i j ≤ G.capacity j) ∧
      (∀ i, ∑ j, X i j = 1) ∧
      MatrixSatisfiesMode .binary X := by
  rfl

/-- Indicator function `Φ(y)` equal to `0` if `y ≤ 0` and `+∞` if `y > 0`
(Eq. `PhiPsi`, `main.tex:293–297`). -/
noncomputable def nonposIndicator (y : ℝ) : EReal :=
  if y ≤ 0 then 0 else ⊤

/-- Indicator function `Ψ(y)` equal to `0` if `y` satisfies `mode` and `+∞` otherwise
(Eq. `PhiPsi`, `main.tex:298–302`). -/
noncomputable def entryIndicator (mode : AssignmentMode) (y : ℝ) : EReal :=
  by
    classical
    exact if mode.Satisfies y then 0 else ⊤

/-- `nonposIndicator y = 0` whenever `y ≤ 0`. -/
theorem nonposIndicator_of_le {y : ℝ} (hy : y ≤ 0) : nonposIndicator y = 0 := by
  simp [nonposIndicator, hy]

/-- `nonposIndicator y = ⊤` whenever `0 < y`. -/
theorem nonposIndicator_of_pos {y : ℝ} (hy : 0 < y) : nonposIndicator y = ⊤ := by
  simp [nonposIndicator, not_le.mpr hy]

/-- `nonposIndicator y` takes values in `{0, ⊤}`. -/
theorem nonposIndicator_eq_zero_or_top (y : ℝ) :
    nonposIndicator y = 0 ∨ nonposIndicator y = ⊤ := by
  by_cases hy : y ≤ 0
  · exact Or.inl (nonposIndicator_of_le hy)
  · exact Or.inr (nonposIndicator_of_pos (lt_of_not_ge hy))

/-- `nonposIndicator y = 0` iff `y ≤ 0`. -/
theorem nonposIndicator_eq_zero_iff {y : ℝ} : nonposIndicator y = 0 ↔ y ≤ 0 := by
  unfold nonposIndicator
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by simp), fun hy ↦ absurd hy h⟩

/-- `nonposIndicator y ≠ ⊤` iff `y ≤ 0`. -/
theorem nonposIndicator_ne_top_iff {y : ℝ} : nonposIndicator y ≠ ⊤ ↔ y ≤ 0 := by
  unfold nonposIndicator
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by simp⟩
  · exact ⟨fun ht ↦ absurd rfl ht, fun hy ↦ absurd hy h⟩

/-- `nonposIndicator y` is always nonnegative (`0` or `⊤`). -/
theorem nonposIndicator_nonneg (y : ℝ) : (0 : EReal) ≤ nonposIndicator y := by
  unfold nonposIndicator
  split_ifs <;> simp

/-- `entryIndicator mode y = 0` whenever `mode.Satisfies y`. -/
theorem entryIndicator_of_satisfies {mode : AssignmentMode} {y : ℝ}
    (hy : mode.Satisfies y) : entryIndicator mode y = 0 := by
  classical
  simp [entryIndicator, hy]

/-- `entryIndicator mode y = ⊤` whenever `¬ mode.Satisfies y`. -/
theorem entryIndicator_of_not_satisfies {mode : AssignmentMode} {y : ℝ}
    (hy : ¬ mode.Satisfies y) : entryIndicator mode y = ⊤ := by
  classical
  simp [entryIndicator, hy]

/-- `entryIndicator mode y` takes values in `{0, ⊤}`. -/
theorem entryIndicator_eq_zero_or_top (mode : AssignmentMode) (y : ℝ) :
    entryIndicator mode y = 0 ∨ entryIndicator mode y = ⊤ := by
  by_cases hy : mode.Satisfies y
  · exact Or.inl (entryIndicator_of_satisfies hy)
  · exact Or.inr (entryIndicator_of_not_satisfies hy)

/-- `entryIndicator mode y = 0` iff `mode.Satisfies y`. -/
theorem entryIndicator_eq_zero_iff {mode : AssignmentMode} {y : ℝ} :
    entryIndicator mode y = 0 ↔ mode.Satisfies y := by
  classical
  unfold entryIndicator
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by simp), fun hy ↦ absurd hy h⟩

/-- `entryIndicator mode y ≠ ⊤` iff `mode.Satisfies y`. -/
theorem entryIndicator_ne_top_iff {mode : AssignmentMode} {y : ℝ} :
    entryIndicator mode y ≠ ⊤ ↔ mode.Satisfies y := by
  classical
  unfold entryIndicator
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ by simp⟩
  · exact ⟨fun ht ↦ absurd rfl ht, fun hy ↦ absurd hy h⟩

/-- `entryIndicator mode y` is always nonnegative (`0` or `⊤`). -/
theorem entryIndicator_nonneg (mode : AssignmentMode) (y : ℝ) :
    (0 : EReal) ≤ entryIndicator mode y := by
  classical
  unfold entryIndicator
  split_ifs <;> simp

/-- Extended-real objective with indicator penalties (Eq. `ObjectiveAL`, `main.tex:287`):
`f(X) + ∑_i Φ(h_i(x_i)) + ∑_{m,j} Φ(-ξ_{m,j}) + ∑_{i,j} Ψ(x_{i,j})`. -/
noncomputable def slackObjective {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (X : Matrix I J ℝ) (ξ : M → J → ℝ) : EReal :=
  (P.obj X : EReal) +
    (∑ i : I, nonposIndicator (P.localConstr i (X i))) +
    (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) +
    (∑ i : I, ∑ j : J, entryIndicator P.mode (X i j))

/-- Expanded formula for `slackObjective`. -/
theorem slackObjective_eq {I J M N : Type*} [Fintype I] [Fintype J] [Fintype M]
    (P : GeneralizedAssignmentProblem I J M N) (X : Matrix I J ℝ) (ξ : M → J → ℝ) :
    slackObjective P X ξ =
      (P.obj X : EReal) +
        (∑ i : I, nonposIndicator (P.localConstr i (X i))) +
        (∑ m : M, ∑ j : J, nonposIndicator (-ξ m j)) +
        (∑ i : I, ∑ j : J, entryIndicator P.mode (X i j)) := by
  rfl

/-- Equality constraints of the slack reformulation (Eqs. `InequalityAL`–`EqualityAL`,
`main.tex:288–289`): `Xᵀ u_m + ξ_m = b_m` and `Xᵀ v_n = c_n`. -/
def SlackEqFeasible {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (X : Matrix I J ℝ) (ξ : M → J → ℝ) : Prop :=
  (∀ m j, (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j = P.ineqBound m j) ∧
  (∀ n j, (Xᵀ *ᵥ P.eqCoeff n) j = P.eqTarget n j)

/-- Characterization of `SlackEqFeasible`. -/
theorem slackEqFeasible_iff {I J M N : Type*} [Fintype I]
    {P : GeneralizedAssignmentProblem I J M N} {X : Matrix I J ℝ} {ξ : M → J → ℝ} :
    SlackEqFeasible P X ξ ↔
      (∀ m j, (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j = P.ineqBound m j) ∧
      (∀ n j, (Xᵀ *ᵥ P.eqCoeff n) j = P.eqTarget n j) := by
  rfl

/-- Squared Euclidean `ℓ₂` norm of a vector `z : J → ℝ`, equal to `∑ j, (z j) ^ 2`. -/
def vecNormSq {J : Type*} [Fintype J] (z : J → ℝ) : ℝ :=
  ∑ j : J, (z j) ^ 2

/-- Sum-of-squares formula for `vecNormSq`. -/
theorem vecNormSq_eq_sum_sq {J : Type*} [Fintype J] (z : J → ℝ) :
    vecNormSq z = ∑ j : J, (z j) ^ 2 := by
  rfl

/-- `vecNormSq` is always nonnegative. -/
theorem vecNormSq_nonneg {J : Type*} [Fintype J] (z : J → ℝ) : 0 ≤ vecNormSq z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Augmented Lagrangian `L(X, ξ, λ, μ)` (Eq. `AugLag`, `main.tex:307–313`). -/
noncomputable def augmentedLagrangian {I J M N : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (ξ lam : M → J → ℝ) (mu : N → J → ℝ) : EReal :=
  slackObjective P X ξ +
    (((ρ / 2) * ∑ m : M,
        vecNormSq (fun j ↦ (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j - P.ineqBound m j + lam m j / ρ) +
      (ρ / 2) * ∑ n : N,
        vecNormSq (fun j ↦ (Xᵀ *ᵥ P.eqCoeff n) j - P.eqTarget n j + mu n j / ρ) : ℝ) : EReal)

/-- Expanded formula for `augmentedLagrangian`. -/
theorem augmentedLagrangian_eq {I J M N : Type*}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (ξ lam : M → J → ℝ) (mu : N → J → ℝ) :
    augmentedLagrangian P ρ X ξ lam mu =
      slackObjective P X ξ +
        (((ρ / 2) * ∑ m : M,
            vecNormSq (fun j ↦ (Xᵀ *ᵥ P.ineqCoeff m) j + ξ m j - P.ineqBound m j + lam m j / ρ) +
          (ρ / 2) * ∑ n : N,
            vecNormSq (fun j ↦ (Xᵀ *ᵥ P.eqCoeff n) j - P.eqTarget n j + mu n j / ρ) : ℝ) :
          EReal) := by
  rfl

/-- Primal-dual state `(X, ξ, λ, μ)` in Algorithm 1 (`alg:ADMMAlgo`, `main.tex:320–334`). -/
@[ext]
structure ADMMState (I J M N : Type*) where
  /-- Current assignment matrix `X^{(t)}`. -/
  X : Matrix I J ℝ
  /-- Current inequality slack variables `ξ^{(t)}`. -/
  ξ : M → J → ℝ
  /-- Current dual multipliers `λ^{(t)}` for inequality constraints. -/
  lam : M → J → ℝ
  /-- Current dual multipliers `μ^{(t)}` for equality constraints. -/
  mu : N → J → ℝ

/-- Zero-initialized ADMM state (Line 1 of Algorithm 1, `main.tex:324`). -/
@[expose, simps]
def ADMMState.zero (I J M N : Type*) : ADMMState I J M N where
  X := 0
  ξ := fun _ _ ↦ 0
  lam := fun _ _ ↦ 0
  mu := fun _ _ ↦ 0

/-- Merged linear-constraint coefficients `(w_s, d_s, ν_s)` indexed by `S = M ⊕ N`, combining
inequality terms `(u_m, b_m - ξ_m, λ_m)` and equality terms `(v_n, c_n, μ_n)` as in Eq.
(`ADMMS1b`), `main.tex:349–355`. -/
structure MergedConstraints (I J S : Type*) where
  /-- Item-feature vector `w_s ∈ ℝ^I`. -/
  coeff : S → I → ℝ
  /-- Right-hand target vector `d_s ∈ ℝ^J`. -/
  target : S → J → ℝ
  /-- Dual multiplier vector `ν_s ∈ ℝ^J`. -/
  dual : S → J → ℝ

/-- Merge the `M` inequality constraints (absorbing `ξ`) and `N` equality constraints into a
single `MergedConstraints` family indexed by `M ⊕ N` (Section 3.1 Step 1, `main.tex:348–355`). -/
@[expose, simps]
def mergeConstraints {I J M N : Type*}
    (P : GeneralizedAssignmentProblem I J M N)
    (ξ lam : M → J → ℝ) (mu : N → J → ℝ) : MergedConstraints I J (M ⊕ N) where
  coeff := Sum.elim P.ineqCoeff P.eqCoeff
  target := Sum.elim (fun m j ↦ P.ineqBound m j - ξ m j) P.eqTarget
  dual := Sum.elim lam mu

/-- Real-valued smooth objective in Step 1 after merging constraints (Eq. `ADMMS1b`,
`main.tex:351–352`): `f(X) + (ρ / 2) * ∑_s ‖Xᵀ w_s - d_s + ν_s / ρ‖₂²`. -/
noncomputable def step1SmoothObj {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f : Matrix I J ℝ → ℝ) (C : MergedConstraints I J S) (ρ : ℝ) (X : Matrix I J ℝ) : ℝ :=
  f X + (ρ / 2) * ∑ s : S,
    vecNormSq (fun j ↦ (Xᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ)

/-- Expanded formula for `step1SmoothObj`. -/
theorem step1SmoothObj_eq {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f : Matrix I J ℝ → ℝ) (C : MergedConstraints I J S) (ρ : ℝ) (X : Matrix I J ℝ) :
    step1SmoothObj f C ρ X =
      f X + (ρ / 2) * ∑ s : S,
        vecNormSq (fun j ↦ (Xᵀ *ᵥ C.coeff s) j - C.target s j + C.dual s j / ρ) := by
  rfl

/-- Extended-real Step 1 objective including indicator penalties `Φ` and `Ψ` (Eq. `ADMMS1b`,
`main.tex:351–352`). -/
noncomputable def step1Obj {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f : Matrix I J ℝ → ℝ) (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ : ℝ) (X : Matrix I J ℝ) : EReal :=
  (step1SmoothObj f C ρ X : EReal) +
    (∑ i : I, nonposIndicator (h i (X i))) +
    (∑ i : I, ∑ j : J, entryIndicator mode (X i j))

/-- Expanded formula for `step1Obj`. -/
theorem step1Obj_eq {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    (f : Matrix I J ℝ → ℝ) (h : I → (J → ℝ) → ℝ) (mode : AssignmentMode)
    (C : MergedConstraints I J S) (ρ : ℝ) (X : Matrix I J ℝ) :
    step1Obj f h mode C ρ X =
      (step1SmoothObj f C ρ X : EReal) +
        (∑ i : I, nonposIndicator (h i (X i))) +
        (∑ i : I, ∑ j : J, entryIndicator mode (X i j)) := by
  rfl

/-- Closed-form target vector `l_m = -(Xᵀ u_m) + b_m - λ_m / ρ` in Step 2 (`main.tex:373`). -/
noncomputable def slackUpdateTarget {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) : ℝ :=
  -(Xᵀ *ᵥ P.ineqCoeff m) j + P.ineqBound m j - lam m j / ρ

/-- Formula for `slackUpdateTarget`. -/
theorem slackUpdateTarget_eq {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) :
    slackUpdateTarget P ρ X lam m j =
      -(Xᵀ *ᵥ P.ineqCoeff m) j + P.ineqBound m j - lam m j / ρ := by
  rfl

/-- Closed-form Step 2 slack update `ξ_{m,j}^{(t+1)} = max(0, l_{m,j})`
(Eq. `XIUpdate`, `main.tex:374–378`). -/
noncomputable def slackUpdate {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) : ℝ :=
  max 0 (slackUpdateTarget P ρ X lam m j)

/-- Closed-form expression for `slackUpdate`. -/
theorem slackUpdate_eq_max {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) :
    slackUpdate P ρ X lam m j = max 0 (slackUpdateTarget P ρ X lam m j) := by
  rfl

/-- Step 2 slack update always produces nonnegative slacks. -/
theorem slackUpdate_nonneg {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (lam : M → J → ℝ) (m : M) (j : J) :
    0 ≤ slackUpdate P ρ X lam m j :=
  le_max_left 0 _

/-- Step 3 dual multiplier update `λ_m^{(t+1)} = λ_m^{(t)} + ρ (Xᵀ u_m + ξ_m^{(t+1)} - b_m)`
(Line 6 of Algorithm 1 and Section 3.1, `main.tex:329, 386`). -/
def lamUpdate {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (ξNew lam : M → J → ℝ) (m : M) (j : J) : ℝ :=
  lam m j + ρ * ((Xᵀ *ᵥ P.ineqCoeff m) j + ξNew m j - P.ineqBound m j)

/-- Formula for `lamUpdate`. -/
theorem lamUpdate_eq {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (ξNew lam : M → J → ℝ) (m : M) (j : J) :
    lamUpdate P ρ X ξNew lam m j =
      lam m j + ρ * ((Xᵀ *ᵥ P.ineqCoeff m) j + ξNew m j - P.ineqBound m j) := by
  rfl

/-- Step 4 dual multiplier update `μ_n^{(t+1)} = μ_n^{(t)} + ρ (Xᵀ v_n - c_n)`
(Line 7 of Algorithm 1 and Section 3.1, `main.tex:330, 387`). -/
def muUpdate {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (mu : N → J → ℝ) (n : N) (j : J) : ℝ :=
  mu n j + ρ * ((Xᵀ *ᵥ P.eqCoeff n) j - P.eqTarget n j)

/-- Formula for `muUpdate`. -/
theorem muUpdate_eq {I J M N : Type*} [Fintype I]
    (P : GeneralizedAssignmentProblem I J M N) (ρ : ℝ)
    (X : Matrix I J ℝ) (mu : N → J → ℝ) (n : N) (j : J) :
    muUpdate P ρ X mu n j =
      mu n j + ρ * ((Xᵀ *ᵥ P.eqCoeff n) j - P.eqTarget n j) := by
  rfl

private lemma finset_sum_ereal_nonneg {α : Type*} {s : Finset α} {g : α → EReal}
    (hg : ∀ a ∈ s, (0 : EReal) ≤ g a) : (0 : EReal) ≤ ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_nonneg (hg a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma finset_sum_ereal_ne_top_iff {α : Type*} {s : Finset α} {g : α → EReal}
    (hg : ∀ a ∈ s, (0 : EReal) ≤ g a) :
    (∑ a ∈ s, g a) ≠ ⊤ ↔ ∀ a ∈ s, g a ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha0 : (0 : EReal) ≤ g a := hg a (Finset.mem_insert_self a s)
      have hs0 : ∀ b ∈ s, (0 : EReal) ≤ g b := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have habot : g a ≠ ⊥ := fun h ↦ by
        rw [h] at ha0; exact not_le_of_gt EReal.bot_lt_zero ha0
      have hsbot : (∑ b ∈ s, g b) ≠ ⊥ := fun h ↦ by
        have hle := finset_sum_ereal_nonneg hs0
        rw [h] at hle; exact not_le_of_gt EReal.bot_lt_zero hle
      rw [Finset.sum_insert ha, ne_eq, EReal.add_eq_top_iff, not_or]
      constructor
      · rintro ⟨h1, h2⟩ b hb
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact fun ht ↦ h1 ⟨ht, hsbot⟩
        · exact (ih hs0).mp (fun ht ↦ h2 ⟨habot, ht⟩) b hbs
      · intro hall
        refine ⟨fun ⟨ht, _⟩ ↦ hall a (Finset.mem_insert_self a s) ht, fun ⟨_, ht⟩ ↦ ?_⟩
        exact (ih hs0).mpr (fun b hb ↦ hall b (Finset.mem_insert_of_mem hb)) ht

private lemma sum_ereal_ne_top_iff {α : Type*} [Fintype α] {g : α → EReal}
    (hg : ∀ a, (0 : EReal) ≤ g a) :
    (∑ a : α, g a) ≠ ⊤ ↔ ∀ a : α, g a ≠ ⊤ := by
  simpa using finset_sum_ereal_ne_top_iff (s := Finset.univ) (fun a _ ↦ hg a)

/-- Nonnegativity of a finite sum of `nonposIndicator` values. -/
theorem sum_nonposIndicator_nonneg {α : Type*} [Fintype α] (f : α → ℝ) :
    (0 : EReal) ≤ ∑ a : α, nonposIndicator (f a) :=
  finset_sum_ereal_nonneg fun a _ ↦ nonposIndicator_nonneg (f a)

/-- Nonnegativity of a double finite sum of `nonposIndicator` values. -/
theorem sum_sum_nonposIndicator_nonneg {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (0 : EReal) ≤ ∑ a : α, ∑ b : β, nonposIndicator (f a b) :=
  finset_sum_ereal_nonneg fun a _ ↦ sum_nonposIndicator_nonneg (f a)

/-- Nonnegativity of a double finite sum of `entryIndicator` values. -/
theorem sum_entryIndicator_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (mode : AssignmentMode) (X : Matrix I J ℝ) :
    (0 : EReal) ≤ ∑ i : I, ∑ j : J, entryIndicator mode (X i j) :=
  finset_sum_ereal_nonneg fun i _ ↦
    finset_sum_ereal_nonneg fun j _ ↦ entryIndicator_nonneg mode (X i j)

/-- A finite sum of `nonposIndicator` values is finite iff every argument is `≤ 0`. -/
theorem sum_nonposIndicator_ne_top_iff {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ a : α, nonposIndicator (f a)) ≠ ⊤ ↔ ∀ a : α, f a ≤ 0 := by
  rw [sum_ereal_ne_top_iff fun a ↦ nonposIndicator_nonneg (f a)]
  simp only [nonposIndicator_ne_top_iff]

/-- A double finite sum of `nonposIndicator` values is finite iff every argument is `≤ 0`. -/
theorem sum_sum_nonposIndicator_ne_top_iff {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, nonposIndicator (f a b)) ≠ ⊤ ↔ ∀ a b, f a b ≤ 0 := by
  rw [sum_ereal_ne_top_iff (g := fun a ↦ ∑ b : β, nonposIndicator (f a b))
    fun a ↦ sum_nonposIndicator_nonneg (f a)]
  simp only [sum_nonposIndicator_ne_top_iff]

/-- The matrix entry-indicator sum is finite iff `MatrixSatisfiesMode mode X`. -/
theorem sum_entryIndicator_ne_top_iff {I J : Type*} [Fintype I] [Fintype J]
    (mode : AssignmentMode) (X : Matrix I J ℝ) :
    (∑ i : I, ∑ j : J, entryIndicator mode (X i j)) ≠ ⊤ ↔ MatrixSatisfiesMode mode X := by
  rw [sum_ereal_ne_top_iff (g := fun i ↦ ∑ j : J, entryIndicator mode (X i j))
    fun i ↦ finset_sum_ereal_nonneg fun j _ ↦ entryIndicator_nonneg mode (X i j),
    matrixSatisfiesMode_iff]
  refine forall_congr' fun i ↦ ?_
  rw [sum_ereal_ne_top_iff (g := fun j ↦ entryIndicator mode (X i j))
    fun j ↦ entryIndicator_nonneg mode (X i j)]
  simp only [entryIndicator_ne_top_iff]

end Papers.arxiv_2210_16986
