module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum

import PaperLib.Optimization.Qubo.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Unit-Interval Complementarity, Bilinear Penalty, and Approximate BQP Subproblem

Unit-interval linear complementarity $0 \le y_k \perp (1 - y_k) \ge 0$, bilinear complementarity
penalty $\phi(y) = y^\top(\mathbf{1} - y)$, concavity and quantitative binary-rounding bounds,
the approximate Boolean quadratic programming (BQP) subproblem, existence and strict-concavity
uniqueness of global maximizers, and diagonal shift regularization ($Q \leftarrow Q - \rho I$)
from Section 3 and Section 4.1–4.2 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He,
*Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method* (`arXiv:2211.06135`,
`ifacconf.tex`).

## Main declarations

- **Unit-interval complementarity**:
  - `Papers.«arxiv-2211.06135».IsUnitComplementarity`,
    `Papers.«arxiv-2211.06135».isUnitComplementarity_iff`,
    `Papers.«arxiv-2211.06135».isUnitComplementarity_iff_isBinaryVec`.
- **Bilinear complementarity penalty, gradient, concavity, and rounding**:
  - `Papers.«arxiv-2211.06135».complPenalty`,
    `Papers.«arxiv-2211.06135».complPenaltyGrad`,
    `Papers.«arxiv-2211.06135».dotProductCLM`,
    `Papers.«arxiv-2211.06135».hasFDerivAt_complPenalty`,
    `Papers.«arxiv-2211.06135».complPenalty_nonneg_of_isUnitBoxVec`,
    `Papers.«arxiv-2211.06135».complPenalty_eq_zero_iff_isBinaryVec`,
    `Papers.«arxiv-2211.06135».complPenalty_eq_zero_iff_isUnitComplementarity`,
    `Papers.«arxiv-2211.06135».complPenalty_le_card_div_four`,
    `Papers.«arxiv-2211.06135».complPenalty_midpoint`,
    `Papers.«arxiv-2211.06135».complPenalty_linApprox_rewrite`,
    `Papers.«arxiv-2211.06135».complPenalty_eq_linApprox_sub_sq`,
    `Papers.«arxiv-2211.06135».complPenalty_le_linApprox`,
    `Papers.«arxiv-2211.06135».roundToBinary`,
    `Papers.«arxiv-2211.06135».isBinaryVec_roundToBinary`,
    `Papers.«arxiv-2211.06135».l1Dist_roundToBinary_le_two_mul_complPenalty`,
    `Papers.«arxiv-2211.06135».l2SqDist_roundToBinary_le_complPenalty`.
- **Approximate BQP subproblem and Hessian shift regularization**:
  - `Papers.«arxiv-2211.06135».bqpApproxObj`,
    `Papers.«arxiv-2211.06135».bqpApproxObj_eq_neg_qpObj`,
    `Papers.«arxiv-2211.06135».bqpSubproblemObj`,
    `Papers.«arxiv-2211.06135».bqpFixedFrameObj`,
    `Papers.«arxiv-2211.06135».IsBQPFeasible`,
    `Papers.«arxiv-2211.06135».bqpFeasibleSet`,
    `Papers.«arxiv-2211.06135».convex_bqpFeasibleSet`,
    `Papers.«arxiv-2211.06135».isClosed_bqpFeasibleSet`,
    `Papers.«arxiv-2211.06135».isCompact_bqpFeasibleSet`,
    `Papers.«arxiv-2211.06135».IsBQPSubproblemOpt`,
    `Papers.«arxiv-2211.06135».IsBQPFixedFrameOpt`,
    `Papers.«arxiv-2211.06135».exists_isBQPSubproblemOpt`,
    `Papers.«arxiv-2211.06135».exists_isBQPFixedFrameOpt`,
    `Papers.«arxiv-2211.06135».existsUnique_isBQPSubproblemOpt_of_negDef`,
    `Papers.«arxiv-2211.06135».existsUnique_isBQPFixedFrameOpt_of_negDef`,
    `Papers.«arxiv-2211.06135».negDef_sub_smul_one_of_negSemidef`,
    `Papers.«arxiv-2211.06135».exists_negDef_sub_smul_one_of_isSymm`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 3 (`\label{cons:lincompls}`, `\label{cons:leftcompcons}`, `\label{cons:rightcompcons}`,
  `\label{cons:bilinearcompcons}`, lines 398–405): `IsUnitComplementarity`,
  `isUnitComplementarity_iff`, `isUnitComplementarity_iff_isBinaryVec`.
- Section 4.1 (`\label{sec:LCQP}`, `\label{eq:approximate}`, lines 416–437) and Section 4.3
  (lines 581–586): `complPenalty`, `complPenaltyGrad`, `hasFDerivAt_complPenalty`,
  `complPenalty_linApprox_rewrite`, concavity/linearization identities, and `roundToBinary`
  integrality bounds.
- Section 4.1 (`\label{eq:BQP}`, `\label{eq:BQP:obj}`, `\label{eq:BQP:affcons}`, `\label{eq: BL}`,
  `\label{eq: UL}`, lines 440–447): `bqpApproxObj`, `bqpSubproblemObj`, `bqpFixedFrameObj`,
  `IsBQPFeasible`, `bqpFeasibleSet`, `IsBQPSubproblemOpt`, `IsBQPFixedFrameOpt`, existence and
  strict-concavity uniqueness theorems.
- Section 4.2 (`\label{prop::SOSC}`, lines 481–485): diagonal shift regularization
  `negDef_sub_smul_one_of_negSemidef` and `exists_negDef_sub_smul_one_of_isSymm`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity

namespace UnitCommitment

/-- A vector `y : D → R` is binary if every entry is `0` or `1`. -/
def IsBinaryVec {D : Type*} {R : Type*} [Zero R] [One R] (y : D → R) : Prop :=
  ∀ k, y k = 0 ∨ y k = 1

lemma isBinaryVec_iff {D : Type*} {R : Type*} [Zero R] [One R] (y : D → R) :
    IsBinaryVec y ↔ ∀ k, y k = 0 ∨ y k = 1 := Iff.rfl

lemma IsBinaryVec.nonneg {D : Type*} {y : D → ℝ} (hy : IsBinaryVec y) (k : D) : 0 ≤ y k := by
  rcases hy k with h0 | h1
  · rw [h0]
  · rw [h1]; norm_num

lemma IsBinaryVec.le_one {D : Type*} {y : D → ℝ} (hy : IsBinaryVec y) (k : D) : y k ≤ 1 := by
  rcases hy k with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]

lemma isBinaryVec_iff_mul_one_sub_eq_zero {D : Type*} {y : D → ℝ} :
    IsBinaryVec y ↔ ∀ k, y k * (1 - y k) = 0 := by
  constructor
  · intro h k
    rcases h k with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro h k
    rcases mul_eq_zero.mp (h k) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm

theorem finite_isBinaryVec {m : Type*} {R : Type*} [Finite m] [Zero R] [One R] :
    {y : m → R | IsBinaryVec y}.Finite := by
  classical
  let f : {y : m → R | IsBinaryVec y} → (m → Bool) := fun y k ↦ decide (y.1 k = 1)
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    ext k
    have hk := congrFun h k
    simp only [f] at hk
    rcases y₁.2 k with h1 | h1 <;> rcases y₂.2 k with h2 | h2
    · rw [h1, h2]
    · rw [h1, h2] at hk
      by_cases h01 : (0 : R) = 1
      · rw [h1, h2, h01]
      · simp [h01] at hk
    · rw [h1, h2] at hk
      by_cases h01 : (0 : R) = 1
      · rw [h1, h2, h01]
      · simp [h01] at hk
    · rw [h1, h2]
  have : Finite {y : m → R | IsBinaryVec y} := Finite.of_injective f hf
  exact Set.toFinite _

end UnitCommitment

/-! ### 1. Unit-Interval Linear Complementarity -/

/-- Unit-box membership $0 \le y_k \le 1$ for all coordinates $k \in D$. -/
def IsUnitBoxVec {D : Type*} (y : D → ℝ) : Prop :=
  ∀ k, 0 ≤ y k ∧ y k ≤ 1

lemma isUnitBoxVec_def {D : Type*} (y : D → ℝ) :
    IsUnitBoxVec y = ∀ k, 0 ≤ y k ∧ y k ≤ 1 := rfl

@[simp, grind =]
lemma isUnitBoxVec_iff {D : Type*} (y : D → ℝ) :
    IsUnitBoxVec y ↔ ∀ k, 0 ≤ y k ∧ y k ≤ 1 := Iff.rfl

lemma isUnitBoxVec_of_isBinaryVec {D : Type*} {y : D → ℝ}
    (hy : UnitCommitment.IsBinaryVec y) : IsUnitBoxVec y :=
  fun k ↦ ⟨hy.nonneg k, hy.le_one k⟩

theorem convex_isUnitBoxVec {D : Type*} :
    Convex ℝ {y : D → ℝ | IsUnitBoxVec y} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨h10, h11⟩ := hy₁ k
  obtain ⟨h20, h21⟩ := hy₂ k
  constructor
  · exact add_nonneg (mul_nonneg ha h10) (mul_nonneg hb h20)
  · nlinarith

section UnitComplementarity

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Unit-interval linear complementarity condition $0 \le y_k \perp (1 - y_k) \ge 0$ for all
coordinates $k \in D$, formulated as a solution of $\mathrm{LCP}(-I, \mathbf{1})$. -/
def IsUnitComplementarity (y : D → ℝ) : Prop :=
  Complementarity.IsLCPSolution (-1 : Matrix D D ℝ) (1 : D → ℝ) y

lemma isUnitComplementarity_def (y : D → ℝ) :
    IsUnitComplementarity y =
      Complementarity.IsLCPSolution (-1 : Matrix D D ℝ) (1 : D → ℝ) y := rfl

@[simp, grind =]
theorem isUnitComplementarity_iff {y : D → ℝ} :
    IsUnitComplementarity y ↔
      (∀ k, 0 ≤ y k) ∧ (∀ k, 0 ≤ 1 - y k) ∧ ∀ k, y k * (1 - y k) = 0 := by
  rw [isUnitComplementarity_def, Complementarity.isLCPSolution_iff]
  have hvec : ∀ k : D, ((-1 : Matrix D D ℝ) *ᵥ y + (1 : D → ℝ)) k = 1 - y k := fun k ↦ by
    simp only [neg_mulVec, one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.one_apply]
    ring
  simp_rw [hvec]

/-- Unit-interval complementarity $0 \le y_k \perp (1 - y_k) \ge 0$ is equivalent to binary
integrality $y \in \{0, 1\}^D$. -/
theorem isUnitComplementarity_iff_isBinaryVec {y : D → ℝ} :
    IsUnitComplementarity y ↔ UnitCommitment.IsBinaryVec y := by
  rw [isUnitComplementarity_iff, UnitCommitment.isBinaryVec_iff_mul_one_sub_eq_zero]
  refine ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  have hbin : UnitCommitment.IsBinaryVec y :=
    UnitCommitment.isBinaryVec_iff_mul_one_sub_eq_zero.mpr h
  exact ⟨fun k ↦ hbin.nonneg k, fun k ↦ sub_nonneg.mpr (hbin.le_one k), h⟩

end UnitComplementarity

/-! ### 2. Bilinear Complementarity Penalty, Gradient, Concavity, and Rounding -/

section ComplementarityPenalty

/-- Bilinear complementarity penalty $\phi(y) = y^\top (\mathbf{1} - y)$ on $\mathbb{R}^D$. -/
def complPenalty {D : Type*} [Fintype D] (y : D → ℝ) : ℝ := y ⬝ᵥ (1 - y)
lemma complPenalty_def {D : Type*} [Fintype D] (y : D → ℝ) : complPenalty y = y ⬝ᵥ (1 - y) := rfl

/-- Coordinate sum expansion $\phi(y) = \sum_k y_k (1 - y_k)$. -/
theorem complPenalty_eq_sum {D : Type*} [Fintype D] (y : D → ℝ) :
    complPenalty y = ∑ k : D, y k * (1 - y k) := rfl
@[simp] lemma complPenalty_zero {D : Type*} [Fintype D] : complPenalty (0 : D → ℝ) = 0 := by
  simp [complPenalty_def]
@[simp] lemma complPenalty_one {D : Type*} [Fintype D] : complPenalty (1 : D → ℝ) = 0 := by
  simp [complPenalty_def]

/-- Gradient vector $\nabla\phi(y) = \mathbf{1} - 2y$ of the bilinear complementarity penalty. -/
def complPenaltyGrad {D : Type*} (y : D → ℝ) : D → ℝ := 1 - (2 : ℝ) • y
lemma complPenaltyGrad_def {D : Type*} (y : D → ℝ) : complPenaltyGrad y = 1 - (2 : ℝ) • y := rfl
@[simp, grind =] lemma complPenaltyGrad_apply {D : Type*} (y : D → ℝ) (k : D) :
    complPenaltyGrad y k = 1 - 2 * y k := by simp [complPenaltyGrad_def]
lemma complPenaltyGrad_midpoint {D : Type*} :
    complPenaltyGrad (fun _ : D ↦ (1 / 2 : ℝ)) = 0 := by ext k; norm_num [complPenaltyGrad_def]

/-- Continuous linear functional $h \mapsto v^\top h$ on `D → ℝ` associated with a covector `v`. -/
noncomputable def dotProductCLM {D : Type*} [Fintype D] (v : D → ℝ) : (D → ℝ) →L[ℝ] ℝ :=
  ∑ k : D, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) k
lemma dotProductCLM_def {D : Type*} [Fintype D] (v : D → ℝ) :
    dotProductCLM v =
      ∑ k : D, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) k := rfl
@[simp, grind =] lemma dotProductCLM_apply {D : Type*} [Fintype D] (v h : D → ℝ) :
    dotProductCLM v h = v ⬝ᵥ h := by simp [dotProductCLM_def, dotProduct]

/-- The Fréchet derivative of `complPenalty` at `y` is `dotProductCLM (complPenaltyGrad y)`,
evaluating $h \mapsto (\mathbf{1} - 2y)^\top h$. -/
theorem hasFDerivAt_complPenalty {D : Type*} [Fintype D] (y : D → ℝ) :
    HasFDerivAt complPenalty (dotProductCLM (complPenaltyGrad y)) y := by
  let π (k : D) : (D → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ ℝ) k
  have hcoord (k : D) : HasFDerivAt (fun z : D → ℝ ↦ z k * (1 - z k))
      ((1 - 2 * y k) • π k) y := by
    have hz : HasFDerivAt (fun z : D → ℝ ↦ z k) (π k) y := (π k).hasFDerivAt
    have h1z : HasFDerivAt (fun z : D → ℝ ↦ 1 - z k) (0 - π k) y :=
      (hasFDerivAt_const (1 : ℝ) y).sub hz
    refine (hz.mul h1z).congr_fderiv ?_
    ext h
    simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun z : D → ℝ ↦ ∑ k : D, z k * (1 - z k))
      (∑ k : D, (1 - 2 * y k) • π k) y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hcoord k
  exact hsum.congr_fderiv (by ext h; simp [π, dotProduct])

/-- On the unit box $[0, 1]^D$, the complementarity penalty $\phi(y)$ is nonnegative. -/
theorem complPenalty_nonneg_of_isUnitBoxVec {D : Type*} [Fintype D] {y : D → ℝ}
    (hy : IsUnitBoxVec y) : 0 ≤ complPenalty y := by
  rw [complPenalty_eq_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  obtain ⟨hk0, hk1⟩ := (isUnitBoxVec_iff y).mp hy k
  exact mul_nonneg hk0 (sub_nonneg.mpr hk1)

/-- On the unit box $[0, 1]^D$, $\phi(y) = 0$ if and only if $y \in \{0, 1\}^D$. -/
theorem complPenalty_eq_zero_iff_isBinaryVec {D : Type*} [Fintype D] {y : D → ℝ}
    (hy : IsUnitBoxVec y) :
    complPenalty y = 0 ↔ UnitCommitment.IsBinaryVec y := by
  rw [complPenalty_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
    obtain ⟨hk0, hk1⟩ := (isUnitBoxVec_iff y).mp hy k
    exact mul_nonneg hk0 (sub_nonneg.mpr hk1)]
  simp only [Finset.mem_univ, forall_true_left]
  exact UnitCommitment.isBinaryVec_iff_mul_one_sub_eq_zero.symm

/-- On the unit box $[0, 1]^D$, $\phi(y) = 0$ if and only if `IsUnitComplementarity y` holds. -/
theorem complPenalty_eq_zero_iff_isUnitComplementarity {D : Type*} [Fintype D] [DecidableEq D]
    {y : D → ℝ} (hy : IsUnitBoxVec y) :
    complPenalty y = 0 ↔ IsUnitComplementarity y :=
  (complPenalty_eq_zero_iff_isBinaryVec hy).trans isUnitComplementarity_iff_isBinaryVec.symm

/-- Global upper bound $\phi(y) \le |D| / 4$ for every vector $y \in \mathbb{R}^D$. -/
theorem complPenalty_le_card_div_four {D : Type*} [Fintype D] (y : D → ℝ) :
    complPenalty y ≤ (Fintype.card D : ℝ) / 4 := by
  rw [complPenalty_eq_sum]
  calc ∑ k : D, y k * (1 - y k)
      ≤ ∑ _k : D, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        nlinarith [sq_nonneg (y k - 1 / 2)]
    _ = (Fintype.card D : ℝ) / 4 := by simp [div_eq_mul_inv]

/-- At the unit-box midpoint $\frac{1}{2}\mathbf{1}$, $\phi(\frac{1}{2}\mathbf{1}) = |D| / 4$. -/
theorem complPenalty_midpoint {D : Type*} [Fintype D] :
    complPenalty (fun _ : D ↦ (1 / 2 : ℝ)) = (Fintype.card D : ℝ) / 4 := by
  rw [complPenalty_eq_sum]
  norm_num [div_eq_mul_inv]

/-- Affine rearrangement of the first-order penalty approximation around $\hat{y}$:
$\phi(\hat{y}) + (y - \hat{y})^\top \nabla\phi(\hat{y}) =
(\phi(\hat{y}) - \hat{y}^\top \nabla\phi(\hat{y})) + y^\top \nabla\phi(\hat{y})$. -/
theorem complPenalty_linApprox_rewrite {D : Type*} [Fintype D] (y yHat : D → ℝ) :
    complPenalty yHat + (y - yHat) ⬝ᵥ complPenaltyGrad yHat =
      (complPenalty yHat - yHat ⬝ᵥ complPenaltyGrad yHat) + y ⬝ᵥ complPenaltyGrad yHat := by
  rw [sub_dotProduct]; ring

/-- Exact second-order concavity identity for $\phi$:
$\phi(y) = \phi(\hat{y}) + (y - \hat{y})^\top \nabla\phi(\hat{y}) - \|y - \hat{y}\|_2^2$. -/
theorem complPenalty_eq_linApprox_sub_sq {D : Type*} [Fintype D] (y yHat : D → ℝ) :
    complPenalty y =
      complPenalty yHat + (y - yHat) ⬝ᵥ complPenaltyGrad yHat - (y - yHat) ⬝ᵥ (y - yHat) := by
  simp only [complPenalty_eq_sum, dotProduct, Pi.sub_apply, complPenaltyGrad_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- First-order concavity upper bound for $\phi$:
$\phi(y) \le \phi(\hat{y}) + (y - \hat{y})^\top \nabla\phi(\hat{y})$. -/
theorem complPenalty_le_linApprox {D : Type*} [Fintype D] (y yHat : D → ℝ) :
    complPenalty y ≤ complPenalty yHat + (y - yHat) ⬝ᵥ complPenaltyGrad yHat := by
  have hsq : 0 ≤ (y - yHat) ⬝ᵥ (y - yHat) :=
    Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (y k - yHat k)
  linarith [complPenalty_eq_linApprox_sub_sq y yHat]

/-- Coordinatewise threshold rounding to `{0, 1}` at threshold `1 / 2`. -/
noncomputable def roundToBinary {D : Type*} (y : D → ℝ) : D → ℝ :=
  fun k ↦ if (1 / 2 : ℝ) ≤ y k then 1 else 0

lemma roundToBinary_def {D : Type*} (y : D → ℝ) :
    roundToBinary y = fun k ↦ if (1 / 2 : ℝ) ≤ y k then 1 else 0 := rfl

@[simp, grind =]
lemma roundToBinary_apply {D : Type*} (y : D → ℝ) (k : D) :
    roundToBinary y k = if (1 / 2 : ℝ) ≤ y k then 1 else 0 := rfl

/-- `roundToBinary y` is always a binary vector in `{0, 1}^D`. -/
theorem isBinaryVec_roundToBinary {D : Type*} (y : D → ℝ) :
    UnitCommitment.IsBinaryVec (roundToBinary y) := by
  rw [UnitCommitment.isBinaryVec_iff]
  intro k
  simp only [roundToBinary_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Quantitative $\ell_1$ integrality bound on the unit box:
$\sum_k |y_k - \mathrm{round}(y)_k| \le 2 \phi(y)$. -/
theorem l1Dist_roundToBinary_le_two_mul_complPenalty {D : Type*} [Fintype D] {y : D → ℝ}
    (hy : IsUnitBoxVec y) :
    ∑ k : D, |y k - roundToBinary y k| ≤ 2 * complPenalty y := by
  rw [complPenalty_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  obtain ⟨hk0, hk1⟩ := (isUnitBoxVec_iff y).mp hy k
  simp only [roundToBinary_apply]
  split_ifs with hmid
  · rw [abs_of_nonpos (by linarith)]
    nlinarith
  · push Not at hmid
    rw [sub_zero, abs_of_nonneg hk0]
    nlinarith

/-- Quantitative squared-$\ell_2$ integrality bound on the unit box:
$\sum_k (y_k - \mathrm{round}(y)_k)^2 \le \phi(y)$. -/
theorem l2SqDist_roundToBinary_le_complPenalty {D : Type*} [Fintype D] {y : D → ℝ}
    (hy : IsUnitBoxVec y) :
    ∑ k : D, (y k - roundToBinary y k) ^ 2 ≤ complPenalty y := by
  rw [complPenalty_eq_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  obtain ⟨hk0, hk1⟩ := (isUnitBoxVec_iff y).mp hy k
  simp only [roundToBinary_apply]
  split_ifs with hmid
  · nlinarith
  · push Not at hmid
    nlinarith

end ComplementarityPenalty

/-! ### 3. Approximate BQP Subproblem and Hessian Shift Regularization -/

section Subproblem

variable {K D : Type*} [Fintype D]

/-- Quadratic model $\upsilon(d) = \frac{1}{2} d^\top Q d + (g - \rho \nabla\phi(\tilde{y}))^\top d$
of the penalized Lagrangian in step/coordinate argument $d$. -/
noncomputable def bqpApproxObj (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) (d : D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (d ⬝ᵥ (Q *ᵥ d)) + (g - ρ • complPenaltyGrad yTilde) ⬝ᵥ d
lemma bqpApproxObj_def (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) (d : D → ℝ) :
    bqpApproxObj Q g yTilde ρ d =
      (1 / 2 : ℝ) * (d ⬝ᵥ (Q *ᵥ d)) + (g - ρ • complPenaltyGrad yTilde) ⬝ᵥ d := rfl
@[simp] lemma bqpApproxObj_zero (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) :
    bqpApproxObj Q g yTilde ρ 0 = 0 := by simp [bqpApproxObj_def]

/-- Sign-conversion bridge identifying maximization of `bqpApproxObj Q g yTilde ρ` with
minimization of `Optimization.qpObj (-Q) (-(g - ρ • complPenaltyGrad yTilde))`. -/
theorem bqpApproxObj_eq_neg_qpObj (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) (d : D → ℝ) :
    bqpApproxObj Q g yTilde ρ d =
      -Optimization.qpObj (-Q) (-(g - ρ • complPenaltyGrad yTilde)) d := by
  rw [bqpApproxObj_def, Optimization.qpObj_def, neg_dotProduct, neg_mulVec, dotProduct_neg]
  ring

/-- Shifted-step objective $\upsilon(y - \tilde{y})$ maximized in the approximate BQP subproblem. -/
noncomputable def bqpSubproblemObj (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (y : D → ℝ) : ℝ := bqpApproxObj Q g yTilde ρ (y - yTilde)
lemma bqpSubproblemObj_def (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) (y : D → ℝ) :
    bqpSubproblemObj Q g yTilde ρ y = bqpApproxObj Q g yTilde ρ (y - yTilde) := rfl
@[simp] lemma bqpSubproblemObj_self (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) :
    bqpSubproblemObj Q g yTilde ρ yTilde = 0 := by simp [bqpSubproblemObj_def]

/-- Fixed-frame quadratic objective $\upsilon(y) = \frac{1}{2} y^\top Q y +
(g - \rho \nabla\phi(\tilde{y}))^\top y$. -/
noncomputable def bqpFixedFrameObj (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ)
    (y : D → ℝ) : ℝ := bqpApproxObj Q g yTilde ρ y
lemma bqpFixedFrameObj_def (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) (y : D → ℝ) :
    bqpFixedFrameObj Q g yTilde ρ y = bqpApproxObj Q g yTilde ρ y := rfl
@[simp] lemma bqpFixedFrameObj_zero (Q : Matrix D D ℝ) (g yTilde : D → ℝ) (ρ : ℝ) :
    bqpFixedFrameObj Q g yTilde ρ 0 = 0 := by simp [bqpFixedFrameObj_def]

/-- Feasibility predicate for the approximate BQP subproblem: linearized physical constraints
$b + A(y - \tilde{y}) \ge 0$ together with unit-box bounds $0 \le y \le \mathbf{1}$. -/
def IsBQPFeasible (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) : Prop :=
  (∀ i, 0 ≤ b i + (A *ᵥ (y - yTilde)) i) ∧ IsUnitBoxVec y
lemma isBQPFeasible_def (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) :
    IsBQPFeasible A b yTilde y =
      ((∀ i, 0 ≤ b i + (A *ᵥ (y - yTilde)) i) ∧ IsUnitBoxVec y) := rfl
@[simp, grind =] lemma isBQPFeasible_iff {A : Matrix K D ℝ} {b : K → ℝ} {yTilde y : D → ℝ} :
    IsBQPFeasible A b yTilde y ↔
      (∀ i, 0 ≤ b i + (A *ᵥ (y - yTilde)) i) ∧ IsUnitBoxVec y := Iff.rfl

/-- Feasible region $\{y \in \mathbb{R}^D \mid b + A(y - \tilde{y}) \ge 0,\; 0 \le y \le 1\}$
of the approximate BQP subproblem. -/
def bqpFeasibleSet (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ) : Set (D → ℝ) :=
  {y | IsBQPFeasible A b yTilde y}
lemma bqpFeasibleSet_def (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ) :
    bqpFeasibleSet A b yTilde = {y | IsBQPFeasible A b yTilde y} := rfl
@[simp, grind =] lemma mem_bqpFeasibleSet_iff {A : Matrix K D ℝ} {b : K → ℝ} {yTilde y : D → ℝ} :
    y ∈ bqpFeasibleSet A b yTilde ↔ IsBQPFeasible A b yTilde y := Iff.rfl

/-- The BQP feasible region `bqpFeasibleSet A b yTilde` is convex. -/
theorem convex_bqpFeasibleSet (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ) :
    Convex ℝ (bqpFeasibleSet A b yTilde) := by
  intro y₁ hy₁ y₂ hy₂ a c ha hc hac
  refine ⟨fun i ↦ ?_, convex_isUnitBoxVec hy₁.2 hy₂.2 ha hc hac⟩
  have hstep : a • y₁ + c • y₂ - yTilde = a • (y₁ - yTilde) + c • (y₂ - yTilde) := by
    have hc_eq : c = 1 - a := by linarith
    subst hc_eq
    ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hb : b i = a * b i + c * b i := by
    have hc_eq : c = 1 - a := by linarith
    subst hc_eq; ring
  rw [hstep, mulVec_add, mulVec_smul, mulVec_smul, hb]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : 0 ≤ a * (b i + (A *ᵥ (y₁ - yTilde)) i) := mul_nonneg ha (hy₁.1 i)
  have h2 : 0 ≤ c * (b i + (A *ᵥ (y₂ - yTilde)) i) := mul_nonneg hc (hy₂.1 i)
  linarith

/-- The BQP feasible region `bqpFeasibleSet A b yTilde` is closed in `D → ℝ`. -/
theorem isClosed_bqpFeasibleSet (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ) :
    IsClosed (bqpFeasibleSet A b yTilde) := by
  have hcont_aff (i : K) : Continuous fun y : D → ℝ ↦ b i + (A *ᵥ (y - yTilde)) i :=
    continuous_const.add <| continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_apply k).sub continuous_const)
  have heq : bqpFeasibleSet A b yTilde =
      (⋂ i : K, {y : D → ℝ | 0 ≤ b i + (A *ᵥ (y - yTilde)) i}) ∩
        (⋂ k : D, {y : D → ℝ | 0 ≤ y k} ∩ {y : D → ℝ | y k ≤ 1}) := by
    ext y
    simp [bqpFeasibleSet_def, isUnitBoxVec_iff, forall_and]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (hcont_aff i)).inter
    (isClosed_iInter fun k ↦ (isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_le (continuous_apply k) continuous_const))

/-- The BQP feasible region `bqpFeasibleSet A b yTilde` is compact in `D → ℝ`. -/
theorem isCompact_bqpFeasibleSet (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ) :
    IsCompact (bqpFeasibleSet A b yTilde) := by
  refine (isCompact_univ_pi fun _ : D ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_bqpFeasibleSet A b yTilde) fun y hy k _ ↦ ?_
  exact (isUnitBoxVec_iff y).mp hy.2 k

/-- Global maximizer predicate for `bqpSubproblemObj Q g yHat ρ` over `bqpFeasibleSet A b yTilde`.
-/
def IsBQPSubproblemOpt (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) : Prop :=
  IsBQPFeasible A b yTilde y ∧
    ∀ y', IsBQPFeasible A b yTilde y' →
      bqpSubproblemObj Q g yHat ρ y' ≤ bqpSubproblemObj Q g yHat ρ y

lemma isBQPSubproblemOpt_def (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) :
    IsBQPSubproblemOpt Q g yHat ρ A b yTilde y =
      (IsBQPFeasible A b yTilde y ∧
        ∀ y', IsBQPFeasible A b yTilde y' →
          bqpSubproblemObj Q g yHat ρ y' ≤ bqpSubproblemObj Q g yHat ρ y) := rfl

@[simp, grind =]
lemma isBQPSubproblemOpt_iff {Q : Matrix D D ℝ} {g yHat : D → ℝ} {ρ : ℝ}
    {A : Matrix K D ℝ} {b : K → ℝ} {yTilde y : D → ℝ} :
    IsBQPSubproblemOpt Q g yHat ρ A b yTilde y ↔
      IsBQPFeasible A b yTilde y ∧
        ∀ y', IsBQPFeasible A b yTilde y' →
          bqpSubproblemObj Q g yHat ρ y' ≤ bqpSubproblemObj Q g yHat ρ y := Iff.rfl

/-- Global maximizer predicate for `bqpFixedFrameObj Q g yHat ρ` over `bqpFeasibleSet A b yTilde`.
-/
def IsBQPFixedFrameOpt (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) : Prop :=
  IsBQPFeasible A b yTilde y ∧
    ∀ y', IsBQPFeasible A b yTilde y' →
      bqpFixedFrameObj Q g yHat ρ y' ≤ bqpFixedFrameObj Q g yHat ρ y

lemma isBQPFixedFrameOpt_def (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (yTilde y : D → ℝ) :
    IsBQPFixedFrameOpt Q g yHat ρ A b yTilde y =
      (IsBQPFeasible A b yTilde y ∧
        ∀ y', IsBQPFeasible A b yTilde y' →
          bqpFixedFrameObj Q g yHat ρ y' ≤ bqpFixedFrameObj Q g yHat ρ y) := rfl

@[simp, grind =]
lemma isBQPFixedFrameOpt_iff {Q : Matrix D D ℝ} {g yHat : D → ℝ} {ρ : ℝ}
    {A : Matrix K D ℝ} {b : K → ℝ} {yTilde y : D → ℝ} :
    IsBQPFixedFrameOpt Q g yHat ρ A b yTilde y ↔
      IsBQPFeasible A b yTilde y ∧
        ∀ y', IsBQPFeasible A b yTilde y' →
          bqpFixedFrameObj Q g yHat ρ y' ≤ bqpFixedFrameObj Q g yHat ρ y := Iff.rfl

private lemma continuous_bqpApproxObj (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ) :
    Continuous (bqpApproxObj Q g yHat ρ) := by
  have heq : bqpApproxObj Q g yHat ρ =
      fun d ↦ -Optimization.qpObj (-Q) (-(g - ρ • complPenaltyGrad yHat)) d :=
    funext (bqpApproxObj_eq_neg_qpObj Q g yHat ρ)
  rw [heq]
  exact (Optimization.continuous_qpObj _ _).neg

/-- Every nonempty BQP feasible region admits a global maximizer for `bqpSubproblemObj`, without
any definiteness or symmetry assumption on `Q`. -/
theorem exists_isBQPSubproblemOpt (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ)
    (hfeas : ∃ y₀, IsBQPFeasible A b yTilde y₀) :
    ∃ y, IsBQPSubproblemOpt Q g yHat ρ A b yTilde y := by
  have hcont : Continuous (bqpSubproblemObj Q g yHat ρ) :=
    (continuous_bqpApproxObj Q g yHat ρ).comp (continuous_id.sub continuous_const)
  obtain ⟨y, hy, hmax⟩ :=
    (isCompact_bqpFeasibleSet A b yTilde).exists_isMaxOn hfeas hcont.continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmax hy'⟩

/-- Every nonempty BQP feasible region admits a global maximizer for `bqpFixedFrameObj`, without
any definiteness or symmetry assumption on `Q`. -/
theorem exists_isBQPFixedFrameOpt (Q : Matrix D D ℝ) (g yHat : D → ℝ) (ρ : ℝ)
    (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ)
    (hfeas : ∃ y₀, IsBQPFeasible A b yTilde y₀) :
    ∃ y, IsBQPFixedFrameOpt Q g yHat ρ A b yTilde y := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_bqpFeasibleSet A b yTilde).exists_isMaxOn hfeas
    (continuous_bqpApproxObj Q g yHat ρ).continuousOn
  exact ⟨y, hy, fun y' hy' ↦ hmax hy'⟩

private lemma eq_of_isBQPSubproblemOpt_of_negDef {Q : Matrix D D ℝ} (hQ : (-Q).PosDef)
    {g yHat : D → ℝ} {ρ : ℝ} {A : Matrix K D ℝ} {b : K → ℝ} {yTilde y₁ y₂ : D → ℝ}
    (hy₁ : IsBQPSubproblemOpt Q g yHat ρ A b yTilde y₁)
    (hy₂ : IsBQPSubproblemOpt Q g yHat ρ A b yTilde y₂) : y₁ = y₂ := by
  by_contra hne
  have hm_feas : IsBQPFeasible A b yTilde ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) :=
    convex_bqpFeasibleSet A b yTilde hy₁.1 hy₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hd_ne : y₁ - yHat ≠ y₂ - yHat := fun heq ↦ hne (sub_left_inj.mp heq)
  have hm_step : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ - yHat =
      (1 / 2 : ℝ) • (y₁ - yHat) + (1 / 2 : ℝ) • (y₂ - yHat) := by
    ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let c := -(g - ρ • complPenaltyGrad yHat)
  have hsc := (Optimization.strictConvexOn_qpObj_of_posDef hQ c).2
    (Set.mem_univ (y₁ - yHat)) (Set.mem_univ (y₂ - yHat)) hd_ne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have h1 := hy₁.2 ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) hm_feas
  have h2 := hy₂.2 ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂) hm_feas
  rw [bqpSubproblemObj_def, bqpSubproblemObj_def, hm_step,
    bqpApproxObj_eq_neg_qpObj, bqpApproxObj_eq_neg_qpObj] at h1 h2
  linarith

/-- Under negative definiteness of `Q` (`(-Q).PosDef`), a nonempty BQP feasible region admits a
unique global maximizer for `bqpSubproblemObj`. -/
theorem existsUnique_isBQPSubproblemOpt_of_negDef {Q : Matrix D D ℝ} (hQ : (-Q).PosDef)
    (g yHat : D → ℝ) (ρ : ℝ) (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ)
    (hfeas : ∃ y₀, IsBQPFeasible A b yTilde y₀) :
    ∃! y, IsBQPSubproblemOpt Q g yHat ρ A b yTilde y := by
  obtain ⟨yStar, hyStar⟩ := exists_isBQPSubproblemOpt Q g yHat ρ A b yTilde hfeas
  exact ⟨yStar, hyStar, fun y hy ↦ eq_of_isBQPSubproblemOpt_of_negDef hQ hy hyStar⟩

/-- Under negative definiteness of `Q` (`(-Q).PosDef`), a nonempty BQP feasible region admits a
unique global maximizer for `bqpFixedFrameObj`. -/
theorem existsUnique_isBQPFixedFrameOpt_of_negDef {Q : Matrix D D ℝ} (hQ : (-Q).PosDef)
    (g yHat : D → ℝ) (ρ : ℝ) (A : Matrix K D ℝ) (b : K → ℝ) (yTilde : D → ℝ)
    (hfeas : ∃ y₀, IsBQPFeasible A b yTilde y₀) :
    ∃! y, IsBQPFixedFrameOpt Q g yHat ρ A b yTilde y := by
  obtain ⟨yStar, hyStar⟩ := exists_isBQPFixedFrameOpt Q g yHat ρ A b yTilde hfeas
  refine ⟨yStar, hyStar, fun y hy ↦ ?_⟩
  by_contra hne
  have hm_feas : IsBQPFeasible A b yTilde ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar) :=
    convex_bqpFeasibleSet A b yTilde hy.1 hyStar.1 (by norm_num) (by norm_num) (by norm_num)
  let c := -(g - ρ • complPenaltyGrad yHat)
  have hsc := (Optimization.strictConvexOn_qpObj_of_posDef hQ c).2
    (Set.mem_univ y) (Set.mem_univ yStar) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have h1 := hy.2 ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar) hm_feas
  have h2 := hyStar.2 ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • yStar) hm_feas
  rw [bqpFixedFrameObj_def, bqpFixedFrameObj_def,
    bqpApproxObj_eq_neg_qpObj, bqpApproxObj_eq_neg_qpObj] at h1 h2
  linarith

omit [Fintype D] in
/-- Diagonal shift regularization (`Q ← Q - ρ • 1`): if `Q` is negative semidefinite
(`(-Q).PosSemidef`) and `0 < ρ`, then `Q - ρ • 1` is strictly negative definite. -/
theorem negDef_sub_smul_one_of_negSemidef [DecidableEq D] {Q : Matrix D D ℝ} {ρ : ℝ}
    (hQ : (-Q).PosSemidef) (hρ : 0 < ρ) :
    (-(Q - ρ • (1 : Matrix D D ℝ))).PosDef := by
  have heq : -(Q - ρ • (1 : Matrix D D ℝ)) = -Q + ρ • (1 : Matrix D D ℝ) := by abel
  rw [heq]
  exact Matrix.PosDef.posSemidef_add hQ (Matrix.PosDef.one.smul hρ)

omit [Fintype D] in
/-- Diagonal shift regularization for any symmetric matrix `Q`: there exists a threshold `ρ₀` such
that for every `ρ > ρ₀`, `Q - ρ • 1` is strictly negative definite (`(-(Q - ρ • 1)).PosDef`). -/
theorem exists_negDef_sub_smul_one_of_isSymm [Finite D] [DecidableEq D]
    {Q : Matrix D D ℝ} (hQ : Q.IsSymm) :
    ∃ ρ₀ : ℝ, ∀ ρ > ρ₀, (-(Q - ρ • (1 : Matrix D D ℝ))).PosDef := by
  have := Fintype.ofFinite D
  let ρ₀ : ℝ := ∑ i : D, ∑ j : D, |Q i j|
  refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
  have hsymm : (-(Q - ρ • (1 : Matrix D D ℝ))).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have heq : -(Q - ρ • (1 : Matrix D D ℝ)) = ρ • (1 : Matrix D D ℝ) - Q := by abel
    rw [heq]
    exact (Matrix.isSymm_one.smul ρ).sub hQ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx
  have hx_sq_le (k : D) : (x k) ^ 2 ≤ x ⬝ᵥ x := by
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun j : D ↦ x j * x j)
      (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ k)
  have hx_pos : 0 < x ⬝ᵥ x := lt_of_lt_of_le (sq_pos_of_ne_zero hk₀) (hx_sq_le k₀)
  have hQ_bound : x ⬝ᵥ (Q *ᵥ x) ≤ ρ₀ * (x ⬝ᵥ x) := by
    have heq : x ⬝ᵥ (Q *ᵥ x) = ∑ i : D, ∑ j : D, Q i j * (x i * x j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; simp only [ρ₀, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hprod : |x i * x j| ≤ x ⬝ᵥ x := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), hx_sq_le i, hx_sq_le j]
    calc Q i j * (x i * x j)
        ≤ |Q i j * (x i * x j)| := le_abs_self _
      _ = |Q i j| * |x i * x j| := abs_mul _ _
      _ ≤ |Q i j| * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  have hval : star x ⬝ᵥ ((-(Q - ρ • (1 : Matrix D D ℝ))) *ᵥ x) =
      ρ * (x ⬝ᵥ x) - x ⬝ᵥ (Q *ᵥ x) := by
    simp only [star_trivial, neg_sub, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  rw [hval]
  nlinarith

end Subproblem

end Papers.arxiv_2211_06135
