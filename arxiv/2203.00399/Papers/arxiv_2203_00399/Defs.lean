module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Liu, Ling-Wei Huang, Yuan-Hai Shao,
   Wei-Jie Chen, Chun-Na Li, "Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin
   Loss", arXiv:2203.00399 (v1), https://arxiv.org/abs/2203.00399. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for Nonlinear Kernel SVM with 0-1 Soft Margin Loss

This module formalizes the core mathematical objects, operators, optimization problems,
optimality predicates, support-vector sets, and alternating direction method of multipliers
(ADMM) operators from `arXiv:2203.00399v1` under standard Lean axioms:

1. **0-1 soft-margin loss and proximal operator**: scalar 0-1 loss $\ell_{0/1}$, positive part
   $t_+$, positive-support cardinality $\|\mathbf{u}_+\|_0$ via canonical
   `EuclideanSpace.l0Norm`, and the proximal operator $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}$
   together with its exact coordinatewise and vectorwise global-minimization properties.
2. **Notation matrices and vectors (Table 1)**: training matrix $X$, label-weighted matrix $A$,
   augmented matrix $\widetilde{A} = [A, \mathbf{y}]$, diagonal label matrix
   $\mathbf{V} = \mathrm{Diag}(\mathbf{y})$, all-ones vector $\mathbf{e}$, Moore-Penrose left
   inverse $\widetilde{A}^+ = (\widetilde{A}^\top \widetilde{A})^{-1} \widetilde{A}^\top$, and
   projected matrix $H$.
3. **Linear $L_{0/1}$-SVM (Section 2.1)**: constrained primal problem, bias-regularized variant,
   linear decision function, and linear P-stationary points (`\label{pstationarypoint}`).
4. **Kernel functions and $L_{0/1}$-KSVM (Sections 2.2, 3.1, 3.2, 3.3.1)**: feature-map kernel
   functions (`\label{kernel f1}`), homogeneous coordinate augmentation
   $\widetilde{\mathbf{x}} = (\mathbf{x}^\top, 1)^\top$, kernel matrices $\mathbf{K}$ and
   $\widetilde{\mathbf{K}} = \mathbf{V}\mathbf{K}\mathbf{V}$, $L_{0/1}$-KSVM problem
   (`\label{gksvmnew}`), decision surface, KSVM P-stationary points (`\label{aaalfi}`), and
   support-vector index set $T^*$ (`\label{index}`).
5. **$L'_{0/1}$-ADMM operators (Section 3.3.2, Algorithm 1)**: augmented Lagrangian $L_\sigma$,
   working set $T_k$ (`\label{prox_T}`), primal $\mathbf{u}$-update (`\label{prox_u}`),
   row-masked Gram product $\widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T$, proximal
   $\alpha$-subproblem objective (`\label{wk1}`) and normal equation (`\label{euqation-w}`),
   masked dual update (`\label{lambda-k}`), iteration step relation (`\label{Alg-SQREDM}`), and
   stopping residuals.

## Main declarations

* `Papers.arxiv_2203_00399.zeroOneLoss`, `Papers.arxiv_2203_00399.l0PosCount`,
  `Papers.arxiv_2203_00399.proxL01Coord`, `Papers.arxiv_2203_00399.proxL01`
* `Papers.arxiv_2203_00399.dataMatrix`, `Papers.arxiv_2203_00399.labelSignedMatrix`,
  `Papers.arxiv_2203_00399.augmentedDataMatrix`, `Papers.arxiv_2203_00399.weightProjMatrix`
* `Papers.arxiv_2203_00399.linearSVMObjective`, `Papers.arxiv_2203_00399.IsLinearSVMFeasible`,
  `Papers.arxiv_2203_00399.IsLinearPStationaryWith`,
  `Papers.arxiv_2203_00399.IsLinearPStationary`
* `Papers.arxiv_2203_00399.IsKernelFunction`, `Papers.arxiv_2203_00399.augmentPoint`,
  `Papers.arxiv_2203_00399.ksvmGramMatrix`, `Papers.arxiv_2203_00399.ksvmTildeK`,
  `Papers.arxiv_2203_00399.ksvmObjective`, `Papers.arxiv_2203_00399.IsKSVMFeasible`,
  `Papers.arxiv_2203_00399.IsKSVMPStationary`, `Papers.arxiv_2203_00399.ksvmSupportSet`
* `Papers.arxiv_2203_00399.admmAugLagrangian`, `Papers.arxiv_2203_00399.admmWorkingSet`,
  `Papers.arxiv_2203_00399.admmUUpdate`, `Papers.arxiv_2203_00399.admmAlphaSubproblemObj`,
  `Papers.arxiv_2203_00399.IsAdmmAlphaNormalEq`, `Papers.arxiv_2203_00399.admmLambdaUpdate`,
  `Papers.arxiv_2203_00399.IsAdmmStep`, `Papers.arxiv_2203_00399.IsAdmmTrajectory`

## Source correspondence

* `L01-KSVM.tex` (`arXiv:2203.00399v1`):
  - Section 1 (`L156-161`) and Table 1 (`\label{TableUCIInfo}`, `L204-234`): 0-1 loss,
    positive-part $\ell_0$ count, and matrix notations.
  - Definition 1 (`\label{pstationarypoint}`, `\label{aaalfi0}`, `\label{exp-proximal1LL01}`,
    `L247-269`): linear $L_{0/1}$-SVM P-stationary point and proximal operator.
  - Definition 2 (`\label{kernel f1}`, `L295-300`): kernel function and feature map.
  - Section 3.1 (`\label{gksvmnew}`, `L341-350`) and Definition 3 (`\label{aaalfi}`,
    `\label{exp-proximal1LL0}`, `L384-403`): $L_{0/1}$-KSVM problem and P-stationary point.
  - Section 3.3.1 (`\label{index}`, `L419-422`): support-vector index set $T^*$.
  - Section 3.3.2 and Algorithm 1 (`\label{ADMM}`, `\label{prox_T}`, `\label{prox_u}`,
    `\label{dk}`, `\label{wk1}`, `\label{euqation-w}`, `\label{lambda-k}`, `\label{Alg-SQREDM}`,
    `L467-543`) and Section 4 (`L595-598`): $L'_{0/1}$-ADMM operators and stopping residuals.
-/

public noncomputable section

namespace Papers.arxiv_2203_00399

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Binary labels, 0-1 soft-margin loss, and positive-part $\ell_0$ count -/

/-- Binary classification label predicate $y_i \in \{+1, -1\}$ for all $i \in \mathrm{Fin}\,m$. -/
def IsBinaryLabelVec {m : ℕ} (y : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, y i = 1 ∨ y i = -1

theorem isBinaryLabelVec_def {m : ℕ} (y : Fin m → ℝ) :
    IsBinaryLabelVec y = ∀ i : Fin m, y i = 1 ∨ y i = -1 := by rfl

@[simp]
theorem isBinaryLabelVec_iff {m : ℕ} {y : Fin m → ℝ} :
    IsBinaryLabelVec y ↔ ∀ i : Fin m, y i = 1 ∨ y i = -1 := by rfl

theorem IsBinaryLabelVec.sq_eq_one {m : ℕ} {y : Fin m → ℝ} (hy : IsBinaryLabelVec y) (i : Fin m) :
    y i ^ 2 = 1 := by
  rcases hy i with h | h <;> simp [h]

theorem IsBinaryLabelVec.mul_self_eq_one {m : ℕ} {y : Fin m → ℝ} (hy : IsBinaryLabelVec y)
    (i : Fin m) : y i * y i = 1 := by
  rcases hy i with h | h <;> simp [h]

theorem IsBinaryLabelVec.ne_zero {m : ℕ} {y : Fin m → ℝ} (hy : IsBinaryLabelVec y) (i : Fin m) :
    y i ≠ 0 := by
  rcases hy i with h | h <;> norm_num [h]

/-- The 0-1 loss function $\ell_{0/1}(u) = 1$ if $u > 0$ and $0$ if $u \le 0$. -/
def zeroOneLoss (u : ℝ) : ℝ :=
  if 0 < u then 1 else 0

theorem zeroOneLoss_def (u : ℝ) : zeroOneLoss u = if 0 < u then 1 else 0 := by rfl

@[simp]
theorem zeroOneLoss_of_pos {u : ℝ} (hu : 0 < u) : zeroOneLoss u = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp]
theorem zeroOneLoss_of_nonpos {u : ℝ} (hu : u ≤ 0) : zeroOneLoss u = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)

theorem zeroOneLoss_nonneg (u : ℝ) : 0 ≤ zeroOneLoss u := by
  by_cases h : 0 < u
  · simp [h]
  · simp [not_lt.mp h]

/-- Scalar positive part $t_+ = \max(t, 0)$ for $t \in \mathbb{R}$. -/
def posPart (t : ℝ) : ℝ :=
  max t 0

theorem posPart_def (t : ℝ) : posPart t = max t 0 := by rfl

@[simp]
theorem posPart_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPart t = 0 :=
  max_eq_right ht

theorem posPart_of_pos {t : ℝ} (ht : 0 < t) : posPart t = t :=
  max_eq_left ht.le

@[simp]
theorem posPart_ne_zero_iff {t : ℝ} : posPart t ≠ 0 ↔ 0 < t := by
  rw [posPart]
  constructor
  · intro h
    by_contra hle
    exact h (max_eq_right (not_lt.mp hle))
  · intro ht
    rw [max_eq_left ht.le]
    exact ht.ne'

/-- Coordinatewise positive part $\mathbf{u}_+ = ((u_1)_+, \dots, (u_m)_+)^\top$ in
$\mathbb{R}^m$. -/
def vecPosPart {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ posPart (u i)

theorem vecPosPart_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    vecPosPart u = WithLp.toLp 2 fun i ↦ posPart (u i) := by rfl

@[simp]
theorem vecPosPart_apply {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    vecPosPart u i = posPart (u i) := by rfl

/-- Positive-support cardinality $\|\mathbf{u}_+\|_0 = \|(\mathbf{u})_+\|_0$, defined via the
canonical $\ell_0$ support cardinality `EuclideanSpace.l0Norm`. -/
def l0PosCount {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) : ℕ :=
  EuclideanSpace.l0Norm (vecPosPart u)

theorem l0PosCount_def {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    l0PosCount u = EuclideanSpace.l0Norm (vecPosPart u) := by rfl

/-- $\|\mathbf{u}_+\|_0$ counts the strictly positive coordinates $\{i : u_i > 0\}$. -/
theorem l0PosCount_eq_card_pos {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    l0PosCount u = (by classical exact (Finset.univ.filter fun i : Fin m ↦ 0 < u i).card) := by
  classical
  simp only [l0PosCount, EuclideanSpace.l0Norm_def, vecPosPart_apply, posPart_ne_zero_iff]

/-- Exact sum identity $\sum_{i=1}^m \ell_{0/1}(u_i) = \|\mathbf{u}_+\|_0$. -/
theorem sum_zeroOneLoss_eq_l0PosCount {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, zeroOneLoss (u i)) = (l0PosCount u : ℝ) := by
  classical
  rw [l0PosCount_eq_card_pos]
  simp [zeroOneLoss]

/-! ### 2. Proximal operator of the 0-1 soft-margin loss -/

/-- Scalar coordinate formula for $[\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{z})]_i$:
returns $0$ when $0 < z \le \sqrt{2 \gamma C}$, and $z$ otherwise. -/
def proxL01Coord (γ C z : ℝ) : ℝ :=
  if 0 < z ∧ z ≤ √(2 * γ * C) then 0 else z

theorem proxL01Coord_def (γ C z : ℝ) :
    proxL01Coord γ C z = if 0 < z ∧ z ≤ √(2 * γ * C) then 0 else z := by rfl

theorem proxL01Coord_of_mem_Ioc {γ C z : ℝ} (hz : z ∈ Set.Ioc 0 (√(2 * γ * C))) :
    proxL01Coord γ C z = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

theorem proxL01Coord_of_notMem_Ioc {γ C z : ℝ} (hz : z ∉ Set.Ioc 0 (√(2 * γ * C))) :
    proxL01Coord γ C z = z :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hz

@[simp]
theorem proxL01Coord_of_nonpos {γ C z : ℝ} (hz : z ≤ 0) : proxL01Coord γ C z = z :=
  proxL01Coord_of_notMem_Ioc fun h ↦ h.1.not_ge hz

theorem proxL01Coord_of_gt {γ C z : ℝ} (hz : √(2 * γ * C) < z) : proxL01Coord γ C z = z :=
  proxL01Coord_of_notMem_Ioc fun h ↦ h.2.not_gt hz

/-- Every output of `proxL01Coord γ C z` is either $0$ or $z$. -/
theorem proxL01Coord_eq_zero_or_self (γ C z : ℝ) :
    proxL01Coord γ C z = 0 ∨ proxL01Coord γ C z = z := by
  by_cases h : z ∈ Set.Ioc 0 (√(2 * γ * C))
  · exact Or.inl (proxL01Coord_of_mem_Ioc h)
  · exact Or.inr (proxL01Coord_of_notMem_Ioc h)

/-- Scalar global optimality of `proxL01Coord γ C z` for the 1D proximal objective
$u \mapsto C \ell_{0/1}(u) + \frac{1}{2\gamma}(u - z)^2$ when $\gamma > 0$ and $C > 0$. -/
theorem proxL01Coord_minimal {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C) (z u : ℝ) :
    C * zeroOneLoss (proxL01Coord γ C z) + (proxL01Coord γ C z - z) ^ 2 / (2 * γ) ≤
      C * zeroOneLoss u + (u - z) ^ 2 / (2 * γ) := by
  have h2γ : 0 < 2 * γ := by linarith
  have h2γC : 0 ≤ 2 * γ * C := by positivity
  by_cases hz0 : z ≤ 0
  · rw [proxL01Coord_of_nonpos hz0, zeroOneLoss_of_nonpos hz0, mul_zero, zero_add, sub_self,
      zero_pow two_ne_zero, zero_div]
    exact add_nonneg (mul_nonneg hC.le (zeroOneLoss_nonneg u)) (by positivity)
  · push Not at hz0
    by_cases hle : z ≤ √(2 * γ * C)
    · rw [proxL01Coord_of_mem_Ioc ⟨hz0, hle⟩, zeroOneLoss_of_nonpos le_rfl, mul_zero, zero_add,
        zero_sub, neg_sq]
      by_cases hu : 0 < u
      · rw [zeroOneLoss_of_pos hu, mul_one]
        have hsq : z ^ 2 ≤ 2 * γ * C := by
          calc
            z ^ 2 ≤ √(2 * γ * C) ^ 2 := pow_le_pow_left₀ hz0.le hle 2
            _ = 2 * γ * C := Real.sq_sqrt h2γC
        have hdiv : z ^ 2 / (2 * γ) ≤ C := (div_le_iff₀ h2γ).mpr (by linarith)
        have hnn : 0 ≤ (u - z) ^ 2 / (2 * γ) := by positivity
        linarith
      · push Not at hu
        rw [zeroOneLoss_of_nonpos hu, mul_zero, zero_add]
        refine div_le_div_of_nonneg_right ?_ h2γ.le
        nlinarith
    · push Not at hle
      rw [proxL01Coord_of_gt hle, zeroOneLoss_of_pos hz0, mul_one, sub_self, zero_pow two_ne_zero,
        zero_div, add_zero]
      by_cases hu : 0 < u
      · rw [zeroOneLoss_of_pos hu, mul_one]
        have hnn : 0 ≤ (u - z) ^ 2 / (2 * γ) := by positivity
        linarith
      · push Not at hu
        rw [zeroOneLoss_of_nonpos hu, mul_zero, zero_add]
        have hsq : 2 * γ * C < z ^ 2 := by
          calc
            2 * γ * C = √(2 * γ * C) ^ 2 := (Real.sq_sqrt h2γC).symm
            _ < z ^ 2 := pow_lt_pow_left₀ hle (Real.sqrt_nonneg _) (by decide)
        have huz : z ^ 2 ≤ (u - z) ^ 2 := by nlinarith
        have hcle : C ≤ z ^ 2 / (2 * γ) := (le_div_iff₀ h2γ).mpr (by linarith)
        exact hcle.trans (div_le_div_of_nonneg_right huz h2γ.le)

/-- Vector proximal operator $\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{z})$ on
`EuclideanSpace ℝ (Fin m)`, defined coordinatewise by `proxL01Coord`. -/
def proxL01 {m : ℕ} (γ C : ℝ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ proxL01Coord γ C (z i)

theorem proxL01_def {m : ℕ} (γ C : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    proxL01 γ C z = WithLp.toLp 2 fun i ↦ proxL01Coord γ C (z i) := by rfl

@[simp]
theorem proxL01_apply {m : ℕ} (γ C : ℝ) (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    proxL01 γ C z i = proxL01Coord γ C (z i) := by rfl

/-- Vector global optimality of `proxL01 γ C z` for the proximal minimization problem
$\min_{\mathbf{u} \in \mathbb{R}^m} C \|\mathbf{u}_+\|_0 +
\frac{1}{2\gamma}\|\mathbf{u}-\mathbf{z}\|^2$ when $\gamma > 0$ and $C > 0$. -/
theorem proxL01_minimal {m : ℕ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (z u : EuclideanSpace ℝ (Fin m)) :
    C * (l0PosCount (proxL01 γ C z) : ℝ) + ‖proxL01 γ C z - z‖ ^ 2 / (2 * γ) ≤
      C * (l0PosCount u : ℝ) + ‖u - z‖ ^ 2 / (2 * γ) := by
  rw [← sum_zeroOneLoss_eq_l0PosCount, ← sum_zeroOneLoss_eq_l0PosCount,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [Real.norm_eq_abs, sq_abs] using proxL01Coord_minimal hγ hC (z i) (u i)

/-! ### 3. Notation matrices and vectors -/

/-- The all-ones vector $\mathbf{e} = (1, \dots, 1)^\top \in \mathbb{R}^m$. -/
def onesVec (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

theorem onesVec_def (m : ℕ) : onesVec m = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem onesVec_apply (m : ℕ) (i : Fin m) : onesVec m i = 1 := by rfl

/-- Training data matrix
$X = [\mathbf{x}_1 \ \dots \ \mathbf{x}_m]^\top \in \mathbb{R}^{m \times n}$. -/
def dataMatrix {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ x i j

theorem dataMatrix_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    dataMatrix x = Matrix.of fun i j ↦ x i j := by rfl

@[simp]
theorem dataMatrix_apply {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    dataMatrix x i j = x i j := by rfl

/-- Label-weighted data matrix
$A = [y_1 \mathbf{x}_1 \ \dots \ y_m \mathbf{x}_m]^\top \in \mathbb{R}^{m \times n}$. -/
def labelSignedMatrix {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ y i * x i j

theorem labelSignedMatrix_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    labelSignedMatrix x y = Matrix.of fun i j ↦ y i * x i j := by rfl

@[simp]
theorem labelSignedMatrix_apply {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (i : Fin m) (j : Fin n) : labelSignedMatrix x y i j = y i * x i j := by rfl

/-- Diagonal label matrix $\mathbf{V} = \mathrm{Diag}(\mathbf{y}) \in \mathbb{R}^{m \times m}$. -/
def labelDiag {m : ℕ} (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal y

theorem labelDiag_def {m : ℕ} (y : Fin m → ℝ) : labelDiag y = Matrix.diagonal y := by rfl

@[simp]
theorem labelDiag_apply_self {m : ℕ} (y : Fin m → ℝ) (i : Fin m) : labelDiag y i i = y i := by
  simp [labelDiag]

/-- Matrix factorization $A = \mathbf{V} X$ relating `labelSignedMatrix`, `labelDiag`, and
`dataMatrix`. -/
theorem labelSignedMatrix_eq_labelDiag_mul_dataMatrix {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    labelSignedMatrix x y = labelDiag y * dataMatrix x := by
  ext i j
  simp [labelDiag, Matrix.diagonal_mul]

/-- Augmented matrix $\widetilde{A} = [A, \mathbf{y}] \in \mathbb{R}^{m \times (n + 1)}$. -/
def augmentedDataMatrix {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.snoc (fun j : Fin n ↦ y i * x i j) (y i)

theorem augmentedDataMatrix_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    augmentedDataMatrix x y =
      Matrix.of fun i ↦ Fin.snoc (fun j : Fin n ↦ y i * x i j) (y i) := by rfl

@[simp]
theorem augmentedDataMatrix_castSucc {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (i : Fin m) (j : Fin n) :
    augmentedDataMatrix x y i j.castSucc = y i * x i j := by
  simp [augmentedDataMatrix]

@[simp]
theorem augmentedDataMatrix_last {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (i : Fin m) : augmentedDataMatrix x y i (Fin.last n) = y i := by
  simp [augmentedDataMatrix]

/-- Full column rank predicate for a rectangular real matrix $M \in \mathbb{R}^{m \times k}$:
the linear map $v \mapsto M v$ is injective. -/
def HasFullColumnRank {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : Prop :=
  Function.Injective M.mulVec

theorem hasFullColumnRank_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    HasFullColumnRank M = Function.Injective M.mulVec := by rfl

@[simp]
theorem hasFullColumnRank_iff {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ} :
    HasFullColumnRank M ↔ Function.Injective M.mulVec := by rfl

/-- Left normal-equation matrix $M^+ = (M^\top M)^{-1} M^\top \in \mathbb{R}^{k \times m}$
associated with a rectangular matrix $M \in \mathbb{R}^{m \times k}$. -/
def leftPseudoinverse {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin k) (Fin m) ℝ :=
  (Mᵀ * M)⁻¹ * Mᵀ

theorem leftPseudoinverse_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    leftPseudoinverse M = (Mᵀ * M)⁻¹ * Mᵀ := by rfl

/-- Coordinate projection block matrix $\mathrm{diag}(I_{n \times n}, 0) \in
\mathbb{R}^{(n+1) \times (n+1)}$ zeroing out the last (bias) coordinate. -/
def featureCoordProj (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) 0)

theorem featureCoordProj_def (n : ℕ) :
    featureCoordProj n = Matrix.diagonal (Fin.snoc (fun _ : Fin n ↦ (1 : ℝ)) 0) := by rfl

/-- Projected pseudoinverse matrix
$H = \begin{bmatrix} I_{n \times n} & \mathbf{0} \\ \mathbf{0} & 0 \end{bmatrix} \widetilde{A}^+
\in \mathbb{R}^{(n+1) \times m}$ mapping slack vectors to weight-space coordinates. -/
def weightProjMatrix {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    Matrix (Fin (n + 1)) (Fin m) ℝ :=
  featureCoordProj n * leftPseudoinverse (augmentedDataMatrix x y)

theorem weightProjMatrix_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    weightProjMatrix x y = featureCoordProj n * leftPseudoinverse (augmentedDataMatrix x y) := by
  rfl

/-! ### 4. Linear $L_{0/1}$-SVM (Section 2.1) -/

/-- Linear decision function $f(\mathbf{z}) = \langle \mathbf{w}, \mathbf{z} \rangle + b$. -/
def linearDecisionFun {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪w, z⟫_ℝ + b

theorem linearDecisionFun_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    linearDecisionFun w b = fun z ↦ ⟪w, z⟫_ℝ + b := by rfl

@[simp]
theorem linearDecisionFun_apply {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : linearDecisionFun w b z = ⟪w, z⟫_ℝ + b := by rfl

/-- Objective function $\frac{1}{2}\|\mathbf{w}\|^2 + C \|\mathbf{u}_+\|_0$ of the linear
$L_{0/1}$-SVM primal problem. -/
def linearSVMObjective {m n : ℕ} (C : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + C * (l0PosCount p.2.2 : ℝ)

theorem linearSVMObjective_def {m n : ℕ} (C : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    linearSVMObjective C p = (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + C * (l0PosCount p.2.2 : ℝ) := by rfl

@[simp]
theorem linearSVMObjective_mk {m n : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    linearSVMObjective C (w, b, u) = (1 / 2 : ℝ) * ‖w‖ ^ 2 + C * (l0PosCount u : ℝ) := by rfl

/-- Bias-regularized linear $L_{0/1}$-SVM objective $\frac{1}{2}\|\mathbf{w}\|^2 +
\frac{1}{2} b^2 + C \|\mathbf{u}_+\|_0$. -/
def biasRegLinearSVMObjective {m n : ℕ} (C : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * p.2.1 ^ 2 + C * (l0PosCount p.2.2 : ℝ)

theorem biasRegLinearSVMObjective_def {m n : ℕ} (C : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :
    biasRegLinearSVMObjective C p =
      (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (1 / 2 : ℝ) * p.2.1 ^ 2 + C * (l0PosCount p.2.2 : ℝ) := by rfl

@[simp]
theorem biasRegLinearSVMObjective_mk {m n : ℕ} (C : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    biasRegLinearSVMObjective C (w, b, u) =
      (1 / 2 : ℝ) * ‖w‖ ^ 2 + (1 / 2 : ℝ) * b ^ 2 + C * (l0PosCount u : ℝ) := by rfl

/-- Primal equality constraint $\mathbf{u} + A \mathbf{w} + b \mathbf{y} = \mathbf{e}$ of the
linear $L_{0/1}$-SVM problem. -/
def IsLinearSVMFeasible {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  u + (labelSignedMatrix x y).toEuclideanLin w + b • WithLp.toLp 2 y = onesVec m

theorem isLinearSVMFeasible_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    IsLinearSVMFeasible x y w b u =
      (u + (labelSignedMatrix x y).toEuclideanLin w + b • WithLp.toLp 2 y = onesVec m) := by rfl

@[simp]
theorem isLinearSVMFeasible_iff {m n : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin n)} {y : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin n)} {b : ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    IsLinearSVMFeasible x y w b u ↔
      u + (labelSignedMatrix x y).toEuclideanLin w + b • WithLp.toLp 2 y = onesVec m := by rfl

/-- Feasible set $\{(\mathbf{w}, b, \mathbf{u}) : \mathbf{u} + A \mathbf{w} + b \mathbf{y} =
\mathbf{e}\}$ of the linear $L_{0/1}$-SVM problem. -/
def linearSVMFeasibleSet {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | IsLinearSVMFeasible x y p.1 p.2.1 p.2.2}

theorem linearSVMFeasibleSet_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    linearSVMFeasibleSet x y = {p | IsLinearSVMFeasible x y p.1 p.2.1 p.2.2} := by rfl

@[simp]
theorem mem_linearSVMFeasibleSet_iff {m n : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin n)}
    {y : Fin m → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ linearSVMFeasibleSet x y ↔ IsLinearSVMFeasible x y p.1 p.2.1 p.2.2 := by rfl

/-- Proximal stationary (P-stationary) system of the linear $L_{0/1}$-SVM at step size
$\gamma > 0$ and multiplier $\boldsymbol{\lambda} \in \mathbb{R}^m$: requires $0 < \gamma$,
$\mathbf{w} + A^\top \boldsymbol{\lambda} = \mathbf{0}$,
$\langle \mathbf{y}, \boldsymbol{\lambda} \rangle = 0$, primal feasibility
$\mathbf{u} + A\mathbf{w} + b\mathbf{y} = \mathbf{e}$, and the proximal fixed-point identity
$\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \boldsymbol{\lambda}) = \mathbf{u}$.
-/
def IsLinearPStationaryAt {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (C γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u lam : EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < γ ∧
    w + (labelSignedMatrix x y)ᵀ.toEuclideanLin lam = 0 ∧
    ⟪WithLp.toLp 2 y, lam⟫_ℝ = 0 ∧
    IsLinearSVMFeasible x y w b u ∧
    proxL01 γ C (u - γ • lam) = u

theorem isLinearPStationaryAt_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (C γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (u lam : EuclideanSpace ℝ (Fin m)) :
    IsLinearPStationaryAt x y C γ w b u lam =
      (0 < γ ∧
        w + (labelSignedMatrix x y)ᵀ.toEuclideanLin lam = 0 ∧
        ⟪WithLp.toLp 2 y, lam⟫_ℝ = 0 ∧
        IsLinearSVMFeasible x y w b u ∧
        proxL01 γ C (u - γ • lam) = u) := by rfl

/-- Proximal stationary (P-stationary) point of the linear $L_{0/1}$-SVM at a given parameter
$\gamma > 0$: there exists a multiplier $\boldsymbol{\lambda} \in \mathbb{R}^m$ satisfying
`IsLinearPStationaryAt`. -/
def IsLinearPStationaryWith {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (C γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ lam : EuclideanSpace ℝ (Fin m), IsLinearPStationaryAt x y C γ w b u lam

theorem isLinearPStationaryWith_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (C γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) :
    IsLinearPStationaryWith x y C γ w b u =
      ∃ lam : EuclideanSpace ℝ (Fin m), IsLinearPStationaryAt x y C γ w b u lam := by rfl

/-- Proximal stationary (P-stationary) point of the linear $L_{0/1}$-SVM: there exist $\gamma > 0$
and $\boldsymbol{\lambda} \in \mathbb{R}^m$ satisfying `IsLinearPStationaryAt`. -/
def IsLinearPStationary {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (C : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ γ : ℝ, IsLinearPStationaryWith x y C γ w b u

theorem isLinearPStationary_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (C : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    IsLinearPStationary x y C w b u = ∃ γ : ℝ, IsLinearPStationaryWith x y C γ w b u := by rfl

/-! ### 5. Kernel function (Definition 2) and $L_{0/1}$-KSVM (Sections 3.1, 3.2, 3.3.1) -/

universe u

/-- Feature-map kernel predicate: a binary function $k : \mathcal{X} \times \mathcal{X} \to
\mathbb{R}$ is a kernel function if there exist a real inner product space $\mathscr{H}$ and a
feature map $\Phi : \mathcal{X} \to \mathscr{H}$ such that
$k(x_1, x_2) = \langle \Phi(x_1), \Phi(x_2) \rangle$ for all $x_1, x_2 \in \mathcal{X}$. -/
def IsKernelFunction {X : Type u} (k : X → X → ℝ) : Prop :=
  ∃ (H : Type u) (_ : SeminormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (Φ : X → H),
    ∀ x₁ x₂ : X, k x₁ x₂ = ⟪Φ x₁, Φ x₂⟫_ℝ

theorem isKernelFunction_def {X : Type u} (k : X → X → ℝ) :
    IsKernelFunction k =
      ∃ (H : Type u) (_ : SeminormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (Φ : X → H),
        ∀ x₁ x₂ : X, k x₁ x₂ = ⟪Φ x₁, Φ x₂⟫_ℝ := by rfl

/-- Homogeneous coordinate augmentation $\widetilde{\mathbf{x}} = (\mathbf{x}^\top, 1)^\top \in
\mathbb{R}^{n+1}$ of an input point $\mathbf{x} \in \mathbb{R}^n$. -/
def augmentPoint {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc z 1)

theorem augmentPoint_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    augmentPoint z = WithLp.toLp 2 (Fin.snoc z 1) := by rfl

@[simp]
theorem augmentPoint_castSucc {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    augmentPoint z j.castSucc = z j := by
  simp [augmentPoint]

@[simp]
theorem augmentPoint_last {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    augmentPoint z (Fin.last n) = 1 := by
  simp [augmentPoint]

/-- Inner product of augmented points:
$\langle \widetilde{\mathbf{z}}_1, \widetilde{\mathbf{z}}_2 \rangle =
\langle \mathbf{z}_1, \mathbf{z}_2 \rangle + 1$. -/
theorem inner_augmentPoint {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪augmentPoint z₁, augmentPoint z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ + 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc, mul_comm]

/-- Kernel Gram matrix $\mathbf{K} = [k(\widetilde{\mathbf{x}}_i, \widetilde{\mathbf{x}}_j)]_{i,j}$
on the homogeneously augmented training points. -/
def ksvmGramMatrix {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ k (augmentPoint (x i)) (augmentPoint (x j))

theorem ksvmGramMatrix_def {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    ksvmGramMatrix k x = Matrix.of fun i j ↦ k (augmentPoint (x i)) (augmentPoint (x j)) := by rfl

@[simp]
theorem ksvmGramMatrix_apply {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    ksvmGramMatrix k x i j = k (augmentPoint (x i)) (augmentPoint (x j)) := by rfl

/-- Label-conjugated kernel matrix $\widetilde{\mathbf{K}} = \mathbf{V}\mathbf{K}\mathbf{V} \in
\mathbb{R}^{m \times m}$. -/
def ksvmTildeK {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  labelDiag y * ksvmGramMatrix k x * labelDiag y

theorem ksvmTildeK_def {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    ksvmTildeK k x y = labelDiag y * ksvmGramMatrix k x * labelDiag y := by rfl

@[simp]
theorem ksvmTildeK_apply {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) (i j : Fin m) :
    ksvmTildeK k x y i j = y i * k (augmentPoint (x i)) (augmentPoint (x j)) * y j := by
  simp [ksvmTildeK, labelDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Decision function $f(\widetilde{\mathbf{z}}) = -\sum_{i=1}^m \alpha_i y_i
k(\widetilde{\mathbf{x}}_i, \widetilde{\mathbf{z}})$ of the $L_{0/1}$-KSVM classifier. -/
def ksvmDecisionFun {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin m, α i * y i * k (augmentPoint (x i)) (augmentPoint z)

theorem ksvmDecisionFun_def {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    ksvmDecisionFun k x y α =
      fun z ↦ -∑ i : Fin m, α i * y i * k (augmentPoint (x i)) (augmentPoint z) := by rfl

@[simp]
theorem ksvmDecisionFun_apply {m n : ℕ}
    (k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    ksvmDecisionFun k x y α z =
      -∑ i : Fin m, α i * y i * k (augmentPoint (x i)) (augmentPoint z) := by rfl

/-- Objective function $\frac{1}{2} \alpha^\top \widetilde{\mathbf{K}} \alpha +
C \|\mathbf{u}_+\|_0$ of the $L_{0/1}$-KSVM primal problem. -/
def ksvmObjective {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪p.1, tildeK.toEuclideanLin p.1⟫_ℝ + C * (l0PosCount p.2 : ℝ)

theorem ksvmObjective_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    ksvmObjective tildeK C p =
      (1 / 2 : ℝ) * ⟪p.1, tildeK.toEuclideanLin p.1⟫_ℝ + C * (l0PosCount p.2 : ℝ) := by rfl

@[simp]
theorem ksvmObjective_mk {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C : ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    ksvmObjective tildeK C (α, u) =
      (1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ + C * (l0PosCount u : ℝ) := by rfl

/-- Primal equality constraint $\mathbf{u} - \widetilde{\mathbf{K}} \alpha = \mathbf{e}$ of the
$L_{0/1}$-KSVM problem. -/
def IsKSVMFeasible {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) : Prop :=
  u - tildeK.toEuclideanLin α = onesVec m

theorem isKSVMFeasible_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    IsKSVMFeasible tildeK α u = (u - tildeK.toEuclideanLin α = onesVec m) := by rfl

@[simp]
theorem isKSVMFeasible_iff {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {α u : EuclideanSpace ℝ (Fin m)} :
    IsKSVMFeasible tildeK α u ↔ u - tildeK.toEuclideanLin α = onesVec m := by rfl

/-- Feasible set $\Theta = \{(\alpha, \mathbf{u}) : \mathbf{u} - \widetilde{\mathbf{K}}\alpha =
\mathbf{e}\}$ of the $L_{0/1}$-KSVM problem. -/
def ksvmFeasibleSet {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) :
    Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | IsKSVMFeasible tildeK p.1 p.2}

theorem ksvmFeasibleSet_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) :
    ksvmFeasibleSet tildeK = {p | IsKSVMFeasible tildeK p.1 p.2} := by rfl

@[simp]
theorem mem_ksvmFeasibleSet_iff {m : ℕ} {tildeK : Matrix (Fin m) (Fin m) ℝ}
    {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)} :
    p ∈ ksvmFeasibleSet tildeK ↔ IsKSVMFeasible tildeK p.1 p.2 := by rfl

/-- Proximal stationary (P-stationary) point of $L_{0/1}$-KSVM at parameter $\gamma > 0$: requires
$0 < \gamma$, primal feasibility $\mathbf{u} - \widetilde{\mathbf{K}}\alpha = \mathbf{e}$, and the
proximal fixed-point equation
$\mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} - \gamma \alpha) = \mathbf{u}$. -/
def IsKSVMPStationary {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C γ : ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < γ ∧ IsKSVMFeasible tildeK α u ∧ proxL01 γ C (u - γ • α) = u

theorem isKSVMPStationary_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C γ : ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    IsKSVMPStationary tildeK C γ α u =
      (0 < γ ∧ IsKSVMFeasible tildeK α u ∧ proxL01 γ C (u - γ • α) = u) := by rfl

/-- Support-vector index set
$T^* = \{i \in \mathrm{Fin}\,m : u_i - \gamma \alpha_i \in (0, \sqrt{2\gamma C}]\}$ of
$L_{0/1}$-KSVM. -/
def ksvmSupportSet {m : ℕ} (γ C : ℝ) (α u : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ 0 < u i - γ * α i ∧ u i - γ * α i ≤ √(2 * γ * C)

theorem ksvmSupportSet_def {m : ℕ} (γ C : ℝ) (α u : EuclideanSpace ℝ (Fin m)) :
    ksvmSupportSet γ C α u = (by
      classical
      exact Finset.univ.filter fun i : Fin m ↦
        0 < u i - γ * α i ∧ u i - γ * α i ≤ √(2 * γ * C)) := by rfl

@[simp]
theorem mem_ksvmSupportSet_iff {m : ℕ} {γ C : ℝ} {α u : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ ksvmSupportSet γ C α u ↔ 0 < u i - γ * α i ∧ u i - γ * α i ≤ √(2 * γ * C) := by
  classical
  simp [ksvmSupportSet]

/-! ### 6. $L'_{0/1}$-ADMM operators and stopping residuals (Section 3.3.2 & Section 4) -/

/-- Coordinate masking projection $\mathbf{v}_T \in \mathbb{R}^m$ setting coordinates outside
$T \subseteq \mathrm{Fin}\,m$ to $0$. -/
def maskVec {m : ℕ} (T : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) := by
  classical
  exact WithLp.toLp 2 fun i ↦ if i ∈ T then v i else 0

theorem maskVec_def {m : ℕ} (T : Finset (Fin m)) (v : EuclideanSpace ℝ (Fin m)) :
    maskVec T v = (by classical exact WithLp.toLp 2 fun i ↦ if i ∈ T then v i else 0) := by rfl

@[simp]
theorem maskVec_apply_of_mem {m : ℕ} {T : Finset (Fin m)} (v : EuclideanSpace ℝ (Fin m))
    {i : Fin m} (hi : i ∈ T) : maskVec T v i = v i := by
  classical
  simp [maskVec, hi]

@[simp]
theorem maskVec_apply_of_notMem {m : ℕ} {T : Finset (Fin m)} (v : EuclideanSpace ℝ (Fin m))
    {i : Fin m} (hi : i ∉ T) : maskVec T v i = 0 := by
  classical
  simp [maskVec, hi]

/-- Diagonal projection matrix $P_T = \mathrm{Diag}(\mathbf{1}_T) \in \mathbb{R}^{m \times m}$ onto
$T \subseteq \mathrm{Fin}\,m$, so that $\widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T =
\widetilde{\mathbf{K}}^\top P_T \widetilde{\mathbf{K}}$ and
$\widetilde{\mathbf{K}}_T^\top \mathbf{v}_T = \widetilde{\mathbf{K}}^\top (P_T \mathbf{v})$. -/
def maskDiagMatrix {m : ℕ} (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ := by
  classical
  exact Matrix.diagonal fun i : Fin m ↦ if i ∈ T then (1 : ℝ) else 0

theorem maskDiagMatrix_def {m : ℕ} (T : Finset (Fin m)) :
    maskDiagMatrix T =
      (by classical exact Matrix.diagonal fun i : Fin m ↦ if i ∈ T then (1 : ℝ) else 0) := by rfl

/-- Row-submatrix Gram product $\widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T \in
\mathbb{R}^{m \times m}$ for a working set $T \subseteq \mathrm{Fin}\,m$. -/
def rowSubmatrixGram {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (T : Finset (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  tildeKᵀ * maskDiagMatrix T * tildeK

theorem rowSubmatrixGram_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (T : Finset (Fin m)) :
    rowSubmatrixGram tildeK T = tildeKᵀ * maskDiagMatrix T * tildeK := by rfl

/-- Augmented Lagrangian $L_\sigma(\alpha; \mathbf{u}; \boldsymbol{\lambda})$ of $L_{0/1}$-KSVM
with penalty parameter $\sigma$. -/
def admmAugLagrangian {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C σ : ℝ)
    (α u lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ + C * (l0PosCount u : ℝ) +
    ⟪lam, u - onesVec m - tildeK.toEuclideanLin α⟫_ℝ +
    (σ / 2) * ‖u - onesVec m - tildeK.toEuclideanLin α‖ ^ 2

theorem admmAugLagrangian_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C σ : ℝ)
    (α u lam : EuclideanSpace ℝ (Fin m)) :
    admmAugLagrangian tildeK C σ α u lam =
      (1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ + C * (l0PosCount u : ℝ) +
        ⟪lam, u - onesVec m - tildeK.toEuclideanLin α⟫_ℝ +
        (σ / 2) * ‖u - onesVec m - tildeK.toEuclideanLin α‖ ^ 2 := by rfl

/-- Auxiliary vector $\mathbf{z} = \mathbf{e} + \widetilde{\mathbf{K}}\alpha -
\boldsymbol{\lambda} / \sigma$ entering the primal $\mathbf{u}$-subproblem. -/
def admmZVec {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (α lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  onesVec m + tildeK.toEuclideanLin α - (1 / σ) • lam

theorem admmZVec_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (α lam : EuclideanSpace ℝ (Fin m)) :
    admmZVec tildeK σ α lam = onesVec m + tildeK.toEuclideanLin α - (1 / σ) • lam := by rfl

/-- Active working set $T = \{i \in \mathrm{Fin}\,m : z_i \in (0, \sqrt{2C/\sigma}]\}$ for the
proximal $\mathbf{u}$-update. -/
def admmWorkingSet {m : ℕ} (C σ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ 0 < z i ∧ z i ≤ √(2 * C / σ)

theorem admmWorkingSet_def {m : ℕ} (C σ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    admmWorkingSet C σ z =
      (by classical exact Finset.univ.filter fun i : Fin m ↦ 0 < z i ∧ z i ≤ √(2 * C / σ)) := by
  rfl

@[simp]
theorem mem_admmWorkingSet_iff {m : ℕ} {C σ : ℝ} {z : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ admmWorkingSet C σ z ↔ 0 < z i ∧ z i ≤ √(2 * C / σ) := by
  classical
  simp [admmWorkingSet]

/-- Closed-form primal $\mathbf{u}$-update setting coordinates in `admmWorkingSet C σ z` to $0$
and retaining $\mathbf{z}$ on the complement. -/
def admmUUpdate {m : ℕ} (C σ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  maskVec (admmWorkingSet C σ z)ᶜ z

theorem admmUUpdate_def {m : ℕ} (C σ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    admmUUpdate C σ z = maskVec (admmWorkingSet C σ z)ᶜ z := by rfl

/-- Proximal $\alpha$-subproblem objective with complement Gram term
$D = -\widetilde{\mathbf{K}}_{\overline{T}}^\top \widetilde{\mathbf{K}}_{\overline{T}}$. -/
def admmAlphaSubproblemObj {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (T : Finset (Fin m)) (αPrev uNext lam : EuclideanSpace ℝ (Fin m))
    (α : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ -
    (σ / 2) * ⟪α - αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin (α - αPrev)⟫_ℝ -
    ⟪lam, tildeK.toEuclideanLin α⟫_ℝ +
    (σ / 2) * ‖uNext - onesVec m - tildeK.toEuclideanLin α‖ ^ 2

theorem admmAlphaSubproblemObj_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (T : Finset (Fin m)) (αPrev uNext lam : EuclideanSpace ℝ (Fin m))
    (α : EuclideanSpace ℝ (Fin m)) :
    admmAlphaSubproblemObj tildeK σ T αPrev uNext lam α =
      (1 / 2 : ℝ) * ⟪α, tildeK.toEuclideanLin α⟫_ℝ -
        (σ / 2) * ⟪α - αPrev, (rowSubmatrixGram tildeK Tᶜ).toEuclideanLin (α - αPrev)⟫_ℝ -
        ⟪lam, tildeK.toEuclideanLin α⟫_ℝ +
        (σ / 2) * ‖uNext - onesVec m - tildeK.toEuclideanLin α‖ ^ 2 := by rfl

/-- Auxiliary vector $\mathbf{v} = \mathbf{u}_{\mathrm{next}} - \mathbf{e} +
\boldsymbol{\lambda} / \sigma$ entering the right-hand side of the $\alpha$-update normal
equation. -/
def admmVVec {m : ℕ} (σ : ℝ) (uNext lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  uNext - onesVec m + (1 / σ) • lam

theorem admmVVec_def {m : ℕ} (σ : ℝ) (uNext lam : EuclideanSpace ℝ (Fin m)) :
    admmVVec σ uNext lam = uNext - onesVec m + (1 / σ) • lam := by rfl

/-- Simplified normal equation
$(\widetilde{\mathbf{K}} + \sigma \widetilde{\mathbf{K}}_T^\top \widetilde{\mathbf{K}}_T) \alpha =
\sigma \widetilde{\mathbf{K}}_T^\top \mathbf{v}_T$ for the proximal $\alpha$-subproblem. -/
def IsAdmmAlphaNormalEq {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (T : Finset (Fin m)) (v α : EuclideanSpace ℝ (Fin m)) : Prop :=
  (tildeK + σ • rowSubmatrixGram tildeK T).toEuclideanLin α =
    σ • tildeKᵀ.toEuclideanLin (maskVec T v)

theorem isAdmmAlphaNormalEq_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (T : Finset (Fin m)) (v α : EuclideanSpace ℝ (Fin m)) :
    IsAdmmAlphaNormalEq tildeK σ T v α =
      ((tildeK + σ • rowSubmatrixGram tildeK T).toEuclideanLin α =
        σ • tildeKᵀ.toEuclideanLin (maskVec T v)) := by rfl

/-- Primal equality residual $\boldsymbol{\varpi} = \mathbf{u}_{\mathrm{next}} - \mathbf{e} -
\widetilde{\mathbf{K}}\alpha_{\mathrm{next}}$. -/
def admmResidual {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (αNext uNext : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  uNext - onesVec m - tildeK.toEuclideanLin αNext

theorem admmResidual_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (αNext uNext : EuclideanSpace ℝ (Fin m)) :
    admmResidual tildeK αNext uNext = uNext - onesVec m - tildeK.toEuclideanLin αNext := by rfl

/-- Masked dual multiplier update setting coordinates on $T$ to
$\boldsymbol{\lambda}_T + \eta \sigma \boldsymbol{\varpi}_T$ and coordinates outside $T$ to $0$. -/
def admmLambdaUpdate {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (η σ : ℝ)
    (T : Finset (Fin m)) (lam αNext uNext : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  maskVec T (lam + (η * σ) • admmResidual tildeK αNext uNext)

theorem admmLambdaUpdate_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (η σ : ℝ)
    (T : Finset (Fin m)) (lam αNext uNext : EuclideanSpace ℝ (Fin m)) :
    admmLambdaUpdate tildeK η σ T lam αNext uNext =
      maskVec T (lam + (η * σ) • admmResidual tildeK αNext uNext) := by rfl

/-- Single-iteration transition relation of $L'_{0/1}$-ADMM from $(\alpha^k, \mathbf{u}^k,
\boldsymbol{\lambda}^k)$ to $(\alpha^{k+1}, \mathbf{u}^{k+1}, \boldsymbol{\lambda}^{k+1})$,
combining `admmUUpdate`, `IsAdmmAlphaNormalEq`, and `admmLambdaUpdate`. -/
def IsAdmmStep {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C η σ : ℝ)
    (s sNext : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  let z := admmZVec tildeK σ s.1 s.2.2
  let T := admmWorkingSet C σ z
  sNext.2.1 = admmUUpdate C σ z ∧
    IsAdmmAlphaNormalEq tildeK σ T (admmVVec σ sNext.2.1 s.2.2) sNext.1 ∧
    sNext.2.2 = admmLambdaUpdate tildeK η σ T s.2.2 sNext.1 sNext.2.1

theorem isAdmmStep_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C η σ : ℝ)
    (s sNext : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmStep tildeK C η σ s sNext =
      (let z := admmZVec tildeK σ s.1 s.2.2
       let T := admmWorkingSet C σ z
       sNext.2.1 = admmUUpdate C σ z ∧
         IsAdmmAlphaNormalEq tildeK σ T (admmVVec σ sNext.2.1 s.2.2) sNext.1 ∧
         sNext.2.2 = admmLambdaUpdate tildeK η σ T s.2.2 sNext.1 sNext.2.1) := by rfl

/-- Infinite iterate trajectory $\{(\alpha^k, \mathbf{u}^k, \boldsymbol{\lambda}^k)\}_{k \in
\mathbb{N}}$ generated by consecutive `IsAdmmStep` transitions. -/
def IsAdmmTrajectory {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C η σ : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    Prop :=
  ∀ k : ℕ, IsAdmmStep tildeK C η σ (Ψ k) (Ψ (k + 1))

theorem isAdmmTrajectory_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ) (C η σ : ℝ)
    (Ψ : ℕ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :
    IsAdmmTrajectory tildeK C η σ Ψ = ∀ k : ℕ, IsAdmmStep tildeK C η σ (Ψ k) (Ψ (k + 1)) := by rfl

/-- Normalized primal feasibility stopping residual
$\theta_1 = \|\mathbf{u} - \mathbf{e} - \widetilde{\mathbf{K}}\alpha\| / \sqrt{m}$. -/
def stoppingResidual1 {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - onesVec m - tildeK.toEuclideanLin α‖ / √(m : ℝ)

theorem stoppingResidual1_def {m : ℕ} (tildeK : Matrix (Fin m) (Fin m) ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    stoppingResidual1 tildeK α u = ‖u - onesVec m - tildeK.toEuclideanLin α‖ / √(m : ℝ) := by rfl

/-- Normalized proximal stationarity stopping residual
$\theta_2 = \|\mathbf{u} - \mathrm{Prox}_{\gamma C \|(\cdot)_+\|_0}(\mathbf{u} -
\gamma \alpha)\| / (1 + \|\mathbf{u}\|)$. -/
def stoppingResidual2 {m : ℕ} (C γ : ℝ) (α u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖u - proxL01 γ C (u - γ • α)‖ / (1 + ‖u‖)

theorem stoppingResidual2_def {m : ℕ} (C γ : ℝ) (α u : EuclideanSpace ℝ (Fin m)) :
    stoppingResidual2 C γ α u = ‖u - proxL01 γ C (u - γ • α)‖ / (1 + ‖u‖) := by rfl

end Papers.arxiv_2203_00399
