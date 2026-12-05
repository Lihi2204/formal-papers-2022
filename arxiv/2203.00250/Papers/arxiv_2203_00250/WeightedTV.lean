module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.Optimization.ADMM.AdmmSplitting
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Statistics.HighDimensional.SparseRegression

/-!
# Nonlinear Weighted Anisotropic Total Variation Objective and Primal $\delta\bm{\sigma}$-Update

This module formalizes the linearized least-squares formulation, sensitivity column correlation,
penalized regularization framework, 2D stacked first-order difference operator, edge-indicator
weights, nonlinear weighted anisotropic total variation (NWATV) objective, Augmented Lagrangian
functional, and closed-form primal $\delta\bm{\sigma}$-update from Section III and Section V-A of
Yizhuang Song, Yanying Wang, and Dong Liu, *A nonlinear weighted anisotropic total variation
regularization for electrical impedance tomography*, `arXiv:2203.00250v1`, under standard Lean
axioms.

## Main declarations

- **Least squares, column correlation, and penalized regularization**:
  `leastSquaresObj`, `isMin_leastSquaresObj_iff_isLeastSquaresSol`,
  `isMin_leastSquaresObj_iff_normal_eq`, `colCorrelation`, `abs_colCorrelation_le_one`,
  `colCorrelation_self`, `not_isUnit_transpose_mul_self_of_colCorrelation_eq_one`,
  `penalizedObj`.
- **2D stacked difference operator, edge indicator weights, and NWATV objective**:
  `stackedDiff`, `stackedDiff_mulVec_zero`, `stackedDiff_mulVec_one`,
  `transpose_stackedDiff_mul_self`, `transpose_stackedDiff_mulVec`, `discreteGradNormSq`,
  `edgeIndicator`, `regEdgeIndicator`, `regEdgeIndicator_pos`, `regEdgeIndicator_le_inv`,
  `regEdgeIndicator_eq_inv_iff`, `strictAnti_regEdgeIndicator_of_grad`,
  `tendsto_regEdgeIndicator_atTop_zero`, `tendsto_regEdgeIndicator_nhdsWithin_zero`,
  `stackWeight`, `weightedL1Norm`, `nwatvObj`.
- **Augmented Lagrangian and closed-form $\delta\bm{\sigma}$-update**:
  `nwatvAugLag`, `coe_nwatvAugLag_eq_augLagrangian`, `sigmaUpdateMatrix`, `sigmaUpdate`,
  `isMin_nwatvAugLag_sigma_iff_normal_eq`, `sigmaUpdateMatrix_posDef`,
  `sigmaUpdate_eq_admmStepX`, `isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate`.

## Source correspondence

Corresponds to `arXiv:2203.00250v1` (`tbme_weighted_anisotropicTV_20220301.tex`):
- `\eqref{least-square}`, `\eqref{regularization}`, and sensitivity column-correlation analysis
  (Section III):
  `leastSquaresObj`, `isMin_leastSquaresObj_iff_isLeastSquaresSol`,
  `isMin_leastSquaresObj_iff_normal_eq`, `colCorrelation`, `abs_colCorrelation_le_one`,
  `not_isUnit_transpose_mul_self_of_colCorrelation_eq_one`, `penalizedObj`.
- `\eqref{proposed method}` (Section III) and Section V-A $\delta$-regularized edge weight:
  `stackedDiff`, `discreteGradNormSq`, `edgeIndicator`, `regEdgeIndicator`, `stackWeight`,
  `weightedL1Norm`, `nwatvObj`.
- `\eqref{a5}`, `\eqref{a51}`, and the Augmented Lagrangian functional (Section III):
  `nwatvAugLag`, `coe_nwatvAugLag_eq_augLagrangian`, `sigmaUpdateMatrix`, `sigmaUpdate`,
  `isMin_nwatvAugLag_sigma_iff_normal_eq`, `sigmaUpdateMatrix_posDef`,
  `sigmaUpdate_eq_admmStepX`, `isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate`.
-/

public section

noncomputable section

open Filter Matrix PaperLib Set Topology

namespace Papers.arxiv_2203_00250

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma vecL2NormSq_sub_comm {J : Type*} [Fintype J] (u v : J → ℝ) :
    Matrix.vecL2NormSq (u - v) = Matrix.vecL2NormSq (v - u) := by
  simpa only [neg_sub] using (Matrix.vecL2NormSq_neg (u - v)).symm

private lemma vecL2NormSq_sub_expand {J : Type*} [Fintype J] (u v : J → ℝ) :
    Matrix.vecL2NormSq (u - v) =
      Matrix.vecL2NormSq u - 2 * dotProduct u v + Matrix.vecL2NormSq v := by
  simp only [Matrix.vecL2NormSq_def, Pi.sub_apply, dotProduct, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end PrivateHelpers

/-! ### 1. Least Squares, Column Correlation, and Penalized Regularization -/

section LeastSquaresAndCorrelation

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Squared Euclidean least-squares residual objective $\|S \delta\sigma - \delta V\|_2^2$. -/
def leastSquaresObj (S : Matrix m ι ℝ) (δV : m → ℝ) (δσ : ι → ℝ) : ℝ :=
  Matrix.vecL2NormSq (S *ᵥ δσ - δV)

/-- Unapplied definitional equality for `leastSquaresObj`. -/
lemma leastSquaresObj_def (S : Matrix m ι ℝ) (δV : m → ℝ) :
    leastSquaresObj S δV = fun δσ ↦ Matrix.vecL2NormSq (S *ᵥ δσ - δV) := by rfl

@[simp, grind =]
lemma leastSquaresObj_apply (S : Matrix m ι ℝ) (δV : m → ℝ) (δσ : ι → ℝ) :
    leastSquaresObj S δV δσ = Matrix.vecL2NormSq (S *ᵥ δσ - δV) := by rfl

/-- Nonnegativity of `leastSquaresObj`. -/
lemma leastSquaresObj_nonneg (S : Matrix m ι ℝ) (δV : m → ℝ) (δσ : ι → ℝ) :
    0 ≤ leastSquaresObj S δV δσ := by
  rw [leastSquaresObj_apply]
  exact Matrix.vecL2NormSq_nonneg _

/-- Exact bridge between global minimization of `leastSquaresObj` and `Matrix.IsLeastSquaresSol`
on `EuclideanSpace ℝ`. -/
theorem isMin_leastSquaresObj_iff_isLeastSquaresSol [DecidableEq ι]
    (S : Matrix m ι ℝ) (δV : m → ℝ) (δσStar : ι → ℝ) :
    (∀ δσ : ι → ℝ, leastSquaresObj S δV δσStar ≤ leastSquaresObj S δV δσ) ↔
      S.IsLeastSquaresSol (WithLp.toLp 2 δV) (WithLp.toLp 2 δσStar) := by
  have hnorm : ∀ x : ι → ℝ,
      ‖S.toEuclideanLin (WithLp.toLp 2 x) - WithLp.toLp 2 δV‖ ^ 2 =
        leastSquaresObj S δV x := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, leastSquaresObj_apply, Matrix.vecL2NormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h y ↦ ?_, fun h δσ ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simpa only [hnorm, WithLp.toLp_ofLp] using h y.ofLp
  · have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h (WithLp.toLp 2 δσ))
    simpa only [hnorm] using hle

/-- Global minimization of `leastSquaresObj` is equivalent to the normal equations
$S^\top S \delta\sigma^* = S^\top \delta V$. -/
theorem isMin_leastSquaresObj_iff_normal_eq (S : Matrix m ι ℝ) (δV : m → ℝ) (δσStar : ι → ℝ) :
    (∀ δσ : ι → ℝ, leastSquaresObj S δV δσStar ≤ leastSquaresObj S δV δσ) ↔
      (Sᵀ * S) *ᵥ δσStar = Sᵀ *ᵥ δV := by
  classical
  rw [isMin_leastSquaresObj_iff_isLeastSquaresSol, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]

end LeastSquaresAndCorrelation

section ColCorrelation

variable {m ι : Type*} [Fintype m]

/-- Normalized correlation
$\langle \mathbf{s}_l / \|\mathbf{s}_l\|_2, \mathbf{s}_k / \|\mathbf{s}_k\|_2 \rangle$
between columns `l` and `k` of a sensitivity matrix `S`. -/
def colCorrelation (S : Matrix m ι ℝ) (l k : ι) : ℝ :=
  dotProduct (Sᵀ l) (Sᵀ k) /
    (Real.sqrt (Matrix.vecL2NormSq (Sᵀ l)) * Real.sqrt (Matrix.vecL2NormSq (Sᵀ k)))

/-- Unapplied definitional equality for `colCorrelation`. -/
lemma colCorrelation_def (S : Matrix m ι ℝ) :
    colCorrelation S = fun l k ↦
      dotProduct (Sᵀ l) (Sᵀ k) /
        (Real.sqrt (Matrix.vecL2NormSq (Sᵀ l)) * Real.sqrt (Matrix.vecL2NormSq (Sᵀ k))) := by rfl

@[simp, grind =]
lemma colCorrelation_apply (S : Matrix m ι ℝ) (l k : ι) :
    colCorrelation S l k =
      dotProduct (Sᵀ l) (Sᵀ k) /
        (Real.sqrt (Matrix.vecL2NormSq (Sᵀ l)) * Real.sqrt (Matrix.vecL2NormSq (Sᵀ k))) := by rfl

/-- Symmetry of normalized column correlation: `colCorrelation S l k = colCorrelation S k l`. -/
lemma colCorrelation_comm (S : Matrix m ι ℝ) (l k : ι) :
    colCorrelation S l k = colCorrelation S k l := by
  rw [colCorrelation_apply, colCorrelation_apply, dotProduct_comm, mul_comm]

/-- Any nonzero column of `S` has unit self-correlation. -/
theorem colCorrelation_self (S : Matrix m ι ℝ) {l : ι} (hl : Sᵀ l ≠ 0) :
    colCorrelation S l l = 1 := by
  have hpos : 0 < Matrix.vecL2NormSq (Sᵀ l) := Matrix.vecL2NormSq_pos_iff.mpr hl
  rw [colCorrelation_apply, ← Matrix.vecL2NormSq_eq_dotProduct,
    Real.mul_self_sqrt hpos.le, div_self hpos.ne']

/-- Cauchy–Schwarz bound: for any two nonzero columns `l` and `k` of `S`,
$|\mathrm{colCorrelation}(S, l, k)| \le 1$. -/
theorem abs_colCorrelation_le_one (S : Matrix m ι ℝ) {l k : ι}
    (hl : Sᵀ l ≠ 0) (hk : Sᵀ k ≠ 0) :
    |colCorrelation S l k| ≤ 1 := by
  have hpl : 0 < Matrix.vecL2NormSq (Sᵀ l) := Matrix.vecL2NormSq_pos_iff.mpr hl
  have hpk : 0 < Matrix.vecL2NormSq (Sᵀ k) := Matrix.vecL2NormSq_pos_iff.mpr hk
  have hden :
      0 < Real.sqrt (Matrix.vecL2NormSq (Sᵀ l)) * Real.sqrt (Matrix.vecL2NormSq (Sᵀ k)) :=
    mul_pos (Real.sqrt_pos.mpr hpl) (Real.sqrt_pos.mpr hpk)
  rw [colCorrelation_apply, abs_div, abs_of_pos hden, div_le_one hden]
  have hcs : (dotProduct (Sᵀ l) (Sᵀ k)) ^ 2 ≤
      Matrix.vecL2NormSq (Sᵀ l) * Matrix.vecL2NormSq (Sᵀ k) := by
    rw [dotProduct, Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Sᵀ l) (Sᵀ k)
  refine (sq_le_sq₀ (abs_nonneg _) hden.le).mp ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt hpl.le, Real.sq_sqrt hpk.le]
  exact hcs

/-- Rank deficiency from perfectly correlated distinct columns: if two distinct nonzero columns
`l ≠ k` of `S` have unit correlation, then $S$ has a nontrivial kernel vector and $S^\top S$ is
singular (`¬ IsUnit (Sᵀ * S)`). -/
theorem not_isUnit_transpose_mul_self_of_colCorrelation_eq_one [Fintype ι] [DecidableEq ι]
    (S : Matrix m ι ℝ) {l k : ι} (hlk : l ≠ k) (hl : Sᵀ l ≠ 0) (hk : Sᵀ k ≠ 0)
    (hcorr : colCorrelation S l k = 1) :
    ¬ IsUnit (Sᵀ * S) := by
  have hpl : 0 < Matrix.vecL2NormSq (Sᵀ l) := Matrix.vecL2NormSq_pos_iff.mpr hl
  have hpk : 0 < Matrix.vecL2NormSq (Sᵀ k) := Matrix.vecL2NormSq_pos_iff.mpr hk
  set nl := Real.sqrt (Matrix.vecL2NormSq (Sᵀ l))
  set nk := Real.sqrt (Matrix.vecL2NormSq (Sᵀ k))
  have hnl : 0 < nl := Real.sqrt_pos.mpr hpl
  have hnk : 0 < nk := Real.sqrt_pos.mpr hpk
  have hdot : dotProduct (Sᵀ l) (Sᵀ k) = nl * nk := by
    rw [colCorrelation_apply, div_eq_one_iff_eq (mul_pos hnl hnk).ne'] at hcorr
    exact hcorr
  let v : ι → ℝ := nl⁻¹ • Pi.single l (1 : ℝ) - nk⁻¹ • Pi.single k (1 : ℝ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hl0 := congr_fun hv0 l
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hlk, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hl0
    exact inv_ne_zero hnl.ne' hl0
  have hSv : S *ᵥ v = nl⁻¹ • Sᵀ l - nk⁻¹ • Sᵀ k := by
    ext i
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.transpose_apply]
  have hSv0 : S *ᵥ v = 0 := by
    refine Matrix.vecL2NormSq_eq_zero_iff.mp ?_
    rw [hSv, vecL2NormSq_sub_expand, Matrix.vecL2NormSq_smul, Matrix.vecL2NormSq_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot,
      show Matrix.vecL2NormSq (Sᵀ l) = nl ^ 2 from (Real.sq_sqrt hpl.le).symm,
      show Matrix.vecL2NormSq (Sᵀ k) = nk ^ 2 from (Real.sq_sqrt hpk.le).symm]
    field_simp [hnl.ne', hnk.ne']
    ring
  intro hu
  have hdet : IsUnit (Sᵀ * S).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmv : (Sᵀ * S) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hSv0, Matrix.mulVec_zero]
  have hv0 : v = 0 := by
    calc v = (1 : Matrix ι ι ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((Sᵀ * S)⁻¹ * (Sᵀ * S)) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (Sᵀ * S)⁻¹ *ᵥ ((Sᵀ * S) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  exact hv_ne hv0

end ColCorrelation

section PenalizedObj

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- General penalized regularization objective
$\frac{1}{2}\|S \delta\sigma - \delta V\|_2^2 + \lambda \, \mathrm{Reg}(\delta\sigma)$. -/
def penalizedObj (S : Matrix m ι ℝ) (δV : m → ℝ) (lam : ℝ) (reg : (ι → ℝ) → ℝ)
    (δσ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * reg δσ

/-- Unapplied definitional equality for `penalizedObj`. -/
lemma penalizedObj_def (S : Matrix m ι ℝ) (δV : m → ℝ) (lam : ℝ) (reg : (ι → ℝ) → ℝ) :
    penalizedObj S δV lam reg =
      fun δσ ↦ (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * reg δσ := by rfl

@[simp, grind =]
lemma penalizedObj_apply (S : Matrix m ι ℝ) (δV : m → ℝ) (lam : ℝ) (reg : (ι → ℝ) → ℝ)
    (δσ : ι → ℝ) :
    penalizedObj S δV lam reg δσ =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * reg δσ := by rfl

/-- At zero regularization weight $\lambda = 0$, `penalizedObj` reduces to half the least-squares
objective. -/
lemma penalizedObj_zero_lam (S : Matrix m ι ℝ) (δV : m → ℝ) (reg : (ι → ℝ) → ℝ) (δσ : ι → ℝ) :
    penalizedObj S δV 0 reg δσ = (1 / 2 : ℝ) * leastSquaresObj S δV δσ := by
  simp

end PenalizedObj

/-! ### 2. 2D Stacked Difference Operator, Edge Indicator Weight, and NWATV Objective -/

section StackedDiffAndEdgeWeights

variable {m ι K : Type*}

/-- Stacked 2D first-order difference matrix $\mathbf{D} = (\mathbf{D}_x; \mathbf{D}_y) \in
\mathbb{R}^{(2 \times \iota) \times \iota}$. -/
def stackedDiff (Dx Dy : Matrix ι ι ℝ) : Matrix (Fin 2 × ι) ι ℝ :=
  Matrix.of fun p j ↦ if p.1 = 0 then Dx p.2 j else Dy p.2 j

/-- Definitional equality for `stackedDiff`. -/
lemma stackedDiff_def (Dx Dy : Matrix ι ι ℝ) :
    stackedDiff Dx Dy = Matrix.of fun p j ↦ if p.1 = 0 then Dx p.2 j else Dy p.2 j := by rfl

@[simp, grind =]
lemma stackedDiff_apply_zero (Dx Dy : Matrix ι ι ℝ) (q j : ι) :
    stackedDiff Dx Dy (0, q) j = Dx q j := by rfl

@[simp, grind =]
lemma stackedDiff_apply_one (Dx Dy : Matrix ι ι ℝ) (q j : ι) :
    stackedDiff Dx Dy (1, q) j = Dy q j := by rfl

/-- The upper block of `stackedDiff Dx Dy *ᵥ δσ` is `Dx *ᵥ δσ`. -/
@[simp, grind =]
theorem stackedDiff_mulVec_zero [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) :
    (stackedDiff Dx Dy *ᵥ δσ) (0, q) = (Dx *ᵥ δσ) q := by
  simp [Matrix.mulVec, dotProduct]

/-- The lower block of `stackedDiff Dx Dy *ᵥ δσ` is `Dy *ᵥ δσ`. -/
@[simp, grind =]
theorem stackedDiff_mulVec_one [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) :
    (stackedDiff Dx Dy *ᵥ δσ) (1, q) = (Dy *ᵥ δσ) q := by
  simp [Matrix.mulVec, dotProduct]

/-- Gram matrix identity $\mathbf{D}^\top \mathbf{D} = \mathbf{D}_x^\top \mathbf{D}_x +
\mathbf{D}_y^\top \mathbf{D}_y$. -/
theorem transpose_stackedDiff_mul_self [Fintype ι] (Dx Dy : Matrix ι ι ℝ) :
    (stackedDiff Dx Dy)ᵀ * stackedDiff Dx Dy = Dxᵀ * Dx + Dyᵀ * Dy := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, stackedDiff_apply_zero, stackedDiff_apply_one]

/-- Block adjoint identity
$\mathbf{D}^\top \mathbf{z} = \mathbf{D}_x^\top \mathbf{z}_0 + \mathbf{D}_y^\top \mathbf{z}_1$. -/
theorem transpose_stackedDiff_mulVec [Fintype ι] (Dx Dy : Matrix ι ι ℝ)
    (z : Fin 2 × ι → ℝ) :
    (stackedDiff Dx Dy)ᵀ *ᵥ z =
      Dxᵀ *ᵥ (fun q ↦ z (0, q)) + Dyᵀ *ᵥ (fun q ↦ z (1, q)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, stackedDiff_apply_zero, stackedDiff_apply_one]

/-- Squared discrete gradient magnitude
$|\nabla \delta\sigma|_q^2 =
((\mathbf{D}_x \delta\sigma)_q)^2 + ((\mathbf{D}_y \delta\sigma)_q)^2$. -/
def discreteGradNormSq [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) : ℝ :=
  ((Dx *ᵥ δσ) q) ^ 2 + ((Dy *ᵥ δσ) q) ^ 2

/-- Unapplied definitional equality for `discreteGradNormSq`. -/
lemma discreteGradNormSq_def [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) :
    discreteGradNormSq Dx Dy δσ = fun q ↦ ((Dx *ᵥ δσ) q) ^ 2 + ((Dy *ᵥ δσ) q) ^ 2 := by rfl

@[simp, grind =]
lemma discreteGradNormSq_apply [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) :
    discreteGradNormSq Dx Dy δσ q = ((Dx *ᵥ δσ) q) ^ 2 + ((Dy *ᵥ δσ) q) ^ 2 := by rfl

/-- Nonnegativity of `discreteGradNormSq`. -/
lemma discreteGradNormSq_nonneg [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) :
    0 ≤ discreteGradNormSq Dx Dy δσ q := by
  rw [discreteGradNormSq_apply]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `discreteGradNormSq Dx Dy δσ q = 0` iff both directional differences vanish at `q`. -/
lemma discreteGradNormSq_eq_zero_iff [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) :
    discreteGradNormSq Dx Dy δσ q = 0 ↔ (Dx *ᵥ δσ) q = 0 ∧ (Dy *ᵥ δσ) q = 0 := by
  rw [discreteGradNormSq_apply, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff]

/-- Formal edge indicator weight $\zeta(\delta\sigma)_q = (|\nabla \delta\sigma|_q^2)^{-1}$.
Well-defined mathematically where `discreteGradNormSq Dx Dy δσ q ≠ 0`. -/
def edgeIndicator [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) : ℝ :=
  (discreteGradNormSq Dx Dy δσ q)⁻¹

/-- Unapplied definitional equality for `edgeIndicator`. -/
lemma edgeIndicator_def [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) :
    edgeIndicator Dx Dy δσ = fun q ↦ (discreteGradNormSq Dx Dy δσ q)⁻¹ := by rfl

@[simp, grind =]
lemma edgeIndicator_apply [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (δσ : ι → ℝ) (q : ι) :
    edgeIndicator Dx Dy δσ q = (discreteGradNormSq Dx Dy δσ q)⁻¹ := by rfl

/-- Regularized edge indicator weight
$\zeta_\delta(\delta\sigma)_q = (|\nabla \delta\sigma|_q^2 + \delta)^{-1}$ with smoothing
parameter $\delta > 0$. -/
def regEdgeIndicator [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (delta : ℝ) (δσ : ι → ℝ) (q : ι) : ℝ :=
  (discreteGradNormSq Dx Dy δσ q + delta)⁻¹

/-- Unapplied definitional equality for `regEdgeIndicator`. -/
lemma regEdgeIndicator_def [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (delta : ℝ) (δσ : ι → ℝ) :
    regEdgeIndicator Dx Dy delta δσ = fun q ↦ (discreteGradNormSq Dx Dy δσ q + delta)⁻¹ := by rfl

@[simp, grind =]
lemma regEdgeIndicator_apply [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (delta : ℝ) (δσ : ι → ℝ) (q : ι) :
    regEdgeIndicator Dx Dy delta δσ q = (discreteGradNormSq Dx Dy δσ q + delta)⁻¹ := by rfl

/-- Strict positivity of `regEdgeIndicator` whenever `0 < delta`. -/
theorem regEdgeIndicator_pos [Fintype ι] (Dx Dy : Matrix ι ι ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (δσ : ι → ℝ) (q : ι) :
    0 < regEdgeIndicator Dx Dy delta δσ q := by
  rw [regEdgeIndicator_apply]
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos (discreteGradNormSq_nonneg Dx Dy δσ q) hdelta)

/-- Upper bound `regEdgeIndicator Dx Dy delta δσ q ≤ delta⁻¹` whenever `0 < delta`. -/
theorem regEdgeIndicator_le_inv [Fintype ι] (Dx Dy : Matrix ι ι ℝ) {delta : ℝ}
    (hdelta : 0 < delta) (δσ : ι → ℝ) (q : ι) :
    regEdgeIndicator Dx Dy delta δσ q ≤ delta⁻¹ := by
  rw [regEdgeIndicator_apply]
  exact inv_anti₀ hdelta (le_add_of_nonneg_left (discreteGradNormSq_nonneg Dx Dy δσ q))

/-- `regEdgeIndicator` attains its maximum `delta⁻¹` iff both discrete directional derivatives
vanish at `q`. -/
theorem regEdgeIndicator_eq_inv_iff [Fintype ι] (Dx Dy : Matrix ι ι ℝ) (delta : ℝ)
    (δσ : ι → ℝ) (q : ι) :
    regEdgeIndicator Dx Dy delta δσ q = delta⁻¹ ↔
      (Dx *ᵥ δσ) q = 0 ∧ (Dy *ᵥ δσ) q = 0 := by
  rw [regEdgeIndicator_apply, inv_inj (G := ℝ), add_eq_right, discreteGradNormSq_eq_zero_iff]

/-- Strict antitonicity of the regularized edge indicator in the squared discrete gradient
magnitude when `0 < delta`. -/
theorem strictAnti_regEdgeIndicator_of_grad [Fintype ι] (Dx Dy : Matrix ι ι ℝ) {delta : ℝ}
    (hdelta : 0 < delta) {δσ₁ δσ₂ : ι → ℝ} {q₁ q₂ : ι}
    (h : discreteGradNormSq Dx Dy δσ₁ q₁ < discreteGradNormSq Dx Dy δσ₂ q₂) :
    regEdgeIndicator Dx Dy delta δσ₂ q₂ < regEdgeIndicator Dx Dy delta δσ₁ q₁ := by
  rw [regEdgeIndicator_apply, regEdgeIndicator_apply]
  exact inv_strictAnti₀
    (add_pos_of_nonneg_of_pos (discreteGradNormSq_nonneg Dx Dy δσ₁ q₁) hdelta)
    (add_lt_add_left h delta)

/-- Edge limit: as the squared gradient magnitude tends to $+\infty$, $(g + \delta)^{-1} \to 0$. -/
theorem tendsto_regEdgeIndicator_atTop_zero (delta : ℝ) :
    Tendsto (fun g : ℝ ↦ (g + delta)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)

/-- Zero-smoothing limit: whenever $|\nabla \delta\sigma|_q^2 > 0$,
$\zeta_\delta(\delta\sigma)_q \to \zeta(\delta\sigma)_q$ as $\delta \to 0^+$. -/
theorem tendsto_regEdgeIndicator_nhdsWithin_zero [Fintype ι] (Dx Dy : Matrix ι ι ℝ)
    (δσ : ι → ℝ) (q : ι) (hpos : 0 < discreteGradNormSq Dx Dy δσ q) :
    Tendsto (fun delta : ℝ ↦ regEdgeIndicator Dx Dy delta δσ q)
      (𝓝[>] (0 : ℝ)) (𝓝 (edgeIndicator Dx Dy δσ q)) := by
  have hcont : ContinuousAt (fun delta : ℝ ↦ (discreteGradNormSq Dx Dy δσ q + delta)⁻¹) 0 := by
    refine ContinuousAt.inv₀ (continuousAt_const.add continuousAt_id) ?_
    simpa using hpos.ne'
  have hlim : Tendsto (fun delta : ℝ ↦ (discreteGradNormSq Dx Dy δσ q + delta)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (discreteGradNormSq Dx Dy δσ q + 0)⁻¹) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [regEdgeIndicator_apply, edgeIndicator_apply, add_zero] using hlim

/-- Duplicated weight vector $\mathbf{p} = (\zeta; \zeta) \in \mathbb{R}^{2 \times \iota}$
matching the stacked 2D difference operator. -/
def stackWeight (ζ : ι → ℝ) : Fin 2 × ι → ℝ := fun p ↦ ζ p.2

/-- Definitional equality for `stackWeight`. -/
lemma stackWeight_def (ζ : ι → ℝ) : stackWeight ζ = fun p ↦ ζ p.2 := by rfl

@[simp, grind =]
lemma stackWeight_apply (ζ : ι → ℝ) (p : Fin 2 × ι) :
    stackWeight ζ p = ζ p.2 := by rfl

/-- Evaluation of `stackWeight` on an explicit pair `(i, q)`. -/
lemma stackWeight_mk (ζ : ι → ℝ) (i : Fin 2) (q : ι) :
    stackWeight ζ (i, q) = ζ q := by rfl

/-- Hadamard-weighted $\ell_1$ penalty $\|\mathbf{p} \cdot \mathbf{z}\|_{\ell_1} =
\sum_k |p_k z_k|$. -/
def weightedL1Norm [Fintype K] (p z : K → ℝ) : ℝ := ∑ k, |p k * z k|

/-- Definitional equality for `weightedL1Norm`. -/
lemma weightedL1Norm_def [Fintype K] (p z : K → ℝ) :
    weightedL1Norm p z = ∑ k, |p k * z k| := by rfl

/-- Nonnegativity of `weightedL1Norm`. -/
lemma weightedL1Norm_nonneg [Fintype K] (p z : K → ℝ) : 0 ≤ weightedL1Norm p z := by
  rw [weightedL1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
lemma weightedL1Norm_zero_right [Fintype K] (p : K → ℝ) : weightedL1Norm p 0 = 0 := by
  simp [weightedL1Norm_def]

/-- Factorization `weightedL1Norm p z = ∑ k, |p k| * |z k|`. -/
theorem weightedL1Norm_eq_sum_abs_mul_abs [Fintype K] (p z : K → ℝ) :
    weightedL1Norm p z = ∑ k, |p k| * |z k| := by
  rw [weightedL1Norm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _

/-- For nonnegative weights `p`, `weightedL1Norm p z = ∑ k, p k * |z k|`. -/
theorem weightedL1Norm_eq_sum_mul_abs [Fintype K] {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (z : K → ℝ) :
    weightedL1Norm p z = ∑ k, p k * |z k| := by
  rw [weightedL1Norm_eq_sum_abs_mul_abs]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (hp k)]

/-- Unit weights reduce `weightedL1Norm` to `Matrix.vecL1Norm`. -/
@[simp, grind =]
theorem weightedL1Norm_one_left [Fintype K] (z : K → ℝ) :
    weightedL1Norm (fun _ : K ↦ (1 : ℝ)) z = Matrix.vecL1Norm z := by
  simp [weightedL1Norm_def, Matrix.vecL1Norm_def]

/-- Convexity of `z ↦ lam * weightedL1Norm p z` for `0 ≤ lam`. -/
lemma convexOn_mul_weightedL1Norm [Fintype K] {lam : ℝ} (hlam : 0 ≤ lam) (p : K → ℝ) :
    ConvexOn ℝ univ (fun z : K → ℝ ↦ lam * weightedL1Norm p z) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [weightedL1Norm_eq_sum_abs_mul_abs, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have htri : |(a • u + b • v) k| ≤ a * |u k| + b * |v k| := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * u k + b * v k| ≤ |a * u k| + |b * v k| := abs_add_le _ _
      _ = a * |u k| + b * |v k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hcoeff : 0 ≤ lam * |p k| := mul_nonneg hlam (abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left htri hcoeff
  linarith

/-- Continuity of `z ↦ lam * weightedL1Norm p z`. -/
@[continuity, fun_prop]
lemma continuous_mul_weightedL1Norm [Fintype K] (lam : ℝ) (p : K → ℝ) :
    Continuous (fun z : K → ℝ ↦ lam * weightedL1Norm p z) := by
  rw [show (fun z : K → ℝ ↦ lam * weightedL1Norm p z) = fun z ↦ lam * ∑ k, |p k * z k| from
    funext fun z ↦ by rw [weightedL1Norm_def]]
  fun_prop

/-- Nonlinear weighted anisotropic total variation (NWATV) objective
$\frac{1}{2}\|S \delta\sigma - \delta V\|_2^2 +
\lambda \|\mathbf{p}(\delta\sigma) \cdot \mathbf{D} \delta\sigma\|_{\ell_1}$
using the $\delta$-regularized edge indicator weight. -/
def nwatvObj [Fintype m] [Fintype ι] (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam delta : ℝ) (δσ : ι → ℝ) : ℝ :=
  penalizedObj S δV lam
    (fun w ↦ weightedL1Norm (stackWeight (regEdgeIndicator Dx Dy delta w))
      (stackedDiff Dx Dy *ᵥ w)) δσ

/-- Unapplied definitional equality for `nwatvObj`. -/
lemma nwatvObj_def [Fintype m] [Fintype ι] (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam delta : ℝ) :
    nwatvObj S Dx Dy δV lam delta =
      penalizedObj S δV lam
        (fun w ↦ weightedL1Norm (stackWeight (regEdgeIndicator Dx Dy delta w))
          (stackedDiff Dx Dy *ᵥ w)) := by rfl

@[simp, grind =]
lemma nwatvObj_apply [Fintype m] [Fintype ι] (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam delta : ℝ) (δσ : ι → ℝ) :
    nwatvObj S Dx Dy δV lam delta δσ =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) +
        lam * weightedL1Norm (stackWeight (regEdgeIndicator Dx Dy delta δσ))
          (stackedDiff Dx Dy *ᵥ δσ) := by rfl

end StackedDiffAndEdgeWeights

/-! ### 3. Augmented Lagrangian and Closed-Form $\delta\bm{\sigma}$-Update -/

section AugLagAndSigmaUpdate

variable {m ι K : Type*} [Fintype m] [Fintype ι] [Fintype K]

/-- Real-valued Augmented Lagrangian functional
$\mathcal{L}_\rho(\delta\sigma, \mathbf{z}, \mathbf{p}; \mathbf{y}) =
\frac{1}{2}\|S \delta\sigma - \delta V\|_2^2 + \lambda \|\mathbf{p} \cdot \mathbf{z}\|_{\ell_1} +
\frac{\rho}{2}\|\mathbf{D}\delta\sigma - \mathbf{z}\|_2^2 +
\mathbf{y}^\top (\mathbf{D}\delta\sigma - \mathbf{z})$. -/
def nwatvAugLag (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (δσ : ι → ℝ) (z p y : K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * weightedL1Norm p z +
    (rho / 2) * Matrix.vecL2NormSq (D *ᵥ δσ - z) + dotProduct y (D *ᵥ δσ - z)

/-- Unapplied definitional equality for `nwatvAugLag`. -/
lemma nwatvAugLag_def (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ) (lam rho : ℝ) :
    nwatvAugLag S D δV lam rho = fun δσ z p y ↦
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * weightedL1Norm p z +
        (rho / 2) * Matrix.vecL2NormSq (D *ᵥ δσ - z) + dotProduct y (D *ᵥ δσ - z) := by rfl

@[simp, grind =]
lemma nwatvAugLag_apply (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (δσ : ι → ℝ) (z p y : K → ℝ) :
    nwatvAugLag S D δV lam rho δσ z p y =
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * weightedL1Norm p z +
        (rho / 2) * Matrix.vecL2NormSq (D *ᵥ δσ - z) + dotProduct y (D *ᵥ δσ - z) := by rfl

/-- Exact bridge between `nwatvAugLag` and the general ADMM Augmented Lagrangian
`Optimization.augLagrangian` at fidelity weight $\mu = 1$ and penalty $\beta = \rho$. -/
theorem coe_nwatvAugLag_eq_augLagrangian (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (δσ : ι → ℝ) (z p y : K → ℝ) :
    ((nwatvAugLag S D δV lam rho δσ z p y : ℝ) : EReal) =
      Optimization.augLagrangian S D δV
        (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho δσ z y := by
  rw [nwatvAugLag_apply, Optimization.augLagrangian_def, ← EReal.coe_add]
  congr 1
  rw [vecL2NormSq_sub_comm (D *ᵥ δσ) z,
    show z - D *ᵥ δσ = -(D *ᵥ δσ - z) by abel, dotProduct_neg]
  ring

end AugLagAndSigmaUpdate

section SigmaMatrix

variable {m ι K : Type*} [Fintype m] [Fintype K]

/-- Normal matrix $\rho^{-1} S^\top S + \mathbf{D}^\top \mathbf{D}$ for the
$\delta\sigma$-subproblem. -/
def sigmaUpdateMatrix (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (rho : ℝ) : Matrix ι ι ℝ :=
  rho⁻¹ • (Sᵀ * S) + Dᵀ * D

/-- Definitional equality for `sigmaUpdateMatrix`. -/
lemma sigmaUpdateMatrix_def (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (rho : ℝ) :
    sigmaUpdateMatrix S D rho = rho⁻¹ • (Sᵀ * S) + Dᵀ * D := by rfl

@[simp, grind =]
lemma sigmaUpdateMatrix_apply (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (rho : ℝ) (i j : ι) :
    sigmaUpdateMatrix S D rho i j = rho⁻¹ * (Sᵀ * S) i j + (Dᵀ * D) i j := by rfl

/-- Scaling relation $\rho \cdot \mathrm{sigmaUpdateMatrix}(S, D, \rho) =
\mathrm{admmXNormal}(S, D, 1, \rho)$ for $\rho \neq 0$. -/
theorem smul_sigmaUpdateMatrix_eq_admmXNormal (S : Matrix m ι ℝ) (D : Matrix K ι ℝ)
    {rho : ℝ} (hrho : rho ≠ 0) :
    rho • sigmaUpdateMatrix S D rho = Optimization.admmXNormal S D 1 rho := by
  rw [sigmaUpdateMatrix_def, Optimization.admmXNormal_def, smul_add, smul_smul,
    mul_inv_cancel₀ hrho, one_smul]

end SigmaMatrix

section SigmaUpdate

variable {m ι K : Type*} [Fintype m] [Fintype ι] [Fintype K]

/-- `sigmaUpdateMatrix S D rho` is positive definite whenever `Matrix.HasJointTrivialKernel S D`
and `0 < rho`. -/
theorem sigmaUpdateMatrix_posDef {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) {rho : ℝ} (hrho : 0 < rho) :
    (sigmaUpdateMatrix S D rho).PosDef := by
  have hgen : sigmaUpdateMatrix S D rho = Matrix.genTikhonovNormal S D rho⁻¹ := by
    rw [sigmaUpdateMatrix_def, Matrix.genTikhonovNormal_def]
  rw [hgen]
  exact Matrix.genTikhonovNormal_posDef hker (inv_pos.mpr hrho)

/-- `sigmaUpdateMatrix S D rho` is nonsingular (`IsUnit`) whenever
`Matrix.HasJointTrivialKernel S D` and `0 < rho`. -/
theorem isUnit_sigmaUpdateMatrix [DecidableEq ι] {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) {rho : ℝ} (hrho : 0 < rho) :
    IsUnit (sigmaUpdateMatrix S D rho) := by
  exact (sigmaUpdateMatrix_posDef hker hrho).isUnit

/-- Closed-form $\delta\sigma$-update
$(\rho^{-1} S^\top S + \mathbf{D}^\top \mathbf{D})^{-1}
(\rho^{-1} S^\top \delta V + \mathbf{D}^\top \mathbf{z} - \mathbf{D}^\top (\rho^{-1} \mathbf{y}))$.
-/
def sigmaUpdate (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ) (rho : ℝ)
    (z y : K → ℝ) : ι → ℝ := by
  classical
  exact (sigmaUpdateMatrix S D rho)⁻¹ *ᵥ
    (rho⁻¹ • (Sᵀ *ᵥ δV) + Dᵀ *ᵥ z - Dᵀ *ᵥ (rho⁻¹ • y))

/-- Definitional equality for `sigmaUpdate` under any `DecidableEq ι` instance. -/
lemma sigmaUpdate_def [DecidableEq ι] (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (rho : ℝ) (z y : K → ℝ) :
    sigmaUpdate S D δV rho z y =
      (sigmaUpdateMatrix S D rho)⁻¹ *ᵥ
        (rho⁻¹ • (Sᵀ *ᵥ δV) + Dᵀ *ᵥ z - Dᵀ *ᵥ (rho⁻¹ • y)) := by
  cases Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›
  rfl

/-- Exact identity `sigmaUpdate S D δV rho z y = Optimization.admmStepX S D δV 1 rho z y`
under `Matrix.HasJointTrivialKernel S D` and `0 < rho`. -/
theorem sigmaUpdate_eq_admmStepX {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) {rho : ℝ} (hrho : 0 < rho)
    (z y : K → ℝ) :
    sigmaUpdate S D δV rho z y = Optimization.admmStepX S D δV 1 rho z y := by
  classical
  have hu : IsUnit (sigmaUpdateMatrix S D rho) := isUnit_sigmaUpdateMatrix hker hrho
  have hdet : IsUnit (sigmaUpdateMatrix S D rho).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hadmm := Optimization.admmXNormal_mulVec_admmStepX
    (Matrix.hasJointTrivialKernel_iff.mp hker) δV zero_lt_one hrho z y
  rw [← smul_sigmaUpdateMatrix_eq_admmXNormal S D hrho.ne', Matrix.smul_mulVec] at hadmm
  have hnorm : sigmaUpdateMatrix S D rho *ᵥ Optimization.admmStepX S D δV 1 rho z y =
      rho⁻¹ • (Sᵀ *ᵥ δV) + Dᵀ *ᵥ z - Dᵀ *ᵥ (rho⁻¹ • y) := by
    have hscaled := congr_arg (fun w : ι → ℝ ↦ rho⁻¹ • w) hadmm
    simp only [smul_smul, inv_mul_cancel₀ hrho.ne', one_smul, smul_add,
      Optimization.admmAuxV_def, Matrix.mulVec_sub] at hscaled
    rw [hscaled]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [sigmaUpdate_def, ← hnorm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- Unconditional normal-equation optimality characterization for the $\delta\sigma$-subproblem
when `0 < rho` (no kernel assumption needed). -/
theorem isMin_nwatvAugLag_sigma_iff_normal_eq (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam : ℝ) {rho : ℝ} (hrho : 0 < rho) (z p y : K → ℝ) (δσStar : ι → ℝ) :
    (∀ δσ : ι → ℝ,
        nwatvAugLag S D δV lam rho δσStar z p y ≤ nwatvAugLag S D δV lam rho δσ z p y) ↔
      sigmaUpdateMatrix S D rho *ᵥ δσStar =
        rho⁻¹ • (Sᵀ *ᵥ δV) + Dᵀ *ᵥ z - Dᵀ *ᵥ (rho⁻¹ • y) := by
  let v : K → ℝ := z - rho⁻¹ • y
  have haug : ∀ δσ : ι → ℝ,
      nwatvAugLag S D δV lam rho δσ z p y =
        rho * Matrix.genTikhonovObj S D δV v rho⁻¹ δσ +
          (lam * weightedL1Norm p z - (1 / (2 * rho)) * Matrix.vecL2NormSq y) := fun δσ ↦ by
    rw [nwatvAugLag_apply, Matrix.genTikhonovObj_def]
    have hcs : (rho / 2) * Matrix.vecL2NormSq (D *ᵥ δσ - z) + dotProduct y (D *ᵥ δσ - z) =
        (rho / 2) * Matrix.vecL2NormSq (D *ᵥ δσ - v) -
          (1 / (2 * rho)) * Matrix.vecL2NormSq y := by
      have hsub : D *ᵥ δσ - v = (D *ᵥ δσ - z) + rho⁻¹ • y := by
        dsimp only [v]; abel
      rw [hsub, Matrix.vecL2NormSq_add, Matrix.vecL2NormSq_smul, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (D *ᵥ δσ - z) y]
      field_simp [hrho.ne']
      ring
    have hmul : rho * ((rho⁻¹ / 2) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) +
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (D *ᵥ δσ - v)) =
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) +
          (rho / 2) * Matrix.vecL2NormSq (D *ᵥ δσ - v) := by
      field_simp [hrho.ne']
    linarith
  have hmin_iff :
      (∀ δσ : ι → ℝ,
          nwatvAugLag S D δV lam rho δσStar z p y ≤ nwatvAugLag S D δV lam rho δσ z p y) ↔
        IsMinOn (Matrix.genTikhonovObj S D δV v rho⁻¹) univ δσStar := by
    rw [isMinOn_univ_iff]
    refine forall_congr' fun δσ ↦ ?_
    rw [haug δσStar, haug δσ, add_le_add_iff_right, mul_le_mul_iff_right₀ hrho]
  have hnorm_mat : Matrix.genTikhonovNormal S D rho⁻¹ = sigmaUpdateMatrix S D rho := by
    rw [Matrix.genTikhonovNormal_def, sigmaUpdateMatrix_def]
  rw [hmin_iff, Matrix.isMinOn_genTikhonovObj_iff_normal_eq S D δV v (inv_nonneg.mpr hrho.le),
    hnorm_mat, Matrix.genTikhonovRHS_def]
  simp only [v, Matrix.mulVec_sub]
  rw [add_sub_assoc]

/-- Unique global optimality of the closed-form $\delta\sigma$-update under
`Matrix.HasJointTrivialKernel S D` and `0 < rho`. -/
theorem isMin_nwatvAugLag_sigma_iff_eq_sigmaUpdate {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) (lam : ℝ) {rho : ℝ} (hrho : 0 < rho)
    (z p y : K → ℝ) (δσStar : ι → ℝ) :
    (∀ δσ : ι → ℝ,
        nwatvAugLag S D δV lam rho δσStar z p y ≤ nwatvAugLag S D δV lam rho δσ z p y) ↔
      δσStar = sigmaUpdate S D δV rho z y := by
  have hcoe :
      (∀ δσ : ι → ℝ,
          nwatvAugLag S D δV lam rho δσStar z p y ≤ nwatvAugLag S D δV lam rho δσ z p y) ↔
        (∀ δσ : ι → ℝ,
          Optimization.augLagrangian S D δV
              (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho δσStar z y ≤
            Optimization.augLagrangian S D δV
              (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho δσ z y) :=
    forall_congr' fun δσ ↦ by
      rw [← coe_nwatvAugLag_eq_augLagrangian, ← coe_nwatvAugLag_eq_augLagrangian,
        EReal.coe_le_coe_iff]
  rw [hcoe, Optimization.isMin_augLagrangian_x_iff_eq_admmStepX
      (Matrix.hasJointTrivialKernel_iff.mp hker) δV zero_lt_one hrho
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) y δσStar,
    sigmaUpdate_eq_admmStepX hker δV hrho z y]

end SigmaUpdate

end Papers.arxiv_2203_00250
