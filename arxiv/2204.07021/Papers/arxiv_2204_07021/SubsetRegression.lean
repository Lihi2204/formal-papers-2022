module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2204_07021.WlsBasic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subset Regression Degrees-of-Freedom Increments

Formalizes Section 4.1 (`\label{subsec: subset_regression}`, lines 370–409) and Appendices A.3–A.4
of Luan, Lee, and Zhu (`arXiv:2204.07021v1`) on classical and predictive degrees-of-freedom
increments along nested predictor subsets in weighted least squares. Optimal-weight monotonicity,
effective sample size $n_\tau$, and the normal inverse-Wishart approximation of Appendix A.5 are in
`Papers.«arxiv-2204.07021».NormalApprox`.

## Main declarations

- `Papers.«arxiv-2204.07021».appendPredictorCol`,
  `Papers.«arxiv-2204.07021».appendCovBlock`,
  `Papers.«arxiv-2204.07021».schurScalar`: single-column design augmentation, partitioned
  $(p+1) \times (p+1)$ second-moment matrix, and Schur complement scalar $a_{p, p+1}$.
- `Papers.«arxiv-2204.07021».normalizedProj`,
  `Papers.«arxiv-2204.07021».normalizedVec`,
  `Papers.«arxiv-2204.07021».normalizedResidual`,
  `Papers.«arxiv-2204.07021».subsetM`: normalized hat projection $\tilde{H}$, normalized covariate
  vector $\tilde{x}$, normalized residual $\tilde{r}$, and operator $M$.
- `Papers.«arxiv-2204.07021».dfFWls_appendPredictorCol_sub`,
  `Papers.«arxiv-2204.07021».dfFWls_lt_appendPredictorCol`,
  `Papers.«arxiv-2204.07021».dfFWls_appendPredictorCol_sub_optimal`,
  `Papers.«arxiv-2204.07021».dfFWls_fin_succ_sub`:
  $\Delta \mathrm{df}_{\mathrm{F}} = \|\tilde{r}\|_U^2 / \|\tilde{r}\|^2$, strict increase in $p$,
  optimal-weight increment $\zeta_\tau$, and `Fin p` to `Fin (p + 1)` specialization.
- `Papers.«arxiv-2204.07021».schurScalar_pos_of_posDef`,
  `Papers.«arxiv-2204.07021».dfRWls_appendPredictorCol_sub`,
  `Papers.«arxiv-2204.07021».dfRWls_fin_succ_sub`:
  $a_{p, p+1} > 0$, exact $\Delta \mathrm{df}_{\mathrm{R}}$ decomposition, and `Fin p` to
  `Fin (p + 1)` specialization.

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Section 4.1 (`\label{subsec: subset_regression}`): `dfFWls_submatrix_cols`,
  `dfRWls_submatrix_cols`, `normalizedProj`, `normalizedVec`, `normalizedResidual`.
- `\label{thm: DdfF_wls_general}` and Appendix A.3 (`\label{pf: DdfF_wls_general}`):
  `dfFWls_appendPredictorCol_sub`, `dfFWls_lt_appendPredictorCol`,
  `dfFWls_appendPredictorCol_sub_optimal`, `dfFWls_fin_succ_sub`.
- `\label{thm: DdfR_wls_general}`, `\label{eq: Ddf_wls_general}`, and Appendix A.4:
  `schurScalar_pos_of_posDef`, `subsetM`, `dfRWls_appendPredictorCol_sub`, `dfRWls_fin_succ_sub`.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### Predictor Augmentation, Block Covariance, and Reindexing Invariance -/

section AugmentationDefs

variable {ι κ : Type*}

/-- Augments `X : Matrix ι κ ℝ` by appending column `xNew : ι → ℝ`. -/
def appendPredictorCol (X : Matrix ι κ ℝ) (xNew : ι → ℝ) : Matrix ι (κ ⊕ Unit) ℝ :=
  Matrix.fromCols X (Matrix.replicateCol Unit xNew)

lemma appendPredictorCol_def (X : Matrix ι κ ℝ) (xNew : ι → ℝ) :
    appendPredictorCol X xNew = Matrix.fromCols X (Matrix.replicateCol Unit xNew) := rfl

@[simp, grind =] lemma appendPredictorCol_apply_inl (X : Matrix ι κ ℝ) (xNew : ι → ℝ) (i : ι)
    (j : κ) : appendPredictorCol X xNew i (Sum.inl j) = X i j := rfl

@[simp, grind =] lemma appendPredictorCol_apply_inr (X : Matrix ι κ ℝ) (xNew : ι → ℝ) (i : ι)
    (u : Unit) : appendPredictorCol X xNew i (Sum.inr u) = xNew i := rfl

/-- If `[X, xNew]` has full column rank, then `X` has full column rank. -/
lemma injective_mulVec_of_appendPredictorCol [Fintype κ] {X : Matrix ι κ ℝ} {xNew : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) : Function.Injective X.mulVec :=
  fun u v huv ↦ funext fun j ↦ congrFun (hAug (by simp [appendPredictorCol_def, huv] :
    appendPredictorCol X xNew *ᵥ Sum.elim u 0 = appendPredictorCol X xNew *ᵥ Sum.elim v 0))
    (Sum.inl j)

private lemma nonempty_of_appendPredictorCol [Fintype κ] {X : Matrix ι κ ℝ} {xNew : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) : Nonempty ι := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have h0 : appendPredictorCol X xNew *ᵥ Sum.elim 0 (fun _ ↦ (1 : ℝ)) =
      appendPredictorCol X xNew *ᵥ 0 := funext fun i ↦ hemp.elim i
  simpa using congrFun (hAug h0) (Sum.inr ())

/-- Partitioned $(p+1) \times (p+1)$ second-moment matrix
$\Sigma_{p+1} = \begin{pmatrix} \Sigma_p & \phi \\ \phi^{\mathsf{T}} & \sigma_{p+1}^2 \end{pmatrix}$
indexed by `κ ⊕ Unit`. -/
def appendCovBlock (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ) (sigmaSqNew : ℝ) :
    Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ :=
  Matrix.fromBlocks SigmaMat (Matrix.replicateCol Unit phiVec)
    (Matrix.replicateRow Unit phiVec) (Matrix.of fun _ _ : Unit ↦ sigmaSqNew)

lemma appendCovBlock_def (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ) (sigmaSqNew : ℝ) :
    appendCovBlock SigmaMat phiVec sigmaSqNew =
      Matrix.fromBlocks SigmaMat (Matrix.replicateCol Unit phiVec)
        (Matrix.replicateRow Unit phiVec) (Matrix.of fun _ _ : Unit ↦ sigmaSqNew) := rfl

@[simp, grind =] lemma appendCovBlock_apply_inl_inl (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ)
    (sigmaSqNew : ℝ) (j k : κ) :
    appendCovBlock SigmaMat phiVec sigmaSqNew (Sum.inl j) (Sum.inl k) = SigmaMat j k := rfl

@[simp, grind =] lemma appendCovBlock_apply_inl_inr (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ)
    (sigmaSqNew : ℝ) (j : κ) (u : Unit) :
    appendCovBlock SigmaMat phiVec sigmaSqNew (Sum.inl j) (Sum.inr u) = phiVec j := rfl

@[simp, grind =] lemma appendCovBlock_apply_inr_inl (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ)
    (sigmaSqNew : ℝ) (u : Unit) (j : κ) :
    appendCovBlock SigmaMat phiVec sigmaSqNew (Sum.inr u) (Sum.inl j) = phiVec j := rfl

@[simp, grind =] lemma appendCovBlock_apply_inr_inr (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ)
    (sigmaSqNew : ℝ) (u v : Unit) :
    appendCovBlock SigmaMat phiVec sigmaSqNew (Sum.inr u) (Sum.inr v) = sigmaSqNew := rfl

lemma appendCovBlock_isSymm {SigmaMat : Matrix κ κ ℝ} (hS : SigmaMat.IsSymm) (phiVec : κ → ℝ)
    (sigmaSqNew : ℝ) : (appendCovBlock SigmaMat phiVec sigmaSqNew).IsSymm := by
  rw [Matrix.IsSymm, appendCovBlock_def, Matrix.fromBlocks_transpose, hS.eq,
    Matrix.transpose_replicateCol, Matrix.transpose_replicateRow]; rfl

end AugmentationDefs

section WlsGramSubmatrix

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι]

/-- Predictor-column reindexing identity for the WLS Gram matrix. -/
lemma wlsGram_submatrix_cols (e : κ' ≃ κ) (X : Matrix ι κ ℝ) (q : ι → ℝ) :
    wlsGram (X.submatrix id e) q = (wlsGram X q).submatrix e e := by
  ext j k; simp [wlsGram_def, Matrix.mul_apply]

end WlsGramSubmatrix

section ReindexingInvariance

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq κ']

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℝ) :
    (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun j ↦ A j j

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℝ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact Equiv.sum_comp e fun l ↦ A (e j) l * B l (e k)

/-- **Invariance of `dfFWls` under predictor-column reindexing**: reindexing predictor columns by
`e : κ' ≃ κ` leaves $\mathrm{df}_{\mathrm{F}}$ unchanged, so `appendPredictorCol` covers any nested
subset extension $\mathcal{S}_p \subset \mathcal{S}_{p+1}$ with
$|\mathcal{S}_{p+1} \setminus \mathcal{S}_p| = 1$. -/
theorem dfFWls_submatrix_cols (e : κ' ≃ κ) (X : Matrix ι κ ℝ) (q τ w : ι → ℝ) :
    dfFWls (X.submatrix id e) q τ w = dfFWls X q τ w := by
  rw [dfFWls_def, dfFWls_def, wlsGram_submatrix_cols, Matrix.inv_submatrix_equiv]
  have hmid : (X.submatrix id e)ᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal w *
      X.submatrix id e =
      (Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal w * X).submatrix e e := by
    ext j k; simp [Matrix.mul_apply]
  rw [show (wlsGram X q)⁻¹.submatrix e e * (X.submatrix id e)ᵀ * Matrix.diagonal q *
      Matrix.diagonal τ * Matrix.diagonal w * X.submatrix id e =
      (wlsGram X q)⁻¹.submatrix e e *
        ((X.submatrix id e)ᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal w *
          X.submatrix id e) by simp only [Matrix.mul_assoc],
    hmid, submatrix_mul_equiv, trace_submatrix_equiv]
  simp only [Matrix.mul_assoc]

/-- **Invariance of `dfRWls` under predictor-column reindexing**: reindexing predictor columns and
the second-moment matrix along `e : κ' ≃ κ` leaves $\mathrm{df}_{\mathrm{R}}$ unchanged. -/
theorem dfRWls_submatrix_cols (e : κ' ≃ κ) (X : Matrix ι κ ℝ) (q τ w : ι → ℝ)
    (SigmaMat : Matrix κ κ ℝ) :
    dfRWls (X.submatrix id e) q τ w (SigmaMat.submatrix e e) = dfRWls X q τ w SigmaMat := by
  rw [dfRWls_def, dfRWls_def, dfFWls_submatrix_cols e, wlsGram_submatrix_cols,
    Matrix.inv_submatrix_equiv]
  congr 2
  have hmid : (X.submatrix id e)ᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q *
      X.submatrix id e =
      (Xᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q * X).submatrix e e := by
    ext j k; simp [Matrix.mul_apply]
  have hR : SigmaMat.submatrix e e - ((Fintype.card ι : ℝ) * meanVal w)⁻¹ •
      ((X.submatrix id e)ᵀ * Matrix.diagonal w * X.submatrix id e) =
      (SigmaMat - ((Fintype.card ι : ℝ) * meanVal w)⁻¹ • (Xᵀ * Matrix.diagonal w * X)).submatrix
        e e := by
    rw [show (X.submatrix id e)ᵀ * Matrix.diagonal w * X.submatrix id e =
      (Xᵀ * Matrix.diagonal w * X).submatrix e e by ext; simp [Matrix.mul_apply]]
    ext; simp
  rw [show (wlsGram X q)⁻¹.submatrix e e * (X.submatrix id e)ᵀ * Matrix.diagonal q *
      Matrix.diagonal τ * Matrix.diagonal q * X.submatrix id e * (wlsGram X q)⁻¹.submatrix e e =
      (wlsGram X q)⁻¹.submatrix e e *
        ((X.submatrix id e)ᵀ * Matrix.diagonal q * Matrix.diagonal τ * Matrix.diagonal q *
          X.submatrix id e) * (wlsGram X q)⁻¹.submatrix e e by simp only [Matrix.mul_assoc],
    hmid, hR, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, trace_submatrix_equiv]
  simp only [Matrix.mul_assoc]

end ReindexingInvariance

section SchurScalar

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Schur-complement scalar $a_{p, p+1} = \sigma_{p+1}^2 - \phi^{\mathsf{T}} \Sigma_p^{-1} \phi$
associated with `appendCovBlock SigmaMat phiVec sigmaSqNew` (Section 4.1). -/
def schurScalar (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ) (sigmaSqNew : ℝ) : ℝ :=
  sigmaSqNew - phiVec ⬝ᵥ (SigmaMat⁻¹ *ᵥ phiVec)

lemma schurScalar_def (SigmaMat : Matrix κ κ ℝ) (phiVec : κ → ℝ) (sigmaSqNew : ℝ) :
    schurScalar SigmaMat phiVec sigmaSqNew = sigmaSqNew - phiVec ⬝ᵥ (SigmaMat⁻¹ *ᵥ phiVec) := rfl

/-- If $\Sigma_{p+1}$ is positive definite, then $\Sigma_p$ is positive definite and
$a_{p, p+1} = \sigma_{p+1}^2 - \phi^{\mathsf{T}} \Sigma_p^{-1} \phi > 0$. -/
theorem schurScalar_pos_of_posDef {SigmaMat : Matrix κ κ ℝ} {phiVec : κ → ℝ} {sigmaSqNew : ℝ}
    (hPos : (appendCovBlock SigmaMat phiVec sigmaSqNew).PosDef) :
    SigmaMat.PosDef ∧ 0 < schurScalar SigmaMat phiVec sigmaSqNew := by
  have hS : SigmaMat.PosDef :=
    (show SigmaMat = (appendCovBlock SigmaMat phiVec sigmaSqNew).submatrix Sum.inl Sum.inl from
      Matrix.ext fun _ _ ↦ rfl) ▸ hPos.submatrix Sum.inl_injective
  refine ⟨hS, ?_⟩
  have hUnit : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  let v : κ ⊕ Unit → ℝ := Sum.elim (-(SigmaMat⁻¹ *ᵥ phiVec)) (fun _ ↦ 1)
  have hquad := hPos.dotProduct_mulVec_pos (x := v) fun h0 ↦ by
    simpa [v] using congrFun h0 (Sum.inr ())
  simp only [star_trivial] at hquad
  have heval : v ⬝ᵥ (appendCovBlock SigmaMat phiVec sigmaSqNew *ᵥ v) =
      schurScalar SigmaMat phiVec sigmaSqNew := by
    rw [appendCovBlock_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [v, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hB1 : Matrix.replicateCol Unit phiVec *ᵥ (fun _ : Unit ↦ (1 : ℝ)) = phiVec := by
      ext; simp [Matrix.mulVec, dotProduct]
    have hA1 : SigmaMat *ᵥ (-(SigmaMat⁻¹ *ᵥ phiVec)) = -phiVec := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit,
        Matrix.one_mulVec]
    have hC1 : Matrix.replicateRow Unit phiVec *ᵥ (-(SigmaMat⁻¹ *ᵥ phiVec)) =
        fun _ : Unit ↦ -(phiVec ⬝ᵥ (SigmaMat⁻¹ *ᵥ phiVec)) := by
      ext; simp [Matrix.mulVec, dotProduct]
    have hD1 : (Matrix.of fun _ _ : Unit ↦ sigmaSqNew) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) =
        fun _ : Unit ↦ sigmaSqNew := by ext; simp [Matrix.mulVec, dotProduct]
    simp [hA1, hB1, hC1, hD1, dotProduct, schurScalar_def, sub_eq_add_neg, add_comm]
  rwa [heval] at hquad

end SchurScalar

/-! ### Normalized Vectors, Orthogonal Projection $\tilde{H}$, and Residual $\tilde{r}$ -/

section NormalizedVecOnly

variable {ι : Type*} [Fintype ι]

/-- Normalized observation vector $\tilde{x} = W^{1/2} x / \sqrt{\bar{w}}$ (Section 4.1). -/
def normalizedVec (x w : ι → ℝ) : ι → ℝ :=
  fun i ↦ (Real.sqrt (w i) / Real.sqrt (meanVal w)) * x i

lemma normalizedVec_def (x w : ι → ℝ) :
    normalizedVec x w = fun i ↦ (Real.sqrt (w i) / Real.sqrt (meanVal w)) * x i := rfl

@[simp, grind =] lemma normalizedVec_apply (x w : ι → ℝ) (i : ι) :
    normalizedVec x w i = (Real.sqrt (w i) / Real.sqrt (meanVal w)) * x i := rfl

lemma normalizedVec_eq_diagonal_mulVec [DecidableEq ι] (x w : ι → ℝ) :
    normalizedVec x w =
      Matrix.diagonal (fun i ↦ Real.sqrt (w i) / Real.sqrt (meanVal w)) *ᵥ x := by
  ext i; rw [Matrix.mulVec_diagonal, normalizedVec_apply]

lemma normalizedDesign_appendPredictorCol [DecidableEq ι] {κ : Type*} (X : Matrix ι κ ℝ)
    (xNew w : ι → ℝ) : normalizedDesign (appendPredictorCol X xNew) w =
      appendPredictorCol (normalizedDesign X w) (normalizedVec xNew w) := by
  ext i (_ | _) <;> simp [normalizedDesign_def, normalizedVec_def]

end NormalizedVecOnly

section NormalizedOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Normalized projection matrix
$\tilde{H} = \tilde{X} (\tilde{X}^{\mathsf{T}} \tilde{X})^{-1} \tilde{X}^{\mathsf{T}}$
(Section 4.1). -/
def normalizedProj (X : Matrix ι κ ℝ) (w : ι → ℝ) : Matrix ι ι ℝ :=
  normalizedDesign X w *
    ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ

lemma normalizedProj_def (X : Matrix ι κ ℝ) (w : ι → ℝ) :
    normalizedProj X w = normalizedDesign X w *
      ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ := rfl

/-- Normalized residual vector $\tilde{r}_{(p+1)} = (I_n - \tilde{H}) \tilde{x}_{(p+1)}$
(Section 4.1). -/
def normalizedResidual (X : Matrix ι κ ℝ) (xNew w : ι → ℝ) : ι → ℝ :=
  (1 - normalizedProj X w) *ᵥ normalizedVec xNew w

lemma normalizedResidual_def (X : Matrix ι κ ℝ) (xNew w : ι → ℝ) :
    normalizedResidual X xNew w = (1 - normalizedProj X w) *ᵥ normalizedVec xNew w := rfl

/-- Auxiliary matrix $M = \tilde{X}_p (\tilde{X}_p^{\mathsf{T}} \tilde{X}_p)^{-1} \Sigma_p
(\tilde{X}_p^{\mathsf{T}} \tilde{X}_p)^{-1} \tilde{X}_p^{\mathsf{T}}$
(`\label{eq: Ddf_wls_general}`). -/
def subsetM (X : Matrix ι κ ℝ) (w : ι → ℝ) (SigmaMat : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  normalizedDesign X w * ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * SigmaMat *
    ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ

lemma subsetM_def (X : Matrix ι κ ℝ) (w : ι → ℝ) (SigmaMat : Matrix κ κ ℝ) :
    subsetM X w SigmaMat = normalizedDesign X w *
      ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * SigmaMat *
      ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ := rfl

private lemma gram_inv_isSymm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) : (Aᵀ * A)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Symmetry of the normalized projection matrix $\tilde{H}$. -/
lemma normalizedProj_isSymm (X : Matrix ι κ ℝ) (w : ι → ℝ) : (normalizedProj X w).IsSymm := by
  rw [Matrix.IsSymm, normalizedProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (gram_inv_isSymm (normalizedDesign X w)).eq, Matrix.mul_assoc]

/-- Symmetry of the residual projection $I_n - \tilde{H}$. -/
lemma one_sub_normalizedProj_isSymm (X : Matrix ι κ ℝ) (w : ι → ℝ) :
    (1 - normalizedProj X w).IsSymm := Matrix.isSymm_one.sub (normalizedProj_isSymm X w)

/-- Symmetry of $M$ whenever $\Sigma_p$ is symmetric. -/
lemma subsetM_isSymm (X : Matrix ι κ ℝ) (w : ι → ℝ) {SigmaMat : Matrix κ κ ℝ}
    (hS : SigmaMat.IsSymm) : (subsetM X w SigmaMat).IsSymm := by
  rw [Matrix.IsSymm, subsetM_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    (gram_inv_isSymm (normalizedDesign X w)).eq, hS.eq, Matrix.mul_assoc]

/-- Full column rank of `X` and $w_i > 0$ imply invertibility of
$\tilde{X}^{\mathsf{T}}\tilde{X}$. -/
lemma isUnit_det_normalizedDesign_gram [Nonempty ι] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det := by
  have hwbar : 0 < meanVal w := meanVal_pos hw
  rw [normalizedDesign_gram (fun i ↦ (hw i).le) hwbar, Matrix.det_smul]
  exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hwbar.ne')))
    (isUnit_det_wlsGram_of_injective hX hw)

/-- $\tilde{H} \tilde{X} = \tilde{X}$ whenever $\tilde{X}^{\mathsf{T}} \tilde{X}$ is invertible. -/
lemma normalizedProj_mul_normalizedDesign {X : Matrix ι κ ℝ} {w : ι → ℝ}
    (hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det) :
    normalizedProj X w * normalizedDesign X w = normalizedDesign X w := by
  calc normalizedProj X w * normalizedDesign X w
      = normalizedDesign X w * (((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *
          ((normalizedDesign X w)ᵀ * normalizedDesign X w)) := by
        simp only [normalizedProj_def, Matrix.mul_assoc]
    _ = normalizedDesign X w := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

/-- Idempotence $\tilde{H}^2 = \tilde{H}$ whenever $\tilde{X}^{\mathsf{T}} \tilde{X}$ is
invertible. -/
lemma normalizedProj_mul_self {X : Matrix ι κ ℝ} {w : ι → ℝ}
    (hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det) :
    normalizedProj X w * normalizedProj X w = normalizedProj X w := by
  calc normalizedProj X w * normalizedProj X w
      = (normalizedProj X w * normalizedDesign X w) *
          (((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ) := by
        simp only [normalizedProj_def, Matrix.mul_assoc]
    _ = normalizedProj X w := by
        rw [normalizedProj_mul_normalizedDesign hG]
        simp only [normalizedProj_def, Matrix.mul_assoc]

/-- Idempotence $(I_n - \tilde{H})^2 = I_n - \tilde{H}$ whenever $\tilde{X}^{\mathsf{T}} \tilde{X}$
is invertible. -/
lemma one_sub_normalizedProj_mul_self {X : Matrix ι κ ℝ} {w : ι → ℝ}
    (hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det) :
    (1 - normalizedProj X w) * (1 - normalizedProj X w) = 1 - normalizedProj X w := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, normalizedProj_mul_self hG, sub_self, sub_zero]

/-- Orthogonality $(I_n - \tilde{H}) \tilde{X} = 0$ whenever $\tilde{X}^{\mathsf{T}} \tilde{X}$ is
invertible. -/
lemma one_sub_normalizedProj_mul_normalizedDesign {X : Matrix ι κ ℝ} {w : ι → ℝ}
    (hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det) :
    (1 - normalizedProj X w) * normalizedDesign X w = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, normalizedProj_mul_normalizedDesign hG, sub_self]

/-- Orthogonality $\tilde{X}^{\mathsf{T}} \tilde{r} = 0$ whenever
$\tilde{X}^{\mathsf{T}} \tilde{X}$ is invertible. -/
lemma normalizedDesign_transpose_mulVec_normalizedResidual {X : Matrix ι κ ℝ} {w : ι → ℝ}
    (hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det) (xNew : ι → ℝ) :
    (normalizedDesign X w)ᵀ *ᵥ normalizedResidual X xNew w = 0 := by
  rw [normalizedResidual_def, Matrix.mulVec_mulVec,
    ← (one_sub_normalizedProj_isSymm X w).eq, ← Matrix.transpose_mul,
    one_sub_normalizedProj_mul_normalizedDesign hG, Matrix.transpose_zero, Matrix.zero_mulVec]

/-- Quadratic-form identity
$\tilde{x}^{\mathsf{T}} (I_n - \tilde{H}) \tilde{x} = \|\tilde{r}\|^2$. -/
lemma dotProduct_one_sub_normalizedProj_eq_weightedNormSq {X : Matrix ι κ ℝ} {w : ι → ℝ}
    (hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det) (xNew : ι → ℝ) :
    normalizedVec xNew w ⬝ᵥ ((1 - normalizedProj X w) *ᵥ normalizedVec xNew w) =
      weightedNormSq (1 : Matrix ι ι ℝ) (normalizedResidual X xNew w) := by
  nth_rw 1 [← one_sub_normalizedProj_mul_self hG]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (one_sub_normalizedProj_isSymm X w).eq, weightedNormSq_def, Matrix.one_mulVec,
    normalizedResidual_def]

/-- **Strict positivity of the residual norm $\|\tilde{r}_{(p+1)}\|^2 > 0$**: if `[X, xNew]` has
full column rank and $w_i > 0$ for all $i$, then $\|\tilde{r}_{(p+1)}\|^2 > 0$. -/
theorem normalizedResidual_normSq_pos {X : Matrix ι κ ℝ} {xNew w : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) (hw : ∀ i, 0 < w i) :
    0 < weightedNormSq (1 : Matrix ι ι ℝ) (normalizedResidual X xNew w) := by
  have _ : Nonempty ι := nonempty_of_appendPredictorCol hAug
  refine weightedNormSq_one_pos fun hr0 ↦ ?_
  let s : κ → ℝ := ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *ᵥ
    ((normalizedDesign X w)ᵀ *ᵥ normalizedVec xNew w)
  have hproj : normalizedVec xNew w = normalizedDesign X w *ᵥ s := by
    have h1 : (1 - normalizedProj X w) *ᵥ normalizedVec xNew w = 0 := hr0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
    rw [h1, normalizedProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hx_eq : xNew = X *ᵥ s := funext fun i ↦ by
    have hi := congrFun hproj i
    rw [normalizedVec_apply, normalizedDesign_def, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀
      (div_ne_zero (Real.sqrt_pos.mpr (hw i)).ne' (Real.sqrt_pos.mpr (meanVal_pos hw)).ne') hi
  have hker : appendPredictorCol X xNew *ᵥ Sum.elim s (fun _ ↦ (-1 : ℝ)) =
      appendPredictorCol X xNew *ᵥ 0 := by
    rw [Matrix.mulVec_zero, appendPredictorCol_def, Matrix.fromCols_mulVec_sumElim]
    ext i; simp [Matrix.mulVec, dotProduct, hx_eq]
  simpa using congrFun (hAug hker) (Sum.inr ())

private lemma normalizedU_optimal {τ : ι → ℝ} [Nonempty ι] (hτ : ∀ i, 0 < τ i)
    {c : ℝ} (hc : 0 < c) :
    normalizedU τ (fun i ↦ c * (τ i)⁻¹) = harmonicMean τ • (1 : Matrix ι ι ℝ) := by
  set w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
  rw [normalizedU_def]
  have hwbar : meanVal w = c * (harmonicMean τ)⁻¹ := by
    simp only [w, meanVal_smul, meanVal_inv_eq_inv_harmonicMean]
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, w, hwbar]
    have hti : τ i ≠ 0 := (hτ i).ne'
    have hhm : harmonicMean τ ≠ 0 := (harmonicMean_pos hτ).ne'
    field_simp [hc.ne', hti, hhm]
  · simp [hij]

end NormalizedOperators

/-! ### Classical Degrees-of-Freedom Increment ($\Delta \mathrm{df}_{\mathrm{F}}$) -/

section IncrementDfF

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Explicit $2 \times 2$ block inverse formula for the augmented normalized Gram matrix
$(\tilde{X}_{p+1}^{\mathsf{T}} \tilde{X}_{p+1})^{-1}$ (Appendix A.3). -/
lemma normalizedDesign_appendPredictorCol_gram_inv {X : Matrix ι κ ℝ} {xNew w : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) (hw : ∀ i, 0 < w i) :
    let Xtilde := normalizedDesign X w
    let xtilde := normalizedVec xNew w
    let G := Xtildeᵀ * Xtilde
    let s := G⁻¹ *ᵥ (Xtildeᵀ *ᵥ xtilde)
    let b := weightedNormSq (1 : Matrix ι ι ℝ) (normalizedResidual X xNew w)
    let Xaug := normalizedDesign (appendPredictorCol X xNew) w
    (Xaugᵀ * Xaug)⁻¹ =
      Matrix.fromBlocks (G⁻¹ + b⁻¹ • Matrix.vecMulVec s s) (-(b⁻¹ • Matrix.replicateCol Unit s))
        (-(b⁻¹ • Matrix.replicateRow Unit s)) (Matrix.of fun _ _ : Unit ↦ b⁻¹) := by
  intro Xtilde xtilde G s b Xaug
  have _ : Nonempty ι := nonempty_of_appendPredictorCol hAug
  have hG : IsUnit G.det :=
    isUnit_det_normalizedDesign_gram (injective_mulVec_of_appendPredictorCol hAug) hw
  have hb_ne : b ≠ 0 := (normalizedResidual_normSq_pos hAug hw).ne'
  have hXaug_eq : Xaug = Matrix.fromCols Xtilde (Matrix.replicateCol Unit xtilde) := by
    rw [show Xaug = normalizedDesign (appendPredictorCol X xNew) w from rfl,
      normalizedDesign_appendPredictorCol]; rfl
  have hGram_blocks : Xaugᵀ * Xaug =
      Matrix.fromBlocks G (Matrix.replicateCol Unit (Xtildeᵀ *ᵥ xtilde))
        (Matrix.replicateRow Unit (Xtildeᵀ *ᵥ xtilde))
        (Matrix.of fun _ _ : Unit ↦ xtilde ⬝ᵥ xtilde) := by
    rw [hXaug_eq, Matrix.transpose_fromCols, Matrix.transpose_replicateCol,
      Matrix.fromRows_mul_fromCols, Matrix.ext_iff_blocks]
    refine ⟨rfl, by ext; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct], ?_,
      by ext; simp [Matrix.mul_apply, dotProduct]⟩
    ext u j
    simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hGs : G *ᵥ s = Xtildeᵀ *ᵥ xtilde := by
    change G *ᵥ (G⁻¹ *ᵥ (Xtildeᵀ *ᵥ xtilde)) = Xtildeᵀ *ᵥ xtilde
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
  have hb_sub : xtilde ⬝ᵥ xtilde - (Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s = b := by
    have hb_eq : (Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s = xtilde ⬝ᵥ (normalizedProj X w *ᵥ xtilde) := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
      simp only [normalizedProj_def, Xtilde, G, s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hb_eq, ← dotProduct_sub, show xtilde - normalizedProj X w *ᵥ xtilde =
      (1 - normalizedProj X w) *ᵥ xtilde by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
    exact dotProduct_one_sub_normalizedProj_eq_weightedNormSq hG xNew
  apply Matrix.inv_eq_right_inv
  rw [hGram_blocks, Matrix.fromBlocks_multiply]
  have h11 : G * (G⁻¹ + b⁻¹ • Matrix.vecMulVec s s) +
      Matrix.replicateCol Unit (Xtildeᵀ *ᵥ xtilde) * (-(b⁻¹ • Matrix.replicateRow Unit s)) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_nonsing_inv _ hG, Matrix.mul_smul, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.vecMulVec_eq Unit, ← Matrix.mul_assoc G,
      ← Matrix.replicateCol_mulVec G s, hGs]; simp
  have h12 : G * (-(b⁻¹ • Matrix.replicateCol Unit s)) +
      Matrix.replicateCol Unit (Xtildeᵀ *ᵥ xtilde) * (Matrix.of fun _ _ : Unit ↦ b⁻¹) = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.replicateCol_mulVec G s, hGs]
    ext; simp [Matrix.mul_apply, mul_comm]
  have h21 : Matrix.replicateRow Unit (Xtildeᵀ *ᵥ xtilde) * (G⁻¹ + b⁻¹ • Matrix.vecMulVec s s) +
      (Matrix.of fun _ _ : Unit ↦ xtilde ⬝ᵥ xtilde) *
        (-(b⁻¹ • Matrix.replicateRow Unit s)) = 0 := by
    have hrowG : Matrix.replicateRow Unit (Xtildeᵀ *ᵥ xtilde) * G⁻¹ =
        Matrix.replicateRow Unit s := by
      ext u j; change ((Xtildeᵀ *ᵥ xtilde) ᵥ* G⁻¹) j = s j
      rw [← Matrix.mulVec_transpose G⁻¹ (Xtildeᵀ *ᵥ xtilde), (gram_inv_isSymm Xtilde).eq]
    rw [Matrix.mul_add, hrowG, Matrix.mul_smul, Matrix.vecMulVec_eq Unit,
      ← Matrix.mul_assoc (Matrix.replicateRow Unit (Xtildeᵀ *ᵥ xtilde))]
    ext u j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.mul_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.zero_apply]
    change s j + b⁻¹ * (((Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s) * s j) + -(b⁻¹ * (xtilde ⬝ᵥ xtilde * s j)) = 0
    rw [show s j + b⁻¹ * (((Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s) * s j) + -(b⁻¹ * (xtilde ⬝ᵥ xtilde * s j)) =
      (1 - b⁻¹ * (xtilde ⬝ᵥ xtilde - (Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s)) * s j by ring,
      hb_sub, inv_mul_cancel₀ hb_ne, sub_self, zero_mul]
  have h22 : Matrix.replicateRow Unit (Xtildeᵀ *ᵥ xtilde) * (-(b⁻¹ • Matrix.replicateCol Unit s)) +
      (Matrix.of fun _ _ : Unit ↦ xtilde ⬝ᵥ xtilde) * (Matrix.of fun _ _ : Unit ↦ b⁻¹) = 1 := by
    ext u v; rcases Subsingleton.elim u v with rfl
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.mul_smul, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.mul_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
    change -(b⁻¹ * ((Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s)) + xtilde ⬝ᵥ xtilde * b⁻¹ = 1
    rw [show -(b⁻¹ * ((Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s)) + xtilde ⬝ᵥ xtilde * b⁻¹ =
      (xtilde ⬝ᵥ xtilde - (Xtildeᵀ *ᵥ xtilde) ⬝ᵥ s) * b⁻¹ by ring, hb_sub, mul_inv_cancel₀ hb_ne]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

private lemma trace_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- **Increment of classical degrees of freedom** (`\label{thm: DdfF_wls_general}`, Appendix A.3
`\label{pf: DdfF_wls_general}`): for a full-column-rank augmented design `[X, xNew]` and positive
weights $w_i > 0$,
$\mathrm{df}_{\mathrm{F}}([X, x_{\mathrm{new}}]) - \mathrm{df}_{\mathrm{F}}(X) =
\|\tilde{r}_{(p+1)}\|_U^2 / \|\tilde{r}_{(p+1)}\|^2$. -/
theorem dfFWls_appendPredictorCol_sub {X : Matrix ι κ ℝ} {xNew τ w : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) (hw : ∀ i, 0 < w i) :
    dfFWls (appendPredictorCol X xNew) w τ w - dfFWls X w τ w =
      weightedNormSq (normalizedU τ w) (normalizedResidual X xNew w) /
        weightedNormSq (1 : Matrix ι ι ℝ) (normalizedResidual X xNew w) := by
  have _ : Nonempty ι := nonempty_of_appendPredictorCol hAug
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hwbar : 0 < meanVal w := meanVal_pos hw
  set Xtilde := normalizedDesign X w
  set xtilde := normalizedVec xNew w
  set U := normalizedU τ w
  set G := Xtildeᵀ * Xtilde
  set s := G⁻¹ *ᵥ (Xtildeᵀ *ᵥ xtilde)
  set b := weightedNormSq (1 : Matrix ι ι ℝ) (normalizedResidual X xNew w)
  set r := normalizedResidual X xNew w
  rw [dfFWls_eq_trace_normalized hw_nn hwbar, dfFWls_eq_trace_normalized hw_nn hwbar]
  have hXaug : normalizedDesign (appendPredictorCol X xNew) w =
      Matrix.fromCols Xtilde (Matrix.replicateCol Unit xtilde) := by
    rw [normalizedDesign_appendPredictorCol]; rfl
  have hU_symm : Uᵀ = U := normalizedU_isSymm τ w
  have hCross : (normalizedDesign (appendPredictorCol X xNew) w)ᵀ * U *
      normalizedDesign (appendPredictorCol X xNew) w =
      Matrix.fromBlocks (Xtildeᵀ * U * Xtilde)
        (Matrix.replicateCol Unit (Xtildeᵀ *ᵥ (U *ᵥ xtilde)))
        (Matrix.replicateRow Unit (Xtildeᵀ *ᵥ (U *ᵥ xtilde)))
        (Matrix.of fun _ _ : Unit ↦ xtilde ⬝ᵥ (U *ᵥ xtilde)) := by
    rw [hXaug, Matrix.transpose_fromCols, Matrix.transpose_replicateCol, Matrix.mul_assoc,
      Matrix.mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.ext_iff_blocks]
    refine ⟨by simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_assoc], ?_, ?_,
      by ext; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]⟩
    · ext; simp only [Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    · ext u j
      have hUj : ∀ a c : ι, U a c = U c a := fun a c ↦ congrFun (congrFun hU_symm c) a
      simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_apply, Matrix.replicateRow_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ a : ι, xtilde a * ∑ c : ι, U a c * Xtilde c j
          = ∑ a : ι, ∑ c : ι, xtilde a * (U a c * Xtilde c j) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
        _ = ∑ c : ι, ∑ a : ι, xtilde a * (U a c * Xtilde c j) := Finset.sum_comm
        _ = ∑ c : ι, Xtilde c j * ∑ a : ι, U c a * xtilde a := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hUj a c]; ring
  rw [show ((normalizedDesign (appendPredictorCol X xNew) w)ᵀ *
          normalizedDesign (appendPredictorCol X xNew) w)⁻¹ *
        (normalizedDesign (appendPredictorCol X xNew) w)ᵀ * U *
        normalizedDesign (appendPredictorCol X xNew) w =
      ((normalizedDesign (appendPredictorCol X xNew) w)ᵀ *
          normalizedDesign (appendPredictorCol X xNew) w)⁻¹ *
        ((normalizedDesign (appendPredictorCol X xNew) w)ᵀ * U *
          normalizedDesign (appendPredictorCol X xNew) w) by simp only [Matrix.mul_assoc],
    normalizedDesign_appendPredictorCol_gram_inv hAug hw, hCross, Matrix.fromBlocks_multiply,
    trace_fromBlocks]
  have htr11 : ((G⁻¹ + b⁻¹ • Matrix.vecMulVec s s) * (Xtildeᵀ * U * Xtilde) +
      -(b⁻¹ • Matrix.replicateCol Unit s) *
        Matrix.replicateRow Unit (Xtildeᵀ *ᵥ (U *ᵥ xtilde))).trace =
      (G⁻¹ * Xtildeᵀ * U * Xtilde).trace +
        b⁻¹ * (s ⬝ᵥ ((Xtildeᵀ * U * Xtilde) *ᵥ s) - s ⬝ᵥ (Xtildeᵀ *ᵥ (U *ᵥ xtilde))) := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Matrix.trace_replicateCol_mul_replicateRow,
      show (Matrix.vecMulVec s s * (Xtildeᵀ * U * Xtilde)).trace =
        s ⬝ᵥ ((Xtildeᵀ * U * Xtilde) *ᵥ s) by
        rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm],
      show G⁻¹ * (Xtildeᵀ * U * Xtilde) = G⁻¹ * Xtildeᵀ * U * Xtilde by
        simp only [Matrix.mul_assoc]]
    ring
  have htr22 : (-(b⁻¹ • Matrix.replicateRow Unit s) *
        Matrix.replicateCol Unit (Xtildeᵀ *ᵥ (U *ᵥ xtilde)) +
      (Matrix.of fun _ _ : Unit ↦ b⁻¹) *
        (Matrix.of fun _ _ : Unit ↦ xtilde ⬝ᵥ (U *ᵥ xtilde))).trace =
      b⁻¹ * (-(s ⬝ᵥ (Xtildeᵀ *ᵥ (U *ᵥ xtilde))) + xtilde ⬝ᵥ (U *ᵥ xtilde)) := by
    simp only [Matrix.trace, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      Matrix.diag_apply, Matrix.add_apply, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
      Matrix.of_apply, smul_eq_mul]
    change -(b⁻¹ * (s ⬝ᵥ (Xtildeᵀ *ᵥ (U *ᵥ xtilde)))) + b⁻¹ * (xtilde ⬝ᵥ (U *ᵥ xtilde)) = _
    ring
  rw [htr11, htr22]
  have hr_eq : r = xtilde - Xtilde *ᵥ s := by
    rw [show r = (1 - normalizedProj X w) *ᵥ xtilde from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [normalizedProj_def, Xtilde, G, s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hquad_s : s ⬝ᵥ ((Xtildeᵀ * U * Xtilde) *ᵥ s) = weightedNormSq U (Xtilde *ᵥ s) := by
    rw [dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_transpose Xtilde (U *ᵥ (Xtilde *ᵥ s)), ← Matrix.dotProduct_mulVec,
      dotProduct_comm]; rfl
  have hcross_s : s ⬝ᵥ (Xtildeᵀ *ᵥ (U *ᵥ xtilde)) = weightedInner U xtilde (Xtilde *ᵥ s) := by
    rw [dotProduct_comm, Matrix.mulVec_transpose Xtilde (U *ᵥ xtilde), ← Matrix.dotProduct_mulVec,
      show (U *ᵥ xtilde) ⬝ᵥ (Xtilde *ᵥ s) = weightedInner U (Xtilde *ᵥ s) xtilde by
        rw [weightedInner_def, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hU_symm]]
    exact weightedInner_comm_of_isSymm (normalizedU_isSymm τ w) (Xtilde *ᵥ s) xtilde
  rw [hquad_s, hcross_s, show xtilde ⬝ᵥ (U *ᵥ xtilde) = weightedNormSq U xtilde from rfl,
    show weightedNormSq U r = weightedNormSq U xtilde - 2 * weightedInner U xtilde (Xtilde *ᵥ s) +
      weightedNormSq U (Xtilde *ᵥ s) by
      rw [hr_eq]; exact weightedNormSq_sub_of_isSymm (normalizedU_isSymm τ w) xtilde (Xtilde *ᵥ s),
    div_eq_inv_mul]
  ring

/-- **Strict monotonicity of $\mathrm{df}_{\mathrm{F}}$ in subset regression**
(`\label{thm: DdfF_wls_general}`): if `[X, xNew]` has full column rank, $w_i > 0$, and
$\tau_i > 0$, then $\mathrm{df}_{\mathrm{F}}$ strictly increases when `xNew` is added:
$\mathrm{df}_{\mathrm{F}}(X) < \mathrm{df}_{\mathrm{F}}([X, x_{\mathrm{new}}])$. -/
theorem dfFWls_lt_appendPredictorCol {X : Matrix ι κ ℝ} {xNew τ w : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec)
    (hw : ∀ i, 0 < w i) (hτ : ∀ i, 0 < τ i) :
    dfFWls X w τ w < dfFWls (appendPredictorCol X xNew) w τ w := by
  have _ : Nonempty ι := nonempty_of_appendPredictorCol hAug
  rw [← sub_pos, dfFWls_appendPredictorCol_sub hAug hw]
  have hb_pos := normalizedResidual_normSq_pos hAug hw
  have hr_ne : normalizedResidual X xNew w ≠ 0 := fun hr0 ↦ by
    rw [hr0, weightedNormSq_def, Matrix.mulVec_zero, dotProduct_zero] at hb_pos
    exact lt_irrefl 0 hb_pos
  have hU_pos : 0 < weightedNormSq (normalizedU τ w) (normalizedResidual X xNew w) := by
    rw [normalizedU_def]
    exact weightedNormSq_diagonal_pos
      (fun i ↦ div_pos (mul_pos (hw i) (hτ i)) (meanVal_pos hw)) hr_ne
  exact div_pos hU_pos hb_pos

/-- **Optimal-weight constant increment** (Section 4.1, line 388): when $w_i = c / \tau_i$
($c > 0$, $\tau_i > 0$) and `[X, xNew]` has full column rank, the increment of
$\mathrm{df}_{\mathrm{F}}$ equals $\zeta_\tau$ (`harmonicMean τ`), independent of collinearity. -/
theorem dfFWls_appendPredictorCol_sub_optimal {X : Matrix ι κ ℝ} {xNew τ : ι → ℝ} {c : ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec)
    (hc : 0 < c) (hτ : ∀ i, 0 < τ i) :
    let w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
    dfFWls (appendPredictorCol X xNew) w τ w - dfFWls X w τ w = harmonicMean τ := by
  intro w
  have _ : Nonempty ι := nonempty_of_appendPredictorCol hAug
  have hw : ∀ i, 0 < w i := fun i ↦ mul_pos hc (inv_pos.mpr (hτ i))
  have hb_pos := normalizedResidual_normSq_pos hAug hw
  rw [dfFWls_appendPredictorCol_sub hAug hw, normalizedU_optimal hτ hc, weightedNormSq_def,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← weightedNormSq_def,
    mul_div_cancel_right₀ _ hb_pos.ne']

end IncrementDfF

/-! ### Predictive Degrees-of-Freedom Increment ($\Delta \mathrm{df}_{\mathrm{R}}$) -/

section IncrementDfR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Partitioned $2 \times 2$ block representation of $G_{p+1}$ (Appendix A.4). -/
private lemma normalized_G_appendPredictorCol_blocks {X : Matrix ι κ ℝ} {xNew τ w : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) (hw : ∀ i, 0 < w i) :
    let Xtilde := normalizedDesign X w; let xtilde := normalizedVec xNew w
    let U := normalizedU τ w; let G := Xtildeᵀ * Xtilde; let s := G⁻¹ *ᵥ (Xtildeᵀ *ᵥ xtilde)
    let r := normalizedResidual X xNew w; let b := weightedNormSq (1 : Matrix ι ι ℝ) r
    let Gp := G⁻¹ * Xtildeᵀ * U * Xtilde * G⁻¹; let q := G⁻¹ *ᵥ (Xtildeᵀ *ᵥ (U *ᵥ r))
    let f := weightedNormSq U r / b ^ 2; let g := b⁻¹ • q - f • s
    let Fmat := Gp - Matrix.vecMulVec g s - Matrix.vecMulVec s g - f • Matrix.vecMulVec s s
    let Xaug := normalizedDesign (appendPredictorCol X xNew) w
    (Xaugᵀ * Xaug)⁻¹ * Xaugᵀ * U * Xaug * (Xaugᵀ * Xaug)⁻¹ =
      Matrix.fromBlocks Fmat (Matrix.replicateCol Unit g) (Matrix.replicateRow Unit g)
        (Matrix.of fun _ _ : Unit ↦ f) := by
  intro Xtilde xtilde U G s r b Gp q f g Fmat Xaug
  have hb_ne : b ≠ 0 := (normalizedResidual_normSq_pos hAug hw).ne'
  have hU_symm : Uᵀ = U := normalizedU_isSymm τ w
  have hGinv_symm : G⁻¹ᵀ = G⁻¹ := gram_inv_isSymm Xtilde
  have hr_eq : r = xtilde - Xtilde *ᵥ s := by
    rw [show r = (1 - normalizedProj X w) *ᵥ xtilde from rfl, Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [normalizedProj_def, Xtilde, G, s, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hXaug_cols : Xaug = Matrix.fromCols Xtilde (Matrix.replicateCol Unit xtilde) := by
    rw [show Xaug = normalizedDesign (appendPredictorCol X xNew) w from rfl,
      normalizedDesign_appendPredictorCol]; rfl
  set A₁ := G⁻¹ * Xtildeᵀ - b⁻¹ • Matrix.vecMulVec s r
  set A₂ := b⁻¹ • Matrix.replicateRow Unit r
  have hProdR : (Xaugᵀ * Xaug)⁻¹ * Xaugᵀ = Matrix.fromRows A₁ A₂ := by
    rw [normalizedDesign_appendPredictorCol_gram_inv hAug hw, hXaug_cols,
      Matrix.transpose_fromCols, Matrix.transpose_replicateCol]
    ext (j | u) i
    · simp only [A₁, Matrix.fromRows_apply_inl, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, Matrix.add_apply, Matrix.neg_apply,
        Matrix.replicateCol_apply, Matrix.fromRows_apply_inr, Matrix.replicateRow_apply]
      change (∑ k : κ, (G⁻¹ j k + b⁻¹ * (s j * s k)) * Xtildeᵀ k i) + -(b⁻¹ * s j) * xtilde i =
        (G⁻¹ * Xtildeᵀ) j i - b⁻¹ * (s j * r i)
      rw [show ∑ k : κ, (G⁻¹ j k + b⁻¹ * (s j * s k)) * Xtildeᵀ k i =
          (G⁻¹ * Xtildeᵀ) j i + b⁻¹ * s j * (Xtilde *ᵥ s) i by
        simp_rw [add_mul, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.transpose_apply,
          mul_assoc, ← Finset.mul_sum]; congr 2; simp [Matrix.mulVec, dotProduct, mul_comm],
        congrFun hr_eq i, Pi.sub_apply]; ring
    · simp only [A₂, Matrix.fromRows_apply_inr, Matrix.smul_apply, Matrix.replicateRow_apply,
        smul_eq_mul, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, Matrix.neg_apply, Matrix.of_apply, Matrix.fromRows_apply_inl]
      change (∑ k : κ, -(b⁻¹ * s k) * Xtildeᵀ k i) + b⁻¹ * xtilde i = b⁻¹ * r i
      rw [show ∑ k : κ, -(b⁻¹ * s k) * Xtildeᵀ k i = -(b⁻¹ * (Xtilde *ᵥ s) i) by
        simp_rw [Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib, mul_assoc,
          ← Finset.mul_sum]; congr 2; simp [Matrix.mulVec, dotProduct, mul_comm],
        congrFun hr_eq i, Pi.sub_apply]; ring
  have hProdL : Xaug * (Xaugᵀ * Xaug)⁻¹ = Matrix.fromCols A₁ᵀ A₂ᵀ := by
    have ht := congrArg Matrix.transpose hProdR
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, (gram_inv_isSymm Xaug).eq] at ht
    rw [ht]; ext i (_ | _) <;> rfl
  rw [show (Xaugᵀ * Xaug)⁻¹ * Xaugᵀ * U * Xaug * (Xaugᵀ * Xaug)⁻¹ =
      ((Xaugᵀ * Xaug)⁻¹ * Xaugᵀ) * U * (Xaug * (Xaugᵀ * Xaug)⁻¹) by simp only [Matrix.mul_assoc],
    hProdR, hProdL, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, Matrix.ext_iff_blocks]
  have hA1t : A₁ᵀ = Xtilde * G⁻¹ - b⁻¹ • Matrix.vecMulVec r s := by
    simp only [A₁, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      hGinv_symm, Matrix.transpose_smul]; ext; simp [Matrix.vecMulVec_apply, mul_comm]
  have hA2t : A₂ᵀ = b⁻¹ • Matrix.replicateCol Unit r := by
    simp only [A₂, Matrix.transpose_smul, Matrix.transpose_replicateRow]
  have hq_apply : ∀ a : κ, q a = ((G⁻¹ * Xtildeᵀ * U) *ᵥ r) a := fun a ↦ by
    simp only [q, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hqt_apply : ∀ a : κ, q a = (r ᵥ* (U * (Xtilde * G⁻¹))) a := fun a ↦ by
    rw [show q = G⁻¹ᵀ *ᵥ (Xtildeᵀ *ᵥ (Uᵀ *ᵥ r)) by rw [hGinv_symm, hU_symm],
      Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  have hrU_sum : ∑ i : ι, (∑ a : ι, r a * U a i) * r i = r ⬝ᵥ (U *ᵥ r) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.toBlocks_fromBlocks₁₁, hA1t]; ext j k
    have hrUr : r ⬝ᵥ (U *ᵥ r) = b ^ 2 * f := by
      simp only [f, weightedNormSq_def]; field_simp [hb_ne]
    have hterm : (A₁ * U * (Xtilde * G⁻¹ - b⁻¹ • Matrix.vecMulVec r s)) j k =
        Gp j k - b⁻¹ * q j * s k - b⁻¹ * s j * q k + (b⁻¹ ^ 2 * (r ⬝ᵥ (U *ᵥ r))) * s j * s k := by
      simp only [A₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : (G⁻¹ * Xtildeᵀ * U * (Xtilde * G⁻¹)) j k = Gp j k := by
        simp only [Gp, Matrix.mul_assoc]
      have h2 : (G⁻¹ * Xtildeᵀ * U * Matrix.vecMulVec r s) j k = q j * s k := by
        rw [hq_apply j]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3 : (Matrix.vecMulVec s r * U * (Xtilde * G⁻¹)) j k = s j * q k := by
        rw [show Matrix.vecMulVec s r * U * (Xtilde * G⁻¹) =
            Matrix.vecMulVec s r * (U * (Xtilde * G⁻¹)) by simp only [Matrix.mul_assoc],
          hqt_apply k]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h4 : (Matrix.vecMulVec s r * U * Matrix.vecMulVec r s) j k =
          (r ⬝ᵥ (U *ᵥ r)) * s j * s k := by
        rw [← hrU_sum, Finset.sum_mul, Finset.sum_mul]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, h2, h3, h4]; ring
    rw [hterm, hrUr]
    simp only [Fmat, g, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hb_ne]; ring
  · simp only [Matrix.toBlocks_fromBlocks₁₂, hA2t]; ext j u
    have h1 : (G⁻¹ * Xtildeᵀ * U * Matrix.replicateCol Unit r) j u = q j := by
      rw [hq_apply j]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h2 : (Matrix.vecMulVec s r * U * Matrix.replicateCol Unit r) j u =
        s j * (r ⬝ᵥ (U *ᵥ r)) := by
      rw [← hrU_sum, Finset.mul_sum]
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.replicateCol_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (A₁ * U * (b⁻¹ • Matrix.replicateCol Unit r)) j u =
        b⁻¹ * ((G⁻¹ * Xtildeᵀ * U * Matrix.replicateCol Unit r) j u -
          b⁻¹ * (Matrix.vecMulVec s r * U * Matrix.replicateCol Unit r) j u) := by
      simp only [A₁, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [h3, h1, h2]
    simp only [Matrix.replicateCol_apply, g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f,
      weightedNormSq_def]; field_simp [hb_ne]
  · simp only [Matrix.toBlocks_fromBlocks₂₁, hA1t]; ext u j
    have h1 : (Matrix.replicateRow Unit r * U * (Xtilde * G⁻¹)) u j = q j := by
      rw [show Matrix.replicateRow Unit r * U * (Xtilde * G⁻¹) =
          Matrix.replicateRow Unit r * (U * (Xtilde * G⁻¹)) by simp only [Matrix.mul_assoc],
        hqt_apply j]; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    have h2 : (Matrix.replicateRow Unit r * U * Matrix.vecMulVec r s) u j =
        (r ⬝ᵥ (U *ᵥ r)) * s j := by
      rw [← hrU_sum, Finset.sum_mul]
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.vecMulVec_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (A₂ * U * (Xtilde * G⁻¹ - b⁻¹ • Matrix.vecMulVec r s)) u j =
        b⁻¹ * ((Matrix.replicateRow Unit r * U * (Xtilde * G⁻¹)) u j -
          b⁻¹ * (Matrix.replicateRow Unit r * U * Matrix.vecMulVec r s) u j) := by
      simp only [A₂, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    rw [h3, h1, h2]
    simp only [Matrix.replicateRow_apply, g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f,
      weightedNormSq_def]; field_simp [hb_ne]
  · simp only [Matrix.toBlocks_fromBlocks₂₂, hA2t]; ext u v
    have h1 : (Matrix.replicateRow Unit r * U * Matrix.replicateCol Unit r) u v =
        r ⬝ᵥ (U *ᵥ r) := by
      rw [← hrU_sum]; simp [Matrix.mul_apply]
    have h2 : (A₂ * U * (b⁻¹ • Matrix.replicateCol Unit r)) u v =
        b⁻¹ * (b⁻¹ * (Matrix.replicateRow Unit r * U * Matrix.replicateCol Unit r) u v) := by
      simp only [A₂, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [h2, h1]; simp only [Matrix.of_apply, f, weightedNormSq_def]; field_simp [hb_ne]

/-- **Increment of predictive degrees of freedom** (`\label{thm: DdfR_wls_general}`,
`\label{eq: Ddf_wls_general}`, Appendix A.4). -/
theorem dfRWls_appendPredictorCol_sub {X : Matrix ι κ ℝ} {xNew τ w : ι → ℝ}
    {SigmaMat : Matrix κ κ ℝ} {phiVec : κ → ℝ} {sigmaSqNew : ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) (hw : ∀ i, 0 < w i)
    (hSymm : SigmaMat.IsSymm) (hUnit : IsUnit SigmaMat.det) :
    let deltaDfF := dfFWls (appendPredictorCol X xNew) w τ w - dfFWls X w τ w
    let Xtilde := normalizedDesign X w
    let xtilde := normalizedVec xNew w
    let r := normalizedResidual X xNew w
    let popRes := xtilde - Xtilde *ᵥ (SigmaMat⁻¹ *ᵥ phiVec)
    let M := subsetM X w SigmaMat
    let b := weightedNormSq (1 : Matrix ι ι ℝ) r
    dfRWls (appendPredictorCol X xNew) w τ w (appendCovBlock SigmaMat phiVec sigmaSqNew) -
        dfRWls X w τ w SigmaMat =
      (1 / 2) * deltaDfF + ((Fintype.card ι : ℝ) / 2) * deltaDfF *
        ((weightedNormSq M popRes + schurScalar SigmaMat phiVec sigmaSqNew) / b) -
      (Fintype.card ι : ℝ) * (weightedInner (normalizedU τ w * M) r popRes / b) := by
  intro deltaDfF Xtilde xtilde r popRes M b
  have _ : Nonempty ι := nonempty_of_appendPredictorCol hAug
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  have hwbar : 0 < meanVal w := meanVal_pos hw
  have hX : Function.Injective X.mulVec := injective_mulVec_of_appendPredictorCol hAug
  have hGX : IsUnit (wlsGram X w).det := isUnit_det_wlsGram_of_injective hX hw
  have hGAug : IsUnit (wlsGram (appendPredictorCol X xNew) w).det :=
    isUnit_det_wlsGram_of_injective hAug hw
  have hG : IsUnit (Xtildeᵀ * Xtilde).det := isUnit_det_normalizedDesign_gram hX hw
  set U := normalizedU τ w
  set G := Xtildeᵀ * Xtilde
  set s := G⁻¹ *ᵥ (Xtildeᵀ *ᵥ xtilde)
  set Gp := G⁻¹ * Xtildeᵀ * U * Xtilde * G⁻¹
  set q := G⁻¹ *ᵥ (Xtildeᵀ *ᵥ (U *ᵥ r))
  set f := weightedNormSq U r / b ^ 2
  set g := b⁻¹ • q - f • s
  set Xaug := normalizedDesign (appendPredictorCol X xNew) w
  set Fmat := Gp - Matrix.vecMulVec g s - Matrix.vecMulVec s g - f • Matrix.vecMulVec s s
  have hdelta : deltaDfF = weightedNormSq U r / b := dfFWls_appendPredictorCol_sub hAug hw
  have hdfR_p := dfRWls_eq_half_dfF_add_trace_normalized (τ := τ) hw_nn hwbar hGX SigmaMat
  have hdfR_aug := dfRWls_eq_half_dfF_add_trace_normalized (τ := τ) hw_nn hwbar hGAug
    (appendCovBlock SigmaMat phiVec sigmaSqNew)
  have hU_symm : Uᵀ = U := normalizedU_isSymm τ w
  have hGinv_symm : G⁻¹ᵀ = G⁻¹ := gram_inv_isSymm Xtilde
  have hGaug_blocks : (Xaugᵀ * Xaug)⁻¹ * Xaugᵀ * U * Xaug * (Xaugᵀ * Xaug)⁻¹ =
      Matrix.fromBlocks Fmat (Matrix.replicateCol Unit g) (Matrix.replicateRow Unit g)
        (Matrix.of fun _ _ : Unit ↦ f) := normalized_G_appendPredictorCol_blocks hAug hw
  have htr_diff : (((Xaugᵀ * Xaug)⁻¹ * Xaugᵀ * U * Xaug * (Xaugᵀ * Xaug)⁻¹) *
        appendCovBlock SigmaMat phiVec sigmaSqNew).trace - (Gp * SigmaMat).trace =
      f * sigmaSqNew - f * (s ⬝ᵥ (SigmaMat *ᵥ s)) - 2 * (g ⬝ᵥ (SigmaMat *ᵥ s)) +
        2 * (g ⬝ᵥ phiVec) := by
    rw [hGaug_blocks, appendCovBlock_def, Matrix.fromBlocks_multiply, trace_fromBlocks]
    have htrF : (Fmat * SigmaMat +
        Matrix.replicateCol Unit g * Matrix.replicateRow Unit phiVec).trace =
        (Gp * SigmaMat).trace - 2 * (g ⬝ᵥ (SigmaMat *ᵥ s)) - f * (s ⬝ᵥ (SigmaMat *ᵥ s)) +
          g ⬝ᵥ phiVec := by
      simp only [Fmat, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul, Matrix.trace_replicateCol_mul_replicateRow]
      have hgs : (Matrix.vecMulVec g s * SigmaMat).trace = g ⬝ᵥ (SigmaMat *ᵥ s) := by
        rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
        exact weightedInner_comm_of_isSymm hSymm s g
      rw [hgs, show (Matrix.vecMulVec s g * SigmaMat).trace = g ⬝ᵥ (SigmaMat *ᵥ s) by
        rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm],
        show (Matrix.vecMulVec s s * SigmaMat).trace = s ⬝ᵥ (SigmaMat *ᵥ s) by
        rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]]
      ring
    have htrD : (Matrix.replicateRow Unit g * Matrix.replicateCol Unit phiVec +
        (Matrix.of fun _ _ : Unit ↦ f) * (Matrix.of fun _ _ : Unit ↦ sigmaSqNew)).trace =
        g ⬝ᵥ phiVec + f * sigmaSqNew := by simp [Matrix.trace, Matrix.mul_apply, dotProduct]
    rw [htrF, htrD]; ring
  have hXt_pop : Xtildeᵀ *ᵥ popRes = G *ᵥ (s - SigmaMat⁻¹ *ᵥ phiVec) := by
    have hGs : G *ᵥ s = Xtildeᵀ *ᵥ xtilde := by
      change G *ᵥ (G⁻¹ *ᵥ (Xtildeᵀ *ᵥ xtilde)) = Xtildeᵀ *ᵥ xtilde
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hGs, Matrix.mulVec_mulVec]
  have hM_popRes : M *ᵥ popRes = Xtilde *ᵥ (G⁻¹ *ᵥ (SigmaMat *ᵥ s - phiVec)) := by
    have hGinv_pop : G⁻¹ *ᵥ (Xtildeᵀ *ᵥ popRes) = s - SigmaMat⁻¹ *ᵥ phiVec := by
      rw [hXt_pop, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
    have hS_phi : SigmaMat *ᵥ (SigmaMat⁻¹ *ᵥ phiVec) = phiVec := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
    calc M *ᵥ popRes = Xtilde *ᵥ (G⁻¹ *ᵥ (SigmaMat *ᵥ (G⁻¹ *ᵥ (Xtildeᵀ *ᵥ popRes)))) := by
          simp only [M, subsetM_def, Xtilde, G, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Xtilde *ᵥ (G⁻¹ *ᵥ (SigmaMat *ᵥ s - phiVec)) := by
          rw [hGinv_pop, Matrix.mulVec_sub, hS_phi]
  have hNorm_popRes : weightedNormSq M popRes + schurScalar SigmaMat phiVec sigmaSqNew =
      s ⬝ᵥ (SigmaMat *ᵥ s) - 2 * (s ⬝ᵥ phiVec) + sigmaSqNew := by
    have hG_symm : Gᵀ = G := by simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hquadM : weightedNormSq M popRes =
        (s - SigmaMat⁻¹ *ᵥ phiVec) ⬝ᵥ (SigmaMat *ᵥ s - phiVec) := by
      rw [weightedNormSq_def, hM_popRes, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hXt_pop, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG_symm,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, dotProduct_comm]
    rw [hquadM, schurScalar_def, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      show (SigmaMat⁻¹ *ᵥ phiVec) ⬝ᵥ (SigmaMat *ᵥ s) = s ⬝ᵥ phiVec by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec, dotProduct_comm],
      dotProduct_comm phiVec (SigmaMat⁻¹ *ᵥ phiVec)]; ring
  have hInner_popRes : weightedInner (U * M) r popRes / b =
      (g + f • s) ⬝ᵥ (SigmaMat *ᵥ s - phiVec) := by
    have hinner : weightedInner (U * M) r popRes = q ⬝ᵥ (SigmaMat *ᵥ s - phiVec) := by
      rw [weightedInner_def, ← Matrix.mulVec_mulVec, hM_popRes, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hU_symm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGinv_symm]
    rw [hinner, show g + f • s = b⁻¹ • q by simp only [g, sub_add_cancel], smul_dotProduct,
      smul_eq_mul, div_eq_inv_mul]
  rw [hdfR_aug, hdfR_p, show (1 / 2 : ℝ) * dfFWls (appendPredictorCol X xNew) w τ w +
      (Fintype.card ι : ℝ) / 2 *
        (((Xaugᵀ * Xaug)⁻¹ * Xaugᵀ * U * Xaug * (Xaugᵀ * Xaug)⁻¹) *
          appendCovBlock SigmaMat phiVec sigmaSqNew).trace -
      (1 / 2 * dfFWls X w τ w + (Fintype.card ι : ℝ) / 2 * (Gp * SigmaMat).trace) =
      (1 / 2) * deltaDfF + ((Fintype.card ι : ℝ) / 2) *
        ((((Xaugᵀ * Xaug)⁻¹ * Xaugᵀ * U * Xaug * (Xaugᵀ * Xaug)⁻¹) *
          appendCovBlock SigmaMat phiVec sigmaSqNew).trace - (Gp * SigmaMat).trace) by
      simp only [deltaDfF]; ring,
    htr_diff, hNorm_popRes, hInner_popRes,
    show (Fintype.card ι : ℝ) / 2 * deltaDfF *
        ((s ⬝ᵥ (SigmaMat *ᵥ s) - 2 * (s ⬝ᵥ phiVec) + sigmaSqNew) / b) =
      (Fintype.card ι : ℝ) / 2 * f *
        (s ⬝ᵥ (SigmaMat *ᵥ s) - 2 * (s ⬝ᵥ phiVec) + sigmaSqNew) by
      rw [← show deltaDfF / b = f by rw [hdelta, div_div, ← sq]]; ring,
    add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sub]
  linarith [weightedInner_comm_of_isSymm hSymm s g]

end IncrementDfR

/-! ### Nested `Fin p` to `Fin (p + 1)` Specializations -/

section FinNestedSubsets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def finSuccEquivSumUnit (p : ℕ) : Fin p ⊕ Unit ≃ Fin (p + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin p)) (finOneEquiv.symm)).trans finSumFinEquiv

private lemma finSuccEquivSumUnit_inl {p : ℕ} (j : Fin p) :
    finSuccEquivSumUnit p (Sum.inl j) = Fin.castSucc j := by ext; simp [finSuccEquivSumUnit]

private lemma finSuccEquivSumUnit_inr {p : ℕ} (u : Unit) :
    finSuccEquivSumUnit p (Sum.inr u) = Fin.last p := by ext; simp [finSuccEquivSumUnit, Fin.last]

private lemma injective_mulVec_submatrix_cols {α β γ : Type*} [Fintype β] [Fintype γ]
    (e : β ≃ γ) {X : Matrix α γ ℝ} (hX : Function.Injective X.mulVec) :
    Function.Injective (X.submatrix id e).mulVec := by
  intro u v huv
  have h1 : ∀ z : β → ℝ, (X.submatrix id e) *ᵥ z = X *ᵥ (z ∘ e.symm) := fun z ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    calc ∑ idx : β, X i (e idx) * z idx
        = ∑ idx : β, X i (e idx) * z (e.symm (e idx)) := by simp
      _ = ∑ k : γ, X i k * z (e.symm k) := Equiv.sum_comp e fun k ↦ X i k * z (e.symm k)
  have heq : X *ᵥ (u ∘ e.symm) = X *ᵥ (v ∘ e.symm) := by rw [← h1, ← h1, huv]
  have hinj := hX heq
  ext idx; simpa using congrFun hinj (e idx)

/-- **Increment of $\mathrm{df}_{\mathrm{F}}$ from `Fin p` to `Fin (p + 1)`**
(`\label{thm: DdfF_wls_general}`): for `X : Matrix ι (Fin (p + 1)) ℝ` of full column rank and
$w_i > 0$, letting $X_p$ be the first $p$ columns and $x_{(p+1)}$ the $(p+1)$th column,
$\mathrm{df}_{\mathrm{F}}(X) - \mathrm{df}_{\mathrm{F}}(X_p) =
\|\tilde{r}_{(p+1)}\|_U^2 / \|\tilde{r}_{(p+1)}\|^2$. -/
theorem dfFWls_fin_succ_sub {p : ℕ} {X : Matrix ι (Fin (p + 1)) ℝ} {τ w : ι → ℝ}
    (hX : Function.Injective X.mulVec) (hw : ∀ i, 0 < w i) :
    let X_p : Matrix ι (Fin p) ℝ := X.submatrix id Fin.castSucc
    let xNew : ι → ℝ := fun i ↦ X i (Fin.last p)
    dfFWls X w τ w - dfFWls X_p w τ w =
      weightedNormSq (normalizedU τ w) (normalizedResidual X_p xNew w) /
        weightedNormSq (1 : Matrix ι ι ℝ) (normalizedResidual X_p xNew w) := by
  intro X_p xNew; let e := finSuccEquivSumUnit p
  have hSub : X.submatrix id e = appendPredictorCol X_p xNew := by
    ext i (_ | _) <;> simp [e, finSuccEquivSumUnit_inl, finSuccEquivSumUnit_inr, X_p, xNew]
  rw [← dfFWls_submatrix_cols e X w τ w, hSub]
  exact dfFWls_appendPredictorCol_sub (hSub ▸ injective_mulVec_submatrix_cols e hX) hw

/-- **Increment of $\mathrm{df}_{\mathrm{R}}$ from `Fin p` to `Fin (p + 1)`**
(`\label{thm: DdfR_wls_general}`): for `X : Matrix ι (Fin (p + 1)) ℝ` of full column rank,
$w_i > 0$, and symmetric `SigmaMat` whose leading $p \times p$ block $\Sigma_p$ is invertible,
$\mathrm{df}_{\mathrm{R}}(X, \Sigma) - \mathrm{df}_{\mathrm{R}}(X_p, \Sigma_p)$ satisfies
`\label{eq: Ddf_wls_general}`. -/
theorem dfRWls_fin_succ_sub {p : ℕ} {X : Matrix ι (Fin (p + 1)) ℝ} {τ w : ι → ℝ}
    {SigmaMat : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hX : Function.Injective X.mulVec) (hw : ∀ i, 0 < w i) (hSymm : SigmaMat.IsSymm)
    (hUnit : IsUnit (SigmaMat.submatrix Fin.castSucc Fin.castSucc).det) :
    let X_p : Matrix ι (Fin p) ℝ := X.submatrix id Fin.castSucc
    let xNew : ι → ℝ := fun i ↦ X i (Fin.last p)
    let Sigma_p : Matrix (Fin p) (Fin p) ℝ := SigmaMat.submatrix Fin.castSucc Fin.castSucc
    let phiVec : Fin p → ℝ := fun j ↦ SigmaMat (Fin.castSucc j) (Fin.last p)
    let sigmaSqNew : ℝ := SigmaMat (Fin.last p) (Fin.last p)
    let deltaDfF := dfFWls X w τ w - dfFWls X_p w τ w
    let r := normalizedResidual X_p xNew w
    let popRes := normalizedVec xNew w - normalizedDesign X_p w *ᵥ (Sigma_p⁻¹ *ᵥ phiVec)
    let M := subsetM X_p w Sigma_p
    let b := weightedNormSq (1 : Matrix ι ι ℝ) r
    dfRWls X w τ w SigmaMat - dfRWls X_p w τ w Sigma_p =
      (1 / 2) * deltaDfF + ((Fintype.card ι : ℝ) / 2) * deltaDfF *
        ((weightedNormSq M popRes + schurScalar Sigma_p phiVec sigmaSqNew) / b) -
      (Fintype.card ι : ℝ) * (weightedInner (normalizedU τ w * M) r popRes / b) := by
  intro X_p xNew Sigma_p phiVec sigmaSqNew deltaDfF r popRes M b
  let e := finSuccEquivSumUnit p
  have hSubX : X.submatrix id e = appendPredictorCol X_p xNew := by
    ext i (_ | _) <;> simp [e, finSuccEquivSumUnit_inl, finSuccEquivSumUnit_inr, X_p, xNew]
  have hSubS : SigmaMat.submatrix e e = appendCovBlock Sigma_p phiVec sigmaSqNew := by
    ext (_ | _) (_ | _)
    · simp [e, finSuccEquivSumUnit_inl, Sigma_p]
    · simp [e, finSuccEquivSumUnit_inl, finSuccEquivSumUnit_inr, phiVec]
    · simp only [Matrix.submatrix_apply, e, finSuccEquivSumUnit_inr, finSuccEquivSumUnit_inl,
        appendCovBlock_apply_inr_inl, phiVec]; exact congrFun (congrFun hSymm.eq _) _
    · simp [e, finSuccEquivSumUnit_inr, sigmaSqNew]
  rw [← dfRWls_submatrix_cols e X w τ w SigmaMat, hSubX, hSubS,
    show deltaDfF = dfFWls (appendPredictorCol X_p xNew) w τ w - dfFWls X_p w τ w by
      simp only [deltaDfF, ← dfFWls_submatrix_cols e X w τ w, hSubX]]
  exact dfRWls_appendPredictorCol_sub (hSubX ▸ injective_mulVec_submatrix_cols e hX) hw
    (Matrix.ext fun j k ↦ congrFun (congrFun hSymm.eq (Fin.castSucc j)) (Fin.castSucc k)) hUnit

end FinNestedSubsets

end Papers.arxiv_2204_07021
