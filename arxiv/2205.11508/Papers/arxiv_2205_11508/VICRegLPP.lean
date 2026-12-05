module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randall Balestriero, Yann LeCun,
   "Contrastive and Non-Contrastive Self-Supervised Learning Recover Global and Local Spectral
   Embedding Methods", arXiv:2205.11508 (v1), https://arxiv.org/abs/2205.11508. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2205_11508.VICRegLaplacianEigenmaps
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Similarity Lemma and Linear VICReg Recovery of Locality Preserving Projections (LPP)

This module formalizes the generalized-eigenvalue similarity lemma (`\label{lemma:NN}`) and the
equivalence between variance-covariance constrained linear VICReg and Locality Preserving
Projections (LPP) (`\label{thm:vicreg_linear}`, `\label{proof:vicreg_lpp}`) from Randall
Balestriero and Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning Recover
Global and Local Spectral Embedding Methods* (`arXiv:2205.11508v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».posSemidef_inv_sqrt_mul_mul_inv_sqrt`,
  `Papers.«arxiv-2205.11508».inv_mul_eq_conj_sqrt`,
  `Papers.«arxiv-2205.11508».charpoly_inv_mul_eq_charpoly_whitened`,
  `Papers.«arxiv-2205.11508».inv_mul_mulVec_iff_whitened`,
  `Papers.«arxiv-2205.11508».mulVec_eq_smul_mulVec_iff_inv_mul`,
  `Papers.«arxiv-2205.11508».nonneg_of_generalizedEigenvec`,
  `Papers.«arxiv-2205.11508».whitened_eigenvalues_nonneg`,
  `Papers.«arxiv-2205.11508».nonneg_of_inv_mul_eigenvec`:
  similarity of `Sw⁻¹ * Sb` to the symmetric PSD matrix `(CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹`
  and nonnegativity of its generalized eigenvalues (`lemma:NN`).
* `Papers.«arxiv-2205.11508».isColumnCentered_mul_right`,
  `Papers.«arxiv-2205.11508».lppObjective_eq_leObjective_mul`,
  `Papers.«arxiv-2205.11508».isLPPFeasible_iff_isLEFeasible_mul`,
  `Papers.«arxiv-2205.11508».isLPPFeasible_iff_rescaled_vicreg_constraints`:
  exact reduction of linear LPP feasibility and objective under `√(N * c)` weight rescaling to
  variance-covariance constrained linear VICReg.
* `Papers.«arxiv-2205.11508».lppWhitenedMatrix`,
  `Papers.«arxiv-2205.11508».lppWhitenedEigenvalues`,
  `Papers.«arxiv-2205.11508».lppWhitenedEigenvectorBasis`,
  `Papers.«arxiv-2205.11508».lppOptimalW`,
  `Papers.«arxiv-2205.11508».isGlobalMin_lppOptimalW`,
  `Papers.«arxiv-2205.11508».lppOptimalW_col_generalizedEigenvec`,
  `Papers.«arxiv-2205.11508».lpp_genEig_iff_inv_laplacian_mul_gram`:
  global Ky Fan optimality of `lppOptimalW` and order-reversing bijection `μ ↦ μ⁻¹ - 1` to
  eigenvectors of `(Xᵀ * L * X)⁻¹ * (Xᵀ * G * X)`.

## Source correspondence

* `content/vicreg.tex` (`\label{sec:vicreg_linear}`, `\label{thm:vicreg_linear}`).
* `content/proof.tex` (`\label{proof:vicreg_lpp}`, `\label{lemma:NN}`).
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped InnerProductSpace MatrixOrder

/-! ### Internal Square-Root and Determinant Helpers -/

private theorem cfcSqrt_transpose_eq_self {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq]

private theorem isUnit_det_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit A.det :=
  hA.det_pos.ne'.isUnit

private theorem isUnit_det_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit (CFC.sqrt A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)

private theorem isUnit_det_inv_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : IsUnit ((CFC.sqrt A)⁻¹).det :=
  Matrix.isUnit_nonsing_inv_det _ (isUnit_det_cfcSqrt hA)

private theorem cfcSqrt_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt hA)

private theorem inv_cfcSqrt_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt hA)

private theorem inv_cfcSqrt_mul_inv_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  rw [hA.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg]

/-! ### 1. Similarity Lemma (`lemma:NN`, `content/proof.tex:451-454`) -/

/-- When `Sb` is positive semidefinite, `(CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹` is positive
semidefinite. -/
theorem posSemidef_inv_sqrt_mul_mul_inv_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sw : Matrix ι ι ℝ) {Sb : Matrix ι ι ℝ} (hSb : Sb.PosSemidef) :
    ((CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹).PosSemidef := by
  have hsqrt : (CFC.sqrt Sw)ᵀ = CFC.sqrt Sw := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Sw)).isHermitian.eq]
  have hct : ((CFC.sqrt Sw)⁻¹)ᴴ = (CFC.sqrt Sw)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hsqrt]
  nth_rewrite 1 [← hct]
  exact hSb.conjTranspose_mul_mul_same _

/-- Similarity conjugation identity: for `Sw.PosDef`,
`Sw⁻¹ * Sb = (CFC.sqrt Sw)⁻¹ * ((CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹) * CFC.sqrt Sw`. -/
theorem inv_mul_eq_conj_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {Sw : Matrix ι ι ℝ}
    (hSw : Sw.PosDef) (Sb : Matrix ι ι ℝ) :
    Sw⁻¹ * Sb = (CFC.sqrt Sw)⁻¹ * ((CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹) * CFC.sqrt Sw := by
  symm
  calc (CFC.sqrt Sw)⁻¹ * ((CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹) * CFC.sqrt Sw
      = ((CFC.sqrt Sw)⁻¹ * (CFC.sqrt Sw)⁻¹) * Sb * ((CFC.sqrt Sw)⁻¹ * CFC.sqrt Sw) := by
        simp only [Matrix.mul_assoc]
    _ = Sw⁻¹ * Sb := by rw [inv_cfcSqrt_mul_inv_cfcSqrt hSw, inv_cfcSqrt_mul hSw, Matrix.mul_one]

/-- `Sw⁻¹ * Sb` and `(CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹` have the exact same characteristic
polynomial when `Sw.PosDef` (`lemma:NN`). -/
theorem charpoly_inv_mul_eq_charpoly_whitened {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sw : Matrix ι ι ℝ} (hSw : Sw.PosDef) (Sb : Matrix ι ι ℝ) :
    (Sw⁻¹ * Sb).charpoly = ((CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹).charpoly := by
  refine Matrix.charpoly_eq_of_mul_eq_mul (isUnit_det_inv_cfcSqrt hSw).ne_zero ?_
  rw [← inv_cfcSqrt_mul_inv_cfcSqrt hSw]; simp only [Matrix.mul_assoc]

/-- Eigenvector bijection between `Sw⁻¹ * Sb` and the symmetric whitened operator
`(CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹`. -/
theorem inv_mul_mulVec_iff_whitened {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sw : Matrix ι ι ℝ} (hSw : Sw.PosDef) (Sb : Matrix ι ι ℝ) (u : ι → ℝ) (lam : ℝ) :
    (Sw⁻¹ * Sb) *ᵥ u = lam • u ↔
      ((CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹) *ᵥ (CFC.sqrt Sw *ᵥ u) =
        lam • (CFC.sqrt Sw *ᵥ u) := by
  constructor
  · intro h
    rw [inv_mul_eq_conj_sqrt hSw Sb, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have h' := congrArg (fun v ↦ CFC.sqrt Sw *ᵥ v) h
    rw [Matrix.mulVec_mulVec, cfcSqrt_mul_inv hSw, Matrix.one_mulVec, Matrix.mulVec_smul] at h'
    exact h'
  · intro h
    have h' := congrArg (fun v ↦ (CFC.sqrt Sw)⁻¹ *ᵥ v) h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← inv_mul_eq_conj_sqrt hSw Sb,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, inv_cfcSqrt_mul hSw, Matrix.one_mulVec] at h'
    exact h'

/-- Generalized eigenvalue equivalence `Sb *ᵥ u = lam • (Sw *ᵥ u) ↔ (Sw⁻¹ * Sb) *ᵥ u = lam • u`
when `Sw.PosDef`. -/
theorem mulVec_eq_smul_mulVec_iff_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sw : Matrix ι ι ℝ} (hSw : Sw.PosDef) (Sb : Matrix ι ι ℝ) (u : ι → ℝ) (lam : ℝ) :
    Sb *ᵥ u = lam • (Sw *ᵥ u) ↔ (Sw⁻¹ * Sb) *ᵥ u = lam • u := by
  have hunit := isUnit_det_of_posDef hSw
  constructor
  · intro h
    have h' := congrArg (fun v ↦ Sw⁻¹ *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mulVec] using h'
  · intro h
    have h' := congrArg (fun v ↦ Sw *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.mul_nonsing_inv_cancel_left Sw Sb hunit] using h'

/-- Every generalized eigenvalue `lam` of `Sb *ᵥ u = lam • (Sw *ᵥ u)` (`u ≠ 0`) with `Sw.PosDef`
and `Sb.PosSemidef` satisfies `0 ≤ lam`. -/
theorem nonneg_of_generalizedEigenvec {ι : Type*} [Fintype ι] {Sw Sb : Matrix ι ι ℝ}
    (hSw : Sw.PosDef) (hSb : Sb.PosSemidef) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ}
    (heig : Sb *ᵥ u = lam • (Sw *ᵥ u)) : 0 ≤ lam := by
  have hnum : 0 ≤ dotProduct u (Sb *ᵥ u) := by
    simpa using hSb.dotProduct_mulVec_nonneg u
  have hden : 0 < dotProduct u (Sw *ᵥ u) := by
    simpa using hSw.dotProduct_mulVec_pos hu
  rw [heig, dotProduct_smul, smul_eq_mul] at hnum
  exact nonneg_of_mul_nonneg_left hnum hden

/-- All eigenvalues of `(CFC.sqrt Sw)⁻¹ * Sb * (CFC.sqrt Sw)⁻¹` are nonnegative when
`Sb.PosSemidef`. -/
theorem whitened_eigenvalues_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Sw : Matrix ι ι ℝ) {Sb : Matrix ι ι ℝ} (hSb : Sb.PosSemidef) (i : ι) :
    0 ≤ (posSemidef_inv_sqrt_mul_mul_inv_sqrt Sw hSb).isHermitian.eigenvalues i :=
  (posSemidef_inv_sqrt_mul_mul_inv_sqrt Sw hSb).eigenvalues_nonneg i

/-- Every eigenvalue of `Sw⁻¹ * Sb` is nonnegative when `Sw.PosDef` and `Sb.PosSemidef`. -/
theorem nonneg_of_inv_mul_eigenvec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sw Sb : Matrix ι ι ℝ} (hSw : Sw.PosDef) (hSb : Sb.PosSemidef) {u : ι → ℝ} (hu : u ≠ 0)
    {lam : ℝ} (heig : (Sw⁻¹ * Sb) *ᵥ u = lam • u) : 0 ≤ lam :=
  nonneg_of_generalizedEigenvec hSw hSb hu
    ((mulVec_eq_smul_mulVec_iff_inv_mul hSw Sb u lam).mpr heig)

/-! ### 2. Linear VICReg Recovers Locality Preserving Projections (`thm:vicreg_linear`,
`proof:vicreg_lpp`) -/

/-- Multiplying a column-centered matrix `X` on the right by `W` preserves column centering. -/
theorem isColumnCentered_mul_right {N D K : ℕ} {X : Matrix (Fin N) (Fin D) ℝ}
    (hX : IsColumnCentered X) (W : Matrix (Fin D) (Fin K) ℝ) :
    IsColumnCentered (X * W) := by
  rw [isColumnCentered_iff] at hX ⊢; intro k
  simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun d _ ↦ by rw [← Finset.sum_mul, hX d, zero_mul]

/-- The linear LPP objective on `(X, W)` equals `leObjective G (X * W)`. -/
theorem lppObjective_eq_leObjective_mul {N D K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) (W : Matrix (Fin D) (Fin K) ℝ) :
    lppObjective G X W = leObjective G (X * W) := by
  rw [lppObjective_def, leObjective_def, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- For column-centered `X`, linear LPP feasibility on `(X, W)` is identical to Laplacian
Eigenmaps feasibility on `Z = X * W`. -/
theorem isLPPFeasible_iff_isLEFeasible_mul {N D K : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    {X : Matrix (Fin N) (Fin D) ℝ} (hX : IsColumnCentered X) (W : Matrix (Fin D) (Fin K) ℝ) :
    IsLPPFeasible G X W ↔ IsLEFeasible G (X * W) := by
  rw [isLPPFeasible_iff, isLEFeasible_iff, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  exact ⟨fun h ↦ ⟨isColumnCentered_mul_right hX W, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Under isotropic degree `degreeMatrix G = c • 1` (`0 < c`, `0 < N`) and column-centered `X`,
linear LPP on `(X, W)` is equivalent via `√(N * c)` weight rescaling to variance-covariance
constrained linear VICReg. -/
theorem isLPPFeasible_iff_rescaled_vicreg_constraints {N D K : ℕ} (hN : 0 < N)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm) {c : ℝ} (hc : 0 < c)
    (hD : degreeMatrix G = c • 1) {X : Matrix (Fin N) (Fin D) ℝ} (hX : IsColumnCentered X)
    (W : Matrix (Fin D) (Fin K) ℝ) :
    (IsLPPFeasible G X W ↔
      IsColumnCentered (X * (Real.sqrt ((N : ℝ) * c) • W)) ∧
      vicregVarSq (X * (Real.sqrt ((N : ℝ) * c) • W)) = 0 ∧
      vicregCovLoss (X * (Real.sqrt ((N : ℝ) * c) • W)) = 0) ∧
    vicregInvLoss G (X * (Real.sqrt ((N : ℝ) * c) • W)) = 2 * c * lppObjective G X W := by
  rw [isLPPFeasible_iff_isLEFeasible_mul G hX W, lppObjective_eq_leObjective_mul G X W,
    Matrix.mul_smul]
  exact ⟨isLEFeasible_iff_rescaled_vicreg_constraints hN hc hD (X * W),
    vicregInvLoss_rescaled_eq_two_mul_leObjective hN hG hc.le (X * W)⟩

/-- Whitened LPP Laplacian matrix `(CFC.sqrt Dx)⁻¹ * Lx * (CFC.sqrt Dx)⁻¹` where
`Dx = Xᵀ * degreeMatrix G * X` and `Lx = Xᵀ * graphLaplacian G * X`. -/
noncomputable def lppWhitenedMatrix {N D : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (CFC.sqrt (Xᵀ * degreeMatrix G * X))⁻¹ * (Xᵀ * graphLaplacian G * X) *
    (CFC.sqrt (Xᵀ * degreeMatrix G * X))⁻¹

theorem lppWhitenedMatrix_def {N D : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    lppWhitenedMatrix G X = (CFC.sqrt (Xᵀ * degreeMatrix G * X))⁻¹ *
      (Xᵀ * graphLaplacian G * X) * (CFC.sqrt (Xᵀ * degreeMatrix G * X))⁻¹ := by rfl

/-- When `G` is symmetric, `lppWhitenedMatrix G X` is symmetric. -/
theorem lppWhitenedMatrix_isSymm {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) : (lppWhitenedMatrix G X).IsSymm := by
  have hL : (Xᵀ * graphLaplacian G * X).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (graphLaplacian_isSymm hG).eq, Matrix.mul_assoc]
  rw [Matrix.IsSymm, lppWhitenedMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, cfcSqrt_transpose_eq_self, hL.eq]
  simp only [Matrix.mul_assoc]

/-- Descending eigenvalues `μ_0 ≥ … ≥ μ_{D-1}` of `lppWhitenedMatrix G X`. -/
noncomputable def lppWhitenedEigenvalues {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) : Fin D → ℝ :=
  LinearMap.IsSymmetric.eigenvalues
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (lppWhitenedMatrix_isSymm hG X)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D))

theorem lppWhitenedEigenvalues_def {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    lppWhitenedEigenvalues hG X = LinearMap.IsSymmetric.eigenvalues
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (lppWhitenedMatrix_isSymm hG X)))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) := by rfl

/-- `lppWhitenedEigenvalues` is sorted in descending (`Antitone`) order. -/
theorem lppWhitenedEigenvalues_antitone {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) : Antitone (lppWhitenedEigenvalues hG X) := by
  rw [lppWhitenedEigenvalues_def]; exact LinearMap.IsSymmetric.eigenvalues_antitone _ _

/-- Orthonormal eigenbasis of `lppWhitenedMatrix G X`. -/
noncomputable def lppWhitenedEigenvectorBasis {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) :
    OrthonormalBasis (Fin D) ℝ (EuclideanSpace ℝ (Fin D)) :=
  LinearMap.IsSymmetric.eigenvectorBasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (lppWhitenedMatrix_isSymm hG X)))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D))

theorem lppWhitenedEigenvectorBasis_def {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    lppWhitenedEigenvectorBasis hG X = LinearMap.IsSymmetric.eigenvectorBasis
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (lppWhitenedMatrix_isSymm hG X)))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) := by rfl

/-- Eigenvector equation for `lppWhitenedEigenvectorBasis`. -/
theorem lppWhitenedMatrix_mulVec_eigenvectorBasis {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (X : Matrix (Fin N) (Fin D) ℝ) (i : Fin D) :
    lppWhitenedMatrix G X *ᵥ (lppWhitenedEigenvectorBasis hG X i).ofLp =
      lppWhitenedEigenvalues hG X i • (lppWhitenedEigenvectorBasis hG X i).ofLp :=
  congrArg WithLp.ofLp ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr
      (lppWhitenedMatrix_isSymm hG X))).apply_eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) i)

/-- Optimal `D × K` LPP projection matrix formed from `(CFC.sqrt Dx)⁻¹` times the eigenvectors
associated with the `K` smallest eigenvalues of `lppWhitenedMatrix G X`. -/
noncomputable def lppOptimalW {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) (hK : K ≤ D) : Matrix (Fin D) (Fin K) ℝ :=
  (CFC.sqrt (Xᵀ * degreeMatrix G * X))⁻¹ *
    Matrix.of fun d k ↦ (lppWhitenedEigenvectorBasis hG X (Fin.rev (Fin.castLE hK k))).ofLp d

theorem lppOptimalW_def {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) (hK : K ≤ D) :
    lppOptimalW hG X hK = (CFC.sqrt (Xᵀ * degreeMatrix G * X))⁻¹ *
      Matrix.of fun d k ↦
        (lppWhitenedEigenvectorBasis hG X (Fin.rev (Fin.castLE hK k))).ofLp d := by rfl

/-- `lppOptimalW` is LPP-feasible whenever `Dx = Xᵀ * degreeMatrix G * X` is `PosDef`. -/
theorem isLPPFeasible_lppOptimalW {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {X : Matrix (Fin N) (Fin D) ℝ} (hDx : (Xᵀ * degreeMatrix G * X).PosDef) (hK : K ≤ D) :
    IsLPPFeasible G X (lppOptimalW hG X hK) := by
  let Dx := Xᵀ * degreeMatrix G * X
  let Q : Matrix (Fin D) (Fin K) ℝ :=
    Matrix.of fun d k ↦ (lppWhitenedEigenvectorBasis hG X (Fin.rev (Fin.castLE hK k))).ofLp d
  have hQ : Qᵀ * Q = 1 := by
    ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
    have horth := orthonormal_iff_ite.mp (lppWhitenedEigenvectorBasis hG X).orthonormal
      (Fin.rev (Fin.castLE hK j)) (Fin.rev (Fin.castLE hK k))
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
    simp only [Fin.rev_inj, Fin.castLE_inj] at horth
    simpa [dotProduct, Matrix.one_apply] using horth
  rw [isLPPFeasible_iff, lppOptimalW_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    cfcSqrt_transpose_eq_self]
  calc Qᵀ * (CFC.sqrt Dx)⁻¹ * Xᵀ * degreeMatrix G * X * ((CFC.sqrt Dx)⁻¹ * Q)
      = Qᵀ * ((CFC.sqrt Dx)⁻¹ * (CFC.sqrt Dx * CFC.sqrt Dx) * (CFC.sqrt Dx)⁻¹) * Q := by
        rw [CFC.sqrt_mul_sqrt_self (Xᵀ * degreeMatrix G * X) hDx.posSemidef.nonneg]
        simp only [Dx, Matrix.mul_assoc]
    _ = 1 := by
        rw [← Matrix.mul_assoc (CFC.sqrt Dx)⁻¹, inv_cfcSqrt_mul hDx, Matrix.one_mul,
          cfcSqrt_mul_inv hDx, Matrix.mul_one, hQ]

/-- `lppOptimalW` achieves the sum of the `K` smallest eigenvalues of `lppWhitenedMatrix G X`. -/
theorem lppObjective_lppOptimalW {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (X : Matrix (Fin N) (Fin D) ℝ) (hK : K ≤ D) :
    lppObjective G X (lppOptimalW hG X hK) =
      ∑ k : Fin K, lppWhitenedEigenvalues hG X (Fin.rev (Fin.castLE hK k)) := by
  let Dx := Xᵀ * degreeMatrix G * X; let Lx := Xᵀ * graphLaplacian G * X
  let Q : Matrix (Fin D) (Fin K) ℝ :=
    Matrix.of fun d k ↦ (lppWhitenedEigenvectorBasis hG X (Fin.rev (Fin.castLE hK k))).ofLp d
  rw [lppObjective_def, lppOptimalW_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    cfcSqrt_transpose_eq_self]
  have hmat : Qᵀ * (CFC.sqrt Dx)⁻¹ * Xᵀ * graphLaplacian G * X * ((CFC.sqrt Dx)⁻¹ * Q) =
      Qᵀ * lppWhitenedMatrix G X * Q := by
    simp only [lppWhitenedMatrix_def, Dx, Matrix.mul_assoc]
  rw [hmat, trace_transpose_mul_mul_self]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let idx := Fin.rev (Fin.castLE hK k)
  have heig : lppWhitenedMatrix G X *ᵥ (lppWhitenedEigenvectorBasis hG X idx).ofLp =
      lppWhitenedEigenvalues hG X idx • (lppWhitenedEigenvectorBasis hG X idx).ofLp :=
    lppWhitenedMatrix_mulVec_eigenvectorBasis hG X idx
  have hnorm : dotProduct (lppWhitenedEigenvectorBasis hG X idx).ofLp
      (lppWhitenedEigenvectorBasis hG X idx).ofLp = 1 := by
    have h := orthonormal_iff_ite.mp (lppWhitenedEigenvectorBasis hG X).orthonormal idx idx
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    simpa using h
  change dotProduct (lppWhitenedEigenvectorBasis hG X idx).ofLp
    (lppWhitenedMatrix G X *ᵥ (lppWhitenedEigenvectorBasis hG X idx).ofLp) = _
  rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]

/-- Ky Fan lower bound for linear LPP: for every LPP-feasible `W`, `lppObjective G X W` is at
least the sum of the `K` smallest eigenvalues of `lppWhitenedMatrix G X`. -/
theorem lppObjective_ge_sum_smallest_eigenvalues {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ} (hDx : (Xᵀ * degreeMatrix G * X).PosDef)
    (hK : K ≤ D) {W : Matrix (Fin D) (Fin K) ℝ} (hfeas : IsLPPFeasible G X W) :
    ∑ k : Fin K, lppWhitenedEigenvalues hG X (Fin.rev (Fin.castLE hK k)) ≤ lppObjective G X W := by
  let Dx := Xᵀ * degreeMatrix G * X; let M := lppWhitenedMatrix G X
  let U : Matrix (Fin D) (Fin K) ℝ := CFC.sqrt Dx * W
  have hUtU : Uᵀ * U = 1 := by
    have h1 : Uᵀ * U = Wᵀ * Dx * W := by
      simp only [U, Matrix.transpose_mul, cfcSqrt_transpose_eq_self, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt Dx),
        CFC.sqrt_mul_sqrt_self (Xᵀ * degreeMatrix G * X) hDx.posSemidef.nonneg]
    rw [h1]
    simpa only [isLPPFeasible_iff, Dx, Matrix.mul_assoc] using hfeas
  let u : Fin K → EuclideanSpace ℝ (Fin D) := fun k ↦ WithLp.toLp 2 (fun d ↦ U d k)
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro j k
    have hentry := congrFun (congrFun hUtU j) k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      ← Matrix.one_apply, ← hentry]
    simp [u, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
  let hnD := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)
  let hM : (Matrix.toEuclideanLin M).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.isHermitian_iff_isSymm.mpr (lppWhitenedMatrix_isSymm hG X))
  have hNeg : (-Matrix.toEuclideanLin M).IsSymmetric := fun x y ↦ by simp [hM x y]
  have hKF := hNeg.sum_re_inner_apply_self_le_sum_eigenvalues hnD hu_orth
  simp only [RCLike.re_to_real, Fintype.card_fin] at hKF
  let bRev : OrthonormalBasis (Fin D) ℝ (EuclideanSpace ℝ (Fin D)) :=
    (hM.eigenvectorBasis hnD).reindex (Equiv.ofBijective Fin.rev Fin.rev_bijective)
  have heig_neg : hNeg.eigenvalues hnD = fun j ↦ -lppWhitenedEigenvalues hG X (Fin.rev j) := by
    refine hNeg.eigenvalues_eq_of_eigenbasis hnD bRev
      (fun i j hij ↦ neg_le_neg (hM.eigenvalues_antitone hnD (Fin.rev_le_rev.mpr hij))) fun j ↦ ?_
    have h := OrthonormalBasis.reindex_apply (hM.eigenvectorBasis hnD)
      (Equiv.ofBijective Fin.rev Fin.rev_bijective) j
    have hrev : (Equiv.ofBijective Fin.rev Fin.rev_bijective).symm j = Fin.rev j := by
      apply (Equiv.ofBijective Fin.rev Fin.rev_bijective).injective; simp [Fin.rev_rev]
    rw [show bRev j = (hM.eigenvectorBasis hnD).reindex
      (Equiv.ofBijective Fin.rev Fin.rev_bijective) j from rfl, h, hrev, LinearMap.neg_apply,
      hM.apply_eigenvectorBasis hnD (Fin.rev j), lppWhitenedEigenvalues_def]; simp [neg_smul]
  rw [heig_neg, sum_filter_lt_eq_sum_castLE hK, Finset.sum_neg_distrib] at hKF
  have hinner : ∑ k : Fin K, ⟪(-Matrix.toEuclideanLin M) (u k), u k⟫_ℝ = -lppObjective G X W := by
    have hMU : (Uᵀ * M * U).trace = lppObjective G X W := by
      have hfac : Uᵀ * M * U = Wᵀ * Xᵀ * graphLaplacian G * X * W := by
        have h1 : Uᵀ * M = Wᵀ * (Xᵀ * graphLaplacian G * X) * (CFC.sqrt Dx)⁻¹ := by
          simp only [U, M, lppWhitenedMatrix_def, Matrix.transpose_mul, cfcSqrt_transpose_eq_self]
          rw [show Xᵀ * degreeMatrix G * X = Dx from rfl]
          calc Wᵀ * CFC.sqrt Dx *
                ((CFC.sqrt Dx)⁻¹ * (Xᵀ * graphLaplacian G * X) * (CFC.sqrt Dx)⁻¹)
              = Wᵀ * (CFC.sqrt Dx * (CFC.sqrt Dx)⁻¹) * (Xᵀ * graphLaplacian G * X) *
                  (CFC.sqrt Dx)⁻¹ := by simp only [Matrix.mul_assoc]
            _ = Wᵀ * (Xᵀ * graphLaplacian G * X) * (CFC.sqrt Dx)⁻¹ := by
                rw [cfcSqrt_mul_inv hDx, Matrix.mul_one]
        rw [h1]
        calc Wᵀ * (Xᵀ * graphLaplacian G * X) * (CFC.sqrt Dx)⁻¹ * (CFC.sqrt Dx * W)
            = Wᵀ * (Xᵀ * graphLaplacian G * X) * ((CFC.sqrt Dx)⁻¹ * CFC.sqrt Dx) * W := by
              simp only [Matrix.mul_assoc]
          _ = Wᵀ * Xᵀ * graphLaplacian G * X * W := by
              rw [inv_cfcSqrt_mul hDx, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hfac, lppObjective_def]
    rw [← hMU, trace_transpose_mul_mul_self, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.neg_apply, inner_neg_left, neg_inj, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    rfl
  rw [hinner] at hKF; linarith

/-- `lppOptimalW` is a global minimizer of `lppObjective G X` among all LPP-feasible `W`. -/
theorem isGlobalMin_lppOptimalW {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {X : Matrix (Fin N) (Fin D) ℝ} (hDx : (Xᵀ * degreeMatrix G * X).PosDef) (hK : K ≤ D)
    {W : Matrix (Fin D) (Fin K) ℝ} (hfeas : IsLPPFeasible G X W) :
    lppObjective G X (lppOptimalW hG X hK) ≤ lppObjective G X W := by
  rw [lppObjective_lppOptimalW hG X hK]
  exact lppObjective_ge_sum_smallest_eigenvalues hG hDx hK hfeas

/-- Each column `k` of `lppOptimalW` satisfies the generalized eigenvalue equation
`Lx *ᵥ w = μ • (Dx *ᵥ w)` with eigenvalue `μ = lppWhitenedEigenvalues hG X (rev (castLE hK k))`. -/
theorem lppOptimalW_col_generalizedEigenvec {N D K : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {X : Matrix (Fin N) (Fin D) ℝ} (hDx : (Xᵀ * degreeMatrix G * X).PosDef)
    (hK : K ≤ D) (k : Fin K) :
    let w : Fin D → ℝ := fun d ↦ lppOptimalW hG X hK d k
    (Xᵀ * graphLaplacian G * X) *ᵥ w =
      lppWhitenedEigenvalues hG X (Fin.rev (Fin.castLE hK k)) •
        ((Xᵀ * degreeMatrix G * X) *ᵥ w) := by
  intro w
  let Dx := Xᵀ * degreeMatrix G * X
  let idx := Fin.rev (Fin.castLE hK k)
  let q := (lppWhitenedEigenvectorBasis hG X idx).ofLp
  have hw_eq : w = (CFC.sqrt Dx)⁻¹ *ᵥ q := by
    ext d; simp [w, lppOptimalW_def, Matrix.mulVec, Matrix.mul_apply, dotProduct, q, idx, Dx]
  have heig := lppWhitenedMatrix_mulVec_eigenvectorBasis hG X idx
  have h1 := congrArg (fun v ↦ CFC.sqrt Dx *ᵥ v) heig
  have hM : CFC.sqrt Dx * lppWhitenedMatrix G X =
      Xᵀ * graphLaplacian G * X * (CFC.sqrt Dx)⁻¹ := by
    rw [lppWhitenedMatrix_def, show Xᵀ * degreeMatrix G * X = Dx from rfl,
      ← Matrix.mul_assoc (CFC.sqrt Dx), ← Matrix.mul_assoc (CFC.sqrt Dx),
      cfcSqrt_mul_inv hDx, Matrix.one_mul]
  have h1' : (Xᵀ * graphLaplacian G * X * (CFC.sqrt Dx)⁻¹) *ᵥ q =
      lppWhitenedEigenvalues hG X idx • (CFC.sqrt Dx *ᵥ q) := by
    simpa only [Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul] using h1
  have hDxw : Dx *ᵥ w = CFC.sqrt Dx *ᵥ q := by
    rw [hw_eq, Matrix.mulVec_mulVec]
    nth_rw 1 [← CFC.sqrt_mul_sqrt_self Dx hDx.posSemidef.nonneg]
    rw [Matrix.mul_assoc, cfcSqrt_mul_inv hDx, Matrix.mul_one]
  rw [← Matrix.mulVec_mulVec, ← hw_eq, ← hDxw] at h1'
  exact h1'

/-- Order-reversing bijection `μ ↦ μ⁻¹ - 1` on `(0, ∞)` mapping smallest LPP eigenvalues `μ`
to largest `(Xᵀ * L * X)⁻¹ * (Xᵀ * G * X)` eigenvalues `λ = μ⁻¹ - 1`. -/
theorem strictAntiOn_inv_sub_one : StrictAntiOn (fun μ : ℝ ↦ μ⁻¹ - 1) (Set.Ioi 0) :=
  fun _ h₁ _ _ h₁₂ ↦ sub_lt_sub_right (inv_strictAnti₀ h₁ h₁₂) 1

/-- Exact equivalence between generalized eigenvectors `Lx *ᵥ u = μ • (Dx *ᵥ u)` (`μ ≠ 0`) and
eigenvectors of `(Xᵀ * L * X)⁻¹ * (Xᵀ * G * X)` with eigenvalue `μ⁻¹ - 1`, when
`Lx = Xᵀ * L * X` has unit determinant. -/
theorem lpp_genEig_iff_inv_laplacian_mul_gram {N D : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin N) (Fin D) ℝ) (hLx : IsUnit (Xᵀ * graphLaplacian G * X).det)
    (u : Fin D → ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (Xᵀ * graphLaplacian G * X) *ᵥ u = μ • ((Xᵀ * degreeMatrix G * X) *ᵥ u) ↔
      ((Xᵀ * graphLaplacian G * X)⁻¹ * (Xᵀ * G * X)) *ᵥ u = (μ⁻¹ - 1) • u := by
  let Lx := Xᵀ * graphLaplacian G * X
  let Dx := Xᵀ * degreeMatrix G * X
  let Gx := Xᵀ * G * X
  have hDx_eq : Dx = Lx + Gx := by
    simp only [Dx, Lx, Gx, graphLaplacian_def, Matrix.mul_sub, Matrix.sub_mul, sub_add_cancel]
  have h1 : Lx *ᵥ u = μ • (Dx *ᵥ u) ↔ (1 - μ) • (Lx *ᵥ u) = μ • (Gx *ᵥ u) := by
    rw [hDx_eq, Matrix.add_mulVec, smul_add, sub_smul, one_smul]
    constructor <;> intro h
    · calc Lx *ᵥ u - μ • (Lx *ᵥ u)
          = (μ • (Lx *ᵥ u) + μ • (Gx *ᵥ u)) - μ • (Lx *ᵥ u) := by nth_rw 1 [h]
        _ = μ • (Gx *ᵥ u) := by abel
    · calc Lx *ᵥ u
          = (Lx *ᵥ u - μ • (Lx *ᵥ u)) + μ • (Lx *ᵥ u) := by abel
        _ = μ • (Gx *ᵥ u) + μ • (Lx *ᵥ u) := by rw [h]
        _ = μ • (Lx *ᵥ u) + μ • (Gx *ᵥ u) := add_comm _ _
  rw [h1]; constructor
  · intro h
    have h' := congrArg (fun v ↦ μ⁻¹ • (Lx⁻¹ *ᵥ v)) h
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Lx hLx,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hμ, one_smul] at h'
    rw [← h']; congr 1; field_simp [hμ]
  · intro h
    have h' := congrArg (fun v ↦ μ • (Lx *ᵥ v)) h
    dsimp only [Lx, Gx] at h' ⊢
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_left _ _ hLx, smul_smul] at h'
    calc (1 - μ) • ((Xᵀ * graphLaplacian G * X) *ᵥ u)
        = (μ * (μ⁻¹ - 1)) • ((Xᵀ * graphLaplacian G * X) *ᵥ u) := by
          congr 1; field_simp [hμ]
      _ = μ • ((Xᵀ * G * X) *ᵥ u) := h'.symm

/-- When `Lx = Xᵀ * L * X` and `Dx = Xᵀ * D * X` are `PosDef`, every generalized eigenvalue `μ`
with nonzero eigenvector `u` satisfies `0 < μ`. -/
theorem lpp_genEig_pos_of_posDef {N D : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    {X : Matrix (Fin N) (Fin D) ℝ} (hLx : (Xᵀ * graphLaplacian G * X).PosDef)
    (hDx : (Xᵀ * degreeMatrix G * X).PosDef) {u : Fin D → ℝ} (hu : u ≠ 0) {μ : ℝ}
    (heig : (Xᵀ * graphLaplacian G * X) *ᵥ u = μ • ((Xᵀ * degreeMatrix G * X) *ᵥ u)) :
    0 < μ := by
  have hnum : 0 < dotProduct u ((Xᵀ * graphLaplacian G * X) *ᵥ u) := by
    simpa using hLx.dotProduct_mulVec_pos hu
  have hden : 0 < dotProduct u ((Xᵀ * degreeMatrix G * X) *ᵥ u) := by
    simpa using hDx.dotProduct_mulVec_pos hu
  rw [heig, dotProduct_smul, smul_eq_mul] at hnum
  exact pos_of_mul_pos_left hnum hden.le

end Papers.arxiv_2205_11508
