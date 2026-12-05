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

public import Papers.arxiv_2205_11508.VICRegLPP
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Linear VICReg Recovery of Linear Discriminant Analysis (LDA)

This module formalizes the supervised relation / Linear Discriminant Analysis (LDA) equivalence of
constrained linear VICReg (`\label{eq:H}`, `\label{thm:vicreg_linear}`, `\label{proof:vicreg_lda}`)
from Randall Balestriero and Yann LeCun, *Contrastive and Non-Contrastive Self-Supervised Learning
Recover Global and Local Spectral Embedding Methods* (`arXiv:2205.11508v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2205.11508».degreeMatrix_normalizedSupervisedRelation`,
  `Papers.«arxiv-2205.11508».betweenScatter_eq_normalizedSupervisedRelation_mul`,
  `Papers.«arxiv-2205.11508».withinScatter_eq_normalizedSupervisedRelation`,
  `Papers.«arxiv-2205.11508».lpp_operator_normalizedSupervisedRelation_eq_lda`:
  exact identification of `withinScatter` and `betweenScatter` with the normalized supervised
  graph Laplacian and cross-product operators.
* `Papers.«arxiv-2205.11508».ldaWhitenedMatrix`,
  `Papers.«arxiv-2205.11508».ldaEigenvalues`,
  `Papers.«arxiv-2205.11508».ldaEigenvalues_nonneg`,
  `Papers.«arxiv-2205.11508».ldaEigenvalues_eq_inv_lppEigenvalues_sub_one`:
  symmetric whitened LDA matrix, descending eigenvalues, and exact order-reversing correspondence
  with LPP whitened eigenvalues.
* `Papers.«arxiv-2205.11508».vicreg_linear_recovers_lda`:
  main equivalence theorem establishing Fisher determinant maximization and top-`K` eigenvector
  recovery for `normalizedSupervisedRelation`.
* `Papers.«arxiv-2205.11508».degreeMatrix_supervisedRelation_of_balanced`,
  `Papers.«arxiv-2205.11508».supervisedRelation_eq_of_balanced`,
  `Papers.«arxiv-2205.11508».graphLaplacian_supervisedRelation_of_balanced`,
  `Papers.«arxiv-2205.11508».lpp_operator_supervisedRelation_eq_affine_lda_of_balanced`,
  `Papers.«arxiv-2205.11508».lpp_eigenvector_iff_lda_eigenvector_of_balanced`:
  exact affine-shift correspondence for balanced unnormalized `supervisedRelation`.
* `Papers.«arxiv-2205.11508».supervisedRelation_unbalanced_counterexample`:
  genuine-carrier witness (`N = 5, C = 2, D = 2`) showing unbalanced unnormalized
  `supervisedRelation` breaks isotropic degree, eigenvector preservation, and affine equivalence.

## Source correspondence

* `content/vicreg.tex` (`\label{eq:H}`, `\label{thm:vicreg_linear}`).
* `content/proof.tex` (`\label{proof:vicreg_lda}`).

## Formalization notes

See `Papers/arxiv-2205.11508/README.md` (`## Formalization Notes`) for the documented note on class
normalization vs. unbalanced unnormalized `supervisedRelation` (`eq:H` vs. `proof:vicreg_lda`).
-/

public section

namespace Papers.arxiv_2205_11508

open Matrix BigOperators
open scoped InnerProductSpace MatrixOrder

/-! ### Internal Matrix Helpers -/

private theorem isSymmetric_eigenvalues_cast {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {n₁ n₂ : ℕ} (hn₁ : Module.finrank ℝ E = n₁) (hn₂ : Module.finrank ℝ E = n₂) (i : Fin n₁) :
    hT.eigenvalues hn₁ i = hT.eigenvalues hn₂ (Fin.cast (hn₁.symm.trans hn₂) i) := by
  subst hn₁; subst hn₂; rfl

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

private theorem cfcSqrt_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_cfcSqrt hA)

private theorem inv_cfcSqrt_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_cfcSqrt hA)

private theorem inv_smul_real {D : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin D) (Fin D) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact Subsingleton.elim _ _
  · rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Matrix.adjugate_smul, Fintype.card_fin]
    have hcD : c ^ D = c ^ (D - 1) * c :=
      calc c ^ D = c ^ (D - 1 + 1) := by rw [Nat.sub_add_cancel hD]
        _ = c ^ (D - 1) * c := pow_succ c (D - 1)
    simp only [Ring.inverse_eq_inv', smul_smul]
    congr 1
    have hpow (r : ℝ) : (c ^ D * r)⁻¹ * c ^ (D - 1) = c⁻¹ * r⁻¹ := by
      rw [hcD, _root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc r⁻¹ c⁻¹,
        mul_assoc (r⁻¹ * c⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hc), mul_one, mul_comm]
    exact hpow A.det

/-! ### Supervised Relation Matrices and LDA Recovery (`proof:vicreg_lda`) -/

/-- The normalized supervised relation matrix has unit diagonal degree matrix `1`. -/
theorem degreeMatrix_normalizedSupervisedRelation {N C : ℕ} (y : Fin N → Fin C) :
    degreeMatrix (normalizedSupervisedRelation y) = 1 := by
  ext i j; simp only [degreeMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij; simp only [degreeVec_apply, normalizedSupervisedRelation_apply]
    have hpos : 0 < classCount y (y i) := by
      rw [classCount_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin N ↦ y i = y m) =
      Finset.univ.filter fun m : Fin N ↦ y m = y i by ext m; simp [eq_comm],
      Finset.sum_const, nsmul_eq_mul, ← classCount_def]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')
  · rfl

/-- Between-class scatter matrix equals `N⁻¹ • (Xᵀ * normalizedSupervisedRelation y * X)`. -/
theorem betweenScatter_eq_normalizedSupervisedRelation_mul {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    betweenScatter y X = (N : ℝ)⁻¹ • (Xᵀ * normalizedSupervisedRelation y * X) := by
  ext d₁ d₂
  simp only [betweenScatter_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    classMean_apply, Matrix.mul_apply, Matrix.transpose_apply, normalizedSupervisedRelation_apply,
    smul_eq_mul]
  have hsum : ∑ i : Fin N, ∑ j : Fin N,
      X i d₁ * (if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0) * X j d₂ =
      ∑ c : Fin C, (classCount y c : ℝ)⁻¹ *
        (∑ i ∈ Finset.univ.filter (fun i ↦ y i = c), X i d₁) *
        (∑ j ∈ Finset.univ.filter (fun j ↦ y j = c), X j d₂) := by
    rw [← Finset.sum_fiberwise Finset.univ y]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hyi : y i = c := (Finset.mem_filter.mp hi).2
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : y j = c
    · simp [hyi, hj]; ring
    · have hj' : c ≠ y j := fun h ↦ hj h.symm
      simp [hyi, hj, hj']
  have hreord : (∑ x : Fin N, (∑ x_2 : Fin N, X x_2 d₁ *
      (if y x_2 = y x then (classCount y (y x_2) : ℝ)⁻¹ else 0)) * X x d₂) =
      ∑ i : Fin N, ∑ j : Fin N,
        X i d₁ * (if y i = y j then (classCount y (y i) : ℝ)⁻¹ else 0) * X j d₂ := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  rw [hreord, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : classCount y c = 0
  · have hemp : Finset.univ.filter (fun i : Fin N ↦ y i = c) = ∅ :=
      Finset.card_eq_zero.mp (by rw [← classCount_def, hc])
    simp [hc, hemp]
  · have hc' : (classCount y c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    field_simp [hc']

/-- Within-class scatter matrix equals
`N⁻¹ • (Xᵀ * graphLaplacian (normalizedSupervisedRelation y) * X)`. -/
theorem withinScatter_eq_normalizedSupervisedRelation {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) :
    withinScatter y X =
      (N : ℝ)⁻¹ • (Xᵀ * graphLaplacian (normalizedSupervisedRelation y) * X) := by
  rw [withinScatter_def, totalScatter_def, betweenScatter_eq_normalizedSupervisedRelation_mul,
    graphLaplacian_def, degreeMatrix_normalizedSupervisedRelation, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, smul_sub]

/-- Exact operator equality between the LPP operator for `normalizedSupervisedRelation y` and
the LDA operator `(withinScatter y X)⁻¹ * betweenScatter y X` when `0 < N`. -/
theorem lpp_operator_normalizedSupervisedRelation_eq_lda {N D C : ℕ} (hN : 0 < N)
    (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ) :
    (Xᵀ * graphLaplacian (normalizedSupervisedRelation y) * X)⁻¹ *
        (Xᵀ * normalizedSupervisedRelation y * X) =
      (withinScatter y X)⁻¹ * betweenScatter y X := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [withinScatter_eq_normalizedSupervisedRelation,
    betweenScatter_eq_normalizedSupervisedRelation_mul, inv_smul_real (inv_ne_zero hNr),
    inv_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hNr, one_smul]

/-- Symmetric whitened LDA matrix `(CFC.sqrt (withinScatter y X))⁻¹ * betweenScatter y X *
(CFC.sqrt (withinScatter y X))⁻¹`. -/
noncomputable def ldaWhitenedMatrix {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  (CFC.sqrt (withinScatter y X))⁻¹ * betweenScatter y X * (CFC.sqrt (withinScatter y X))⁻¹

theorem ldaWhitenedMatrix_def {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ) :
    ldaWhitenedMatrix y X = (CFC.sqrt (withinScatter y X))⁻¹ * betweenScatter y X *
      (CFC.sqrt (withinScatter y X))⁻¹ := by rfl

/-- `ldaWhitenedMatrix y X` is positive semidefinite. -/
theorem ldaWhitenedMatrix_posSemidef {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) : (ldaWhitenedMatrix y X).PosSemidef := by
  rw [ldaWhitenedMatrix_def]
  exact posSemidef_inv_sqrt_mul_mul_inv_sqrt _ (betweenScatter_posSemidef y X)

/-- Descending eigenvalues `λ_0 ≥ … ≥ λ_{D-1} ≥ 0` of `ldaWhitenedMatrix y X`. -/
noncomputable def ldaEigenvalues {N D C : ℕ} (y : Fin N → Fin C)
    (X : Matrix (Fin N) (Fin D) ℝ) : Fin D → ℝ :=
  LinearMap.IsSymmetric.eigenvalues
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (ldaWhitenedMatrix_posSemidef y X).isHermitian)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D))

theorem ldaEigenvalues_def {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ) :
    ldaEigenvalues y X = LinearMap.IsSymmetric.eigenvalues
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (ldaWhitenedMatrix_posSemidef y X).isHermitian)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) := by rfl

/-- `ldaEigenvalues y X` is nonnegative. -/
theorem ldaEigenvalues_nonneg {N D C : ℕ} (y : Fin N → Fin C) (X : Matrix (Fin N) (Fin D) ℝ)
    (i : Fin D) : 0 ≤ ldaEigenvalues y X i := by
  have h := isSymmetric_eigenvalues_cast
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (ldaWhitenedMatrix_posSemidef y X).isHermitian)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) finrank_euclideanSpace i
  rw [← ldaEigenvalues_def] at h; rw [h]
  exact (ldaWhitenedMatrix_posSemidef y X).eigenvalues₀_nonneg _

/-- Exact eigenvalue correspondence between `ldaEigenvalues y X` and the reversed LPP whitened
eigenvalues of `normalizedSupervisedRelation y`: `λ_i = μ_{D - 1 - i}⁻¹ - 1`. -/
theorem ldaEigenvalues_eq_inv_lppEigenvalues_sub_one {N D C : ℕ} (hN : 0 < N)
    (y : Fin N → Fin C) {X : Matrix (Fin N) (Fin D) ℝ} (hSw : (withinScatter y X).PosDef)
    (i : Fin D) :
    ldaEigenvalues y X i =
      (lppWhitenedEigenvalues (normalizedSupervisedRelation_isSymm y) X (Fin.rev i))⁻¹ - 1 := by
  let G := normalizedSupervisedRelation y; let hG := normalizedSupervisedRelation_isSymm y
  let Sw := withinScatter y X; let Sb := betweenScatter y X
  let Dx := Xᵀ * degreeMatrix G * X; let Lx := Xᵀ * graphLaplacian G * X
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLx_eq : Lx = (N : ℝ) • Sw := by
    dsimp only [Lx, Sw, G]
    rw [withinScatter_eq_normalizedSupervisedRelation, smul_smul, mul_inv_cancel₀ hNr, one_smul]
  have hDx_eq : Dx = (N : ℝ) • (Sw + Sb) := by
    dsimp only [Dx, Sw, Sb, G]
    rw [degreeMatrix_normalizedSupervisedRelation, Matrix.mul_one,
      ← totalScatter_eq_withinScatter_add_betweenScatter y X, totalScatter_def, smul_smul,
      mul_inv_cancel₀ hNr, one_smul]
  have hLx : Lx.PosDef := hLx_eq ▸ hSw.smul hNpos
  have hDx : Dx.PosDef := hDx_eq ▸ (hSw.add_posSemidef (betweenScatter_posSemidef y X)).smul hNpos
  let μ := lppWhitenedEigenvalues hG X
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ by
    let u := (lppWhitenedEigenvectorBasis hG X j).ofLp
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have hn := (lppWhitenedEigenvectorBasis hG X).orthonormal.1 j
      rw [show lppWhitenedEigenvectorBasis hG X j = WithLp.toLp 2 u from rfl, h0] at hn
      simp at hn
    let w := (CFC.sqrt Dx)⁻¹ *ᵥ u
    have hw0 : w ≠ 0 := fun h0 ↦ hu0 (by
      have h1 := congrArg (fun v ↦ CFC.sqrt Dx *ᵥ v) h0
      simpa only [w, Matrix.mulVec_mulVec, cfcSqrt_mul_inv hDx, Matrix.one_mulVec,
        Matrix.mulVec_zero] using h1)
    have hMx := lppWhitenedMatrix_mulVec_eigenvectorBasis hG X j
    have h1 : CFC.sqrt Dx *ᵥ (lppWhitenedMatrix G X *ᵥ u) = CFC.sqrt Dx *ᵥ (μ j • u) :=
      congrArg (fun v ↦ CFC.sqrt Dx *ᵥ v) hMx
    rw [lppWhitenedMatrix_def, show Xᵀ * degreeMatrix G * X = Dx from rfl,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc (CFC.sqrt Dx), ← Matrix.mul_assoc (CFC.sqrt Dx),
      cfcSqrt_mul_inv hDx, Matrix.one_mul, Matrix.mulVec_smul] at h1
    have hDxw : Dx *ᵥ w = CFC.sqrt Dx *ᵥ u := by
      rw [show w = (CFC.sqrt Dx)⁻¹ *ᵥ u from rfl, Matrix.mulVec_mulVec]
      nth_rw 1 [← CFC.sqrt_mul_sqrt_self Dx hDx.posSemidef.nonneg]
      rw [Matrix.mul_assoc, cfcSqrt_mul_inv hDx, Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, ← show w = (CFC.sqrt Dx)⁻¹ *ᵥ u from rfl, ← hDxw] at h1
    change Lx *ᵥ w = μ j • (Dx *ᵥ w) at h1
    exact lpp_genEig_pos_of_posDef hLx hDx hw0 h1
  let v : Fin D → EuclideanSpace ℝ (Fin D) := fun j ↦ WithLp.toLp 2
    (Real.sqrt ((N : ℝ) / μ (Fin.rev j)) •
      (CFC.sqrt Sw *ᵥ ((CFC.sqrt Dx)⁻¹ *ᵥ (lppWhitenedEigenvectorBasis hG X (Fin.rev j)).ofLp)))
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    let j' := Fin.rev j; let k' := Fin.rev k
    let u₁ := (lppWhitenedEigenvectorBasis hG X j').ofLp
    let u₂ := (lppWhitenedEigenvectorBasis hG X k').ofLp
    have hsj : (CFC.sqrt Sw *ᵥ ((CFC.sqrt Dx)⁻¹ *ᵥ u₁)) ⬝ᵥ
        (CFC.sqrt Sw *ᵥ ((CFC.sqrt Dx)⁻¹ *ᵥ u₂)) =
        (N : ℝ)⁻¹ * (u₁ ⬝ᵥ (lppWhitenedMatrix G X *ᵥ u₂)) := by
      have hL_symm : Lxᵀ = Lx := by
        dsimp only [Lx]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (graphLaplacian_isSymm hG).eq, Matrix.mul_assoc]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, cfcSqrt_transpose_eq_self,
        Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self Sw hSw.posSemidef.nonneg,
        show Sw = (N : ℝ)⁻¹ • Lx by rw [hLx_eq, smul_smul, inv_mul_cancel₀ hNr, one_smul],
        Matrix.smul_mulVec, Matrix.mulVec_mulVec, smul_dotProduct, smul_eq_mul]
      congr 1
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, cfcSqrt_transpose_eq_self, hL_symm,
        Matrix.mulVec_mulVec]
      dsimp only [Dx, Lx]
      rw [← lppWhitenedMatrix_def, dotProduct_comm]
    have hudot : u₁ ⬝ᵥ u₂ = if j = k then 1 else 0 := by
      have h := orthonormal_iff_ite.mp (lppWhitenedEigenvectorBasis hG X).orthonormal j' k'
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
      dsimp only [u₁, u₂, j', k'] at h ⊢
      simpa only [Fin.rev_inj] using h
    have hM : u₁ ⬝ᵥ (lppWhitenedMatrix G X *ᵥ u₂) = μ k' * (if j = k then 1 else 0) := by
      rw [lppWhitenedMatrix_mulVec_eigenvectorBasis hG X k', dotProduct_smul, smul_eq_mul, hudot]
    change dotProduct (Real.sqrt ((N : ℝ) / μ j') • (CFC.sqrt Sw *ᵥ ((CFC.sqrt Dx)⁻¹ *ᵥ u₁)))
      (Real.sqrt ((N : ℝ) / μ k') • (CFC.sqrt Sw *ᵥ ((CFC.sqrt Dx)⁻¹ *ᵥ u₂))) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsj, hM]
    split_ifs with hjk
    · subst hjk
      have hp : 0 ≤ (N : ℝ) / μ (Fin.rev j) := div_nonneg hNpos.le (hμ_pos _).le
      dsimp only [j', k']
      rw [mul_one, ← mul_assoc, Real.mul_self_sqrt hp]; field_simp [hNr, (hμ_pos _).ne']
    · simp
  have : Nonempty (Fin D) := ⟨i⟩
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let bv := OrthonormalBasis.mk hv_orth hspan
  have hbv_eig : ∀ j, Matrix.toEuclideanLin (ldaWhitenedMatrix y X) (bv j) =
      ((μ (Fin.rev j))⁻¹ - 1) • bv j := fun j ↦ by
    rw [OrthonormalBasis.coe_mk]
    let j' := Fin.rev j; let u := (lppWhitenedEigenvectorBasis hG X j').ofLp
    let w := (CFC.sqrt Dx)⁻¹ *ᵥ u
    have hMx := lppWhitenedMatrix_mulVec_eigenvectorBasis hG X j'
    have h1 : CFC.sqrt Dx *ᵥ (lppWhitenedMatrix G X *ᵥ u) = CFC.sqrt Dx *ᵥ (μ j' • u) :=
      congrArg (fun x ↦ CFC.sqrt Dx *ᵥ x) hMx
    rw [lppWhitenedMatrix_def, show Xᵀ * degreeMatrix G * X = Dx from rfl,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc (CFC.sqrt Dx), ← Matrix.mul_assoc (CFC.sqrt Dx),
      cfcSqrt_mul_inv hDx, Matrix.one_mul, Matrix.mulVec_smul] at h1
    have hDxw : Dx *ᵥ w = CFC.sqrt Dx *ᵥ u := by
      rw [show w = (CFC.sqrt Dx)⁻¹ *ᵥ u from rfl, Matrix.mulVec_mulVec]
      nth_rw 1 [← CFC.sqrt_mul_sqrt_self Dx hDx.posSemidef.nonneg]
      rw [Matrix.mul_assoc, cfcSqrt_mul_inv hDx, Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, ← show w = (CFC.sqrt Dx)⁻¹ *ᵥ u from rfl, ← hDxw] at h1
    change Lx *ᵥ w = μ j' • (Dx *ᵥ w) at h1
    have hgen : Sb *ᵥ w = ((μ j')⁻¹ - 1) • (Sw *ᵥ w) := by
      have hDx_apply : Dx *ᵥ w = (N : ℝ) • (Sw *ᵥ w + Sb *ᵥ w) := by
        rw [hDx_eq, Matrix.smul_mulVec, Matrix.add_mulVec]
      rw [hLx_eq, Matrix.smul_mulVec, hDx_apply, smul_smul, mul_comm (μ j') (N : ℝ),
        ← smul_smul (N : ℝ)] at h1
      have hsub := smul_right_injective (Fin D → ℝ) hNr h1
      have h' := congrArg (fun x ↦ (μ j')⁻¹ • x) hsub
      rw [smul_smul, inv_mul_cancel₀ (hμ_pos j').ne', one_smul] at h'
      ext d; have hd := congrFun h' d
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd ⊢
      linarith
    have hwhit : ldaWhitenedMatrix y X *ᵥ (CFC.sqrt Sw *ᵥ w) =
        ((μ j')⁻¹ - 1) • (CFC.sqrt Sw *ᵥ w) := by
      rw [ldaWhitenedMatrix_def, ← inv_mul_mulVec_iff_whitened hSw Sb w ((μ j')⁻¹ - 1),
        ← mulVec_eq_smul_mulVec_iff_inv_mul hSw Sb w ((μ j')⁻¹ - 1)]
      exact hgen
    ext d
    change (ldaWhitenedMatrix y X *ᵥ (v j).ofLp) d = (((μ (Fin.rev j))⁻¹ - 1) • v j).ofLp d
    dsimp only [v]
    rw [Matrix.mulVec_smul, show CFC.sqrt Sw *ᵥ ((CFC.sqrt Dx)⁻¹ *ᵥ u) = CFC.sqrt Sw *ᵥ w from rfl,
      hwhit, WithLp.ofLp_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    dsimp only [j']
    ring
  have hanti : Antitone (fun j : Fin D ↦ (μ (Fin.rev j))⁻¹ - 1) := fun j k hjk ↦ by
    rcases eq_or_lt_of_le (lppWhitenedEigenvalues_antitone hG X (Fin.rev_le_rev.mpr hjk)) with
      heq | hlt
    · exact le_of_eq (by dsimp only [μ]; rw [heq])
    · exact (strictAntiOn_inv_sub_one (hμ_pos _) (hμ_pos _) hlt).le
  have heq := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (ldaWhitenedMatrix_posSemidef y X).isHermitian).eigenvalues_eq_of_eigenbasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)) bv hanti hbv_eig
  exact congrFun heq i

/-- **Theorem 2 / `proof:vicreg_lda` (`thm:vicreg_linear`)**: With `normalizedSupervisedRelation y`,
linear VICReg recovers LPP and LDA:
1. Constrained VICReg variance/covariance feasibility and invariance loss match LPP and
   `withinScatter`.
2. `(Xᵀ * L * X)⁻¹ * (Xᵀ * G * X) = (withinScatter y X)⁻¹ * betweenScatter y X`, with identical
   generalized eigenvectors and order-reversing eigenvalue correspondence.
3. The columns of `W_opt = lppOptimalW` are top-`K` eigenvectors of `Sw⁻¹ * Sb` and maximize
   Fisher's determinant criterion `det(Wᵀ Σ_b W) / det(Wᵀ Σ_w W)` over all `W` with
   `(Wᵀ Σ_w W).PosDef`. -/
theorem vicreg_linear_recovers_lda {N D C K : ℕ} (hN : 0 < N) (y : Fin N → Fin C)
    {X : Matrix (Fin N) (Fin D) ℝ} (hX : IsColumnCentered X)
    (hSw : (withinScatter y X).PosDef) (hK : K ≤ D) :
    let G := normalizedSupervisedRelation y
    let hG := normalizedSupervisedRelation_isSymm y
    let Sw := withinScatter y X; let Sb := betweenScatter y X
    let W_opt := lppOptimalW hG X hK
    (∀ W : Matrix (Fin D) (Fin K) ℝ,
      (IsLPPFeasible G X W ↔
        IsColumnCentered (X * (Real.sqrt (N : ℝ) • W)) ∧
        vicregVarSq (X * (Real.sqrt (N : ℝ) • W)) = 0 ∧
        vicregCovLoss (X * (Real.sqrt (N : ℝ) • W)) = 0) ∧
      vicregInvLoss G (X * (Real.sqrt (N : ℝ) • W)) =
        2 * (N : ℝ) * (Wᵀ * Sw * W).trace) ∧
    ((Xᵀ * graphLaplacian G * X)⁻¹ * (Xᵀ * G * X) = Sw⁻¹ * Sb) ∧
    (∀ k : Fin K, (Sw⁻¹ * Sb) *ᵥ (fun d ↦ W_opt d k) =
      ldaEigenvalues y X (Fin.castLE hK k) • (fun d ↦ W_opt d k)) ∧
    ((W_optᵀ * Sb * W_opt).det / (W_optᵀ * Sw * W_opt).det =
      ∏ k : Fin K, ldaEigenvalues y X (Fin.castLE hK k)) ∧
    (∀ W : Matrix (Fin D) (Fin K) ℝ, (Wᵀ * Sw * W).PosDef →
      (Wᵀ * Sb * W).det / (Wᵀ * Sw * W).det ≤
        (W_optᵀ * Sb * W_opt).det / (W_optᵀ * Sw * W_opt).det) := by
  intro G hG Sw Sb W_opt
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hD : degreeMatrix G = (1 : ℝ) • 1 := by
    rw [one_smul]; exact degreeMatrix_normalizedSupervisedRelation y
  have hLx_eq : Xᵀ * graphLaplacian G * X = (N : ℝ) • Sw := by
    dsimp only [G, Sw]
    rw [withinScatter_eq_normalizedSupervisedRelation, smul_smul, mul_inv_cancel₀ hNr, one_smul]
  have hDx_eq : Xᵀ * degreeMatrix G * X = (N : ℝ) • (Sw + Sb) := by
    dsimp only [G, Sw, Sb]
    rw [degreeMatrix_normalizedSupervisedRelation, Matrix.mul_one,
      ← totalScatter_eq_withinScatter_add_betweenScatter y X, totalScatter_def, smul_smul,
      mul_inv_cancel₀ hNr, one_smul]
  have hLx : (Xᵀ * graphLaplacian G * X).PosDef := hLx_eq ▸ hSw.smul hNpos
  have hDx : (Xᵀ * degreeMatrix G * X).PosDef :=
    hDx_eq ▸ (hSw.add_posSemidef (betweenScatter_posSemidef y X)).smul hNpos
  have hW_col : ∀ k : Fin K, (Sw⁻¹ * Sb) *ᵥ (fun d ↦ W_opt d k) =
      ldaEigenvalues y X (Fin.castLE hK k) • (fun d ↦ W_opt d k) := fun k ↦ by
    let w := fun d ↦ W_opt d k
    have hw_gen := lppOptimalW_col_generalizedEigenvec hG hDx hK k
    dsimp only at hw_gen
    have hμ0 : lppWhitenedEigenvalues hG X (Fin.rev (Fin.castLE hK k)) ≠ 0 := by
      have hw0 : w ≠ 0 := fun h0 ↦ by
        have hfeas := (isLPPFeasible_iff G X W_opt).mp (isLPPFeasible_lppOptimalW hG hDx hK)
        have h1 := congrFun (congrFun hfeas k) k
        simp only [Matrix.one_apply_eq] at h1
        rw [Matrix.mul_apply] at h1
        have hcol0 : ∑ d : Fin D, (W_optᵀ * Xᵀ * degreeMatrix G * X) k d * W_opt d k = 0 :=
          Finset.sum_eq_zero fun d _ ↦ by
            have := congrFun h0 d; simp only [w, Pi.zero_apply] at this; simp [this]
        linarith
      exact (lpp_genEig_pos_of_posDef hLx hDx hw0 hw_gen).ne'
    rw [lpp_genEig_iff_inv_laplacian_mul_gram G X (isUnit_det_of_posDef hLx) w hμ0,
      lpp_operator_normalizedSupervisedRelation_eq_lda hN] at hw_gen
    rwa [ldaEigenvalues_eq_inv_lppEigenvalues_sub_one hN y hSw]
  have hdet_opt : (W_optᵀ * Sb * W_opt).det / (W_optᵀ * Sw * W_opt).det =
      ∏ k : Fin K, ldaEigenvalues y X (Fin.castLE hK k) := by
    let μ : Fin K → ℝ := fun k ↦ lppWhitenedEigenvalues hG X (Fin.rev (Fin.castLE hK k))
    have hdot_col : ∀ (M : Matrix (Fin D) (Fin D) ℝ) (j k : Fin K),
        dotProduct (fun d ↦ W_opt d j) (M *ᵥ fun d ↦ W_opt d k) = (W_optᵀ * M * W_opt) j k := by
      intro M j k
      rw [Matrix.dotProduct_mulVec]
      simp only [dotProduct, Matrix.vecMul, Matrix.mul_apply, Matrix.transpose_apply]
    have hW_Sw : W_optᵀ * Sw * W_opt = Matrix.diagonal (fun k ↦ (N : ℝ)⁻¹ * μ k) := by
      ext j k
      have hcol : (Sw *ᵥ fun d ↦ W_opt d k) =
          ((N : ℝ)⁻¹ * μ k) • ((Xᵀ * degreeMatrix G * X) *ᵥ fun d ↦ W_opt d k) := by
        have hg := lppOptimalW_col_generalizedEigenvec hG hDx hK k
        dsimp only at hg
        rw [show Sw = (N : ℝ)⁻¹ • (Xᵀ * graphLaplacian G * X) by
          rw [hLx_eq, smul_smul, inv_mul_cancel₀ hNr, one_smul], Matrix.smul_mulVec, hg, smul_smul]
      have hfeas := (isLPPFeasible_iff G X W_opt).mp (isLPPFeasible_lppOptimalW hG hDx hK)
      have hjk := congrFun (congrFun hfeas j) k
      simp only [Matrix.one_apply] at hjk
      have hjk' : dotProduct (fun d ↦ W_opt d j)
          ((Xᵀ * degreeMatrix G * X) *ᵥ fun d ↦ W_opt d k) = if j = k then 1 else 0 := by
        rw [hdot_col]
        simpa only [Matrix.mul_assoc] using hjk
      rw [← hdot_col Sw j k, hcol, dotProduct_smul, smul_eq_mul, hjk', Matrix.diagonal_apply]
      split_ifs with heq
      · subst heq; simp
      · simp
    have hW_St : W_optᵀ * (Sw + Sb) * W_opt = Matrix.diagonal (fun _ ↦ (N : ℝ)⁻¹) := by
      have hfeas : W_optᵀ * (Xᵀ * degreeMatrix G * X) * W_opt = 1 := by
        have hf := (isLPPFeasible_iff G X W_opt).mp (isLPPFeasible_lppOptimalW hG hDx hK)
        simpa only [Matrix.mul_assoc] using hf
      rw [hDx_eq, Matrix.mul_smul, Matrix.smul_mul] at hfeas
      have h2 := congrArg (fun M ↦ (N : ℝ)⁻¹ • M) hfeas
      rw [smul_smul, inv_mul_cancel₀ hNr, one_smul] at h2
      rw [h2]; ext j k; simp [Matrix.one_apply, Matrix.diagonal_apply]
    have hW_Sb : W_optᵀ * Sb * W_opt = Matrix.diagonal (fun k ↦ (N : ℝ)⁻¹ * (1 - μ k)) := by
      have hsub : W_optᵀ * Sb * W_opt = W_optᵀ * (Sw + Sb) * W_opt - W_optᵀ * Sw * W_opt := by
        simp only [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left]
      rw [hsub, hW_St, hW_Sw, Matrix.diagonal_sub]; congr 1; ext k; ring
    rw [hW_Sb, hW_Sw, Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hμ_pos : 0 < μ k := by
      have hSwk : dotProduct (fun d ↦ W_opt d k) (Sw *ᵥ fun d ↦ W_opt d k) = (N : ℝ)⁻¹ * μ k := by
        rw [hdot_col, hW_Sw]; simp
      have hw0 : (fun d ↦ W_opt d k) ≠ 0 := fun h0 ↦ by
        have hst := congrFun (congrFun hW_St k) k
        simp only [Matrix.diagonal_apply_eq] at hst
        rw [← hdot_col (Sw + Sb) k k] at hst
        have h00 : dotProduct (fun d ↦ W_opt d k) ((Sw + Sb) *ᵥ fun d ↦ W_opt d k) = 0 := by
          simp [h0]
        rw [h00] at hst; exact (inv_ne_zero hNr) hst.symm
      have hpos := hSw.dotProduct_mulVec_pos hw0
      simp only [star_trivial] at hpos
      change 0 < dotProduct (fun d ↦ W_opt d k) (Sw *ᵥ fun d ↦ W_opt d k) at hpos
      rw [hSwk] at hpos; exact pos_of_mul_pos_right hpos (inv_nonneg.mpr hNpos.le)
    dsimp only [μ] at hμ_pos ⊢
    rw [ldaEigenvalues_eq_inv_lppEigenvalues_sub_one hN y hSw]
    field_simp [hNr, hμ_pos.ne']
  have hmax : ∀ W : Matrix (Fin D) (Fin K) ℝ, (Wᵀ * Sw * W).PosDef →
      (Wᵀ * Sb * W).det / (Wᵀ * Sw * W).det ≤
        (W_optᵀ * Sb * W_opt).det / (W_optᵀ * Sw * W_opt).det := fun W hWSw ↦ by
    rw [hdet_opt]
    let Gw := Wᵀ * Sw * W; let R := CFC.sqrt Gw
    have hR_unit : IsUnit R.det := isUnit_det_cfcSqrt hWSw
    have hR_sq : R * R = Gw := CFC.sqrt_mul_sqrt_self Gw hWSw.posSemidef.nonneg
    let Q : Matrix (Fin D) (Fin K) ℝ := CFC.sqrt Sw * W * R⁻¹
    have hRT : Rᵀ = R := cfcSqrt_transpose_eq_self Gw
    have hQtQ : Qᵀ * Q = 1 := by
      have h1 : Qᵀ * Q = R⁻¹ * (Wᵀ * (CFC.sqrt Sw * CFC.sqrt Sw) * W) * R⁻¹ := by
        simp only [Q, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
          cfcSqrt_transpose_eq_self, hRT, Matrix.mul_assoc]
      rw [h1, CFC.sqrt_mul_sqrt_self Sw hSw.posSemidef.nonneg,
        show Wᵀ * Sw * W = Gw from rfl, ← hR_sq,
        show R⁻¹ * (R * R) * R⁻¹ = (R⁻¹ * R) * (R * R⁻¹) by simp only [Matrix.mul_assoc],
        Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_nonsing_inv R hR_unit, Matrix.one_mul]
    have hQ_gram : Qᵀ * ldaWhitenedMatrix y X * Q = R⁻¹ * (Wᵀ * Sb * W) * R⁻¹ := by
      have hid : (CFC.sqrt Sw * (CFC.sqrt Sw)⁻¹) * Sb * ((CFC.sqrt Sw)⁻¹ * CFC.sqrt Sw) = Sb := by
        rw [cfcSqrt_mul_inv hSw, Matrix.one_mul, inv_cfcSqrt_mul hSw, Matrix.mul_one]
      rw [← hid]
      dsimp only [Q, Sw, Sb]
      rw [ldaWhitenedMatrix_def]
      simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
        cfcSqrt_transpose_eq_self, hRT, Matrix.mul_assoc]
    have hdet_eq : (Wᵀ * Sb * W).det / Gw.det = (Qᵀ * ldaWhitenedMatrix y X * Q).det := by
      rw [hQ_gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        show Gw.det = R.det * R.det by rw [← hR_sq, Matrix.det_mul]]
      have hR0 : R.det ≠ 0 := hR_unit.ne_zero
      field_simp [hR0]
    rw [hdet_eq]
    have hQMQ_psd : (Qᵀ * ldaWhitenedMatrix y X * Q).PosSemidef := by
      have hct : Qᴴ = Qᵀ := Matrix.conjTranspose_eq_transpose_of_trivial Q
      nth_rewrite 1 [← hct]
      exact (ldaWhitenedMatrix_posSemidef y X).conjTranspose_mul_mul_same Q
    let hnK := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := K)
    let hnD := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := D)
    let hS_sym : (Qᵀ * ldaWhitenedMatrix y X * Q).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hQMQ_psd.isHermitian
    let hT_sym : (ldaWhitenedMatrix y X).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (ldaWhitenedMatrix_posSemidef y X).isHermitian
    let ι : EuclideanSpace ℝ (Fin K) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
      { toLinearMap := Q.toEuclideanLin
        norm_map' := fun x ↦ by
          have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
              EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, star_trivial]
            change dotProduct (Q *ᵥ x.ofLp) (Q *ᵥ x.ofLp) = dotProduct x.ofLp x.ofLp
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQtQ,
              Matrix.one_mulVec]
          nlinarith [norm_nonneg (Q.toEuclideanLin x), norm_nonneg x] }
    have hST : ∀ x, ⟪(Qᵀ * ldaWhitenedMatrix y X * Q).toEuclideanLin x, x⟫_ℝ =
        ⟪(ldaWhitenedMatrix y X).toEuclideanLin (ι x), ι x⟫_ℝ := fun x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change dotProduct x.ofLp ((Qᵀ * ldaWhitenedMatrix y X * Q) *ᵥ x.ofLp) =
        dotProduct (Q *ᵥ x.ofLp) (ldaWhitenedMatrix y X *ᵥ (Q *ᵥ x.ofLp))
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    have hdet_prod :
        (Qᵀ * ldaWhitenedMatrix y X * Q).det = ∏ k : Fin K, hS_sym.eigenvalues hnK k := by
      rw [hQMQ_psd.isHermitian.det_eq_prod_eigenvalues]
      change ∏ i : Fin K, hQMQ_psd.isHermitian.eigenvalues i =
        ∏ k : Fin K, hS_sym.eigenvalues hnK k
      let f : Fin (Fintype.card (Fin K)) ≃ Fin K := Fintype.equivOfCardEq (Fintype.card_fin _)
      let g : Fin (Fintype.card (Fin K)) ≃ Fin K :=
        finCongr (finrank_euclideanSpace.symm.trans hnK)
      have h1 : ∏ i : Fin K, hQMQ_psd.isHermitian.eigenvalues i =
          ∏ j : Fin (Fintype.card (Fin K)), hQMQ_psd.isHermitian.eigenvalues (f j) :=
        (Fintype.prod_equiv f _ _ fun _ ↦ rfl).symm
      have h2 : ∏ j : Fin (Fintype.card (Fin K)), hS_sym.eigenvalues hnK (g j) =
          ∏ k : Fin K, hS_sym.eigenvalues hnK k :=
        Fintype.prod_equiv g _ _ fun _ ↦ rfl
      rw [h1, ← h2]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change hS_sym.eigenvalues finrank_euclideanSpace (f.symm (f j)) =
        hS_sym.eigenvalues hnK (Fin.cast (finrank_euclideanSpace.symm.trans hnK) j)
      rw [Equiv.symm_apply_apply f j]
      exact isSymmetric_eigenvalues_cast hS_sym finrank_euclideanSpace hnK j
    rw [hdet_prod]
    refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · have h0 := isSymmetric_eigenvalues_cast hS_sym hnK finrank_euclideanSpace k
      rw [h0]; exact hQMQ_psd.eigenvalues₀_nonneg _
    · rw [ldaEigenvalues_def]
      exact hT_sym.eigenvalues_le_eigenvalues_of_isometry hS_sym hnD hnK ι hST hK k
  refine ⟨fun W ↦ ?_, lpp_operator_normalizedSupervisedRelation_eq_lda hN y X,
    hW_col, hdet_opt, hmax⟩
  have h1 := isLPPFeasible_iff_rescaled_vicreg_constraints hN hG one_pos hD hX W
  rw [mul_one] at h1
  refine ⟨h1.1, ?_⟩
  have htr : (Wᵀ * Xᵀ * graphLaplacian G * X * W).trace = (N : ℝ) * (Wᵀ * Sw * W).trace := by
    have ha : Wᵀ * Xᵀ * graphLaplacian G * X * W = Wᵀ * (Xᵀ * graphLaplacian G * X) * W := by
      simp only [Matrix.mul_assoc]
    rw [ha, hLx_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h1.2, lppObjective_def, htr]; ring

/-- For balanced classes `∀ c, classCount y c = m` (`1 ≤ m`), `degreeMatrix (supervisedRelation y)`
is isotropic with value `m - 1`. -/
theorem degreeMatrix_supervisedRelation_of_balanced {N C m : ℕ} (y : Fin N → Fin C)
    (hbal : ∀ c : Fin C, classCount y c = m) (hm : 1 ≤ m) :
    degreeMatrix (supervisedRelation y) = ((m : ℝ) - 1) • 1 := by
  ext i j; simp only [degreeMatrix_def, Matrix.diagonal_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; simp only [degreeVec_apply, supervisedRelation_apply, mul_one]
    have hcard : ((Finset.univ.filter fun j : Fin N ↦ y j = y i).erase i).card = m - 1 := by
      have hi : i ∈ Finset.univ.filter fun j : Fin N ↦ y j = y i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hi, ← classCount_def, hbal (y i)]
    have hsum : (∑ j : Fin N, if y i = y j ∧ i ≠ j then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun j : Fin N ↦ y j = y i).erase i).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      rw [show (Finset.univ.filter fun j : Fin N ↦ y i = y j ∧ i ≠ j) =
        (Finset.univ.filter fun j : Fin N ↦ y j = y i).erase i by
        ext j; simp [Finset.mem_erase, eq_comm, and_comm]]
      simp
    rw [hsum, hcard, Nat.cast_sub hm, Nat.cast_one]
  · simp

/-- For balanced classes `∀ c, classCount y c = m` (`1 ≤ m`),
`supervisedRelation y = m • normalizedSupervisedRelation y - 1`. -/
theorem supervisedRelation_eq_of_balanced {N C m : ℕ} (y : Fin N → Fin C)
    (hbal : ∀ c : Fin C, classCount y c = m) (hm : 1 ≤ m) :
    supervisedRelation y = (m : ℝ) • normalizedSupervisedRelation y - 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  simp only [supervisedRelation_apply, Matrix.sub_apply, Matrix.smul_apply,
    normalizedSupervisedRelation_apply, Matrix.one_apply, smul_eq_mul, hbal (y i)]
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ hm0]
  · by_cases hy : y i = y j
    · simp [hij, hy, mul_inv_cancel₀ hm0]
    · simp [hij, hy]

/-- For balanced classes `∀ c, classCount y c = m` (`1 ≤ m`),
`graphLaplacian (supervisedRelation y) = m • graphLaplacian (normalizedSupervisedRelation y)`. -/
theorem graphLaplacian_supervisedRelation_of_balanced {N C m : ℕ} (y : Fin N → Fin C)
    (hbal : ∀ c : Fin C, classCount y c = m) (hm : 1 ≤ m) :
    graphLaplacian (supervisedRelation y) =
      (m : ℝ) • graphLaplacian (normalizedSupervisedRelation y) := by
  rw [graphLaplacian_def, degreeMatrix_supervisedRelation_of_balanced y hbal hm,
    supervisedRelation_eq_of_balanced y hbal hm, graphLaplacian_def,
    degreeMatrix_normalizedSupervisedRelation, smul_sub, sub_smul, one_smul]
  abel

/-- Exact affine-shift operator identity for balanced `supervisedRelation y`
(`∀ c, classCount y c = m`, `1 ≤ m`): when `0 < N` and `(withinScatter y X).PosDef` (or
invertible), `(Xᵀ * L_sup * X)⁻¹ * (Xᵀ * G_sup * X)` equals
`(1 - m⁻¹) • (withinScatter y X)⁻¹ * betweenScatter y X - m⁻¹ • 1`. -/
theorem lpp_operator_supervisedRelation_eq_affine_lda_of_balanced {N D C m : ℕ} (hN : 0 < N)
    (y : Fin N → Fin C) (hbal : ∀ c : Fin C, classCount y c = m) (hm : 1 ≤ m)
    {X : Matrix (Fin N) (Fin D) ℝ} (hSw : IsUnit (withinScatter y X).det) :
    (Xᵀ * graphLaplacian (supervisedRelation y) * X)⁻¹ *
        (Xᵀ * supervisedRelation y * X) =
      (1 - (m : ℝ)⁻¹) • ((withinScatter y X)⁻¹ * betweenScatter y X) - (m : ℝ)⁻¹ • 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hLs : Xᵀ * graphLaplacian (supervisedRelation y) * X =
      ((m : ℝ) * (N : ℝ)) • withinScatter y X := by
    rw [graphLaplacian_supervisedRelation_of_balanced y hbal hm, Matrix.mul_smul, Matrix.smul_mul,
      withinScatter_eq_normalizedSupervisedRelation, smul_smul, mul_assoc, mul_inv_cancel₀ hNr,
      mul_one]
  have hGs : Xᵀ * supervisedRelation y * X =
      ((m : ℝ) * (N : ℝ)) • betweenScatter y X -
        (N : ℝ) • (withinScatter y X + betweenScatter y X) := by
    rw [supervisedRelation_eq_of_balanced y hbal hm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul]
    nth_rw 1 [betweenScatter_eq_normalizedSupervisedRelation_mul]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hNr, mul_one,
      ← totalScatter_eq_withinScatter_add_betweenScatter y X, totalScatter_def, smul_smul,
      mul_inv_cancel₀ hNr, one_smul]
  rw [hLs, hGs, inv_smul_real (mul_ne_zero hm0 hNr), Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.nonsing_inv_mul _ hSw, smul_sub,
    smul_smul, smul_smul]
  have hc1 : ((m : ℝ) * (N : ℝ))⁻¹ * ((m : ℝ) * (N : ℝ)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero hm0 hNr)
  have hc2 : ((m : ℝ) * (N : ℝ))⁻¹ * (N : ℝ) = (m : ℝ)⁻¹ := by field_simp [hm0, hNr]
  rw [hc1, hc2, one_smul, smul_add, sub_smul, one_smul]
  abel

/-- When `2 ≤ m`, balanced `supervisedRelation y` LPP eigenvectors coincide with LDA eigenvectors
with strictly order-preserving affine eigenvalue shift `λ ↦ (1 - m⁻¹) * λ - m⁻¹`. -/
theorem lpp_eigenvector_iff_lda_eigenvector_of_balanced {N D C m : ℕ} (hN : 0 < N)
    (y : Fin N → Fin C) (hbal : ∀ c : Fin C, classCount y c = m) (hm : 2 ≤ m)
    {X : Matrix (Fin N) (Fin D) ℝ} (hSw : IsUnit (withinScatter y X).det) (u : Fin D → ℝ)
    (lam : ℝ) :
    ((Xᵀ * graphLaplacian (supervisedRelation y) * X)⁻¹ *
        (Xᵀ * supervisedRelation y * X)) *ᵥ u = ((1 - (m : ℝ)⁻¹) * lam - (m : ℝ)⁻¹) • u ↔
      ((withinScatter y X)⁻¹ * betweenScatter y X) *ᵥ u = lam • u := by
  have hm1 : 1 ≤ m := by omega
  have hpos : 0 < 1 - (m : ℝ)⁻¹ := by
    have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hinv : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hm2
    linarith
  rw [lpp_operator_supervisedRelation_eq_affine_lda_of_balanced hN y hbal hm1 hSw,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [show ((1 - (m : ℝ)⁻¹) * lam - (m : ℝ)⁻¹) • u =
    (1 - (m : ℝ)⁻¹) • (lam • u) - (m : ℝ)⁻¹ • u by rw [sub_smul, mul_smul]]
  rw [sub_left_inj]
  constructor
  · intro h; exact smul_right_injective (Fin D → ℝ) hpos.ne' h
  · intro h; rw [h]

/-- Genuine-carrier unbalanced-class counterexample (`N = 5, C = 2, D = 2`): with
`y = ![0, 0, 0, 1, 1]`, `degreeMatrix (supervisedRelation y)` is non-isotropic, the top LDA
eigenvector `![2, 1]` is not an eigenvector of the `supervisedRelation` LPP operator, and the two
operators are not even related by an affine shift `a • A_lda + b • 1`. -/
theorem supervisedRelation_unbalanced_counterexample :
    let y : Fin 5 → Fin 2 := ![0, 0, 0, 1, 1]
    let X : Matrix (Fin 5) (Fin 2) ℝ := !![2, 1; 2, -1; 2, 0; -4, 1; -2, -1]
    let L_op := (Xᵀ * graphLaplacian (supervisedRelation y) * X)⁻¹ *
      (Xᵀ * supervisedRelation y * X)
    let A_lda := (withinScatter y X)⁻¹ * betweenScatter y X
    IsColumnCentered X ∧ (withinScatter y X).PosDef ∧
      (Xᵀ * graphLaplacian (supervisedRelation y) * X).PosDef ∧
      (¬ ∃ c : ℝ, degreeMatrix (supervisedRelation y) = c • 1) ∧
      A_lda *ᵥ ![2, 1] = (30 : ℝ) • ![2, 1] ∧
      (¬ ∃ lam : ℝ, L_op *ᵥ ![2, 1] = lam • ![2, 1]) ∧
      (¬ ∃ a b : ℝ, L_op = a • A_lda + b • 1) := by
  intro y X L_op A_lda
  have hc0 : classCount y 0 = 3 := by rw [classCount_def]; decide
  have hc1 : classCount y 1 = 2 := by rw [classCount_def]; decide
  have hcent : IsColumnCentered X := by
    rw [isColumnCentered_iff]; intro k; fin_cases k <;>
      simp [X, Fin.sum_univ_five]; norm_num
  have hSw_eq : withinScatter y X = !![2 / 5, -2 / 5; -2 / 5, 4 / 5] := by
    rw [withinScatter_eq_normalizedSupervisedRelation]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [y, X, graphLaplacian_def, degreeMatrix_def, degreeVec_apply,
        normalizedSupervisedRelation_apply, hc0, hc1, Matrix.mul_apply,
        Fin.sum_univ_five] <;> norm_num
  have hSb_eq : betweenScatter y X = !![6, 0; 0, 0] := by
    rw [betweenScatter_eq_normalizedSupervisedRelation_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [y, X, normalizedSupervisedRelation_apply, hc0, hc1, Matrix.mul_apply,
        Fin.sum_univ_five]; norm_num
  have hSw : (withinScatter y X).PosDef := by
    rw [hSw_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ (!![2 / 5, -2 / 5; -2 / 5, 4 / 5] *ᵥ x) =
        2 / 5 * (x 0 - x 1) ^ 2 + 2 / 5 * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      rw [hx1]; positivity
    · have h1 : 0 ≤ 2 / 5 * (x 0 - x 1) ^ 2 := by positivity
      have h2 : 0 < 2 / 5 * x 1 ^ 2 := by positivity
      linarith
  have hLx_eq : Xᵀ * graphLaplacian (supervisedRelation y) * X = !![4, -4; -4, 10] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [y, X, graphLaplacian_def, degreeMatrix_def, degreeVec_apply, supervisedRelation_apply,
        Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hLx : (Xᵀ * graphLaplacian (supervisedRelation y) * X).PosDef := by
    rw [hLx_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
    have hq : star x ⬝ᵥ (!![4, -4; -4, 10] *ᵥ x) =
        4 * (x 0 - x 1) ^ 2 + 6 * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [h0, hx1])
      rw [hx1]; positivity
    · have h1 : 0 ≤ 4 * (x 0 - x 1) ^ 2 := by positivity
      have h2 : 0 < 6 * x 1 ^ 2 := by positivity
      linarith
  have hSw_inv : (withinScatter y X)⁻¹ = !![5, 5 / 2; 5 / 2, 5 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSw_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLx_inv : (Xᵀ * graphLaplacian (supervisedRelation y) * X)⁻¹ =
      !![5 / 12, 1 / 6; 1 / 6, 1 / 6] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hLx_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA_lda_eq : A_lda = !![30, 0; 15, 0] := by
    change (withinScatter y X)⁻¹ * betweenScatter y X = _
    rw [hSw_inv, hSb_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGs_eq : Xᵀ * supervisedRelation y * X = !![40, 2; 2, -4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [y, X, supervisedRelation_apply, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hL_op_eq : L_op = !![17, 1 / 6; 7, -1 / 3] := by
    change (Xᵀ * graphLaplacian (supervisedRelation y) * X)⁻¹ * (Xᵀ * supervisedRelation y * X) = _
    rw [hLx_inv, hGs_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hcent, hSw, hLx, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := congrFun (congrFun hc 0) 0; have h3 := congrFun (congrFun hc 3) 3
    simp [supervisedRelation_apply, y, Fin.sum_univ_five] at h0 h3
    linarith
  · rw [hA_lda_eq]; ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · rintro ⟨lam, hlam⟩
    have h0 := congrFun hlam 0; have h1 := congrFun hlam 1
    rw [hL_op_eq] at h0 h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1; linarith
  · rintro ⟨a, b, hab⟩
    have h01 := congrFun (congrFun hab 0) 1
    rw [hL_op_eq, hA_lda_eq] at h01; norm_num at h01

end Papers.arxiv_2205_11508
