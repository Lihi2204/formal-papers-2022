module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Saddle-Point Preconditioning, Diagonal-Dropping Schur Complements, and Spectral Enclosures

This module formalizes the matrix splittings, submatrix operators, diagonal-dropping approximate
Schur complements, and symmetric quasi-definite saddle-point spectral enclosures underlying the
preconditioned linear solvers in Spyridon Pougkakiotis, Jacek Gondzio, and Dionysios S. Kalogerias,
*An active-set method for sparse approximations. Part I: Separable $\ell_1$ terms*
(`arXiv:2201.10211v2`), proved unconditionally under standard Lean axioms:

1. **Diagonal / off-diagonal splittings, proximal regularization, and submatrices**: `diagPart`,
   `offDiagPart`, `offDiagProxMatrix`, `colSubmatrix`, and `prinSubmatrix`, including symmetry,
   positive-(semi)definiteness inheritance, Gershgorin row-sum and spectral-norm criteria for
   $\hat{\sigma} I - \mathrm{Off}(Q)$, and Euclidean singular-value contraction of column
   submatrices.
2. **Diagonal-dropping approximate Schur complement spectral bounds**: `approxSchurFull`,
   `approxSchurDropped`, and `normSchurMatrix`, establishing positive definiteness, similarity to
   the normalized Schur matrix, realness of complex eigenvalues, and two-sided eigenvalue bounds in
   terms of $\sigma_{\max}(A)$ and $(\beta, \tau)$ with $(\beta_\infty, \tau_\infty)$ monotonicity.
3. **Symmetric quasi-definite saddle-point preconditioning and spectral enclosure**:
   `sqdSaddleMatrix`, `sqdBlockPrecond`, `minRealEig`, `maxRealEig`, `normPrimalMatrix`, and
   `normDualMatrix`, proving extremal Rayleigh sandwiches, diagonal-preconditioned primal bounds
   $\alpha_H \le 1 \le \beta_H$, Bergamaschi et al. (2020) Theorem 3 under standard Lean axioms,
   the empty-primal-block case, and a concrete non-degenerate $2 \times 2$ witness.

## Main declarations

- Matrix splittings and submatrices: `Papers.arxiv_2201_10211.diagPart`,
  `Papers.arxiv_2201_10211.offDiagPart`, `Papers.arxiv_2201_10211.offDiagProxMatrix`,
  `Papers.arxiv_2201_10211.posDef_offDiagProxMatrix_of_offDiagRowSum_lt`,
  `Papers.arxiv_2201_10211.posDef_offDiagProxMatrix_of_norm_lt`,
  `Papers.arxiv_2201_10211.colSubmatrix`, `Papers.arxiv_2201_10211.prinSubmatrix`,
  `Papers.arxiv_2201_10211.norm_colSubmatrix_transpose_toEuclideanLin_le`,
  `Papers.arxiv_2201_10211.norm_colSubmatrix_transpose_le_singularValues_zero_mul`.
- Approximate Schur complements: `Papers.arxiv_2201_10211.approxSchurFull`,
  `Papers.arxiv_2201_10211.approxSchurDropped`, `Papers.arxiv_2201_10211.normSchurMatrix`,
  `Papers.arxiv_2201_10211.spectrum_complex_approxSchur_real`,
  `Papers.arxiv_2201_10211.spectrum_approxSchur_eq_normSchurMatrix`,
  `Papers.arxiv_2201_10211.mem_spectrum_approxSchur_bounds`,
  `Papers.arxiv_2201_10211.mem_spectrum_approxSchur_bounds_mono`.
- Symmetric quasi-definite saddle-point enclosure: `Papers.arxiv_2201_10211.sqdSaddleMatrix`,
  `Papers.arxiv_2201_10211.sqdBlockPrecond`, `Papers.arxiv_2201_10211.minRealEig`,
  `Papers.arxiv_2201_10211.maxRealEig`, `Papers.arxiv_2201_10211.rayleigh_sandwich_of_isSymm`,
  `Papers.arxiv_2201_10211.normPrimalMatrix`, `Papers.arxiv_2201_10211.normDualMatrix`,
  `Papers.arxiv_2201_10211.normPrimalMatrix_diagPart_eig_bounds`,
  `Papers.arxiv_2201_10211.bergamaschi_sqd_precond_spectrum_enclosure`,
  `Papers.arxiv_2201_10211.sqdPrecond_mul_eq_one_of_isEmpty`,
  `Papers.arxiv_2201_10211.spectrum_sqdPrecond_eq_singleton_one_of_isEmpty`.

## Source correspondence

- `SSN_PMM_report.tex` (`arXiv:2201.10211v2`):
  - Section 1, Paragraph *Notation*: `diagPart`, `offDiagPart`, `colSubmatrix`,
    `prinSubmatrix`, `minRealEig`, `maxRealEig`.
  - Section 3.2, equations `(3.8)`–`(3.9)` and Lemma 3.1: `approxSchurFull`,
    `approxSchurDropped`, `normSchurMatrix`, `mem_spectrum_approxSchur_bounds`,
    `mem_spectrum_approxSchur_bounds_mono`.
  - Section 3.2, Theorem 3.2 and Bergamaschi et al. (2020) Theorem 3:
    `sqdSaddleMatrix`, `sqdBlockPrecond`, `normPrimalMatrix`, `normDualMatrix`,
    `normPrimalMatrix_diagPart_eig_bounds`, `bergamaschi_sqd_precond_spectrum_enclosure`,
    `spectrum_sqdPrecond_eq_singleton_one_of_isEmpty`.
  - Section 4, off-diagonal proximal regularization $R_x = \hat{\sigma} I_n - \mathrm{Off}(Q)$:
    `offDiagProxMatrix`, `add_offDiagProxMatrix`, `posDef_offDiagProxMatrix_of_offDiagRowSum_lt`,
    `posDef_offDiagProxMatrix_of_norm_lt`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2201_10211

private lemma norm_sq_toLp_eq_dot {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ α)‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, pow_two]

private lemma inner_toEuclideanLin_eq_dot {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

/-! ### 1. Diagonal / Off-Diagonal Splitting, Proximal Regularization, and Submatrices -/

section DiagOffDiag

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal part $\mathrm{Diag}(Q)$ of a real square matrix $Q$. -/
def diagPart (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := Matrix.diagonal Q.diag

/-- Off-diagonal part $\mathrm{Off}(Q) = Q - \mathrm{Diag}(Q)$ of a real square matrix $Q$. -/
def offDiagPart (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := Q - diagPart Q

/-- Definitional expansion of `diagPart`. -/
theorem diagPart_def (Q : Matrix ι ι ℝ) : diagPart Q = Matrix.diagonal Q.diag := rfl

/-- Definitional expansion of `offDiagPart`. -/
theorem offDiagPart_def (Q : Matrix ι ι ℝ) : offDiagPart Q = Q - diagPart Q := rfl

/-- Entrywise formula for `diagPart Q`. -/
@[simp, grind =]
theorem diagPart_apply (Q : Matrix ι ι ℝ) (i j : ι) :
    diagPart Q i j = if i = j then Q i i else 0 := by
  rw [diagPart_def, Matrix.diagonal_apply, Matrix.diag_apply]

/-- Entrywise formula for `offDiagPart Q`. -/
theorem offDiagPart_apply (Q : Matrix ι ι ℝ) (i j : ι) :
    offDiagPart Q i j = if i = j then 0 else Q i j := by
  rw [offDiagPart_def, Matrix.sub_apply, diagPart_apply]; by_cases h : i = j <;> simp [h]

/-- Diagonal entries of `offDiagPart Q` vanish. -/
@[simp, grind =]
theorem offDiagPart_apply_self (Q : Matrix ι ι ℝ) (i : ι) : offDiagPart Q i i = 0 := by
  rw [offDiagPart_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Off-diagonal entries of `offDiagPart Q` agree with those of `Q`. -/
@[simp, grind =]
theorem offDiagPart_apply_of_ne (Q : Matrix ι ι ℝ) {i j : ι} (h : i ≠ j) :
    offDiagPart Q i j = Q i j := by
  rw [offDiagPart_apply, ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]

/-- Additive decomposition $\mathrm{Diag}(Q) + \mathrm{Off}(Q) = Q$. -/
@[simp, grind =]
theorem diagPart_add_offDiagPart (Q : Matrix ι ι ℝ) : diagPart Q + offDiagPart Q = Q :=
  add_sub_cancel _ _

/-- `diagPart Q` is unconditionally symmetric. -/
theorem isSymm_diagPart (Q : Matrix ι ι ℝ) : (diagPart Q).IsSymm := Matrix.isSymm_diagonal Q.diag

/-- If `Q` is symmetric, then `offDiagPart Q` is symmetric. -/
theorem isSymm_offDiagPart {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) : (offDiagPart Q).IsSymm :=
  hQ.sub (isSymm_diagPart Q)

/-- If `Q` is positive semidefinite, then `diagPart Q` is positive semidefinite. -/
theorem posSemidef_diagPart {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) : (diagPart Q).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ hQ.diag_nonneg

/-- If `Q` is positive definite, then `diagPart Q` is positive definite. -/
theorem posDef_diagPart {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) : (diagPart Q).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ hQ.diag_pos

/-- Off-diagonal proximal regularization matrix $R_x = \hat{\sigma} I - \mathrm{Off}(Q)$. -/
def offDiagProxMatrix (Q : Matrix ι ι ℝ) (σHat : ℝ) : Matrix ι ι ℝ := σHat • 1 - offDiagPart Q

/-- Definitional expansion of `offDiagProxMatrix`. -/
theorem offDiagProxMatrix_def (Q : Matrix ι ι ℝ) (σHat : ℝ) :
    offDiagProxMatrix Q σHat = σHat • 1 - offDiagPart Q := rfl

/-- Diagonal entries of `offDiagProxMatrix Q σHat` equal `σHat`. -/
@[simp, grind =]
theorem offDiagProxMatrix_apply_self (Q : Matrix ι ι ℝ) (σHat : ℝ) (i : ι) :
    offDiagProxMatrix Q σHat i i = σHat := by simp [offDiagProxMatrix_def]

/-- Off-diagonal entries of `offDiagProxMatrix Q σHat` equal `-Q i j`. -/
@[simp, grind =]
theorem offDiagProxMatrix_apply_of_ne (Q : Matrix ι ι ℝ) (σHat : ℝ) {i j : ι} (h : i ≠ j) :
    offDiagProxMatrix Q σHat i j = -Q i j := by
  simp [offDiagProxMatrix_def, Matrix.one_apply_ne h, h]

/-- Adding `offDiagProxMatrix Q σHat` to `Q` yields `diagPart Q + σHat • 1`. -/
theorem add_offDiagProxMatrix (Q : Matrix ι ι ℝ) (σHat : ℝ) :
    Q + offDiagProxMatrix Q σHat = diagPart Q + σHat • 1 := by
  rw [offDiagProxMatrix_def, offDiagPart_def]; abel

/-- If `Q` is symmetric, then `offDiagProxMatrix Q σHat` is symmetric. -/
theorem isSymm_offDiagProxMatrix {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (σHat : ℝ) :
    (offDiagProxMatrix Q σHat).IsSymm := (Matrix.isSymm_one.smul σHat).sub (isSymm_offDiagPart hQ)

/-- If `Q` is positive semidefinite and `0 < σHat`, then `Q + offDiagProxMatrix Q σHat` is
positive definite. -/
theorem posDef_add_offDiagProxMatrix {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) {σHat : ℝ}
    (hσ : 0 < σHat) : (Q + offDiagProxMatrix Q σHat).PosDef := by
  rw [add_offDiagProxMatrix]
  exact Matrix.PosDef.posSemidef_add (posSemidef_diagPart hQ) (Matrix.PosDef.one.smul hσ)

/-- Strict row-sum (Gershgorin) sufficient condition for positive definiteness of
`offDiagProxMatrix Q σHat`. -/
theorem posDef_offDiagProxMatrix_of_offDiagRowSum_lt [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.IsSymm) {σHat : ℝ} (hσ : ∀ i : ι, Q.offDiagRowSum i < σHat) :
    (offDiagProxMatrix Q σHat).PosDef := by
  have hHerm : (offDiagProxMatrix Q σHat).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_offDiagProxMatrix hQ σHat
  have hrow (i : ι) : (offDiagProxMatrix Q σHat).offDiagRowSum i = Q.offDiagRowSum i := by
    rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [offDiagProxMatrix_apply_of_ne Q σHat (Finset.ne_of_mem_erase hj).symm, norm_neg]
  have hdiag (i : ι) : 0 ≤ RCLike.re (offDiagProxMatrix Q σHat i i) := by
    change 0 ≤ offDiagProxMatrix Q σHat i i; rw [offDiagProxMatrix_apply_self]
    exact (Q.offDiagRowSum_nonneg i).trans (hσ i).le
  refine hHerm.posDef_of_isStrictlyRowDiagDominant hdiag fun i ↦ ?_
  rw [hrow i, offDiagProxMatrix_apply_self]; exact (hσ i).trans_le (le_abs_self σHat)

/-- Euclidean spectral-norm sufficient condition: if `Q` is symmetric and `‖offDiagPart Q‖ < σHat`
in `Matrix.Norms.L2Operator`, then `offDiagProxMatrix Q σHat` is positive definite. -/
theorem posDef_offDiagProxMatrix_of_norm_lt [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {σHat : ℝ} (hσ : (open scoped Matrix.Norms.L2Operator in ‖offDiagPart Q‖) < σHat) :
    (offDiagProxMatrix Q σHat).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  have hHerm : (offDiagProxMatrix Q σHat).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_offDiagProxMatrix hQ σHat
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hx (congrArg (WithLp.ofLp (p := 2)) hv0)
  have hnorm_sq : x ⬝ᵥ x = ‖v‖ ^ 2 := (norm_sq_toLp_eq_dot x).symm
  have hbound : x ⬝ᵥ (offDiagPart Q *ᵥ x) ≤ ‖offDiagPart Q‖ * ‖v‖ ^ 2 := by
    rw [← inner_toEuclideanLin_eq_dot (offDiagPart Q) v v]
    calc ⟪v, (offDiagPart Q).toEuclideanLin v⟫_ℝ ≤ ‖v‖ * ‖(offDiagPart Q).toEuclideanLin v‖ :=
        real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖offDiagPart Q‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((offDiagPart Q).l2_opNorm_mulVec v) (norm_nonneg v)
      _ = ‖offDiagPart Q‖ * ‖v‖ ^ 2 := by ring
  have hlt : ‖offDiagPart Q‖ * ‖v‖ ^ 2 < σHat * ‖v‖ ^ 2 :=
    mul_lt_mul_of_pos_right hσ (pow_pos hv_pos 2)
  change 0 < star x ⬝ᵥ ((σHat • 1 - offDiagPart Q) *ᵥ x)
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm_sq]; linarith

end DiagOffDiag

section Submatrices

/-- Column submatrix $A_{\mathcal{B}}$ restricting column indices to `Bset : Set n`. -/
def colSubmatrix {m n : Type*} (A : Matrix m n ℝ) (Bset : Set n) : Matrix m Bset ℝ :=
  A.submatrix id Subtype.val

/-- Principal submatrix $Q_{(\mathcal{B}, \mathcal{B})}$ restricting rows and columns to `Bset`. -/
def prinSubmatrix {n : Type*} (Q : Matrix n n ℝ) (Bset : Set n) : Matrix Bset Bset ℝ :=
  Q.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `colSubmatrix`. -/
theorem colSubmatrix_def {m n : Type*} (A : Matrix m n ℝ) (Bset : Set n) :
    colSubmatrix A Bset = A.submatrix id Subtype.val := rfl

/-- Definitional expansion of `prinSubmatrix`. -/
theorem prinSubmatrix_def {n : Type*} (Q : Matrix n n ℝ) (Bset : Set n) :
    prinSubmatrix Q Bset = Q.submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `colSubmatrix A Bset`. -/
@[simp, grind =]
theorem colSubmatrix_apply {m n : Type*} (A : Matrix m n ℝ) (Bset : Set n) (i : m) (j : Bset) :
    colSubmatrix A Bset i j = A i j.1 := rfl

/-- Entrywise evaluation of `prinSubmatrix Q Bset`. -/
@[simp, grind =]
theorem prinSubmatrix_apply {n : Type*} (Q : Matrix n n ℝ) (Bset : Set n) (i j : Bset) :
    prinSubmatrix Q Bset i j = Q i.1 j.1 := rfl

/-- Symmetry passes to principal submatrices. -/
theorem isSymm_prinSubmatrix {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (Bset : Set n) :
    (prinSubmatrix Q Bset).IsSymm := hQ.submatrix Subtype.val

/-- Positive semidefiniteness passes to principal submatrices. -/
theorem posSemidef_prinSubmatrix {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (Bset : Set n) : (prinSubmatrix Q Bset).PosSemidef := hQ.submatrix Subtype.val

/-- Positive definiteness passes to principal submatrices. -/
theorem posDef_prinSubmatrix {n : Type*} {Q : Matrix n n ℝ} (hQ : Q.PosDef) (Bset : Set n) :
    (prinSubmatrix Q Bset).PosDef := hQ.submatrix Subtype.val_injective

/-- Taking `diagPart` commutes with principal submatrix extraction `prinSubmatrix`. -/
theorem diagPart_prinSubmatrix {n : Type*} [DecidableEq n] (Q : Matrix n n ℝ) (Bset : Set n)
    [DecidableEq Bset] : diagPart (prinSubmatrix Q Bset) = prinSubmatrix (diagPart Q) Bset := by
  ext i j; simp [diagPart_apply, Subtype.ext_iff]

/-- Euclidean norm contraction under column restriction: $\|A_{\mathcal{B}}^\top u\|_2 \le
\|A^\top u\|_2$. -/
theorem norm_colSubmatrix_transpose_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] (u : EuclideanSpace ℝ (Fin m)) :
    ‖((colSubmatrix A Bset)ᵀ).toEuclideanLin u‖ ≤ ‖(Aᵀ).toEuclideanLin u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hentry (j : Bset) :
      (((colSubmatrix A Bset)ᵀ).toEuclideanLin u).ofLp j = ((Aᵀ).toEuclideanLin u).ofLp j.1 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  simp_rw [hentry]; let emb : Bset ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  calc ∑ j : Bset, ‖((Aᵀ).toEuclideanLin u).ofLp j.1‖ ^ 2
      = ∑ k ∈ Finset.univ.map emb, ‖((Aᵀ).toEuclideanLin u).ofLp k‖ ^ 2 :=
        (Finset.sum_map Finset.univ emb (fun k ↦ ‖((Aᵀ).toEuclideanLin u).ofLp k‖ ^ 2)).symm
    _ ≤ ∑ k : Fin n, ‖((Aᵀ).toEuclideanLin u).ofLp k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Singular-value bound for column-restricted transposes: $\|A_{\mathcal{B}}^\top u\|_2 \le
\sigma_0(A) \|u\|_2$. -/
theorem norm_colSubmatrix_transpose_le_singularValues_zero_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n)) [Fintype Bset]
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖((colSubmatrix A Bset)ᵀ).toEuclideanLin u‖ ≤
      (Matrix.toEuclideanLin A).singularValues 0 * ‖u‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hAT_norm : ‖Aᵀ‖ = (Matrix.toEuclideanLin A).singularValues 0 := by
    rw [Matrix.l2_opNorm_eq_singularValues_zero (Aᵀ),
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  calc ‖((colSubmatrix A Bset)ᵀ).toEuclideanLin u‖
      ≤ ‖(Aᵀ).toEuclideanLin u‖ := norm_colSubmatrix_transpose_toEuclideanLin_le A Bset u
    _ ≤ ‖Aᵀ‖ * ‖u‖ := Aᵀ.l2_opNorm_mulVec u
    _ = (Matrix.toEuclideanLin A).singularValues 0 * ‖u‖ := by rw [hAT_norm]

end Submatrices

/-! ### 2. Similarity to Symmetric Matrices and Realness of Preconditioned Spectra -/

section PrecondSpectrumHelpers

private lemma mem_spectrum_iff_det_eq_zero {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (X : Matrix α α K) (μ : K) : μ ∈ spectrum K X ↔ (μ • 1 - X).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, Classical.not_not]

private lemma ofReal_mem_spectrum_complex_map_iff {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℝ) (r : ℝ) :
    (r : ℂ) ∈ spectrum ℂ (X.map Complex.ofReal) ↔ r ∈ spectrum ℝ X := by
  rw [mem_spectrum_iff_det_eq_zero, mem_spectrum_iff_det_eq_zero]
  have hmap : ((r : ℂ) • (1 : Matrix α α ℂ) - X.map Complex.ofReal) =
      (r • 1 - X).map Complex.ofRealHom := by ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap]
  change (Complex.ofRealHom.mapMatrix (r • 1 - X)).det = 0 ↔ (r • 1 - X).det = 0
  rw [← Complex.ofRealHom.map_det (r • 1 - X)]; exact Complex.ofReal_eq_zero

private def conjBySqrtAlgEquiv {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]
    {R S : Matrix α α K} (hRS : R * S = 1) (hSR : S * R = 1) :
    Matrix α α K ≃ₐ[K] Matrix α α K where
  toFun X := R * X * S
  invFun Y := S * Y * R
  left_inv X := by calc
    S * (R * X * S) * R = (S * R) * X * (S * R) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hSR, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by calc
    R * (S * Y * R) * S = (R * S) * Y * (R * S) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hRS, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by calc
    R * (X * Y) * S = R * X * (S * R) * Y * S := by rw [hSR, Matrix.mul_one, Matrix.mul_assoc R X Y]
    _ = (R * X * S) * (R * Y * S) := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hRS]

/-- If `P` is positive definite, then `P⁻¹ * M` has the exact same real spectrum as the
symmetrized matrix `hP.invSqrt * M * hP.invSqrt`. -/
theorem spectrum_inv_mul_eq_invSqrt_conj {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : P.PosDef) (M : Matrix α α ℝ) :
    spectrum ℝ (P⁻¹ * M) = spectrum ℝ (hP.invSqrt * M * hP.invSqrt) := by
  let e := conjBySqrtAlgEquiv hP.sqrt_mul_invSqrt hP.invSqrt_mul_sqrt
  have hconj : e (P⁻¹ * M) = hP.invSqrt * M * hP.invSqrt := by
    change CFC.sqrt P * (P⁻¹ * M) * hP.invSqrt = hP.invSqrt * M * hP.invSqrt
    rw [← hP.invSqrt_mul_invSqrt]
    simp only [← Matrix.mul_assoc, hP.sqrt_mul_invSqrt, Matrix.one_mul]
  simpa only [hconj] using (AlgEquiv.spectrum_eq e (P⁻¹ * M)).symm

/-- If `P` is positive definite and `M` is symmetric, every complex eigenvalue of `(P⁻¹ * M)`
mapped over `ℂ` has zero imaginary part and its real part lies in `spectrum ℝ (P⁻¹ * M)`. -/
theorem spectrum_complex_inv_mul_real_of_posDef_isSymm {α : Type*} [Fintype α] [DecidableEq α]
    {P M : Matrix α α ℝ} (hP : P.PosDef) (hM : M.IsSymm)
    {ν : ℂ} (hν : ν ∈ spectrum ℂ ((P⁻¹ * M).map Complex.ofReal)) :
    ν.im = 0 ∧ ν.re ∈ spectrum ℝ (P⁻¹ * M) := by
  let Rℂ : Matrix α α ℂ := (CFC.sqrt P).map Complex.ofRealHom
  let Sℂ : Matrix α α ℂ := hP.invSqrt.map Complex.ofRealHom
  have hRSℂ : Rℂ * Sℂ = 1 := by
    rw [← Matrix.map_mul, hP.sqrt_mul_invSqrt]; ext i j; simp [Matrix.one_apply]
  have hSRℂ : Sℂ * Rℂ = 1 := by
    rw [← Matrix.map_mul, hP.invSqrt_mul_sqrt]; ext i j; simp [Matrix.one_apply]
  let eℂ := conjBySqrtAlgEquiv hRSℂ hSRℂ; let N : Matrix α α ℝ := hP.invSqrt * M * hP.invSqrt
  have hN_symm : N.IsSymm := hP.isSymm_invSqrt_mul_mul_invSqrt hM
  have hconjℂ : eℂ ((P⁻¹ * M).map Complex.ofReal) = N.map Complex.ofReal := by
    change Rℂ * (P⁻¹ * M).map Complex.ofRealHom * Sℂ = N.map Complex.ofRealHom
    rw [← Matrix.map_mul, ← Matrix.map_mul]; congr 1
    rw [← hP.invSqrt_mul_invSqrt]
    simp only [← Matrix.mul_assoc, hP.sqrt_mul_invSqrt, Matrix.one_mul, N]
  have hspec := AlgEquiv.spectrum_eq eℂ ((P⁻¹ * M).map Complex.ofReal); rw [hconjℂ] at hspec
  have hν_N : ν ∈ spectrum ℂ (N.map Complex.ofReal) := hspec ▸ hν
  have hHerm : (N.map Complex.ofReal).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hN_symm.apply j i]
  obtain ⟨r, _, hν_eq⟩ := hHerm.spectrum_eq_image_range.subset hν_N
  subst hν_eq; refine ⟨Complex.ofReal_im r, ?_⟩
  change r ∈ spectrum ℝ (P⁻¹ * M)
  rw [spectrum_inv_mul_eq_invSqrt_conj hP M, ← ofReal_mem_spectrum_complex_map_iff N r]
  exact hν_N

end PrecondSpectrumHelpers

/-! ### 3. Diagonal-Dropping Approximate Schur Complement Spectral Bounds -/

section ApproxSchur

/-- Full diagonal-approximated stabilized Schur complement
$\widehat{S} = A_{\mathcal{B}} \mathrm{Diag}(d_H)^{-1} A_{\mathcal{B}}^\top + \beta^{-1} I_m$. -/
noncomputable def approxSchurFull {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (β : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  colSubmatrix A Bset * Matrix.diagonal (fun i ↦ (dH i)⁻¹) * ((colSubmatrix A Bset)ᵀ) + β⁻¹ • 1

/-- Sparsified (diagonal-dropping) approximate Schur complement
$\widetilde{S} = A_{\mathcal{B}} E A_{\mathcal{B}}^\top + \beta^{-1} I_m$. -/
noncomputable def approxSchurDropped {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] (β : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  colSubmatrix A Bset * Matrix.diagonal (fun i ↦ if i ∈ Iset then (dH i)⁻¹ else 0) *
    ((colSubmatrix A Bset)ᵀ) + β⁻¹ • 1

/-- Definitional expansion of `approxSchurFull`. -/
theorem approxSchurFull_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (β : ℝ) :
    approxSchurFull A Bset dH β =
      colSubmatrix A Bset * Matrix.diagonal (fun i ↦ (dH i)⁻¹) * ((colSubmatrix A Bset)ᵀ) +
        β⁻¹ • 1 := rfl

/-- Definitional expansion of `approxSchurDropped`. -/
theorem approxSchurDropped_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] (β : ℝ) :
    approxSchurDropped A Bset dH Iset β =
      colSubmatrix A Bset * Matrix.diagonal (fun i ↦ if i ∈ Iset then (dH i)⁻¹ else 0) *
        ((colSubmatrix A Bset)ᵀ) + β⁻¹ • 1 := rfl

/-- `approxSchurFull` is symmetric. -/
theorem isSymm_approxSchurFull {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (β : ℝ) :
    (approxSchurFull A Bset dH β).IsSymm := by
  rw [approxSchurFull_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- `approxSchurDropped` is symmetric. -/
theorem isSymm_approxSchurDropped {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] (β : ℝ) : (approxSchurDropped A Bset dH Iset β).IsSymm := by
  rw [approxSchurDropped_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Subtracting $\beta^{-1} I_m$ from `approxSchurDropped` leaves a positive-semidefinite Gram
term whenever $d_{H,i} > 0$. -/
theorem posSemidef_approxSchurDropped_sub_reg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ}
    (hdH : ∀ i, 0 < dH i) (Iset : Set Bset) [DecidablePred (· ∈ Iset)] (β : ℝ) :
    (approxSchurDropped A Bset dH Iset β - β⁻¹ • 1).PosSemidef := by
  rw [approxSchurDropped_def, add_sub_cancel_right]
  have hD : (Matrix.diagonal fun i : Bset ↦ if i ∈ Iset then (dH i)⁻¹ else 0).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by split_ifs; exacts [inv_nonneg.mpr (hdH i).le, le_rfl]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (colSubmatrix A Bset)

private lemma approxSchurFull_sub_dropped_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] (dH : Bset → ℝ) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] (β : ℝ) :
    approxSchurFull A Bset dH β - approxSchurDropped A Bset dH Iset β =
      colSubmatrix A Bset * Matrix.diagonal (fun i ↦ if i ∈ Iset then 0 else (dH i)⁻¹) *
        ((colSubmatrix A Bset)ᵀ) := by
  rw [approxSchurFull_def, approxSchurDropped_def, add_sub_add_right_eq_sub, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  congr 2; rw [Matrix.diagonal_sub]; congr 1; ext i; split_ifs <;> ring

/-- Subtracting `approxSchurDropped` from `approxSchurFull` yields the positive-semidefinite
dropped-column Gram matrix whenever $d_{H,i} > 0$. -/
theorem posSemidef_approxSchurFull_sub_dropped {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ}
    (hdH : ∀ i, 0 < dH i) (Iset : Set Bset) [DecidablePred (· ∈ Iset)] (β : ℝ) :
    (approxSchurFull A Bset dH β - approxSchurDropped A Bset dH Iset β).PosSemidef := by
  rw [approxSchurFull_sub_dropped_eq]
  have hD : (Matrix.diagonal fun i : Bset ↦ if i ∈ Iset then 0 else (dH i)⁻¹).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by split_ifs; exacts [le_rfl, inv_nonneg.mpr (hdH i).le]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (colSubmatrix A Bset)

/-- `approxSchurDropped` is positive definite whenever $d_{H,i} > 0$ and $\beta > 0$. -/
theorem posDef_approxSchurDropped {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    (approxSchurDropped A Bset dH Iset β).PosDef := by
  have hreg : (β⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (inv_pos.mpr hβ)
  rw [← sub_add_cancel (approxSchurDropped A Bset dH Iset β) (β⁻¹ • 1)]
  exact Matrix.PosDef.posSemidef_add (posSemidef_approxSchurDropped_sub_reg A Bset hdH Iset β) hreg

/-- `approxSchurDropped` is nonsingular whenever $d_{H,i} > 0$ and $\beta > 0$. -/
theorem isUnit_approxSchurDropped {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    IsUnit (approxSchurDropped A Bset dH Iset β) :=
  (posDef_approxSchurDropped A Bset hdH Iset hβ).isUnit

/-- `approxSchurFull` is positive definite whenever $d_{H,i} > 0$ and $\beta > 0$. -/
theorem posDef_approxSchurFull {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) {β : ℝ}
    (hβ : 0 < β) : (approxSchurFull A Bset dH β).PosDef := by
  classical
  rw [← sub_add_cancel (approxSchurFull A Bset dH β) (approxSchurDropped A Bset dH Set.univ β)]
  exact Matrix.PosDef.posSemidef_add (posSemidef_approxSchurFull_sub_dropped A Bset hdH Set.univ β)
    (posDef_approxSchurDropped A Bset hdH Set.univ hβ)

/-- `approxSchurFull` is nonsingular whenever $d_{H,i} > 0$ and $\beta > 0$. -/
theorem isUnit_approxSchurFull {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) {β : ℝ}
    (hβ : 0 < β) : IsUnit (approxSchurFull A Bset dH β) :=
  (posDef_approxSchurFull A Bset hdH hβ).isUnit

/-- Normalized symmetric Schur matrix
$\bar{S} = \widetilde{S}^{-1/2} \widehat{S} \widetilde{S}^{-1/2}$. -/
noncomputable def normSchurMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) : Matrix (Fin m) (Fin m) ℝ :=
  (posDef_approxSchurDropped A Bset hdH Iset hβ).invSqrt * approxSchurFull A Bset dH β *
    (posDef_approxSchurDropped A Bset hdH Iset hβ).invSqrt

/-- Definitional expansion of `normSchurMatrix`. -/
theorem normSchurMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    normSchurMatrix A Bset hdH Iset hβ =
      (posDef_approxSchurDropped A Bset hdH Iset hβ).invSqrt * approxSchurFull A Bset dH β *
        (posDef_approxSchurDropped A Bset hdH Iset hβ).invSqrt := rfl

/-- `normSchurMatrix` is symmetric and positive definite. -/
theorem posDef_normSchurMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    (normSchurMatrix A Bset hdH Iset hβ).PosDef :=
  (posDef_approxSchurDropped A Bset hdH Iset hβ).posDef_invSqrt_mul_mul_invSqrt
    (posDef_approxSchurFull A Bset hdH hβ)

/-- `normSchurMatrix` is symmetric. -/
theorem isSymm_normSchurMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (Bset : Set (Fin n))
    [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i) (Iset : Set Bset)
    [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    (normSchurMatrix A Bset hdH Iset hβ).IsSymm :=
  (posDef_approxSchurDropped A Bset hdH Iset hβ).isSymm_invSqrt_mul_mul_invSqrt
    (isSymm_approxSchurFull A Bset dH β)

/-- The preconditioned Schur operator $\widetilde{S}^{-1} \widehat{S}$ has the exact same real
spectrum as `normSchurMatrix`. -/
theorem spectrum_approxSchur_eq_normSchurMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i)
    (Iset : Set Bset) [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    spectrum ℝ ((approxSchurDropped A Bset dH Iset β)⁻¹ * approxSchurFull A Bset dH β) =
      spectrum ℝ (normSchurMatrix A Bset hdH Iset hβ) :=
  spectrum_inv_mul_eq_invSqrt_conj (posDef_approxSchurDropped A Bset hdH Iset hβ)
    (approxSchurFull A Bset dH β)

/-- Every complex eigenvalue of $\widetilde{S}^{-1} \widehat{S}$ is real and belongs to its real
spectrum. -/
theorem spectrum_complex_approxSchur_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i)
    (Iset : Set Bset) [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ (((approxSchurDropped A Bset dH Iset β)⁻¹ *
      approxSchurFull A Bset dH β).map Complex.ofReal)) :
    ν.im = 0 ∧
      ν.re ∈ spectrum ℝ ((approxSchurDropped A Bset dH Iset β)⁻¹ * approxSchurFull A Bset dH β) :=
  spectrum_complex_inv_mul_real_of_posDef_isSymm (posDef_approxSchurDropped A Bset hdH Iset hβ)
    (isSymm_approxSchurFull A Bset dH β) hν

/-- Whenever `[NeZero m]`, the real spectrum of $\widetilde{S}^{-1} \widehat{S}$ is nonempty. -/
theorem spectrum_approxSchur_nonempty {m n : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i)
    (Iset : Set Bset) [DecidablePred (· ∈ Iset)] {β : ℝ} (hβ : 0 < β) :
    (spectrum ℝ ((approxSchurDropped A Bset dH Iset β)⁻¹ *
      approxSchurFull A Bset dH β)).Nonempty := by
  rw [spectrum_approxSchur_eq_normSchurMatrix A Bset hdH Iset hβ,
    (posDef_normSchurMatrix A Bset hdH Iset hβ).isHermitian.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

/-- **Two-sided eigenvalue enclosure for diagonal-dropping approximate Schur complements**: if
$\beta > 0$, $\tau > 0$, $d_{H,i} > 0$ for all $i \in \mathcal{B}$, and every dropped index
$i \notin \mathcal{I}$ satisfies $\beta + (\beta / \tau)^{-1} \le d_{H,i}$, then every real
eigenvalue $\mu$ of $\widetilde{S}^{-1} \widehat{S}$ satisfies
$1 \le \mu \le 1 + \sigma_0(A)^2 / (1 + \beta^{-2} \tau)$. -/
theorem mem_spectrum_approxSchur_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i)
    (Iset : Set Bset) [DecidablePred (· ∈ Iset)] {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (hdH_drop : ∀ i : Bset, i ∉ Iset → β + (β / τ)⁻¹ ≤ dH i) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((approxSchurDropped A Bset dH Iset β)⁻¹ *
      approxSchurFull A Bset dH β)) :
    1 ≤ μ ∧ μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / (1 + β⁻¹ ^ 2 * τ)) := by
  set Stilde := approxSchurDropped A Bset dH Iset β; set Shat := approxSchurFull A Bset dH β
  have hSt : Stilde.PosDef := posDef_approxSchurDropped A Bset hdH Iset hβ
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ; obtain ⟨v, hv_ne, hv_eig⟩ := hμ
  have hgen : Shat *ᵥ v = μ • (Stilde *ᵥ v) := by
    have hmul := congrArg (Stilde *ᵥ ·) hv_eig
    rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Stilde (Stilde.isUnit_iff_isUnit_det.mp hSt.isUnit),
      Matrix.one_mul, Matrix.mulVec_smul] at hmul
  have hvSt_pos : 0 < v ⬝ᵥ (Stilde *ᵥ v) := by
    simpa only [star_trivial] using hSt.dotProduct_mulVec_pos hv_ne
  have hdiff_eq : v ⬝ᵥ ((Shat - Stilde) *ᵥ v) = (μ - 1) * (v ⬝ᵥ (Stilde *ᵥ v)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hgen, dotProduct_smul, smul_eq_mul]; ring
  have hdiff_nonneg : 0 ≤ v ⬝ᵥ ((Shat - Stilde) *ᵥ v) := by
    simpa only [star_trivial] using
      (posSemidef_approxSchurFull_sub_dropped A Bset hdH Iset β).dotProduct_mulVec_nonneg v
  have hμ_ge : 1 ≤ μ := by
    have h1 : 0 ≤ μ - 1 := nonneg_of_mul_nonneg_left (hdiff_eq ▸ hdiff_nonneg) hvSt_pos; linarith
  have hreg_le : β⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Stilde *ᵥ v) := by
    have h0 : 0 ≤ v ⬝ᵥ ((Stilde - β⁻¹ • 1) *ᵥ v) := by
      simpa only [star_trivial] using
        (posSemidef_approxSchurDropped_sub_reg A Bset hdH Iset β).dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h0; linarith
  have hvv_le : v ⬝ᵥ v ≤ β * (v ⬝ᵥ (Stilde *ᵥ v)) := by
    have hmul := mul_le_mul_of_nonneg_left hreg_le hβ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at hmul
  let c : ℝ := β + (β / τ)⁻¹; have hc_pos : 0 < c := add_pos hβ (inv_pos.mpr (div_pos hβ hτ))
  let w : Bset → ℝ := (colSubmatrix A Bset)ᵀ *ᵥ v
  have hquad_drop : v ⬝ᵥ ((Shat - Stilde) *ᵥ v) =
      ∑ i : Bset, (if i ∈ Iset then 0 else (dH i)⁻¹) * (w i) ^ 2 := by
    rw [approxSchurFull_sub_dropped_eq A Bset dH Iset β, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvw : v ᵥ* colSubmatrix A Bset = w := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose (colSubmatrix A Bset)ᵀ v
    rw [hvw]; simp only [w, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad_le : v ⬝ᵥ ((Shat - Stilde) *ᵥ v) ≤ c⁻¹ * ∑ i : Bset, (w i) ^ 2 := by
    rw [hquad_drop, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with hi; exacts [inv_nonneg.mpr hc_pos.le, inv_anti₀ hc_pos (hdH_drop i hi)]
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hw_norm : ∑ i : Bset, (w i) ^ 2 = ‖((colSubmatrix A Bset)ᵀ).toEuclideanLin u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (w i) ^ 2 = ‖((colSubmatrix A Bset)ᵀ *ᵥ v) i‖ ^ 2; rw [Real.norm_eq_abs, sq_abs]
  have hsing_sq : ∑ i : Bset, (w i) ^ 2 ≤
      (Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (v ⬝ᵥ v) := by
    rw [hw_norm, ← norm_sq_toLp_eq_dot v, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_colSubmatrix_transpose_le_singularValues_zero_mul A Bset u) 2
  have hscalar : c⁻¹ * β = 1 / (1 + β⁻¹ ^ 2 * τ) := by
    have hβ_ne : β ≠ 0 := hβ.ne'; have hτ_ne : τ ≠ 0 := hτ.ne'; dsimp [c]; field_simp
  have hcomb : (μ - 1) * (v ⬝ᵥ (Stilde *ᵥ v)) ≤
      ((Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / (1 + β⁻¹ ^ 2 * τ))) *
        (v ⬝ᵥ (Stilde *ᵥ v)) := by
    calc (μ - 1) * (v ⬝ᵥ (Stilde *ᵥ v)) = v ⬝ᵥ ((Shat - Stilde) *ᵥ v) := hdiff_eq.symm
      _ ≤ c⁻¹ * ∑ i : Bset, (w i) ^ 2 := hquad_le
      _ ≤ c⁻¹ * ((Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (v ⬝ᵥ v)) :=
        mul_le_mul_of_nonneg_left hsing_sq (inv_nonneg.mpr hc_pos.le)
      _ ≤ c⁻¹ * ((Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (β * (v ⬝ᵥ (Stilde *ᵥ v)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hvv_le (sq_nonneg _)) (inv_nonneg.mpr hc_pos.le)
      _ = ((Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / (1 + β⁻¹ ^ 2 * τ))) *
          (v ⬝ᵥ (Stilde *ᵥ v)) := by rw [← hscalar]; ring
  exact ⟨hμ_ge, by linarith [le_of_mul_le_mul_right hcomb hvSt_pos]⟩

/-- Monotonicity of $(1 + \beta^{-2} \tau)^{-1}$ for $0 < \beta \le \beta_\infty$ and
$0 < \tau_\infty \le \tau$. -/
theorem penalty_factor_mono {β β_inf τ τ_inf : ℝ} (hβ : 0 < β) (hβ_le : β ≤ β_inf)
    (hτ_inf : 0 < τ_inf) (hτ_le : τ_inf ≤ τ) :
    1 / (1 + β⁻¹ ^ 2 * τ) ≤ 1 / (1 + β_inf⁻¹ ^ 2 * τ_inf) := by
  have hβ_inf : 0 < β_inf := hβ.trans_le hβ_le
  have hsq : β_inf⁻¹ ^ 2 ≤ β⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hβ_inf.le) (inv_anti₀ hβ hβ_le) 2
  have hmul : β_inf⁻¹ ^ 2 * τ_inf ≤ β⁻¹ ^ 2 * τ := mul_le_mul hsq hτ_le hτ_inf.le (sq_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Uniform $(\beta_\infty, \tau_\infty)$ eigenvalue bound for diagonal-dropping approximate Schur
complements, together with the unconditional $1 + \sigma_0(A)^2$ upper bound. -/
theorem mem_spectrum_approxSchur_bounds_mono {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Bset : Set (Fin n)) [Fintype Bset] [DecidableEq Bset] {dH : Bset → ℝ} (hdH : ∀ i, 0 < dH i)
    (Iset : Set Bset) [DecidablePred (· ∈ Iset)] {β β_inf τ τ_inf : ℝ} (hβ : 0 < β)
    (hβ_le : β ≤ β_inf) (hτ_inf : 0 < τ_inf) (hτ_le : τ_inf ≤ τ)
    (hdH_drop : ∀ i : Bset, i ∉ Iset → β + (β / τ)⁻¹ ≤ dH i) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((approxSchurDropped A Bset dH Iset β)⁻¹ *
      approxSchurFull A Bset dH β)) :
    1 ≤ μ ∧
      μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 *
        (1 / (1 + β_inf⁻¹ ^ 2 * τ_inf)) ∧
      μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 := by
  obtain ⟨hlow, hhigh⟩ :=
    mem_spectrum_approxSchur_bounds A Bset hdH Iset hβ (hτ_inf.trans_le hτ_le) hdH_drop hμ
  have hhigh_inf : μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 *
      (1 / (1 + β_inf⁻¹ ^ 2 * τ_inf)) :=
    hhigh.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (penalty_factor_mono hβ hβ_le hτ_inf hτ_le) (sq_nonneg _)) 1)
  have hunit : 1 / (1 + β_inf⁻¹ ^ 2 * τ_inf) ≤ 1 := by
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hτ_inf.le))
  have hmul :=
    mul_le_mul_of_nonneg_left hunit (sq_nonneg ((Matrix.toEuclideanLin A).singularValues 0))
  exact ⟨hlow, hhigh_inf, by linarith⟩

end ApproxSchur

/-! ### 4. Extremal Real Eigenvalues and Rayleigh-Quotient Sandwiches -/

section ExtremalEigenvalues

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Minimum real eigenvalue $\lambda_{\min}(M) = \inf \sigma_{\mathbb{R}}(M)$ of a real matrix. -/
noncomputable def minRealEig (M : Matrix α α ℝ) : ℝ := sInf (spectrum ℝ M)

/-- Maximum real eigenvalue $\lambda_{\max}(M) = \sup \sigma_{\mathbb{R}}(M)$ of a real matrix. -/
noncomputable def maxRealEig (M : Matrix α α ℝ) : ℝ := sSup (spectrum ℝ M)

/-- Definitional expansion of `minRealEig`. -/
theorem minRealEig_def (M : Matrix α α ℝ) : minRealEig M = sInf (spectrum ℝ M) := rfl

/-- Definitional expansion of `maxRealEig`. -/
theorem maxRealEig_def (M : Matrix α α ℝ) : maxRealEig M = sSup (spectrum ℝ M) := rfl

/-- The real spectrum of any finite real matrix is finite, bounded below, and bounded above. -/
theorem spectrum_real_finite_bdd (M : Matrix α α ℝ) :
    (spectrum ℝ M).Finite ∧ BddBelow (spectrum ℝ M) ∧ BddAbove (spectrum ℝ M) :=
  ⟨M.finite_real_spectrum, M.finite_real_spectrum.bddBelow, M.finite_real_spectrum.bddAbove⟩

/-- Every real eigenvalue $\mu \in \sigma_{\mathbb{R}}(M)$ lies in
$[\lambda_{\min}(M), \lambda_{\max}(M)]$. -/
theorem minRealEig_le_and_le_maxRealEig_of_mem_spectrum {M : Matrix α α ℝ} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ M) : minRealEig M ≤ μ ∧ μ ≤ maxRealEig M :=
  ⟨csInf_le M.finite_real_spectrum.bddBelow hμ, le_csSup M.finite_real_spectrum.bddAbove hμ⟩

/-- On a nonempty index type, the real spectrum of a symmetric matrix is nonempty and contains both
`minRealEig M` and `maxRealEig M`. -/
theorem minRealEig_and_maxRealEig_mem_spectrum [Nonempty α] {M : Matrix α α ℝ} (hM : M.IsSymm) :
    (spectrum ℝ M).Nonempty ∧ minRealEig M ∈ spectrum ℝ M ∧ maxRealEig M ∈ spectrum ℝ M ∧
      minRealEig M ≤ maxRealEig M := by
  have hHerm : M.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hne : (spectrum ℝ M).Nonempty := by
    rw [hHerm.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  have hmin : minRealEig M ∈ spectrum ℝ M := M.finite_real_spectrum.isCompact.sInf_mem hne
  exact ⟨hne, hmin, M.finite_real_spectrum.isCompact.sSup_mem hne,
    (minRealEig_le_and_le_maxRealEig_of_mem_spectrum hmin).2⟩

/-- **Rayleigh-quotient sandwich for real symmetric matrices**: for every symmetric matrix $M$ and
Euclidean vector $x$,
$\lambda_{\min}(M) \|x\|_2^2 \le \langle x, M x \rangle \le \lambda_{\max}(M) \|x\|_2^2$. -/
theorem rayleigh_sandwich_of_isSymm {M : Matrix α α ℝ} (hM : M.IsSymm)
    (x : EuclideanSpace ℝ α) :
    minRealEig M * ‖x‖ ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ ∧
      ⟪x, M.toEuclideanLin x⟫_ℝ ≤ maxRealEig M * ‖x‖ ^ 2 := by
  have hHerm : M.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let b := hHerm.eigenvectorBasis; let c : α → ℝ := b.repr x
  have hnorm_sq : ‖x‖ ^ 2 = ∑ j : α, ‖c j‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hquad : ⟪x, M.toEuclideanLin x⟫_ℝ = ∑ j : α, hHerm.eigenvalues j * ‖c j‖ ^ 2 := by
    conv_lhs => rw [← b.sum_repr x]
    simpa [b] using hHerm.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  have heig_bounds (j : α) :
      minRealEig M ≤ hHerm.eigenvalues j ∧ hHerm.eigenvalues j ≤ maxRealEig M :=
    minRealEig_le_and_le_maxRealEig_of_mem_spectrum (hHerm.eigenvalues_mem_spectrum_real j)
  rw [hnorm_sq, hquad, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig_bounds j).1 (sq_nonneg _),
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (heig_bounds j).2 (sq_nonneg _)⟩

/-- On `[Nonempty α]`, if `M` is positive definite then `0 < minRealEig M`. -/
theorem minRealEig_pos_of_posDef [Nonempty α] {M : Matrix α α ℝ} (hM : M.PosDef) :
    0 < minRealEig M := by
  obtain ⟨_, hmin_mem, _, _⟩ := minRealEig_and_maxRealEig_mem_spectrum hM.isHermitian.isSymm
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmin_mem
  obtain ⟨v, hv_ne, hv_eig⟩ := hmin_mem
  have hvM : 0 < v ⬝ᵥ (M *ᵥ v) := by simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv_ne
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hv_ne
  rw [hv_eig, dotProduct_smul, smul_eq_mul] at hvM; exact pos_of_mul_pos_left hvM hvv.le

/-- Loewner monotonicity of `minRealEig` and `maxRealEig`: if $M_1, M_2$ are symmetric and
$M_2 - M_1$ is positive semidefinite on `[Nonempty α]`, then
$\lambda_{\min}(M_1) \le \lambda_{\min}(M_2)$ and $\lambda_{\max}(M_1) \le \lambda_{\max}(M_2)$. -/
theorem minRealEig_and_maxRealEig_mono [Nonempty α] {M₁ M₂ : Matrix α α ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (hle : (M₂ - M₁).PosSemidef) :
    minRealEig M₁ ≤ minRealEig M₂ ∧ maxRealEig M₁ ≤ maxRealEig M₂ := by
  have hquad_le (x : EuclideanSpace ℝ α) :
      ⟪x, M₁.toEuclideanLin x⟫_ℝ ≤ ⟪x, M₂.toEuclideanLin x⟫_ℝ := by
    have h0 : 0 ≤ x.ofLp ⬝ᵥ ((M₂ - M₁) *ᵥ x.ofLp) := by
      simpa only [star_trivial] using hle.dotProduct_mulVec_nonneg x.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, ← inner_toEuclideanLin_eq_dot M₂ x x,
      ← inner_toEuclideanLin_eq_dot M₁ x x] at h0; linarith
  obtain ⟨_, hmin₂, _, _⟩ := minRealEig_and_maxRealEig_mem_spectrum h₂
  obtain ⟨_, _, hmax₁, _⟩ := minRealEig_and_maxRealEig_mem_spectrum h₁
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmin₂ hmax₁
  obtain ⟨v₂, hv₂_ne, hv₂_eig⟩ := hmin₂; obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ := hmax₁
  let x₂ : EuclideanSpace ℝ α := WithLp.toLp 2 v₂; let x₁ : EuclideanSpace ℝ α := WithLp.toLp 2 v₁
  have hx₂_pos : 0 < ‖x₂‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr fun h0 ↦ hv₂_ne (congrArg (WithLp.ofLp (p := 2)) h0)) 2
  have hx₁_pos : 0 < ‖x₁‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr fun h0 ↦ hv₁_ne (congrArg (WithLp.ofLp (p := 2)) h0)) 2
  have heig_quad {M : Matrix α α ℝ} {v : α → ℝ} {μ : ℝ} (heig : M *ᵥ v = μ • v) :
      ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = μ * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [inner_toEuclideanLin_eq_dot, norm_sq_toLp_eq_dot, heig, dotProduct_smul, smul_eq_mul]
  exact ⟨le_of_mul_le_mul_right ((rayleigh_sandwich_of_isSymm h₁ x₂).1.trans
      ((hquad_le x₂).trans_eq (heig_quad hv₂_eig))) hx₂_pos,
    le_of_mul_le_mul_right (((heig_quad hv₁_eig).symm.trans_le (hquad_le x₁)).trans
      (rayleigh_sandwich_of_isSymm h₂ x₁).2) hx₁_pos⟩

private lemma rayleigh_inv_sandwich [Nonempty α] {A : Matrix α α ℝ} (hA : A.PosDef)
    {c_low c_high : ℝ} (hclow_pos : 0 < c_low) (hlow : c_low ≤ minRealEig A)
    (hhigh : maxRealEig A ≤ c_high) (w : EuclideanSpace ℝ α) :
    (‖w‖ ^ 2) / c_high ≤ ⟪w, A⁻¹.toEuclideanLin w⟫_ℝ ∧
      ⟪w, A⁻¹.toEuclideanLin w⟫_ℝ ≤ (‖w‖ ^ 2) / c_low := by
  have hAinv : A⁻¹.PosDef := hA.inv; have hAinv_symm : A⁻¹.IsSymm := hAinv.isHermitian.isSymm
  have hspec_bounds : ∀ ξ ∈ spectrum ℝ A⁻¹, c_high⁻¹ ≤ ξ ∧ ξ ≤ c_low⁻¹ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := (minRealEig_pos_of_posDef hAinv).trans_le
      (minRealEig_le_and_le_maxRealEig_of_mem_spectrum hξ).1
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hξ; obtain ⟨y, hy_ne, hy_eig⟩ := hξ
    have hyA : A *ᵥ y = ξ⁻¹ • y := by
      have hmul := congrArg (A *ᵥ ·) hy_eig
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
        Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
      have hmul2 := congrArg (ξ⁻¹ • ·) hmul.symm
      rwa [smul_smul, inv_mul_cancel₀ hξ_pos.ne', one_smul] at hmul2
    obtain ⟨hm1, hm2⟩ := minRealEig_le_and_le_maxRealEig_of_mem_spectrum
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨y, hy_ne, hyA⟩)
    exact ⟨by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hξ_pos) (hm2.trans hhigh),
      by simpa only [inv_inv] using inv_anti₀ hclow_pos (hlow.trans hm1)⟩
  obtain ⟨_, hmin_mem, hmax_mem, _⟩ := minRealEig_and_maxRealEig_mem_spectrum hAinv_symm
  obtain ⟨hr1, hr2⟩ := rayleigh_sandwich_of_isSymm hAinv_symm w
  exact ⟨by
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_right (hspec_bounds _ hmin_mem).1 (sq_nonneg _)).trans hr1,
    by
      rw [div_eq_inv_mul]
      exact hr2.trans (mul_le_mul_of_nonneg_right (hspec_bounds _ hmax_mem).2 (sq_nonneg _))⟩

end ExtremalEigenvalues

/-! ### 5. Symmetric Quasi-Definite Saddle-Point Preconditioning and Spectral Enclosure -/

section SQDSaddlePrecond

/-- Symmetric quasi-definite $2 \times 2$ saddle-point matrix
$M = \begin{bmatrix} -H & B^\top \\ B & C \end{bmatrix}$. -/
def sqdSaddleMatrix {ι κ : Type*} (H : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (C : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks (-H) (Bᵀ) B C

/-- Block-diagonal positive-definite preconditioner
$\widetilde{M} = \begin{bmatrix} \widetilde{H} & 0 \\ 0 & \widetilde{S} \end{bmatrix}$. -/
def sqdBlockPrecond {ι κ : Type*} (Htilde : Matrix ι ι ℝ) (Stilde : Matrix κ κ ℝ) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Htilde 0 0 Stilde

/-- Definitional expansion of `sqdSaddleMatrix`. -/
theorem sqdSaddleMatrix_def {ι κ : Type*} (H : Matrix ι ι ℝ) (B : Matrix κ ι ℝ)
    (C : Matrix κ κ ℝ) : sqdSaddleMatrix H B C = Matrix.fromBlocks (-H) (Bᵀ) B C := rfl

/-- Definitional expansion of `sqdBlockPrecond`. -/
theorem sqdBlockPrecond_def {ι κ : Type*} (Htilde : Matrix ι ι ℝ) (Stilde : Matrix κ κ ℝ) :
    sqdBlockPrecond Htilde Stilde = Matrix.fromBlocks Htilde 0 0 Stilde := rfl

/-- If `H` and `C` are symmetric, then `sqdSaddleMatrix H B C` is symmetric. -/
theorem isSymm_sqdSaddleMatrix {ι κ : Type*} {H : Matrix ι ι ℝ} {C : Matrix κ κ ℝ}
    (hH : H.IsSymm) (B : Matrix κ ι ℝ) (hC : C.IsSymm) : (sqdSaddleMatrix H B C).IsSymm := by
  rw [Matrix.IsSymm, sqdSaddleMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
    Matrix.transpose_transpose, hH.eq, hC.eq]

/-- If `Htilde` and `Stilde` are symmetric, then `sqdBlockPrecond Htilde Stilde` is symmetric. -/
theorem isSymm_sqdBlockPrecond {ι κ : Type*} {Htilde : Matrix ι ι ℝ} {Stilde : Matrix κ κ ℝ}
    (hHt : Htilde.IsSymm) (hSt : Stilde.IsSymm) : (sqdBlockPrecond Htilde Stilde).IsSymm := by
  rw [Matrix.IsSymm, sqdBlockPrecond_def, Matrix.fromBlocks_transpose, hHt.eq, hSt.eq]
  simp only [Matrix.transpose_zero]

/-- Every symmetric quasi-definite saddle-point matrix with `H.PosDef` and `C.PosDef` is
nonsingular (`IsUnit`). -/
theorem isUnit_sqdSaddleMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {H : Matrix ι ι ℝ} (B : Matrix κ ι ℝ) {C : Matrix κ κ ℝ}
    (hH : H.PosDef) (hC : C.PosDef) : IsUnit (sqdSaddleMatrix H B C) := by
  have hneg : -sqdSaddleMatrix H B C = Matrix.stabilizedSaddleMatrix H (-B) C := by
    ext (i | i) (j | j) <;> simp [sqdSaddleMatrix_def]
  have hunit_neg : IsUnit (-sqdSaddleMatrix H B C) := by
    rw [hneg]; exact Matrix.isUnit_stabilizedSaddleMatrix_of_posDef hH hC.posSemidef fun q _ hCq ↦
      hC.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hCq)
  rw [← neg_neg (sqdSaddleMatrix H B C)]; exact hunit_neg.neg

/-- When `Htilde` and `Stilde` are positive definite, `sqdBlockPrecond Htilde Stilde` is
positive definite. -/
theorem posDef_sqdBlockPrecond {ι κ : Type*} [Finite ι] [Finite κ]
    {Htilde : Matrix ι ι ℝ} {Stilde : Matrix κ κ ℝ} (hHt : Htilde.PosDef) (hSt : Stilde.PosDef) :
    (sqdBlockPrecond Htilde Stilde).PosDef := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have hHerm : (sqdBlockPrecond Htilde Stilde).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_sqdBlockPrecond hHt.isHermitian.isSymm hSt.isHermitian.isSymm
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun z hz ↦ ?_⟩
  let u : ι → ℝ := z ∘ Sum.inl; let v : κ → ℝ := z ∘ Sum.inr
  have hz_eq : Sum.elim u v = z := by ext (i | k) <;> rfl
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h0; apply hz; rw [← hz_eq, h0.1, h0.2]; ext (i | k) <;> rfl
  have hquad : star z ⬝ᵥ (sqdBlockPrecond Htilde Stilde *ᵥ z) =
      u ⬝ᵥ (Htilde *ᵥ u) + v ⬝ᵥ (Stilde *ᵥ v) := by
    rw [← hz_eq, star_trivial, sqdBlockPrecond_def, Matrix.fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hquad]; rcases huv_ne with hu | hv
  · exact add_pos_of_pos_of_nonneg (by simpa only [star_trivial] using hHt.dotProduct_mulVec_pos hu)
      (by simpa only [star_trivial] using hSt.posSemidef.dotProduct_mulVec_nonneg v)
  · exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hHt.posSemidef.dotProduct_mulVec_nonneg u)
      (by simpa only [star_trivial] using hSt.dotProduct_mulVec_pos hv)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Explicit block-diagonal inverse of `sqdBlockPrecond Htilde Stilde` when both blocks are
units. -/
theorem sqdBlockPrecond_inv {Htilde : Matrix ι ι ℝ} {Stilde : Matrix κ κ ℝ}
    (hHt : IsUnit Htilde) (hSt : IsUnit Stilde) :
    (sqdBlockPrecond Htilde Stilde)⁻¹ = sqdBlockPrecond Htilde⁻¹ Stilde⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [sqdBlockPrecond_def, sqdBlockPrecond_def, Matrix.fromBlocks_multiply]
  simp [Matrix.nonsing_inv_mul _ (Htilde.isUnit_iff_isUnit_det.mp hHt),
    Matrix.nonsing_inv_mul _ (Stilde.isUnit_iff_isUnit_det.mp hSt), Matrix.fromBlocks_one]

/-- Every complex eigenvalue of the preconditioned saddle-point matrix $\widetilde{M}^{-1} M$
is real and belongs to $\sigma_{\mathbb{R}}(\widetilde{M}^{-1} M)$ whenever
$\widetilde{H}, \widetilde{S} \succ 0$ and $H, C$ are symmetric. -/
theorem spectrum_complex_sqdPrecond_real {H Htilde : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    {C Stilde : Matrix κ κ ℝ} (hH : H.IsSymm) (hC : C.IsSymm)
    (hHt : Htilde.PosDef) (hSt : Stilde.PosDef) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ (((sqdBlockPrecond Htilde Stilde)⁻¹ *
      sqdSaddleMatrix H B C).map Complex.ofReal)) :
    ν.im = 0 ∧
      ν.re ∈ spectrum ℝ ((sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C) :=
  spectrum_complex_inv_mul_real_of_posDef_isSymm (posDef_sqdBlockPrecond hHt hSt)
    (isSymm_sqdSaddleMatrix hH B hC) hν

/-- Normalized primal matrix $\bar{H} = \widetilde{H}^{-1/2} H \widetilde{H}^{-1/2}$. -/
noncomputable def normPrimalMatrix (H Htilde : Matrix ι ι ℝ) (hHt : Htilde.PosDef) :
    Matrix ι ι ℝ := hHt.invSqrt * H * hHt.invSqrt

/-- Normalized dual Schur matrix
$\bar{S} = \widetilde{S}^{-1/2} \widehat{S} \widetilde{S}^{-1/2}$. -/
noncomputable def normDualMatrix (Shat Stilde : Matrix κ κ ℝ) (hSt : Stilde.PosDef) :
    Matrix κ κ ℝ := hSt.invSqrt * Shat * hSt.invSqrt

/-- Definitional expansion of `normPrimalMatrix`. -/
theorem normPrimalMatrix_def (H Htilde : Matrix ι ι ℝ) (hHt : Htilde.PosDef) :
    normPrimalMatrix H Htilde hHt = hHt.invSqrt * H * hHt.invSqrt := rfl

/-- Definitional expansion of `normDualMatrix`. -/
theorem normDualMatrix_def (Shat Stilde : Matrix κ κ ℝ) (hSt : Stilde.PosDef) :
    normDualMatrix Shat Stilde hSt = hSt.invSqrt * Shat * hSt.invSqrt := rfl

/-- If `H` is positive definite, then `normPrimalMatrix H Htilde hHt` is positive definite. -/
theorem posDef_normPrimalMatrix {H Htilde : Matrix ι ι ℝ} (hH : H.PosDef) (hHt : Htilde.PosDef) :
    (normPrimalMatrix H Htilde hHt).PosDef := hHt.posDef_invSqrt_mul_mul_invSqrt hH

/-- If `Shat` is positive definite, then `normDualMatrix Shat Stilde hSt` is positive definite. -/
theorem posDef_normDualMatrix {Shat Stilde : Matrix κ κ ℝ} (hShat : Shat.PosDef)
    (hSt : Stilde.PosDef) : (normDualMatrix Shat Stilde hSt).PosDef :=
  hSt.posDef_invSqrt_mul_mul_invSqrt hShat

/-- Inverse square root of a positive-definite diagonal matrix `Matrix.diagonal d`. -/
theorem invSqrt_diagonal {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hD : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd) :
    hD.invSqrt = Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
  let S : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ Real.sqrt (d i)
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)
  have hSS : S * S = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hd i).le
  have hsqrt : CFC.sqrt (Matrix.diagonal d) = S :=
    (CFC.sqrt_eq_iff (Matrix.diagonal d) S hD.posSemidef.nonneg hS_psd.nonneg).mpr hSS
  rw [hD.invSqrt_def, hsqrt]; apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal,
    show (fun i : ι ↦ (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ ↦ 1 from
      funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne']
  exact Matrix.diagonal_one

/-- When $\widetilde{H} = \mathrm{Diag}(H)$ for a positive-definite matrix $H$, every diagonal
entry of $\bar{H} = \widetilde{H}^{-1/2} H \widetilde{H}^{-1/2}$ equals $1$. -/
theorem normPrimalMatrix_diagPart_apply_self {H Htilde : Matrix ι ι ℝ} (hH : H.PosDef)
    (hHt : Htilde.PosDef) (hEq : Htilde = diagPart H) (i : ι) :
    normPrimalMatrix H Htilde hHt i i = 1 := by
  have hEq' : Htilde = Matrix.diagonal H.diag := hEq; subst hEq'
  have hinv : hHt.invSqrt = Matrix.diagonal fun j ↦ (Real.sqrt (H.diag j))⁻¹ :=
    invSqrt_diagonal (fun _ ↦ hH.diag_pos) hHt
  rw [normPrimalMatrix_def]
  change (hHt.invSqrt * H * hHt.invSqrt) i i = 1
  rw [hinv]; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diag_apply]
  have hpos : 0 < H i i := hH.diag_pos
  have hsq : Real.sqrt (H i i) * Real.sqrt (H i i) = H i i := Real.mul_self_sqrt hpos.le
  calc (Real.sqrt (H i i))⁻¹ * H i i * (Real.sqrt (H i i))⁻¹
      = H i i * ((Real.sqrt (H i i))⁻¹ * (Real.sqrt (H i i))⁻¹) := by ring
    _ = H i i * (Real.sqrt (H i i) * Real.sqrt (H i i))⁻¹ := by rw [mul_inv]
    _ = H i i * (H i i)⁻¹ := by rw [hsq]
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- When `[Nonempty ι]`, `H.PosDef`, and `Htilde = diagPart H`, the normalized primal matrix
satisfies $0 < \lambda_{\min}(\bar{H}) \le 1 \le \lambda_{\max}(\bar{H})$. -/
theorem normPrimalMatrix_diagPart_eig_bounds [Nonempty ι] {H Htilde : Matrix ι ι ℝ}
    (hH : H.PosDef) (hHt : Htilde.PosDef) (hEq : Htilde = diagPart H) :
    0 < minRealEig (normPrimalMatrix H Htilde hHt) ∧
      minRealEig (normPrimalMatrix H Htilde hHt) ≤ 1 ∧
      1 ≤ maxRealEig (normPrimalMatrix H Htilde hHt) := by
  set Hbar := normPrimalMatrix H Htilde hHt
  have hHbar_pos : Hbar.PosDef := posDef_normPrimalMatrix hH hHt
  let i₀ : ι := Classical.arbitrary ι; let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he_norm : ‖e‖ ^ 2 = 1 := by simp [e]
  have he_quad : ⟪e, Hbar.toEuclideanLin e⟫_ℝ = 1 := by
    rw [inner_toEuclideanLin_eq_dot]
    change (Pi.single i₀ (1 : ℝ)) ⬝ᵥ (Hbar *ᵥ Pi.single i₀ (1 : ℝ)) = 1
    rw [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]
    exact normPrimalMatrix_diagPart_apply_self hH hHt hEq i₀
  obtain ⟨hlow, hhigh⟩ := rayleigh_sandwich_of_isSymm hHbar_pos.isHermitian.isSymm e
  rw [he_norm, mul_one, he_quad] at hlow hhigh
  exact ⟨minRealEig_pos_of_posDef hHbar_pos, hlow, hhigh⟩

private lemma bergamaschi_neg_branch
    {Hbar : Matrix ι ι ℝ} {Btilde : Matrix κ ι ℝ} {Ctilde Sbar : Matrix κ κ ℝ}
    (hHbar_symm : Hbar.IsSymm) (hCtilde : Ctilde.PosDef) (hSbar_symm : Sbar.IsSymm)
    (hSbar_decomp : Btilde * (Btildeᵀ) + Ctilde = Sbar)
    (hβH_ge_one : 1 ≤ maxRealEig Hbar) (hαNE_ge_one : 1 ≤ minRealEig Sbar)
    (hαNE_le_βNE : minRealEig Sbar ≤ maxRealEig Sbar)
    {u0 : ι → ℝ} {v0 : κ → ℝ} (huv_ne : u0 ≠ 0 ∨ v0 ≠ 0) {μ : ℝ} (hμ_neg : μ < 0)
    (heq1 : -Hbar *ᵥ u0 + (Btildeᵀ) *ᵥ v0 = μ • u0)
    (heq2 : Btilde *ᵥ u0 + Ctilde *ᵥ v0 = μ • v0) :
    μ ∈ Set.Icc (-maxRealEig Hbar - Real.sqrt (maxRealEig Sbar)) (-minRealEig Hbar) := by
  set α_H := minRealEig Hbar; set β_H := maxRealEig Hbar; set β_NE := maxRealEig Sbar
  set ν : ℝ := -μ; have hν_pos : 0 < ν := neg_pos.mpr hμ_neg
  let A₂ : Matrix κ κ ℝ := Ctilde + ν • 1
  have hA₂_pos : A₂.PosDef := hCtilde.add (Matrix.PosDef.one.smul hν_pos)
  have heq2_ν : A₂ *ᵥ v0 = -(Btilde *ᵥ u0) := by
    dsimp [A₂]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext k; have hk := congrFun heq2 k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hk ⊢; linarith
  have hu0_ne : u0 ≠ 0 := fun hu0 ↦ by
    have hv0 : v0 = 0 := hA₂_pos.mulVec_injective
      (by rw [heq2_ν, hu0, Matrix.mulVec_zero, neg_zero, Matrix.mulVec_zero])
    exact huv_ne.elim (fun h ↦ h hu0) (fun h ↦ h hv0)
  let u0E : EuclideanSpace ℝ ι := WithLp.toLp 2 u0
  have hu0_norm_pos : 0 < ‖u0E‖ :=
    norm_pos_iff.mpr fun h0 ↦ hu0_ne (congrArg (WithLp.ofLp (p := 2)) h0)
  let u : ι → ℝ := ‖u0E‖⁻¹ • u0; let v : κ → ℝ := ‖u0E‖⁻¹ • v0
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hu_norm : ‖uE‖ = 1 := by
    change ‖‖u0E‖⁻¹ • u0E‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0_norm_pos),
      inv_mul_cancel₀ hu0_norm_pos.ne']
  have hu_dot : u ⬝ᵥ u = 1 := by rw [← norm_sq_toLp_eq_dot u, hu_norm, one_pow]
  have heq1_u : Hbar *ᵥ u - (Btildeᵀ) *ᵥ v = ν • u := by
    ext i; have hi := congrFun heq1 i
    simp only [u, v, Matrix.mulVec_smul, Matrix.neg_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ν] at hi ⊢
    have hsum : (Hbar *ᵥ u0) i - ((Btildeᵀ) *ᵥ v0) i = -(μ * u0 i) := by linarith
    calc ‖u0E‖⁻¹ * (Hbar *ᵥ u0) i - ‖u0E‖⁻¹ * ((Btildeᵀ) *ᵥ v0) i
        = ‖u0E‖⁻¹ * ((Hbar *ᵥ u0) i - ((Btildeᵀ) *ᵥ v0) i) := by ring
      _ = (-μ) * (‖u0E‖⁻¹ * u0 i) := by rw [hsum]; ring
  have hv_sol : v = -(A₂⁻¹ *ᵥ (Btilde *ᵥ u)) := by
    have hA₂v : A₂ *ᵥ v = -(Btilde *ᵥ u) := by
      dsimp [u, v]; rw [Matrix.mulVec_smul, heq2_ν, Matrix.mulVec_smul, smul_neg]
    have hmul := congrArg (A₂⁻¹ *ᵥ ·) hA₂v
    rwa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A₂ (A₂.isUnit_iff_isUnit_det.mp hA₂_pos.isUnit),
      Matrix.one_mulVec, Matrix.mulVec_neg] at hmul
  let y : κ → ℝ := Btilde *ᵥ u; let yE : EuclideanSpace ℝ κ := WithLp.toLp 2 y
  have hν_eq : ν = ⟪uE, Hbar.toEuclideanLin uE⟫_ℝ + ⟪yE, A₂⁻¹.toEuclideanLin yE⟫_ℝ := by
    have hdot := congrArg (u ⬝ᵥ ·) heq1_u
    rw [hv_sol, Matrix.mulVec_neg, sub_neg_eq_add, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hu_dot, mul_one] at hdot
    rw [inner_toEuclideanLin_eq_dot Hbar uE uE, inner_toEuclideanLin_eq_dot A₂⁻¹ yE yE]
    have hBT : u ⬝ᵥ ((Btildeᵀ) *ᵥ (A₂⁻¹ *ᵥ y)) = y ⬝ᵥ (A₂⁻¹ *ᵥ y) := by
      rw [Matrix.dotProduct_mulVec]
      have hvy : u ᵥ* Btildeᵀ = y := Matrix.vecMul_transpose Btilde u
      rw [hvy]
    have hdot' : u ⬝ᵥ (Hbar *ᵥ u) + u ⬝ᵥ ((Btildeᵀ) *ᵥ (A₂⁻¹ *ᵥ y)) = ν := hdot
    change ν = u ⬝ᵥ (Hbar *ᵥ u) + y ⬝ᵥ (A₂⁻¹ *ᵥ y)
    linarith [hBT, hdot']
  have hA₂_inv_nonneg : 0 ≤ ⟪yE, A₂⁻¹.toEuclideanLin yE⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot A₂⁻¹ yE yE]
    simpa only [star_trivial] using hA₂_pos.inv.posSemidef.dotProduct_mulVec_nonneg y
  obtain ⟨hH_low, hH_high⟩ := rayleigh_sandwich_of_isSymm hHbar_symm uE
  rw [hu_norm, one_pow, mul_one] at hH_low hH_high
  have hν_ge_αH : α_H ≤ ν := by linarith
  let zE : EuclideanSpace ℝ κ := A₂⁻¹.toEuclideanLin yE
  have hAz : A₂.toEuclideanLin zE = yE := by
    apply WithLp.ofLp_injective 2; change A₂ *ᵥ (A₂⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A₂ (A₂.isUnit_iff_isUnit_det.mp hA₂_pos.isUnit), Matrix.one_mulVec]
  have hCz_nonneg : 0 ≤ ⟪zE, Ctilde.toEuclideanLin zE⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot Ctilde zE zE]
    simpa only [star_trivial] using hCtilde.posSemidef.dotProduct_mulVec_nonneg zE.ofLp
  have hνz_le : ν * ‖zE‖ ^ 2 ≤ ‖zE‖ * ‖yE‖ := by
    have h1 : ⟪zE, A₂.toEuclideanLin zE⟫_ℝ = ⟪zE, Ctilde.toEuclideanLin zE⟫_ℝ + ν * ‖zE‖ ^ 2 := by
      have hadd : A₂.toEuclideanLin zE = Ctilde.toEuclideanLin zE + ν • zE := by
        apply WithLp.ofLp_injective 2
        change (Ctilde + ν • 1) *ᵥ zE.ofLp = Ctilde *ᵥ zE.ofLp + ν • zE.ofLp
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hadd, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    calc ν * ‖zE‖ ^ 2 ≤ ⟪zE, Ctilde.toEuclideanLin zE⟫_ℝ + ν * ‖zE‖ ^ 2 := by linarith
      _ = ⟪zE, yE⟫_ℝ := by rw [← h1, hAz]
      _ ≤ ‖zE‖ * ‖yE‖ := real_inner_le_norm zE yE
  have hyA₂_le : ⟪yE, A₂⁻¹.toEuclideanLin yE⟫_ℝ ≤ ‖yE‖ ^ 2 / ν := by
    change ⟪yE, zE⟫_ℝ ≤ ‖yE‖ ^ 2 / ν
    rcases eq_or_lt_of_le (norm_nonneg zE) with hz0 | hz_pos
    · rw [norm_eq_zero.mp hz0.symm, inner_zero_right]; exact div_nonneg (sq_nonneg _) hν_pos.le
    · have hz_le : ‖zE‖ ≤ ‖yE‖ / ν := by
        rw [le_div_iff₀' hν_pos]; exact le_of_mul_le_mul_right (by nlinarith) hz_pos
      calc ⟪yE, zE⟫_ℝ ≤ ‖yE‖ * ‖zE‖ := real_inner_le_norm yE zE
        _ ≤ ‖yE‖ * (‖yE‖ / ν) := mul_le_mul_of_nonneg_left hz_le (norm_nonneg yE)
        _ = ‖yE‖ ^ 2 / ν := by ring
  have hy_sq_le_βNE : ‖yE‖ ^ 2 ≤ β_NE := by
    have hβNE_pos : 0 < β_NE := zero_lt_one.trans_le (hαNE_ge_one.trans hαNE_le_βNE)
    rcases eq_or_lt_of_le (sq_nonneg ‖yE‖) with hy0 | hy_pos
    · linarith
    · have hy_adj : ‖yE‖ ^ 2 = ⟪(Btildeᵀ).toEuclideanLin yE, uE⟫_ℝ := by
        rw [norm_sq_toLp_eq_dot, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        exact (Matrix.dotProduct_transpose_mulVec Btilde u y).symm
      have hy_cs : ‖yE‖ ^ 2 ≤ ‖(Btildeᵀ).toEuclideanLin yE‖ := by
        rw [hy_adj]; simpa only [hu_norm, mul_one] using
          real_inner_le_norm ((Btildeᵀ).toEuclideanLin yE) uE
      have hBTy_sq : ‖(Btildeᵀ).toEuclideanLin yE‖ ^ 2 ≤ β_NE * ‖yE‖ ^ 2 := by
        have h1 : ‖(Btildeᵀ).toEuclideanLin yE‖ ^ 2 = y ⬝ᵥ ((Btilde * (Btildeᵀ)) *ᵥ y) := by
          change ‖WithLp.toLp 2 ((Btildeᵀ) *ᵥ y)‖ ^ 2 = _
          rw [norm_sq_toLp_eq_dot, ← Matrix.mulVec_mulVec]
          exact Matrix.dotProduct_transpose_mulVec Btilde (Btildeᵀ *ᵥ y) y
        have h2 : y ⬝ᵥ ((Btilde * (Btildeᵀ)) *ᵥ y) ≤ ⟪yE, Sbar.toEuclideanLin yE⟫_ℝ := by
          rw [inner_toEuclideanLin_eq_dot Sbar yE yE]; change _ ≤ y ⬝ᵥ (Sbar *ᵥ y)
          rw [← hSbar_decomp, Matrix.add_mulVec, dotProduct_add]
          have hCy : 0 ≤ y ⬝ᵥ (Ctilde *ᵥ y) := by
            simpa only [star_trivial] using hCtilde.posSemidef.dotProduct_mulVec_nonneg y
          linarith
        exact (h1.trans_le h2).trans (rayleigh_sandwich_of_isSymm hSbar_symm yE).2
      have hcs2 : (‖yE‖ ^ 2) ^ 2 ≤ ‖(Btildeᵀ).toEuclideanLin yE‖ ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hy_cs 2
      exact le_of_mul_le_mul_right (by linarith) hy_pos
  have hν_le_quad : ν ≤ β_H + β_NE / ν := by
    have hdiv : ‖yE‖ ^ 2 / ν ≤ β_NE / ν := div_le_div_of_nonneg_right hy_sq_le_βNE hν_pos.le
    linarith
  have hν_le : ν ≤ β_H + Real.sqrt β_NE := by
    by_contra! hlt
    have hβNE_nonneg : 0 ≤ β_NE := zero_le_one.trans (hαNE_ge_one.trans hαNE_le_βNE)
    set r := Real.sqrt β_NE; have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg β_NE
    have hr_sq : r ^ 2 = β_NE := Real.sq_sqrt hβNE_nonneg
    have hβH_pos : 0 < β_H := zero_lt_one.trans_le hβH_ge_one
    have h1 : ν * ν ≤ β_H * ν + β_NE := by
      have h2 := mul_le_mul_of_nonneg_right hν_le_quad hν_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hν_pos.ne'] at h2
    nlinarith
  exact ⟨by dsimp [ν] at hν_le; linarith, by dsimp [ν] at hν_ge_αH; linarith⟩

private lemma bergamaschi_pos_branch [Nonempty ι]
    {Hbar : Matrix ι ι ℝ} {Btilde : Matrix κ ι ℝ} {Ctilde Sbar : Matrix κ κ ℝ}
    (hHbar : Hbar.PosDef) (hCtilde : Ctilde.PosDef) (hOne_sub_Ctilde : (1 - Ctilde).PosSemidef)
    (hSbar_symm : Sbar.IsSymm) (hSbar_decomp : Btilde * (Btildeᵀ) + Ctilde = Sbar)
    (hβH_ge_one : 1 ≤ maxRealEig Hbar) (hαNE_ge_one : 1 ≤ minRealEig Sbar)
    {u0 : ι → ℝ} {v0 : κ → ℝ} (huv_ne : u0 ≠ 0 ∨ v0 ≠ 0) {μ : ℝ} (hμ_pos : 0 < μ)
    (heq1 : -Hbar *ᵥ u0 + (Btildeᵀ) *ᵥ v0 = μ • u0)
    (heq2 : Btilde *ᵥ u0 + Ctilde *ᵥ v0 = μ • v0) :
    μ ∈ Set.Icc (1 / (1 + maxRealEig Hbar)) (1 + Real.sqrt (maxRealEig Sbar - 1)) := by
  set β_H := maxRealEig Hbar; set β_NE := maxRealEig Sbar
  let A₁ : Matrix ι ι ℝ := Hbar + μ • 1
  have hA₁_pos : A₁.PosDef := hHbar.add (Matrix.PosDef.one.smul hμ_pos)
  have heq1_μ : A₁ *ᵥ u0 = (Btildeᵀ) *ᵥ v0 := by
    dsimp [A₁]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; have hi := congrFun heq1 i
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hv0_ne : v0 ≠ 0 := fun hv0 ↦ by
    have hu0 : u0 = 0 := hA₁_pos.mulVec_injective
      (by rw [heq1_μ, hv0, Matrix.mulVec_zero, Matrix.mulVec_zero])
    exact huv_ne.elim (fun h ↦ h hu0) (fun h ↦ h hv0)
  let v0E : EuclideanSpace ℝ κ := WithLp.toLp 2 v0
  have hv0_norm_pos : 0 < ‖v0E‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv0_ne (congrArg (WithLp.ofLp (p := 2)) h0)
  let u : ι → ℝ := ‖v0E‖⁻¹ • u0; let v : κ → ℝ := ‖v0E‖⁻¹ • v0
  let vE : EuclideanSpace ℝ κ := WithLp.toLp 2 v
  have hv_norm : ‖vE‖ = 1 := by
    change ‖‖v0E‖⁻¹ • v0E‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0_norm_pos),
      inv_mul_cancel₀ hv0_norm_pos.ne']
  have hv_dot : v ⬝ᵥ v = 1 := by rw [← norm_sq_toLp_eq_dot v, hv_norm, one_pow]
  have hu_sol : u = A₁⁻¹ *ᵥ ((Btildeᵀ) *ᵥ v) := by
    have hA₁u : A₁ *ᵥ u = (Btildeᵀ) *ᵥ v := by
      dsimp [u, v]; rw [Matrix.mulVec_smul, heq1_μ, Matrix.mulVec_smul]
    have hmul := congrArg (A₁⁻¹ *ᵥ ·) hA₁u
    rwa [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A₁ (A₁.isUnit_iff_isUnit_det.mp hA₁_pos.isUnit),
      Matrix.one_mulVec] at hmul
  have heq2_v : Btilde *ᵥ u + Ctilde *ᵥ v = μ • v := by
    dsimp [u, v]; rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, heq2, smul_comm]
  let w : ι → ℝ := (Btildeᵀ) *ᵥ v; let wE : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  set b : ℝ := ‖wE‖ ^ 2; set c : ℝ := v ⬝ᵥ (Ctilde *ᵥ v)
  have hc_pos : 0 < c := by
    have hv_ne : v ≠ 0 := fun hvz ↦ by simp [hvz] at hv_dot
    simpa only [star_trivial] using hCtilde.dotProduct_mulVec_pos hv_ne
  have hc_le_one : c ≤ 1 := by
    have h0 : 0 ≤ v ⬝ᵥ ((1 - Ctilde) *ᵥ v) := by
      simpa only [star_trivial] using hOne_sub_Ctilde.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hv_dot] at h0; linarith
  have hbc_eq : b + c = ⟪vE, Sbar.toEuclideanLin vE⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot Sbar vE vE]; change b + c = v ⬝ᵥ (Sbar *ᵥ v)
    dsimp [b, wE]; rw [← hSbar_decomp, Matrix.add_mulVec, dotProduct_add, norm_sq_toLp_eq_dot]
    congr 1; dsimp [w]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  obtain ⟨hS_low, hS_high⟩ := rayleigh_sandwich_of_isSymm hSbar_symm vE
  rw [hv_norm, one_pow, mul_one, ← hbc_eq] at hS_low hS_high
  have hμ_eq : μ = ⟪wE, A₁⁻¹.toEuclideanLin wE⟫_ℝ + c := by
    have hdot := congrArg (v ⬝ᵥ ·) heq2_v
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, hu_sol] at hdot
    rw [inner_toEuclideanLin_eq_dot A₁⁻¹ wE wE]
    have hvw : v ⬝ᵥ (Btilde *ᵥ (A₁⁻¹ *ᵥ w)) = w ⬝ᵥ (A₁⁻¹ *ᵥ w) := by
      rw [Matrix.dotProduct_mulVec]
      have hvy : v ᵥ* Btilde = w := (Matrix.mulVec_transpose Btilde v).symm
      rw [hvy]
    have hdot' : v ⬝ᵥ (Btilde *ᵥ (A₁⁻¹ *ᵥ w)) + c = μ := hdot
    change μ = w ⬝ᵥ (A₁⁻¹ *ᵥ w) + c
    linarith [hvw, hdot']
  have hA₁_spec : ∀ ξ ∈ spectrum ℝ A₁, μ ≤ ξ ∧ ξ ≤ β_H + μ := by
    intro ξ hξ; rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hξ
    obtain ⟨y, hy_ne, hy_eig⟩ := hξ
    have hyH : Hbar *ᵥ y = (ξ - μ) • y := by
      dsimp [A₁] at hy_eig; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hy_eig
      ext i; have hi := congrFun hy_eig i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    obtain ⟨h1, h2⟩ := minRealEig_le_and_le_maxRealEig_of_mem_spectrum
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨y, hy_ne, hyH⟩)
    exact ⟨by linarith [minRealEig_pos_of_posDef hHbar], by linarith⟩
  obtain ⟨_, hminA₁, hmaxA₁, _⟩ :=
    minRealEig_and_maxRealEig_mem_spectrum hA₁_pos.isHermitian.isSymm
  obtain ⟨hw_low, hw_high⟩ := rayleigh_inv_sandwich hA₁_pos hμ_pos
    (hA₁_spec _ hminA₁).1 (hA₁_spec _ hmaxA₁).2 wE
  have hμ_ge_frac : b / (β_H + μ) + c ≤ μ := by linarith
  have hμ_le_frac : μ ≤ b / μ + c := by linarith
  refine ⟨?_, ?_⟩
  · have hden_pos : 0 < β_H + μ := by linarith
    have hmul : b + c * (β_H + μ) ≤ μ * (β_H + μ) := by
      have h1 := mul_le_mul_of_nonneg_right hμ_ge_frac hden_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hden_pos.ne'] at h1
    have hbc_ge_one : 1 ≤ b + c := hαNE_ge_one.trans hS_low
    have hpos_term : 0 < c * (β_H + μ - 1) := mul_pos hc_pos (by linarith)
    have hprod_ge_one : 1 ≤ μ * (β_H + μ) := by nlinarith
    by_contra! hlt
    have h1_pos : 0 < 1 + β_H := by linarith
    have hμ_lt_one : μ < 1 :=
      hlt.trans_le (div_le_one_of_le₀ (by linarith) h1_pos.le)
    have hprod_lt : μ * (β_H + μ) < (1 / (1 + β_H)) * (1 + β_H) :=
      mul_lt_mul'' hlt (by linarith) hμ_pos.le hden_pos.le
    rw [one_div_mul_cancel h1_pos.ne'] at hprod_lt; linarith
  · rcases le_or_gt μ 1 with hμ_le1 | hμ_gt1
    · linarith [Real.sqrt_nonneg (β_NE - 1)]
    · have hmul : μ ^ 2 ≤ b + μ * c := by
        have h1 := mul_le_mul_of_nonneg_right hμ_le_frac hμ_pos.le
        rw [add_mul, div_mul_cancel₀ _ hμ_pos.ne'] at h1; linarith
      have hc_term : c * (μ - 1) ≤ 1 * (μ - 1) :=
        mul_le_mul_of_nonneg_right hc_le_one (by linarith)
      have hsq_le : (μ - 1) ^ 2 ≤ β_NE - 1 := by nlinarith
      rw [← sub_le_iff_le_add', ← Real.sqrt_sq (by linarith : 0 ≤ μ - 1)]
      exact Real.sqrt_le_sqrt hsq_le

/-- **Bergamaschi–Gondzio–Martínez–Pearson–Pougkakiotis spectral enclosure for preconditioned
symmetric quasi-definite saddle-point systems**: assume `[Nonempty ι]`, `[Nonempty κ]`,
$H \succ 0$, $\widetilde{H} \succ 0$, $C \succ 0$, $\widetilde{S} \succ 0$, with
$\widehat{S} = B \widetilde{H}^{-1} B^\top + C$, $C \preceq \widetilde{S} \preceq \widehat{S}$,
and $1 \le \beta_H = \lambda_{\max}(\bar{H})$. Then $1 \le \alpha_{NE} \le \beta_{NE}$ and every
eigenvalue $\mu \in \sigma_{\mathbb{R}}(\widetilde{M}^{-1} M)$ lies in
$[-\beta_H - \sqrt{\beta_{NE}}, -\alpha_H] \cup [1 / (1 + \beta_H), 1 + \sqrt{\beta_{NE} - 1}]$.
-/
theorem bergamaschi_sqd_precond_spectrum_enclosure [Nonempty ι] [Nonempty κ]
    {H Htilde : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} {C Stilde : Matrix κ κ ℝ}
    (hH : H.PosDef) (hHt : Htilde.PosDef) (hC : C.PosDef) (hSt : Stilde.PosDef)
    (hC_le : (Stilde - C).PosSemidef)
    (hSt_le : (B * Htilde⁻¹ * (Bᵀ) + C - Stilde).PosSemidef)
    (hβH_ge_one : 1 ≤ maxRealEig (normPrimalMatrix H Htilde hHt)) :
    let Shat := B * Htilde⁻¹ * (Bᵀ) + C
    let α_H := minRealEig (normPrimalMatrix H Htilde hHt)
    let β_H := maxRealEig (normPrimalMatrix H Htilde hHt)
    let α_NE := minRealEig (normDualMatrix Shat Stilde hSt)
    let β_NE := maxRealEig (normDualMatrix Shat Stilde hSt)
    1 ≤ α_NE ∧ α_NE ≤ β_NE ∧
      ∀ μ ∈ spectrum ℝ ((sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C),
        μ ∈ Set.Icc (-β_H - Real.sqrt β_NE) (-α_H) ∪
          Set.Icc (1 / (1 + β_H)) (1 + Real.sqrt (β_NE - 1)) := by
  intro Shat α_H β_H α_NE β_NE
  set Hbar := normPrimalMatrix H Htilde hHt; set Sbar := normDualMatrix Shat Stilde hSt
  set Btilde : Matrix κ ι ℝ := hSt.invSqrt * B * hHt.invSqrt
  set Ctilde : Matrix κ κ ℝ := hSt.invSqrt * C * hSt.invSqrt
  have hHbar : Hbar.PosDef := posDef_normPrimalMatrix hH hHt
  have hShat : Shat.PosDef := Matrix.PosDef.posSemidef_add
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hHt.inv.posSemidef.mul_mul_conjTranspose_same B) hC
  have hSbar_symm : Sbar.IsSymm := (posDef_normDualMatrix hShat hSt).isHermitian.isSymm
  have hCtilde : Ctilde.PosDef := hSt.posDef_invSqrt_mul_mul_invSqrt hC
  have hSbar_decomp : Btilde * (Btildeᵀ) + Ctilde = Sbar := by
    have hBB : Btilde * (Btildeᵀ) = hSt.invSqrt * (B * Htilde⁻¹ * (Bᵀ)) * hSt.invSqrt := by
      dsimp [Btilde]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hHt.isSymm_invSqrt.eq,
        hSt.isSymm_invSqrt.eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc, hHt.invSqrt_mul_invSqrt]
    rw [hBB]; dsimp [Ctilde, Sbar, normDualMatrix, Shat]; rw [← Matrix.add_mul, ← Matrix.mul_add]
  have hShat_sub : ∀ {X : Matrix κ κ ℝ}, X.PosSemidef →
      (hSt.invSqrt * X * hSt.invSqrt).PosSemidef := fun hX ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSt.isSymm_invSqrt.eq] using
      hX.mul_mul_conjTranspose_same hSt.invSqrt
  have hSbar_sub_one : (Sbar - 1).PosSemidef := by
    have h1 : Sbar - 1 = hSt.invSqrt * (Shat - Stilde) * hSt.invSqrt := by
      rw [← hSt.invSqrt_mul_self_mul_invSqrt]; dsimp [Sbar, normDualMatrix]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [h1]; exact hShat_sub hSt_le
  have hOne_sub_Ctilde : (1 - Ctilde).PosSemidef := by
    have h1 : 1 - Ctilde = hSt.invSqrt * (Stilde - C) * hSt.invSqrt := by
      rw [← hSt.invSqrt_mul_self_mul_invSqrt]; dsimp [Ctilde]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [h1]; exact hShat_sub hC_le
  have hOne_eig : minRealEig (1 : Matrix κ κ ℝ) = 1 := by
    rw [minRealEig_def, spectrum.one_eq, csInf_singleton]
  have hαNE_ge_one : 1 ≤ α_NE := by
    have hmono := (minRealEig_and_maxRealEig_mono Matrix.isSymm_one hSbar_symm hSbar_sub_one).1
    rwa [hOne_eig] at hmono
  have hαNE_le_βNE : α_NE ≤ β_NE := (minRealEig_and_maxRealEig_mem_spectrum hSbar_symm).2.2.2
  refine ⟨hαNE_ge_one, hαNE_le_βNE, ?_⟩
  let R_blk : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
    Matrix.fromBlocks (CFC.sqrt Htilde) 0 0 (CFC.sqrt Stilde)
  let S_blk : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks hHt.invSqrt 0 0 hSt.invSqrt
  have hRS_blk : R_blk * S_blk = 1 := by
    dsimp [R_blk, S_blk]; rw [Matrix.fromBlocks_multiply]
    simp [hHt.sqrt_mul_invSqrt, hSt.sqrt_mul_invSqrt, Matrix.fromBlocks_one]
  have hSR_blk : S_blk * R_blk = 1 := by
    dsimp [R_blk, S_blk]; rw [Matrix.fromBlocks_multiply]
    simp [hHt.invSqrt_mul_sqrt, hSt.invSqrt_mul_sqrt, Matrix.fromBlocks_one]
  let e_blk := conjBySqrtAlgEquiv hRS_blk hSR_blk; let M_sym := sqdSaddleMatrix Hbar Btilde Ctilde
  have hconj_blk :
      e_blk ((sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C) = M_sym := by
    change R_blk * ((sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C) * S_blk = M_sym
    rw [sqdBlockPrecond_inv hHt.isUnit hSt.isUnit, ← hHt.invSqrt_mul_invSqrt,
      ← hSt.invSqrt_mul_invSqrt]
    have hSS : sqdBlockPrecond (hHt.invSqrt * hHt.invSqrt) (hSt.invSqrt * hSt.invSqrt) =
        S_blk * S_blk := by dsimp [S_blk, sqdBlockPrecond]; rw [Matrix.fromBlocks_multiply]; simp
    rw [hSS, ← Matrix.mul_assoc R_blk, ← Matrix.mul_assoc R_blk, hRS_blk, Matrix.one_mul]
    dsimp [S_blk, sqdSaddleMatrix, M_sym, Hbar, normPrimalMatrix, Btilde, Ctilde]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_mul, hHt.isSymm_invSqrt.eq, hSt.isSymm_invSqrt.eq, Matrix.mul_assoc]
  intro μ hμ_orig
  have hspec :=
    AlgEquiv.spectrum_eq e_blk ((sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C)
  rw [hconj_blk] at hspec
  have hμ : μ ∈ spectrum ℝ M_sym := hspec ▸ hμ_orig
  have hμ_ne_zero : μ ≠ 0 := fun h0 ↦ by
    subst h0; rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hμ
    exact hμ (isUnit_sqdSaddleMatrix Btilde hHbar hCtilde)
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ; obtain ⟨z, hz_ne, hz_eig⟩ := hμ
  let u0 : ι → ℝ := z ∘ Sum.inl; let v0 : κ → ℝ := z ∘ Sum.inr
  have hz_sum : Sum.elim u0 v0 = z := by ext (i | k) <;> rfl
  have huv_ne : u0 ≠ 0 ∨ v0 ≠ 0 := by
    by_contra! h0; apply hz_ne; rw [← hz_sum, h0.1, h0.2]; ext (i | k) <;> rfl
  have hz_eig' : Matrix.fromBlocks (-Hbar) (Btildeᵀ) Btilde Ctilde *ᵥ Sum.elim u0 v0 =
      μ • Sum.elim u0 v0 := by simpa only [hz_sum, M_sym, sqdSaddleMatrix_def] using hz_eig
  rw [Matrix.fromBlocks_mulVec] at hz_eig'
  have heq1 : -Hbar *ᵥ u0 + (Btildeᵀ) *ᵥ v0 = μ • u0 := by ext i; exact congrFun hz_eig' (Sum.inl i)
  have heq2 : Btilde *ᵥ u0 + Ctilde *ᵥ v0 = μ • v0 := by ext k; exact congrFun hz_eig' (Sum.inr k)
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · exact Or.inl (bergamaschi_neg_branch hHbar.isHermitian.isSymm hCtilde hSbar_symm hSbar_decomp
      hβH_ge_one hαNE_ge_one hαNE_le_βNE huv_ne hμ_neg heq1 heq2)
  · exact (hμ_ne_zero rfl).elim
  · exact Or.inr (bergamaschi_pos_branch hHbar hCtilde hOne_sub_Ctilde hSbar_symm hSbar_decomp
      hβH_ge_one hαNE_ge_one huv_ne hμ_pos heq1 heq2)

/-- Boundary case `[IsEmpty ι]`: when the primal block index type is empty and `Stilde = C` is a
unit, the preconditioned saddle-point matrix equals the identity matrix `1`. -/
theorem sqdPrecond_mul_eq_one_of_isEmpty [IsEmpty ι] (H Htilde : Matrix ι ι ℝ)
    (B : Matrix κ ι ℝ) {C Stilde : Matrix κ κ ℝ} (hC : IsUnit C) (hEq : Stilde = C) :
    (sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C = 1 := by
  have hPM : sqdBlockPrecond Htilde Stilde = sqdSaddleMatrix H B C := by
    subst hEq; ext i j
    rcases i with i₁ | k₁ <;> rcases j with j₁ | k₂
    · exact IsEmpty.elim ‹IsEmpty ι› i₁
    · exact IsEmpty.elim ‹IsEmpty ι› i₁
    · exact IsEmpty.elim ‹IsEmpty ι› j₁
    · rfl
  have hP_unit : IsUnit (sqdBlockPrecond Htilde Stilde) := by
    rw [hEq, sqdBlockPrecond_def]
    exact Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_of_subsingleton Htilde, hC⟩
  rw [← hPM,
    Matrix.nonsing_inv_mul _ ((sqdBlockPrecond Htilde Stilde).isUnit_iff_isUnit_det.mp hP_unit)]

/-- Boundary case `[IsEmpty ι]` with `[Nonempty κ]`: when `Stilde = C` is a unit, the real spectrum
of the preconditioned saddle-point matrix collapses to `{1}`. -/
theorem spectrum_sqdPrecond_eq_singleton_one_of_isEmpty [IsEmpty ι] [Nonempty κ]
    (H Htilde : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) {C Stilde : Matrix κ κ ℝ}
    (hC : IsUnit C) (hEq : Stilde = C) :
    spectrum ℝ ((sqdBlockPrecond Htilde Stilde)⁻¹ * sqdSaddleMatrix H B C) = {1} := by
  have : Nonempty (ι ⊕ κ) := ⟨Sum.inr (Classical.arbitrary κ)⟩
  rw [sqdPrecond_mul_eq_one_of_isEmpty H Htilde B hC hEq]; exact spectrum.one_eq

end SQDSaddlePrecond

/-! ### 6. Non-Vacuity Witness on Non-Diagonal $2 \times 2$ Matrices -/

section NonVacuityWitness

/-- Joint non-vacuity witness on `Fin 2`: constructs a symmetric positive-definite matrix `H` with
nonzero off-diagonal entries, a proximal off-diagonal regularization `offDiagProxMatrix H 2`, a
nontrivial active/dropped Schur complement pair, and a preconditioned $4 \times 4$ symmetric
quasi-definite saddle-point system satisfying all hypotheses and spectral enclosures. -/
theorem exists_sqd_preconditioner_nonvacuity_witness :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (Bset : Set (Fin 2)) (Iset : Set Bset)
      (_ : Fintype Bset) (_ : DecidableEq Bset) (_ : DecidablePred (· ∈ Iset)),
      let Hsub := prinSubmatrix H Bset; let B := colSubmatrix A Bset
      H 0 1 ≠ 0 ∧ H.PosDef ∧ (offDiagProxMatrix H 2).PosDef ∧
      (∀ μ ∈ spectrum ℝ ((approxSchurDropped A Bset Hsub.diag Iset 1)⁻¹ *
          approxSchurFull A Bset Hsub.diag 1),
        1 ≤ μ ∧ μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / 2)) ∧
      ∃ (_hne : Nonempty Bset) (hHt : (diagPart Hsub).PosDef)
          (hSt : (approxSchurDropped A Bset Hsub.diag Iset 1).PosDef),
        let Shat := B * (diagPart Hsub)⁻¹ * (Bᵀ) + 1
        let α_H := minRealEig (normPrimalMatrix Hsub (diagPart Hsub) hHt)
        let β_H := maxRealEig (normPrimalMatrix Hsub (diagPart Hsub) hHt)
        let β_NE := maxRealEig (normDualMatrix Shat
          (approxSchurDropped A Bset Hsub.diag Iset 1) hSt)
        ∀ μ ∈ spectrum ℝ ((sqdBlockPrecond (diagPart Hsub)
            (approxSchurDropped A Bset Hsub.diag Iset 1))⁻¹ *
            sqdSaddleMatrix Hsub B 1),
          μ ∈ Set.Icc (-β_H - Real.sqrt β_NE) (-α_H) ∪
            Set.Icc (1 / (1 + β_H)) (1 + Real.sqrt (β_NE - 1)) := by
  classical
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Bset : Set (Fin 2) := Set.univ; let Iset : Set Bset := ∅
  let Hsub := prinSubmatrix H Bset; let B := colSubmatrix A Bset
  have hH01 : H 0 1 ≠ 0 := by simp [H]
  have hH_symm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH_herm : H.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hH_row (i : Fin 2) : H.offDiagRowSum i = 1 := by
    fin_cases i <;> simp [H, Matrix.offDiagRowSum_def, Fin.univ_succ]
  have hH_pos : H.PosDef := by
    refine hH_herm.posDef_of_isStrictlyRowDiagDominant
      (fun i ↦ by fin_cases i <;> simp [H]) (fun i ↦ by rw [hH_row i]; fin_cases i <;> simp [H])
  have hProx_pos : (offDiagProxMatrix H 2).PosDef :=
    posDef_offDiagProxMatrix_of_offDiagRowSum_lt hH_symm fun i ↦ by rw [hH_row i]; norm_num
  have hHsub_pos : Hsub.PosDef := posDef_prinSubmatrix hH_pos Bset
  have hdH : ∀ i : Bset, 0 < Hsub.diag i := fun _ ↦ hHsub_pos.diag_pos
  have hdrop_bound : ∀ i : Bset, i ∉ Iset → (1 : ℝ) + ((1 : ℝ) / 1)⁻¹ ≤ Hsub.diag i := by
    intro i _; rcases i with ⟨i, _⟩; fin_cases i <;> norm_num [Hsub, prinSubmatrix, H]
  have hSchur_bound : ∀ μ ∈ spectrum ℝ
      ((approxSchurDropped A Bset Hsub.diag Iset 1)⁻¹ * approxSchurFull A Bset Hsub.diag 1),
      1 ≤ μ ∧ μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / 2) := fun μ hμ ↦ by
    have hb :=
      mem_spectrum_approxSchur_bounds A Bset hdH Iset zero_lt_one zero_lt_one hdrop_bound hμ
    rwa [show (1 : ℝ) / (1 + (1 : ℝ)⁻¹ ^ 2 * 1) = 1 / 2 by norm_num] at hb
  have hHt : (diagPart Hsub).PosDef := posDef_diagPart hHsub_pos
  have hSt : (approxSchurDropped A Bset Hsub.diag Iset 1).PosDef :=
    posDef_approxSchurDropped A Bset hdH Iset zero_lt_one
  have hdiag_inv : (diagPart Hsub)⁻¹ = Matrix.diagonal fun i ↦ (Hsub.diag i)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [diagPart_def, Matrix.diagonal_mul_diagonal,
      show (fun i : Bset ↦ Hsub.diag i * (Hsub.diag i)⁻¹) = fun _ ↦ 1 from
        funext fun i ↦ mul_inv_cancel₀ (hdH i).ne']
    exact Matrix.diagonal_one
  have hCle : (approxSchurDropped A Bset Hsub.diag Iset 1 - 1).PosSemidef := by
    simpa only [inv_one, one_smul] using posSemidef_approxSchurDropped_sub_reg A Bset hdH Iset 1
  have hSt_le : (B * (diagPart Hsub)⁻¹ * (Bᵀ) + 1 -
      approxSchurDropped A Bset Hsub.diag Iset 1).PosSemidef := by
    rw [show B * (diagPart Hsub)⁻¹ * (Bᵀ) + 1 = approxSchurFull A Bset Hsub.diag 1 by
      rw [approxSchurFull_def, hdiag_inv]; simp only [inv_one, one_smul]; rfl]
    exact posSemidef_approxSchurFull_sub_dropped A Bset hdH Iset 1
  refine ⟨H, A, Bset, Iset, inferInstance, inferInstance, inferInstance,
    hH01, hH_pos, hProx_pos, hSchur_bound, ⟨⟨0, trivial⟩⟩, hHt, hSt,
    (bergamaschi_sqd_precond_spectrum_enclosure hHsub_pos hHt Matrix.PosDef.one hSt
      hCle hSt_le (normPrimalMatrix_diagPart_eig_bounds hHsub_pos hHt rfl).2.2).2.2⟩

end NonVacuityWitness

end Papers.arxiv_2201_10211
