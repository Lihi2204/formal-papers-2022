module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Joshua Miller,
   Jean-Baptiste Jeannin, "Formalization of Asymptotic Convergence for Stationary Iterative
   Methods", arXiv:2202.05587v3, https://arxiv.org/abs/2202.05587v3. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05587.IterativeConvergence
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

/-!
# Jacobi Iteration and 1D Finite-Difference Dirichlet Laplacian Example

This module formalizes Sections 2 and 6.2 of Tekriwal, Miller, and Jeannin (`arXiv:2202.05587v3`),
covering the general Jacobi splitting and asymptotic convergence criterion, the 1D finite-difference
Dirichlet Laplacian instantiation, the full elimination of the paper's `Hypothesis Lambda_eq` via
exact DST-I spectral diagonalization (`Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal`),
explicit counterexamples and repaired forms for two source sign mismatches, and a non-vacuity
witness on the benchmark `3 × 3` system.

## Main declarations

- **General Jacobi splitting and convergence**: `jacobiA1`, `jacobiA1_def`, `jacobiA1_apply`,
  `jacobiA2`, `jacobiA2_def`, `jacobiA2_apply`, `jacobiA1_add_jacobiA2`, `jacobiA1_isUnit_iff`,
  `jacobiA1_inv_eq_diagonal`, `jacobiIterMatrix_eq_jacobiMatrix`, `jacobiIterMatrix_eq_one_sub`,
  `jacobi_iterSeq_succ_apply`, `jacobi_iter_convergence`, `jacobi_iter_convergence_eigenvalue`.
- **Negated 1D Dirichlet Laplacian splitting and `sMatJ`**: `ahNeg`, `ahNeg_def`, `ahNeg_apply`,
  `jacobiExA1`, `jacobiExA1_def`, `jacobiExA1_apply`, `jacobiExA1_eq_smul_one`, `jacobiExA2`,
  `jacobiExA2_def`, `jacobiExA2_apply`, `jacobiExA1_add_jacobiExA2`, `invmx_A1_J`,
  `invmx_A1_J_of_pos`, `invmx_A1_mul_A1_1`, `isUnit_jacobiExA1`, `A1_invertible`, `sMatJ`,
  `S_mat_J_def`, `S_mat_J_apply`, `S_mat_simp_repaired`, `S_mat_J_eq_one_sub_smul`,
  `S_mat_J_apply_ne_zero`, `S_mat_J_eq_one_add_smul_neg`, `S_mat_simp_counterexample`,
  `not_S_mat_simp_literal`.
- **Spectral analysis and elimination of `Hypothesis Lambda_eq`**: `lambdaAh`, `lambdaAh_def`,
  `lambdaJ`, `lambdaJ_def`, `lambdaJ_eq_cos`, `lambda_simp`, `eig_less_than_1_all`,
  `eig_less_than_1`, `S_mat_J_isSimilar_diagonal`, `S_mat_J_mulVec_discreteSineMode`,
  `hasEigenvalue_S_mat_J_iff`, `lambda_J_is_an_eigenvalue_general`, `lambda_J_is_an_eigenvalue`,
  `spectralRadius_S_mat_J_lt_one`, `forall_cMod_lambda_S_mat_J_lt_one`.
- **Jacobi convergence on the 1D Dirichlet Laplacian and non-vacuity**:
  `jacobi_converges_neg_rhs_general`, `jacobi_converges_neg_rhs`,
  `jacobi_converges_literal_false_of_ne_zero`, `jacobi_converges_counterexample`,
  `jacobi_converges_general`, `jacobi_converges`, `jacobi_ah_nonvacuous_witness`.

## Source correspondence

- `arXiv:2202.05587v3`, Section 2 (`samplepaper.tex:110-112, 213`) and Section 6.2
  (`samplepaper.tex:948-1001`):
  - General Jacobi splitting `M = D`, `N = L + U` and `S_J = I - D⁻¹ A` (`samplepaper.tex:110-112,
    213`): `jacobiA1`, `jacobiA2`, `jacobiA1_add_jacobiA2`, `jacobiA1_isUnit_iff`,
    `jacobiIterMatrix_eq_jacobiMatrix`, `jacobiIterMatrix_eq_one_sub`, `jacobi_iterSeq_succ_apply`,
    `jacobi_iter_convergence`, `jacobi_iter_convergence_eigenvalue`.
  - Negated 1D Dirichlet Laplacian `A_J = -A_h` (Eq. (24) at `samplepaper.tex:901-927`, Section 6.2
    at `samplepaper.tex:949, 985`) and splitting `(M_J, N_J)`: `ahNeg`, `jacobiExA1`, `jacobiExA2`,
    `invmx_A1_J`, `invmx_A1_mul_A1_1`, `A1_invertible`, `sMatJ`, `S_mat_simp_repaired`.
  - Displayed eigenvalue modulus formula (`samplepaper.tex:984-987`) and `eig_less_than_1`
    (`samplepaper.tex:980-981`): `lambdaAh`, `lambdaJ`, `lambdaJ_eq_cos`, `lambda_simp`,
    `eig_less_than_1`, `eig_less_than_1_all`.
  - Elimination of `Hypothesis Lambda_eq` (`samplepaper.tex:997-999`): `hasEigenvalue_S_mat_J_iff`,
    `lambda_J_is_an_eigenvalue_general`, `lambda_J_is_an_eigenvalue`,
    `spectralRadius_S_mat_J_lt_one`, `forall_cMod_lambda_S_mat_J_lt_one`.
  - Repaired and unnegated versions of `Jacobi_converges` (`samplepaper.tex:973-976`):
    `jacobi_converges_neg_rhs_general`, `jacobi_converges_neg_rhs`, `jacobi_converges_general`,
    `jacobi_converges`, and `jacobi_ah_nonvacuous_witness`.

## Formalization Notes

- **`S_mat_simp` sign mismatch (Section 6.2 / companion Coq development, omitted from printed
  `arXiv:2202.05587v3` text)**:
  The companion Coq lemma writes `S_mat_J n h = RtoCMat (1 - (A1_J n h)⁻¹ * Ah n h)` using the
  unnegated matrix `Ah n h` (`Matrix.dirichletLaplacian1D (n + 1) h`), whereas `A1_J` and `A2_J`
  split `-Ah n h`. At `n = 2`, `h = 1`, `(sMatJ 2 1) 0 0 = 0` while the literal RHS `(0, 0)`
  entry equals `2`. Formalized in `S_mat_simp_counterexample` (`not_S_mat_simp_literal`) and
  repaired in `S_mat_simp_repaired`.
- **`Jacobi_converges` RHS sign mismatch (Section 6.2, `samplepaper.tex:973-976`)**:
  The source statement pairs the negated splitting `(M_J 2 h, N_J 2 h)` of `-Ah 2 h` with the
  unnegated RHS `+b` while asserting convergence to `x = (Ah 2 h)⁻¹ *ᵥ b`. Because the iteration
  solves `(-Ah 2 h) *ᵥ y = b`, its iterates converge to `-x`, leaving `vecNorm (x_m - x) →
  2 * vecNorm x > 0` whenever `b ≠ 0`. Formalized in `jacobi_converges_counterexample`
  (`jacobi_converges_literal_false_of_ne_zero`) and repaired in `jacobi_converges_neg_rhs`
  (negated RHS `-b`) and `jacobi_converges` (positive Laplacian splitting with `+b`).
-/

public section

namespace Papers.arxiv_2202_05587

open Filter
open scoped Matrix Topology

private lemma matrix_inv_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M) :
    (-M)⁻¹ = -M⁻¹ := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  refine Matrix.inv_eq_right_inv ?_
  rw [neg_mul_neg, Matrix.mul_nonsing_inv M hdet]

private lemma rToCMat_diagonal {n : ℕ} (d : Fin n → ℝ) :
    RtoCMat (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [RtoCMat_apply]
  · simp [hij, RtoCMat_apply]

private lemma hasEigenvalue_diagonal_iff {n : ℕ} (d : Fin n → ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.diagonal d).mulVecLin μ ↔ ∃ i : Fin n, μ = d i := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv.2
    have hmul : Matrix.diagonal d *ᵥ v = μ • v := by
      simpa [Matrix.mulVecLin_apply] using hv.apply_eq_smul
    have hcoord := congr_fun hmul i
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    exact ⟨i, (mul_right_cancel₀ hi hcoord).symm⟩
  · rintro ⟨i, rfl⟩
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨eVec i, ?_, eVec_ne_zero i⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    ext j
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, eVec_apply]
    split_ifs with hji
    · subst hji; rfl
    · simp

/-! ### 1. General Jacobi Splitting and Convergence -/

section GeneralJacobi

/-- Diagonal part `A_1 = D` of a real square matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`
for the Jacobi splitting `A = jacobiA1 A + jacobiA2 A`. -/
def jacobiA1 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  A.diagPart

/-- Definitional unfolding of `jacobiA1`. -/
theorem jacobiA1_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    jacobiA1 A = A.diagPart := by rfl

/-- Entrywise formula for `jacobiA1`. -/
@[simp, grind =]
theorem jacobiA1_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    jacobiA1 A i j = if i = j then A i j else 0 := by
  rw [jacobiA1_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Off-diagonal remainder `A_2 = A - D` of a real square matrix
`A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` for the Jacobi splitting
`A = jacobiA1 A + jacobiA2 A`. -/
def jacobiA2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  A - A.diagPart

/-- Definitional unfolding of `jacobiA2`. -/
theorem jacobiA2_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    jacobiA2 A = A - A.diagPart := by rfl

/-- Entrywise formula for `jacobiA2`: `0` on the diagonal and `A i j` off the diagonal. -/
@[simp, grind =]
theorem jacobiA2_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    jacobiA2 A i j = if i = j then 0 else A i j := by
  rw [jacobiA2_def, Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Additive splitting identity `jacobiA1 A + jacobiA2 A = A`. -/
theorem jacobiA1_add_jacobiA2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    jacobiA1 A + jacobiA2 A = A := by
  rw [jacobiA1_def, jacobiA2_def, add_sub_cancel]

/-- Invertibility criterion for the Jacobi diagonal preconditioner `jacobiA1 A`. -/
theorem jacobiA1_isUnit_iff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsUnit (jacobiA1 A) ↔ ∀ i : Fin (n + 1), A i i ≠ 0 := by
  rw [jacobiA1_def, Matrix.isUnit_diagPart_iff]

/-- Explicit inverse of `jacobiA1 A` as a diagonal matrix when every diagonal entry of `A` is
nonzero. -/
theorem jacobiA1_inv_eq_diagonal {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) :
    (jacobiA1 A)⁻¹ = Matrix.diagonal (fun i : Fin (n + 1) ↦ (A i i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [jacobiA1_def, Matrix.diagPart_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hdiag i)]
  · simp [hij]

/-- Identification of the Jacobi splitting iteration matrix `-(jacobiA1 A)⁻¹ * jacobiA2 A` with
`A.jacobiMatrix`. -/
theorem jacobiIterMatrix_eq_jacobiMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    -(jacobiA1 A)⁻¹ * jacobiA2 A = A.jacobiMatrix := by
  rw [jacobiA1_def, jacobiA2_def, Matrix.jacobiMatrix_def, neg_mul, ← Matrix.mul_neg, neg_sub]

/-- Identity `-(jacobiA1 A)⁻¹ * jacobiA2 A = 1 - (jacobiA1 A)⁻¹ * A` when every diagonal entry
of `A` is nonzero. -/
theorem jacobiIterMatrix_eq_one_sub {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) :
    -(jacobiA1 A)⁻¹ * jacobiA2 A = 1 - (jacobiA1 A)⁻¹ * A := by
  have hunit : IsUnit (jacobiA1 A) := (jacobiA1_isUnit_iff A).mpr hdiag
  have hdet : IsUnit (jacobiA1 A).det := (jacobiA1 A).isUnit_iff_isUnit_det.mp hunit
  calc
    -(jacobiA1 A)⁻¹ * jacobiA2 A
        = -(jacobiA1 A)⁻¹ * (A - jacobiA1 A) := by rw [jacobiA2_def, jacobiA1_def]
    _ = -((jacobiA1 A)⁻¹ * A) + (jacobiA1 A)⁻¹ * jacobiA1 A := by
        rw [Matrix.mul_sub, neg_mul, neg_mul, sub_neg_eq_add]
    _ = -((jacobiA1 A)⁻¹ * A) + 1 := by rw [Matrix.nonsing_inv_mul (jacobiA1 A) hdet]
    _ = 1 - (jacobiA1 A)⁻¹ * A := by rw [sub_eq_add_neg]; abel

/-- Componentwise Jacobi update formula:
`(x_{m + 1})_i = (b_i - ∑_{j ≠ i} A_{ij} (x_m)_j) / A_{ii}` when all diagonal entries are
nonzero. -/
theorem jacobi_iterSeq_succ_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b x0 : Fin (n + 1) → ℝ) (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) (m : ℕ)
    (i : Fin (n + 1)) :
    iterSeq (m + 1) x0 b (jacobiA1 A) (jacobiA2 A) i =
      (b i - ∑ j ∈ Finset.univ.erase i, A i j * iterSeq m x0 b (jacobiA1 A) (jacobiA2 A) j) /
        A i i := by
  set y := iterSeq m x0 b (jacobiA1 A) (jacobiA2 A)
  rw [iterSeq_succ, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec,
    jacobiA1_inv_eq_diagonal A hdiag, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  have hsum : (∑ j : Fin (n + 1), jacobiA2 A i j * y j) =
      ∑ j ∈ Finset.univ.erase i, A i j * y j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ jacobiA2 A i j * y j) (Finset.mem_univ i)]
    have hii : jacobiA2 A i i * y i = 0 := by simp
    rw [hii, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [hne]
  change -((A i i)⁻¹ * (jacobiA2 A *ᵥ y) i) + (A i i)⁻¹ * b i =
    (b i - ∑ j ∈ Finset.univ.erase i, A i j * y j) / A i i
  rw [Matrix.mulVec, dotProduct, hsum]
  ring

/-- Necessary and sufficient spectral-radius condition for convergence of the Jacobi iterative
method on any nonsingular real matrix `A` with nonzero diagonal entries. -/
theorem jacobi_iter_convergence {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ) (hA : IsUnit A) (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) :
    let x := A⁻¹ *ᵥ b
    let S_J := RtoCMat (1 - (jacobiA1 A)⁻¹ * A)
    spectralRadius ℂ S_J < 1 ↔
      ∀ x0 : Fin (n + 1) → ℝ,
        Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiA1 A) (jacobiA2 A) - x))
          atTop (nhds 0) := by
  have hA1 : IsUnit (jacobiA1 A) := (jacobiA1_isUnit_iff A).mpr hdiag
  have hsplit : A = jacobiA1 A + jacobiA2 A := (jacobiA1_add_jacobiA2 A).symm
  have hS : RtoCMat (1 - (jacobiA1 A)⁻¹ * A) = RtoCMat (-((jacobiA1 A)⁻¹ * jacobiA2 A)) := by
    rw [← neg_mul, jacobiIterMatrix_eq_one_sub A hdiag]
  dsimp only
  rw [hS]
  exact iter_convergence_spectralRadius A b (jacobiA1 A) (jacobiA2 A) hA hA1 hsplit

/-- Necessary and sufficient eigenvalue-modulus condition for convergence of the Jacobi iterative
method on any nonsingular real matrix `A` with nonzero diagonal entries. -/
theorem jacobi_iter_convergence_eigenvalue {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ) (hA : IsUnit A) (hdiag : ∀ i : Fin (n + 1), A i i ≠ 0) :
    let x := A⁻¹ *ᵥ b
    let S_J := RtoCMat (1 - (jacobiA1 A)⁻¹ * A)
    (∀ μ : ℂ, Module.End.HasEigenvalue S_J.mulVecLin μ → cMod μ < 1) ↔
      ∀ x0 : Fin (n + 1) → ℝ,
        Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiA1 A) (jacobiA2 A) - x))
          atTop (nhds 0) := by
  dsimp only
  exact (spectralRadius_lt_one_iff_forall_hasEigenvalue _).symm.trans
    (jacobi_iter_convergence A b hA hdiag)

end GeneralJacobi

/-! ### 2. Negated 1D Dirichlet Laplacian Splitting and `sMatJ` -/

section DirichletLaplacianSplitting

/-- Negated 1D finite-difference Dirichlet Laplacian `A_J = -dirichletLaplacian1D (n + 1) h`,
having `-2 / h²` on the main diagonal and `1 / h²` on the first sub- and super-diagonals. -/
noncomputable def ahNeg (n : ℕ) (h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  -(Matrix.dirichletLaplacian1D (n + 1) h)

/-- Definitional unfolding of `ahNeg`. -/
theorem ahNeg_def (n : ℕ) (h : ℝ) :
    ahNeg n h = -(Matrix.dirichletLaplacian1D (n + 1) h) := by rfl

/-- Entrywise formula for `ahNeg`. -/
@[simp, grind =]
theorem ahNeg_apply (n : ℕ) (h : ℝ) (i j : Fin (n + 1)) :
    ahNeg n h i j = -((1 / h ^ 2) * Matrix.poissonTridiag (n + 1) i j) := by
  rw [ahNeg_def, Matrix.neg_apply, Matrix.dirichletLaplacian1D_apply]

/-- Diagonal Jacobi matrix `A1_J = jacobiA1 (ahNeg n h)` for the negated 1D Dirichlet
Laplacian. -/
noncomputable def jacobiExA1 (n : ℕ) (h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  jacobiA1 (ahNeg n h)

/-- Definitional unfolding of `jacobiExA1`. -/
theorem jacobiExA1_def (n : ℕ) (h : ℝ) :
    jacobiExA1 n h = jacobiA1 (ahNeg n h) := by rfl

/-- Entrywise formula for `jacobiExA1`. -/
@[simp, grind =]
theorem jacobiExA1_apply (n : ℕ) (h : ℝ) (i j : Fin (n + 1)) :
    jacobiExA1 n h i j = if i = j then -(2 / h ^ 2) else 0 := by
  rw [jacobiExA1_def, jacobiA1_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ahNeg_apply, Matrix.poissonTridiag_apply]
    ring
  · simp [hij]

/-- Scalar-identity representation `jacobiExA1 n h = (-(2 / h ^ 2)) • 1`. -/
theorem jacobiExA1_eq_smul_one (n : ℕ) (h : ℝ) :
    jacobiExA1 n h = (-(2 / h ^ 2)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Off-diagonal Jacobi matrix `A2_J = jacobiA2 (ahNeg n h)` for the negated 1D Dirichlet
Laplacian. -/
noncomputable def jacobiExA2 (n : ℕ) (h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  jacobiA2 (ahNeg n h)

/-- Definitional unfolding of `jacobiExA2`. -/
theorem jacobiExA2_def (n : ℕ) (h : ℝ) :
    jacobiExA2 n h = jacobiA2 (ahNeg n h) := by rfl

/-- Entrywise formula for `jacobiExA2`. -/
@[simp, grind =]
theorem jacobiExA2_apply (n : ℕ) (h : ℝ) (i j : Fin (n + 1)) :
    jacobiExA2 n h i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 / h ^ 2 else 0 := by
  rw [jacobiExA2_def, jacobiA2_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hval : i.1 ≠ j.1 := fun hval ↦ hij (Fin.ext hval)
    simp only [hij, ↓reduceIte, ahNeg_apply, Matrix.poissonTridiag_apply, hval]
    split_ifs <;> ring

/-- Additive splitting identity `jacobiExA1 n h + jacobiExA2 n h = ahNeg n h`. -/
theorem jacobiExA1_add_jacobiExA2 (n : ℕ) (h : ℝ) :
    jacobiExA1 n h + jacobiExA2 n h = ahNeg n h := by
  rw [jacobiExA1_def, jacobiExA2_def, jacobiA1_add_jacobiA2]

/-- Explicit inverse `(jacobiExA1 n h)⁻¹ = (-(h ^ 2 / 2)) • 1` for every `h ≠ 0`. -/
theorem invmx_A1_J (n : ℕ) (h : ℝ) (hh : h ≠ 0) :
    (jacobiExA1 n h)⁻¹ =
      (-(h ^ 2 / 2)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [jacobiExA1_eq_smul_one, smul_mul_smul_comm, Matrix.one_mul]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hcoeff : -(2 / h ^ 2) * -(h ^ 2 / 2) = 1 := by field_simp
  rw [hcoeff, one_smul]

/-- Explicit inverse `(jacobiExA1 n h)⁻¹ = (-(h ^ 2 / 2)) • 1` for `0 < h`. -/
theorem invmx_A1_J_of_pos (n : ℕ) (h : ℝ) (hh : 0 < h) :
    (jacobiExA1 n h)⁻¹ =
      (-(h ^ 2 / 2)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  invmx_A1_J n h hh.ne'

/-- Right-inverse identity `jacobiExA1 n h * (jacobiExA1 n h)⁻¹ = 1` for `h ≠ 0`. -/
theorem invmx_A1_mul_A1_1 (n : ℕ) (h : ℝ) (hh : h ≠ 0) :
    jacobiExA1 n h * (jacobiExA1 n h)⁻¹ = 1 := by
  rw [invmx_A1_J n h hh, jacobiExA1_eq_smul_one, smul_mul_smul_comm, Matrix.one_mul]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hcoeff : -(2 / h ^ 2) * -(h ^ 2 / 2) = 1 := by field_simp
  rw [hcoeff, one_smul]

/-- Invertibility of `jacobiExA1 n h` for `h ≠ 0`. -/
theorem isUnit_jacobiExA1 (n : ℕ) (h : ℝ) (hh : h ≠ 0) : IsUnit (jacobiExA1 n h) := by
  refine ⟨⟨jacobiExA1 n h, (jacobiExA1 n h)⁻¹, invmx_A1_mul_A1_1 n h hh, ?_⟩, rfl⟩
  rw [invmx_A1_J n h hh, jacobiExA1_eq_smul_one, smul_mul_smul_comm, Matrix.one_mul]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hcoeff : -(h ^ 2 / 2) * -(2 / h ^ 2) = 1 := by field_simp
  rw [hcoeff, one_smul]

/-- Invertibility of `jacobiExA1 n h` for `0 < h`. -/
theorem A1_invertible (n : ℕ) (h : ℝ) (hh : 0 < h) : IsUnit (jacobiExA1 n h) :=
  isUnit_jacobiExA1 n h hh.ne'

/-- Complexified Jacobi iteration matrix `sMatJ n h = RtoCMat (-(A1_J n h)⁻¹ * A2_J n h)`
for the negated 1D finite-difference Dirichlet Laplacian. -/
noncomputable def sMatJ (n : ℕ) (h : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  RtoCMat (-(jacobiExA1 n h)⁻¹ * jacobiExA2 n h)

/-- Definitional unfolding of `sMatJ`. -/
theorem S_mat_J_def (n : ℕ) (h : ℝ) :
    sMatJ n h = RtoCMat (-(jacobiExA1 n h)⁻¹ * jacobiExA2 n h) := by rfl

/-- Entrywise formula for `sMatJ`. -/
@[simp, grind =]
theorem S_mat_J_apply (n : ℕ) (h : ℝ) (i j : Fin (n + 1)) :
    sMatJ n h i j = (((-(jacobiExA1 n h)⁻¹ * jacobiExA2 n h) i j : ℝ) : ℂ) := by
  rw [S_mat_J_def, RtoCMat_apply]

/-- Repaired simplification of `sMatJ` using `-dirichletLaplacian1D (n + 1) h`. -/
theorem S_mat_simp_repaired (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    sMatJ n h =
      RtoCMat (1 - (jacobiExA1 n h)⁻¹ * (-Matrix.dirichletLaplacian1D (n + 1) h)) := by
  have hdiag : ∀ i : Fin (n + 1), ahNeg n h i i ≠ 0 := by
    intro i
    simp only [ahNeg_apply, Matrix.poissonTridiag_apply, ↓reduceIte]
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    exact neg_ne_zero.mpr (by positivity)
  rw [S_mat_J_def, jacobiExA1_def, jacobiExA2_def, jacobiIterMatrix_eq_one_sub (ahNeg n h) hdiag,
    ahNeg_def]

/-- Simplified scaled-Laplacian form `sMatJ n h = RtoCMat (1 - (h ^ 2 / 2) • L_{n + 1, h})`
for `h ≠ 0`. -/
theorem S_mat_J_eq_one_sub_smul (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    sMatJ n h = RtoCMat (1 - (h ^ 2 / 2) • Matrix.dirichletLaplacian1D (n + 1) h) := by
  rw [S_mat_simp_repaired n hh, invmx_A1_J n h hh, neg_smul, neg_mul_neg, smul_mul_assoc,
    Matrix.one_mul]

/-- Explicit tridiagonal entry formula for `sMatJ n h` when `h ≠ 0`: `1 / 2` on the first
sub- and super-diagonals and `0` elsewhere. -/
theorem S_mat_J_apply_ne_zero (n : ℕ) {h : ℝ} (hh : h ≠ 0) (i j : Fin (n + 1)) :
    sMatJ n h i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (1 / 2 : ℂ) else 0 := by
  rw [S_mat_J_eq_one_sub_smul n hh, RtoCMat_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, smul_eq_mul]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  by_cases hij : i = j
  · subst hij
    have hnot : ¬ (i.1 + 1 = i.1 ∨ i.1 + 1 = i.1) := by omega
    simp only [↓reduceIte, hnot]
    have h0 : 1 - h ^ 2 / 2 * (1 / h ^ 2 * 2) = 0 := by field_simp; ring
    rw [h0, Complex.ofReal_zero]
  · have hval : i.1 ≠ j.1 := fun hval ↦ hij (Fin.ext hval)
    simp only [hij, ↓reduceIte, hval, zero_sub]
    split_ifs
    · have hhalf : -(h ^ 2 / 2 * (1 / h ^ 2 * -1)) = 1 / 2 := by field_simp
      rw [hhalf]
      push_cast
      rfl
    · simp

/-- Simplified negated-Laplacian form
`sMatJ n h = RtoCMat (1 + (h ^ 2 / 2) • (-L_{n + 1, h}))` for `h ≠ 0`. -/
theorem S_mat_J_eq_one_add_smul_neg (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    sMatJ n h = RtoCMat (1 + (h ^ 2 / 2) • (-Matrix.dirichletLaplacian1D (n + 1) h)) := by
  rw [S_mat_J_eq_one_sub_smul n hh, smul_neg, sub_eq_add_neg]

/-- Entry `(0, 0)` witness for the sign mismatch in the unnegated form of `S_mat_simp`:
for every `n : ℕ` and `h ≠ 0`, `sMatJ n h` differs from
`RtoCMat (1 - (jacobiExA1 n h)⁻¹ * Matrix.dirichletLaplacian1D (n + 1) h)` at `(0, 0)`. -/
theorem not_S_mat_simp_literal (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    sMatJ n h ≠
      RtoCMat (1 - (jacobiExA1 n h)⁻¹ * Matrix.dirichletLaplacian1D (n + 1) h) := by
  have hlhs : (sMatJ n h) 0 0 = 0 := by
    rw [S_mat_J_apply_ne_zero n hh 0 0]
    simp
  have hrhs :
      RtoCMat (1 - (jacobiExA1 n h)⁻¹ * Matrix.dirichletLaplacian1D (n + 1) h) 0 0 = 2 := by
    rw [invmx_A1_J n h hh, neg_smul, neg_mul, smul_mul_assoc, Matrix.one_mul, sub_neg_eq_add,
      RtoCMat_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    simp only [↓reduceIte, smul_eq_mul]
    have h2 : 1 + h ^ 2 / 2 * (1 / h ^ 2 * 2) = 2 := by field_simp; ring
    rw [h2]
    norm_num
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ ↦ M 0 0) heq
  rw [hlhs, hrhs] at h00
  norm_num at h00

/-- Concrete `n = 2`, `h = 1` counterexample falsifying the literal unnegated `S_mat_simp`
identity: `(sMatJ 2 1) 0 0 = 0`, whereas the unnegated expression has `(0, 0)` entry `2`. -/
theorem S_mat_simp_counterexample :
    (sMatJ 2 1) 0 0 = 0 ∧
      RtoCMat (1 - (jacobiExA1 2 1)⁻¹ * Matrix.dirichletLaplacian1D 3 1) 0 0 = 2 ∧
      sMatJ 2 1 ≠
        RtoCMat (1 - (jacobiExA1 2 1)⁻¹ * Matrix.dirichletLaplacian1D 3 1) := by
  have hlhs : (sMatJ 2 1) 0 0 = 0 := by
    rw [S_mat_J_apply_ne_zero 2 one_ne_zero 0 0]
    simp
  have hrhs :
      RtoCMat (1 - (jacobiExA1 2 1)⁻¹ * Matrix.dirichletLaplacian1D 3 1) 0 0 = 2 := by
    rw [invmx_A1_J 2 1 one_ne_zero, neg_smul, neg_mul, smul_mul_assoc, Matrix.one_mul,
      sub_neg_eq_add, RtoCMat_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
    simp only [↓reduceIte, one_pow, div_one, one_mul, smul_eq_mul]
    norm_num
  exact ⟨hlhs, hrhs, not_S_mat_simp_literal 2 one_ne_zero⟩

end DirichletLaplacianSplitting

/-! ### 3. Spectral Analysis of `sMatJ` and Elimination of `Hypothesis Lambda_eq` -/

section SpectralAnalysis

/-- Analytical `m`-th eigenvalue `-(2 / h²) * (1 - cos((m + 1) π / (n + 2)))` of the negated
`(n + 1) × (n + 1)` 1D finite-difference Dirichlet Laplacian `ahNeg n h`. -/
noncomputable def lambdaAh (m n : ℕ) (h : ℝ) : ℝ :=
  -(2 / h ^ 2) * (1 - Real.cos (((m + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2)))

/-- Definitional unfolding of `lambdaAh`. -/
theorem lambdaAh_def (m n : ℕ) (h : ℝ) :
    lambdaAh m n h =
      -(2 / h ^ 2) * (1 - Real.cos (((m + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2))) := by rfl

/-- Tridiagonal eigenvalue formula `lambdaJ m n h` for `sMatJ n h` with diagonal entry
`1 + (h² / 2) * (-2 / h²)` and off-diagonal entries `(h² / 2) * (1 / h²)`. -/
noncomputable def lambdaJ (m n : ℕ) (h : ℝ) : ℂ :=
  ((1 + (h ^ 2 / 2) * (-(2 / h ^ 2)) +
      2 * Real.sqrt ((h ^ 2 / 2 * (1 / h ^ 2)) * (h ^ 2 / 2 * (1 / h ^ 2))) *
        Real.cos (((m + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2)) : ℝ) : ℂ)

/-- Definitional unfolding of `lambdaJ`. -/
theorem lambdaJ_def (m n : ℕ) (h : ℝ) :
    lambdaJ m n h =
      ((1 + (h ^ 2 / 2) * (-(2 / h ^ 2)) +
          2 * Real.sqrt ((h ^ 2 / 2 * (1 / h ^ 2)) * (h ^ 2 / 2 * (1 / h ^ 2))) *
            Real.cos (((m + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2)) : ℝ) : ℂ) := by rfl

/-- Cosine simplification of `lambdaJ`: for all `h ≠ 0`,
`lambdaJ m n h = (Real.cos (((m + 1) π) / (n + 2)) : ℂ)`. -/
theorem lambdaJ_eq_cos (m n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    lambdaJ m n h = (Real.cos (((m + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2)) : ℂ) := by
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hdiag : (1 : ℝ) + (h ^ 2 / 2) * (-(2 / h ^ 2)) = 0 := by field_simp; ring
  have hoff : h ^ 2 / 2 * (1 / h ^ 2) = 1 / 2 := by field_simp
  rw [lambdaJ_def, hdiag, zero_add, hoff, Real.sqrt_mul_self (by norm_num)]
  congr 1
  ring

/-- Real-part identity `(lambdaJ m n h).re = 1 + (h ^ 2 / 2) * lambdaAh m n h` for all `m n : ℕ`
and `0 < h` (generalizing the source's redundant `0 < n` guard, since `n + 2 ≠ 0` already holds for
all `n : ℕ`). -/
theorem lambda_simp (m n : ℕ) (h : ℝ) (hh : 0 < h) :
    (lambdaJ m n h).re = 1 + (h ^ 2 / 2) * lambdaAh m n h := by
  rw [lambdaJ_eq_cos m n hh.ne', Complex.ofReal_re, lambdaAh_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  field_simp
  ring

/-- Strict eigenvalue modulus bound `cMod (lambdaJ i.1 n h) < 1` for all `n : ℕ` and `h ≠ 0`. -/
theorem eig_less_than_1_all {n : ℕ} (i : Fin (n + 1)) {h : ℝ} (hh : h ≠ 0) :
    cMod (lambdaJ i.1 n h) < 1 := by
  let θ : ℝ := ((i.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2)
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hi : (i.1 : ℝ) + 1 < (n : ℝ) + 2 := by
      have : (i.1 : ℕ) < n + 1 := i.isLt
      exact_mod_cast Nat.succ_lt_succ this
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hcos_sq : Real.cos θ ^ 2 < 1 := by
    linarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_pos]
  have hcos_abs : |Real.cos θ| < 1 := by
    nlinarith [abs_nonneg (Real.cos θ), sq_abs (Real.cos θ)]
  rw [lambdaJ_eq_cos i.1 n hh, cMod_ofReal]
  exact hcos_abs

/-- Strict eigenvalue modulus bound `cMod (lambdaJ i.1 n h) < 1` for all `n : ℕ` and `0 < h`
(generalizing the source's redundant `0 < n` guard, since `Fin (n + 1)` already indexes at least
one interior point). -/
theorem eig_less_than_1 {n : ℕ} (i : Fin (n + 1)) (h : ℝ) (hh : 0 < h) :
    cMod (lambdaJ i.1 n h) < 1 :=
  eig_less_than_1_all i hh.ne'

/-- Exact DST-I similarity relating `sMatJ n h` to `Matrix.diagonal (fun i ↦ lambdaJ i.1 n h)`
for every `h ≠ 0`. -/
theorem S_mat_J_isSimilar_diagonal {n : ℕ} {h : ℝ} (hh : h ≠ 0) :
    Matrix.IsSimilar (Matrix.diagonal (fun i : Fin (n + 1) ↦ lambdaJ i.1 n h)) (sMatJ n h) := by
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.dstOneMatrix (n + 1)
  let d : Fin (n + 1) → ℝ := fun i ↦ Real.cos (((i.1 + 1 : ℝ) * Real.pi) / ((n : ℝ) + 2))
  have hQQ : Q * Q = 1 := Matrix.dstOneMatrix_mul_self (n + 1)
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hreal_diag :
      1 - (h ^ 2 / 2) • Matrix.diagonal (fun k : Fin (n + 1) ↦
          (1 / h ^ 2) * Matrix.poissonTridiagEig (n + 1) k) =
        Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul, Matrix.poissonTridiagEig_eq_two_sub_two_cos, d]
      have hn_eq : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      rw [hn_eq]
      field_simp
      ring
    · simp [hij]
  have hreal_sim :
      Q * Matrix.diagonal d * Q = 1 - (h ^ 2 / 2) • Matrix.dirichletLaplacian1D (n + 1) h := by
    rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
    change Q * Matrix.diagonal d * Q =
      1 - (h ^ 2 / 2) • (Q * Matrix.diagonal (fun k ↦
        (1 / h ^ 2) * Matrix.poissonTridiagEig (n + 1) k) * Q)
    rw [← hreal_diag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ,
      mul_smul_comm, smul_mul_assoc]
  have hS_eq :
      RtoCMat Q * Matrix.diagonal (fun i : Fin (n + 1) ↦ lambdaJ i.1 n h) * RtoCMat Q =
        sMatJ n h := by
    have hd : Matrix.diagonal (fun i : Fin (n + 1) ↦ lambdaJ i.1 n h) =
        RtoCMat (Matrix.diagonal d) := by
      rw [rToCMat_diagonal]
      refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
      exact lambdaJ_eq_cos i.1 n hh
    rw [hd, ← RtoCMat_mul, ← RtoCMat_mul, hreal_sim, ← S_mat_J_eq_one_sub_smul n hh]
  let QC : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ :=
    { val := RtoCMat Q
      inv := RtoCMat Q
      val_inv := by rw [← RtoCMat_mul, hQQ, RtoCMat_one]
      inv_val := by rw [← RtoCMat_mul, hQQ, RtoCMat_one] }
  exact ⟨QC, hS_eq⟩

/-- Direct discrete sine eigenvector identity:
`sMatJ n h *ᵥ RtoCVec (Matrix.discreteSineMode (n + 1) i) =
lambdaJ i.1 n h • RtoCVec (Matrix.discreteSineMode (n + 1) i)` for `h ≠ 0`. -/
theorem S_mat_J_mulVec_discreteSineMode {n : ℕ} {h : ℝ} (hh : h ≠ 0) (i : Fin (n + 1)) :
    sMatJ n h *ᵥ RtoCVec (Matrix.discreteSineMode (n + 1) i) =
      lambdaJ i.1 n h • RtoCVec (Matrix.discreteSineMode (n + 1) i) := by
  rw [S_mat_J_eq_one_sub_smul n hh, ← RtoCVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  have hlap : Matrix.dirichletLaplacian1D (n + 1) h *ᵥ Matrix.discreteSineMode (n + 1) i =
      ((1 / h ^ 2) * Matrix.poissonTridiagEig (n + 1) i) •
        Matrix.discreteSineMode (n + 1) i := by
    rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec,
      Matrix.mulVec_poissonTridiag_discreteSineMode, ← Matrix.poissonTridiagEig_def, smul_smul]
  rw [hlap, smul_smul]
  nth_rw 1 [← one_smul ℝ (Matrix.discreteSineMode (n + 1) i)]
  rw [← sub_smul, lambdaJ_eq_cos i.1 n hh, RtoCVec_smul]
  congr 1
  rw [Complex.ofReal_inj, Matrix.poissonTridiagEig_eq_two_sub_two_cos]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hn_eq : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hn_eq]
  field_simp
  ring

/-- Complete spectral characterization of `sMatJ n h` for `h ≠ 0`, eliminating `Hypothesis
Lambda_eq`: `μ : ℂ` is an eigenvalue of `(sMatJ n h).mulVecLin` if and only if
`μ = lambdaJ i.1 n h` for some `i : Fin (n + 1)`. -/
theorem hasEigenvalue_S_mat_J_iff {n : ℕ} {h : ℝ} (hh : h ≠ 0) (μ : ℂ) :
    Module.End.HasEigenvalue (sMatJ n h).mulVecLin μ ↔
      ∃ i : Fin (n + 1), μ = lambdaJ i.1 n h := by
  rw [← (S_mat_J_isSimilar_diagonal hh).hasEigenvalue_iff μ]
  exact hasEigenvalue_diagonal_iff (fun i : Fin (n + 1) ↦ lambdaJ i.1 n h) μ

/-- Every `lambdaJ i.1 n h` is an eigenvalue of `(sMatJ n h).mulVecLin` for `0 < h`. -/
theorem lambda_J_is_an_eigenvalue_general {n : ℕ} (h : ℝ) (hh : 0 < h) (i : Fin (n + 1)) :
    Module.End.HasEigenvalue (sMatJ n h).mulVecLin (lambdaJ i.1 n h) :=
  (hasEigenvalue_S_mat_J_iff hh.ne' (lambdaJ i.1 n h)).mpr ⟨i, rfl⟩

/-- `3 × 3` specialization of `lambda_J_is_an_eigenvalue_general`: every `lambdaJ i.1 2 h` is an
eigenvalue of `(sMatJ 2 h).mulVecLin` for `0 < h`. -/
theorem lambda_J_is_an_eigenvalue (h : ℝ) (hh : 0 < h) (i : Fin 3) :
    Module.End.HasEigenvalue (sMatJ 2 h).mulVecLin (lambdaJ i.1 2 h) :=
  lambda_J_is_an_eigenvalue_general h hh i

/-- The spectral radius of `sMatJ n h` is strictly less than `1` for every `n : ℕ` and
`h ≠ 0`. -/
theorem spectralRadius_S_mat_J_lt_one {n : ℕ} {h : ℝ} (hh : h ≠ 0) :
    spectralRadius ℂ (sMatJ n h) < 1 := by
  rw [spectralRadius_lt_one_iff_forall_hasEigenvalue]
  intro μ hμ
  obtain ⟨i, rfl⟩ := (hasEigenvalue_S_mat_J_iff hh μ).mp hμ
  exact eig_less_than_1_all i hh

/-- Every Jordan-diagonal entry `lambda (sMatJ n h) i` has modulus strictly less than `1` for
every `n : ℕ` and `h ≠ 0`. -/
theorem forall_cMod_lambda_S_mat_J_lt_one {n : ℕ} {h : ℝ} (hh : h ≠ 0) :
    ∀ i : Fin (n + 1), cMod (lambda (sMatJ n h) i) < 1 := by
  rw [forall_cMod_lambda_lt_one_iff]
  intro μ hμ
  obtain ⟨i, rfl⟩ := (hasEigenvalue_S_mat_J_iff hh μ).mp hμ
  exact eig_less_than_1_all i hh

end SpectralAnalysis

/-! ### 4. Convergence of Jacobi Iteration on the 1D Dirichlet Laplacian -/

section ConvergenceAndWitnesses

private lemma ahNeg_isUnit {n : ℕ} {h : ℝ} (hh : h ≠ 0) : IsUnit (ahNeg n h) := by
  rw [ahNeg_def]
  exact (Matrix.posDef_dirichletLaplacian1D (n + 1) hh).isUnit.neg

private lemma rToCMat_one_sub_jacobiA1_inv_mul_dirichletLaplacian1D (n : ℕ) {h : ℝ} (hh : h ≠ 0) :
    RtoCMat (1 - (jacobiA1 (Matrix.dirichletLaplacian1D (n + 1) h))⁻¹ *
        Matrix.dirichletLaplacian1D (n + 1) h) = sMatJ n h := by
  let A := Matrix.dirichletLaplacian1D (n + 1) h
  have hA1 : jacobiA1 A = -jacobiExA1 n h := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [A, jacobiA1_apply, ↓reduceIte, Matrix.dirichletLaplacian1D_apply,
        Matrix.poissonTridiag_apply, Matrix.neg_apply, jacobiExA1_apply]
      ring
    · simp [hij]
  have hA1_inv : (jacobiA1 A)⁻¹ = -(jacobiExA1 n h)⁻¹ := by
    rw [hA1, matrix_inv_neg (jacobiExA1 n h) (isUnit_jacobiExA1 n h hh)]
  rw [S_mat_simp_repaired n hh, hA1_inv, neg_mul, Matrix.mul_neg]

/-- Repaired general Jacobi convergence for the negated-Laplacian splitting
`(jacobiExA1 n h, jacobiExA2 n h)` with negated right-hand side `-b`: iterates converge to
`(dirichletLaplacian1D (n + 1) h)⁻¹ *ᵥ b` for all `x0` and `0 < h`. -/
theorem jacobi_converges_neg_rhs_general {n : ℕ} (b : Fin (n + 1) → ℝ) (h : ℝ) (hh : 0 < h) :
    let A := Matrix.dirichletLaplacian1D (n + 1) h
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin (n + 1) → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 (-b) (jacobiExA1 n h) (jacobiExA2 n h) - x))
        atTop (nhds 0) := by
  intro A x x0
  have hAh_unit : IsUnit A := (Matrix.posDef_dirichletLaplacian1D (n + 1) hh.ne').isUnit
  have hneg_unit : IsUnit (ahNeg n h) := ahNeg_isUnit hh.ne'
  have hA1 : IsUnit (jacobiExA1 n h) := A1_invertible n h hh
  have hsplit : ahNeg n h = jacobiExA1 n h + jacobiExA2 n h :=
    (jacobiExA1_add_jacobiExA2 n h).symm
  have hx_eq : (ahNeg n h)⁻¹ *ᵥ (-b) = x := by
    dsimp only [x]
    rw [ahNeg_def, matrix_inv_neg A hAh_unit, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  have hconv := (iter_convergence (ahNeg n h) (-b) (jacobiExA1 n h) (jacobiExA2 n h)
    hneg_unit hA1 hsplit).mp ?_ x0
  · simpa only [hx_eq] using hconv
  · intro μ hμ
    have hS : RtoCMat (-((jacobiExA1 n h)⁻¹ * jacobiExA2 n h)) = sMatJ n h := by
      rw [← neg_mul, S_mat_J_def]
    rw [hS] at hμ
    obtain ⟨i, rfl⟩ := (hasEigenvalue_S_mat_J_iff hh.ne' μ).mp hμ
    exact eig_less_than_1_all i hh.ne'

/-- Repaired `3 × 3` Jacobi convergence for the negated-Laplacian splitting
`(jacobiExA1 2 h, jacobiExA2 2 h)` with negated right-hand side `-b`. -/
theorem jacobi_converges_neg_rhs (b : Fin 3 → ℝ) (h : ℝ) (hh : 0 < h) :
    let A := Matrix.dirichletLaplacian1D 3 h
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin 3 → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 (-b) (jacobiExA1 2 h) (jacobiExA2 2 h) - x))
        atTop (nhds 0) :=
  jacobi_converges_neg_rhs_general b h hh

/-- General falsification of the unnegated-RHS form of `Jacobi_converges`: for every `n : ℕ`,
`h > 0`, `b ≠ 0`, and `x0`, iterating `(jacobiExA1 n h, jacobiExA2 n h)` with `+b` converges to
`-(dirichletLaplacian1D (n + 1) h)⁻¹ *ᵥ b` rather than `+(dirichletLaplacian1D (n + 1) h)⁻¹ *ᵥ b`,
so the distance to `x` stays bounded away from `0`. -/
theorem jacobi_converges_literal_false_of_ne_zero {n : ℕ} {b : Fin (n + 1) → ℝ} (hb : b ≠ 0)
    (x0 : Fin (n + 1) → ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ Tendsto
      (fun m : ℕ ↦
        vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) -
          (Matrix.dirichletLaplacian1D (n + 1) h)⁻¹ *ᵥ b))
      atTop (nhds 0) := by
  let A := Matrix.dirichletLaplacian1D (n + 1) h
  let x := A⁻¹ *ᵥ b
  have hconv_neg : Tendsto
      (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) - (-x)))
      atTop (nhds 0) := by
    have hneg := jacobi_converges_neg_rhs_general (-b) h hh x0
    simpa only [neg_neg, Matrix.mulVec_neg] using hneg
  intro hconv_pos
  have hbound : ∀ m : ℕ, 2 * vecNorm x ≤
      vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) - (-x)) +
        vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) - x) := fun m ↦ by
    set xm := iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h)
    have hdiff : (-2 : ℝ) • x = (-(xm - (-x))) + (xm - x) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      ring
    have hnorm_neg : vecNorm (-(xm - (-x))) = vecNorm (xm - (-x)) := by
      rw [← neg_one_smul ℝ (xm - (-x)), vecNorm_smul]
      norm_num
    have hnorm_two : vecNorm ((-2 : ℝ) • x) = 2 * vecNorm x := by
      rw [vecNorm_smul]
      norm_num
    calc
      2 * vecNorm x = vecNorm ((-2 : ℝ) • x) := hnorm_two.symm
      _ = vecNorm ((-(xm - (-x))) + (xm - x)) := by rw [hdiff]
      _ ≤ vecNorm (-(xm - (-x))) + vecNorm (xm - x) := vecNorm_add_le _ _
      _ = vecNorm (xm - (-x)) + vecNorm (xm - x) := by rw [hnorm_neg]
  have hsum_lim : Tendsto
      (fun m : ℕ ↦
        vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) - (-x)) +
          vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 n h) (jacobiExA2 n h) - x))
      atTop (nhds 0) := by
    simpa using hconv_neg.add hconv_pos
  have hle0 : 2 * vecNorm x ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim hbound
  have hx_norm0 : vecNorm x = 0 := le_antisymm (by linarith) (vecNorm_nonneg x)
  have hx0 : x = 0 := (vecNorm_eq_zero_iff x).mp hx_norm0
  have hA_unit : IsUnit A := (Matrix.posDef_dirichletLaplacian1D (n + 1) hh.ne').isUnit
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA_unit
  have hb0 : b = 0 := by
    calc
      b = (A * A⁻¹) *ᵥ b := by rw [Matrix.mul_nonsing_inv A hdetA, Matrix.one_mulVec]
      _ = A *ᵥ x := by rw [Matrix.mulVec_mulVec]
      _ = A *ᵥ 0 := by rw [hx0]
      _ = 0 := Matrix.mulVec_zero A
  exact hb hb0

/-- Explicit counterexample falsifying the literal unnegated-RHS `Jacobi_converges` statement:
with `b = fun _ ↦ 1`, `x0 = 0`, and `h = 1`, the `(jacobiExA1 2 1, jacobiExA2 2 1)` iterates do
not converge to `(dirichletLaplacian1D 3 1)⁻¹ *ᵥ b`. -/
theorem jacobi_converges_counterexample :
    ∃ (b x0 : Fin 3 → ℝ) (h : ℝ), 0 < h ∧
      ¬ Tendsto
        (fun m : ℕ ↦
          vecNorm (iterSeq (m + 1) x0 b (jacobiExA1 2 h) (jacobiExA2 2 h) -
            (Matrix.dirichletLaplacian1D 3 h)⁻¹ *ᵥ b))
        atTop (nhds 0) := by
  refine ⟨fun _ ↦ 1, 0, 1, one_pos, ?_⟩
  refine jacobi_converges_literal_false_of_ne_zero ?_ 0 one_pos
  intro h0
  have hval := congr_fun h0 0
  simp at hval

/-- Unnegated general Jacobi convergence for the positive 1D Dirichlet Laplacian splitting
`(jacobiA1 (dirichletLaplacian1D (n + 1) h), jacobiA2 (dirichletLaplacian1D (n + 1) h))` with
unnegated right-hand side `+b`. -/
theorem jacobi_converges_general {n : ℕ} (b : Fin (n + 1) → ℝ) (h : ℝ) (hh : 0 < h) :
    let A := Matrix.dirichletLaplacian1D (n + 1) h
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin (n + 1) → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiA1 A) (jacobiA2 A) - x))
        atTop (nhds 0) := by
  intro A x
  have hA : IsUnit A := (Matrix.posDef_dirichletLaplacian1D (n + 1) hh.ne').isUnit
  have hdiag : ∀ i : Fin (n + 1), A i i ≠ 0 := by
    intro i
    simp only [A, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, ↓reduceIte]
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    positivity
  refine (jacobi_iter_convergence A b hA hdiag).mp ?_
  rw [rToCMat_one_sub_jacobiA1_inv_mul_dirichletLaplacian1D n hh.ne']
  exact spectralRadius_S_mat_J_lt_one hh.ne'

/-- Unnegated `3 × 3` Jacobi convergence for the positive 1D Dirichlet Laplacian splitting
`(jacobiA1 (dirichletLaplacian1D 3 h), jacobiA2 (dirichletLaplacian1D 3 h))` with `+b`. -/
theorem jacobi_converges (b : Fin 3 → ℝ) (h : ℝ) (hh : 0 < h) :
    let A := Matrix.dirichletLaplacian1D 3 h
    let x := A⁻¹ *ᵥ b
    ∀ x0 : Fin 3 → ℝ,
      Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiA1 A) (jacobiA2 A) - x))
        atTop (nhds 0) :=
  jacobi_converges_general b h hh

/-- Non-vacuity witness for `jacobi_iter_convergence` on the concrete `3 × 3` 1D Dirichlet
Laplacian system at `n = 2`, `h = 1 / 2`, and `b = fun _ ↦ -1`: all hypotheses of
`jacobi_iter_convergence` hold jointly and the Jacobi sequence converges to `A⁻¹ *ᵥ b`. -/
theorem jacobi_ah_nonvacuous_witness :
    let A := Matrix.dirichletLaplacian1D 3 (1 / 2)
    let b : Fin 3 → ℝ := fun _ ↦ (-1 : ℝ)
    let x := A⁻¹ *ᵥ b
    let S_J := RtoCMat (1 - (jacobiA1 A)⁻¹ * A)
    IsUnit A ∧ (∀ i : Fin 3, A i i ≠ 0) ∧ spectralRadius ℂ S_J < 1 ∧
      ∀ x0 : Fin 3 → ℝ,
        Tendsto (fun m : ℕ ↦ vecNorm (iterSeq (m + 1) x0 b (jacobiA1 A) (jacobiA2 A) - x))
          atTop (nhds 0) := by
  intro A b x S_J
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hA : IsUnit A := (Matrix.posDef_dirichletLaplacian1D 3 hh.ne').isUnit
  have hdiag : ∀ i : Fin 3, A i i ≠ 0 := by
    intro i
    simp only [A, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, ↓reduceIte]
    norm_num
  have hrho : spectralRadius ℂ S_J < 1 := by
    dsimp only [S_J, A]
    rw [rToCMat_one_sub_jacobiA1_inv_mul_dirichletLaplacian1D 2 hh.ne']
    exact spectralRadius_S_mat_J_lt_one hh.ne'
  exact ⟨hA, hdiag, hrho, jacobi_converges b (1 / 2) hh⟩

end ConvergenceAndWitnesses

end Papers.arxiv_2202_05587
