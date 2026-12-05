module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadym Koval, Patryk Pagacz, "Matrix pencils
   with the numerical range equal to the whole complex plane", arXiv:2205.05051 (v1),
   https://arxiv.org/abs/2205.05051, DOI: https://doi.org/10.1016/j.laa.2022.10.021. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Polynomials, Linear Pencils, and Common Isotropic Vectors

Foundational definitions and invariance properties for complex matrix polynomials
$P(\lambda) = \sum_{j=0}^{k} A_j \lambda^j \in M_{n \times n}(\mathbb{C})[\lambda]$, their
numerical ranges
$W(P(\lambda)) = \{\lambda \in \mathbb{C} : \exists x \neq 0, \langle x, P(\lambda)x \rangle = 0\}$,
linear pencils $A\lambda + B$, common isotropic vectors, and semidefinite/indefinite Hermitian
matrices.

## Main declarations

- `Papers.arxiv_2205_05051.evalMatrixPoly`: evaluation $P(z) = \sum_k z^k A_k$ of a matrix
  polynomial $P \in M_{n \times n}(\mathbb{C})[X]$ at $z \in \mathbb{C}$, with linearity and
  monomial `@[simp]` lemmas (`evalMatrixPoly_zero`, `evalMatrixPoly_C`, `evalMatrixPoly_X`,
  `evalMatrixPoly_add`, `evalMatrixPoly_neg`, `evalMatrixPoly_sub`, `evalMatrixPoly_smul`,
  `evalMatrixPoly_C_mul_X_pow`, `evalMatrixPoly_C_mul_X`, `evalMatrixPoly_sum_fin`).
- `Papers.arxiv_2205_05051.matrixPolyNumericalRange`: numerical range $W(P)$ of a matrix
  polynomial, with unit-sphere characterization `mem_matrixPolyNumericalRange_iff_unit` and
  classical bridge `matrixPolyNumericalRange_X_sub_C` showing $W(\lambda I - A) = W(A)$.
- `Papers.arxiv_2205_05051.pencilNumericalRange`: numerical range $W(A\lambda + B)$ of a linear
  pencil, with unit-sphere characterization `mem_pencilNumericalRange_iff_unit`, invertible
  $*$-congruence invariance `pencilNumericalRange_conjTranspose_mul_mul`, and reindexing invariance
  `pencilNumericalRange_submatrix_equiv`.
- `Papers.arxiv_2205_05051.IsCommonIsotropicVec`,
  `Papers.arxiv_2205_05051.HasCommonIsotropicVec`: common isotropic vectors for families of
  complex matrices, with congruence/reindexing equivalences and the universal-range implications
  `matrixPolyNumericalRange_eq_univ_of_hasCommonIsotropicVec`,
  `pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec`, and
  `quadraticNumericalRange_eq_univ_of_hasCommonIsotropicVec`.
- `Papers.arxiv_2205_05051.IsSemidefinite`, `Papers.arxiv_2205_05051.IsIndefinite`:
  semidefiniteness and indefiniteness of complex matrices, together with quadratic-form
  characterizations `coe_re_inner_toEuclideanLin_of_isHermitian`,
  `posSemidef_iff_isHermitian_and_forall_re_inner_nonneg`, and `isIndefinite_iff_exists_pos_neg`.

## Source correspondence

- `numericalRange.tex` (`arXiv:2205.05051v1`):
  - Section 1, lines 76--80 (matrix polynomial, linear pencil, numerical range $W(P(\lambda))$,
    and observation $W(\lambda I - A) = W(A)$): `evalMatrixPoly`, `matrixPolyNumericalRange`,
    `matrixPolyNumericalRange_X_sub_C`, `pencilNumericalRange`, `pencilNumericalRange_one_neg`.
  - Section 1, lines 90--93 (common isotropic vectors and $W(P(\lambda)) = \mathbb{C}$):
    `IsCommonIsotropicVec`, `HasCommonIsotropicVec`,
    `matrixPolyNumericalRange_eq_univ_of_hasCommonIsotropicVec`,
    `pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec`,
    `quadraticNumericalRange_eq_univ_of_hasCommonIsotropicVec`.
  - Section 1, line 112 & Sections 3--4, lines 297--305, 386--404 (semidefinite and indefinite
    Hermitian matrices): `IsSemidefinite`, `IsIndefinite`, `isIndefinite_iff_exists_pos_neg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_05051

open scoped InnerProductSpace Polynomial Matrix ComplexOrder

/-! ### Unit-Normalization and Quadratic-Form Helpers -/

section Helpers

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma exists_ne_zero_forall_inner_eq_zero_iff_unit {ι : Type*} (M : ι → Matrix n n ℂ) :
    (∃ x : EuclideanSpace ℂ n, x ≠ 0 ∧ ∀ i, ⟪x, (M i).toEuclideanLin x⟫_ℂ = 0) ↔
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ∀ i, ⟪u, (M i).toEuclideanLin u⟫_ℂ = 0 := by
  refine ⟨fun ⟨x, hx, h0⟩ ↦ ?_, fun ⟨u, hu, h0⟩ ↦ ⟨u, fun h ↦ by simp [h] at hu, h0⟩⟩
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, ?_, fun i ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm.le,
      inv_mul_cancel₀ hnorm.ne']
  · rw [map_smul, inner_smul_left, inner_smul_right, h0 i, mul_zero, mul_zero]

private lemma exists_ne_zero_forall_inner_conjTranspose_mul_mul_iff {ι : Type*}
    (M : ι → Matrix n n ℂ) {X : Matrix n n ℂ} (hX : IsUnit X) :
    (∃ y : EuclideanSpace ℂ n, y ≠ 0 ∧ ∀ i, ⟪y, (Xᴴ * M i * X).toEuclideanLin y⟫_ℂ = 0) ↔
      ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧ ∀ i, ⟪v, (M i).toEuclideanLin v⟫_ℂ = 0 := by
  have hd : X.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  let e := X.toEuclideanCLE hd
  refine ⟨fun ⟨y, hy, h0⟩ ↦ ⟨e y, (map_ne_zero_iff e e.injective).mpr hy, fun i ↦ ?_⟩,
    fun ⟨v, hv, h0⟩ ↦ ⟨e.symm v, (map_ne_zero_iff e.symm e.symm.injective).mpr hv, fun i ↦ ?_⟩⟩
  · simpa only [e, Matrix.toEuclideanCLE_apply, Matrix.inner_toEuclideanLin_toEuclideanLin] using
      h0 i
  · have hvy : X.toEuclideanLin (e.symm v) = v := by
      simpa only [e, Matrix.toEuclideanCLE_apply] using e.apply_symm_apply v
    rw [← X.inner_toEuclideanLin_toEuclideanLin (M i) (e.symm v), hvy]
    exact h0 i

private lemma exists_ne_zero_forall_inner_submatrix_imp {ι : Type*}
    (M : ι → Matrix n n ℂ) (f : m ↪ n) :
    (∃ y : EuclideanSpace ℂ m, y ≠ 0 ∧ ∀ i, ⟪y, ((M i).submatrix f f).toEuclideanLin y⟫_ℂ = 0) →
      ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧ ∀ i, ⟪v, (M i).toEuclideanLin v⟫_ℂ = 0 := by
  rintro ⟨y, hy, h0⟩
  let g := LinearIsometry.piLpExtendByZero 2 ℂ ℂ f
  refine ⟨g y, fun hg ↦ hy (g.injective (hg.trans g.map_zero.symm)), fun i ↦ ?_⟩
  have hsub := congrArg star ((M i).inner_toEuclideanLin_piLpExtendByZero f y)
  simpa only [g, RCLike.star_def, inner_conj_symm] using hsub.trans (by simp [h0 i])

end Helpers

/-! ### Matrix Polynomial Evaluation and Numerical Range -/

section MatrixPoly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Evaluation `P(z) = ∑ k ∈ P.support, z ^ k • P.coeff k` of a complex matrix polynomial
`P : (Matrix n n ℂ)[X]` at a scalar `z : ℂ`. -/
def evalMatrixPoly (P : (Matrix n n ℂ)[X]) (z : ℂ) : Matrix n n ℂ :=
  P.sum fun k A ↦ z ^ k • A

/-- Definitional expansion of `Papers.arxiv_2205_05051.evalMatrixPoly`. -/
theorem evalMatrixPoly_def (P : (Matrix n n ℂ)[X]) (z : ℂ) :
    evalMatrixPoly P z = P.sum fun k A ↦ z ^ k • A := by rfl

@[simp]
theorem evalMatrixPoly_zero (z : ℂ) : evalMatrixPoly (0 : (Matrix n n ℂ)[X]) z = 0 :=
  Polynomial.sum_zero_index _

@[simp]
theorem evalMatrixPoly_C (A : Matrix n n ℂ) (z : ℂ) :
    evalMatrixPoly (Polynomial.C A) z = A := by
  simp [evalMatrixPoly_def]

@[simp]
theorem evalMatrixPoly_X (z : ℂ) :
    evalMatrixPoly (Polynomial.X : (Matrix n n ℂ)[X]) z = z • 1 := by
  simp [evalMatrixPoly_def]

@[simp]
theorem evalMatrixPoly_add (P Q : (Matrix n n ℂ)[X]) (z : ℂ) :
    evalMatrixPoly (P + Q) z = evalMatrixPoly P z + evalMatrixPoly Q z :=
  Polynomial.sum_add_index P Q _ (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)

@[simp]
theorem evalMatrixPoly_smul (c : ℂ) (P : (Matrix n n ℂ)[X]) (z : ℂ) :
    evalMatrixPoly (c • P) z = c • evalMatrixPoly P z := by
  rw [evalMatrixPoly_def, Polynomial.sum_smul_index' P c _ (fun _ ↦ smul_zero _),
    evalMatrixPoly_def, Polynomial.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

@[simp]
theorem evalMatrixPoly_neg (P : (Matrix n n ℂ)[X]) (z : ℂ) :
    evalMatrixPoly (-P) z = -evalMatrixPoly P z := by
  rw [← neg_one_smul ℂ P, evalMatrixPoly_smul, neg_one_smul]

@[simp]
theorem evalMatrixPoly_sub (P Q : (Matrix n n ℂ)[X]) (z : ℂ) :
    evalMatrixPoly (P - Q) z = evalMatrixPoly P z - evalMatrixPoly Q z := by
  rw [sub_eq_add_neg, evalMatrixPoly_add, evalMatrixPoly_neg, ← sub_eq_add_neg]

@[simp]
theorem evalMatrixPoly_C_mul_X_pow (A : Matrix n n ℂ) (k : ℕ) (z : ℂ) :
    evalMatrixPoly (Polynomial.C A * Polynomial.X ^ k) z = z ^ k • A := by
  simp [evalMatrixPoly_def, Polynomial.C_mul_X_pow_eq_monomial]

@[simp]
theorem evalMatrixPoly_C_mul_X (A : Matrix n n ℂ) (z : ℂ) :
    evalMatrixPoly (Polynomial.C A * Polynomial.X) z = z • A := by
  simpa using evalMatrixPoly_C_mul_X_pow A 1 z

/-- `evalMatrixPoly` commutes with finite sums of matrix polynomials. -/
theorem evalMatrixPoly_sum {ι : Type*} (s : Finset ι) (f : ι → (Matrix n n ℂ)[X]) (z : ℂ) :
    evalMatrixPoly (∑ i ∈ s, f i) z = ∑ i ∈ s, evalMatrixPoly (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalMatrixPoly_add, ih, Finset.sum_insert hi]

/-- Evaluation of a matrix polynomial `∑ k : Fin (d + 1), C (A k) * X ^ k` at `z`. -/
theorem evalMatrixPoly_sum_fin {d : ℕ} (A : Fin (d + 1) → Matrix n n ℂ) (z : ℂ) :
    evalMatrixPoly (∑ k : Fin (d + 1), Polynomial.C (A k) * Polynomial.X ^ (k : ℕ)) z =
      ∑ k : Fin (d + 1), z ^ (k : ℕ) • A k := by
  rw [evalMatrixPoly_sum]
  exact Finset.sum_congr rfl fun k _ ↦ evalMatrixPoly_C_mul_X_pow (A k) (k : ℕ) z

/-- The numerical range `{z : ℂ | ∃ x ≠ 0, ⟪x, P(z) x⟫_ℂ = 0}` of a complex matrix polynomial
`P : (Matrix n n ℂ)[X]`. -/
def matrixPolyNumericalRange (P : (Matrix n n ℂ)[X]) : Set ℂ :=
  {z | ∃ x : EuclideanSpace ℂ n, x ≠ 0 ∧ ⟪x, (evalMatrixPoly P z).toEuclideanLin x⟫_ℂ = 0}

/-- Definitional expansion of `Papers.arxiv_2205_05051.matrixPolyNumericalRange`. -/
theorem matrixPolyNumericalRange_def (P : (Matrix n n ℂ)[X]) :
    matrixPolyNumericalRange P =
      {z | ∃ x : EuclideanSpace ℂ n, x ≠ 0 ∧ ⟪x, (evalMatrixPoly P z).toEuclideanLin x⟫_ℂ = 0} :=
  by rfl

@[simp, grind =]
theorem mem_matrixPolyNumericalRange_iff {P : (Matrix n n ℂ)[X]} {z : ℂ} :
    z ∈ matrixPolyNumericalRange P ↔
      ∃ x : EuclideanSpace ℂ n, x ≠ 0 ∧ ⟪x, (evalMatrixPoly P z).toEuclideanLin x⟫_ℂ = 0 := by
  rfl

/-- Unit-sphere characterization of membership in `matrixPolyNumericalRange P`. -/
theorem mem_matrixPolyNumericalRange_iff_unit {P : (Matrix n n ℂ)[X]} {z : ℂ} :
    z ∈ matrixPolyNumericalRange P ↔
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ⟪u, (evalMatrixPoly P z).toEuclideanLin u⟫_ℂ = 0 := by
  simpa [mem_matrixPolyNumericalRange_iff] using
    exists_ne_zero_forall_inner_eq_zero_iff_unit (fun _ : Unit ↦ evalMatrixPoly P z)

@[simp]
theorem matrixPolyNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (P : (Matrix n n ℂ)[X]) :
    matrixPolyNumericalRange P = ∅ := by
  ext z
  simp only [mem_matrixPolyNumericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro x hx
  exact (hx (Subsingleton.elim x 0)).elim

@[simp]
theorem matrixPolyNumericalRange_neg (P : (Matrix n n ℂ)[X]) :
    matrixPolyNumericalRange (-P) = matrixPolyNumericalRange P := by
  ext z
  simp [mem_matrixPolyNumericalRange_iff]

/-- Scaling a matrix polynomial by a nonzero complex scalar preserves its numerical range. -/
theorem matrixPolyNumericalRange_smul {c : ℂ} (hc : c ≠ 0) (P : (Matrix n n ℂ)[X]) :
    matrixPolyNumericalRange (c • P) = matrixPolyNumericalRange P := by
  ext z
  simp [mem_matrixPolyNumericalRange_iff, map_smul, inner_smul_right, hc]

/-- For every complex square matrix `A`, the numerical range of the characteristic pencil
`X - C A` coincides with the classical matrix numerical range `A.numericalRange`. -/
theorem matrixPolyNumericalRange_X_sub_C (A : Matrix n n ℂ) :
    matrixPolyNumericalRange (Polynomial.X - Polynomial.C A) = A.numericalRange := by
  ext z
  rw [mem_matrixPolyNumericalRange_iff_unit, Matrix.mem_numericalRange_iff]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  have huu : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow]
  rw [evalMatrixPoly_sub, evalMatrixPoly_X, evalMatrixPoly_C, map_sub, map_smul,
    Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, inner_smul_right, huu, mul_one, sub_eq_zero, eq_comm]

end MatrixPoly

/-! ### Linear Pencil Numerical Range -/

section Pencil

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The numerical range `W(A z + B)` of a complex linear matrix pencil `C A * X + C B`. -/
def pencilNumericalRange (A B : Matrix n n ℂ) : Set ℂ :=
  matrixPolyNumericalRange (Polynomial.C A * Polynomial.X + Polynomial.C B)

/-- Definitional expansion of `Papers.arxiv_2205_05051.pencilNumericalRange`. -/
theorem pencilNumericalRange_def (A B : Matrix n n ℂ) :
    pencilNumericalRange A B =
      matrixPolyNumericalRange (Polynomial.C A * Polynomial.X + Polynomial.C B) := by rfl

@[simp, grind =]
theorem mem_pencilNumericalRange_iff {A B : Matrix n n ℂ} {z : ℂ} :
    z ∈ pencilNumericalRange A B ↔
      ∃ x : EuclideanSpace ℂ n, x ≠ 0 ∧ ⟪x, (z • A + B).toEuclideanLin x⟫_ℂ = 0 := by
  simp [pencilNumericalRange_def]

/-- Unit-sphere characterization of membership in `pencilNumericalRange A B`. -/
theorem mem_pencilNumericalRange_iff_unit {A B : Matrix n n ℂ} {z : ℂ} :
    z ∈ pencilNumericalRange A B ↔
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧
        z * ⟪u, A.toEuclideanLin u⟫_ℂ + ⟪u, B.toEuclideanLin u⟫_ℂ = 0 := by
  rw [pencilNumericalRange_def, mem_matrixPolyNumericalRange_iff_unit]
  simp [map_add, map_smul, inner_add_right, inner_smul_right]

@[simp]
theorem pencilNumericalRange_eq_empty_of_isEmpty [IsEmpty n] (A B : Matrix n n ℂ) :
    pencilNumericalRange A B = ∅ := by
  simp [pencilNumericalRange_def]

@[simp]
theorem pencilNumericalRange_neg_neg (A B : Matrix n n ℂ) :
    pencilNumericalRange (-A) (-B) = pencilNumericalRange A B := by
  rw [pencilNumericalRange_def, pencilNumericalRange_def, map_neg, map_neg, neg_mul, ← neg_add,
    matrixPolyNumericalRange_neg]

/-- The linear pencil `1 * X + (-A)` has numerical range equal to `A.numericalRange`. -/
theorem pencilNumericalRange_one_neg (A : Matrix n n ℂ) :
    pencilNumericalRange 1 (-A) = A.numericalRange := by
  rw [pencilNumericalRange_def, map_one, one_mul, map_neg, ← sub_eq_add_neg,
    matrixPolyNumericalRange_X_sub_C]

/-- Nonsingular `*`-congruence invariance of the linear pencil numerical range:
if `IsUnit X`, then `W(Xᴴ A X z + Xᴴ B X) = W(A z + B)`. -/
theorem pencilNumericalRange_conjTranspose_mul_mul {A B X : Matrix n n ℂ} (hX : IsUnit X) :
    pencilNumericalRange (Xᴴ * A * X) (Xᴴ * B * X) = pencilNumericalRange A B := by
  ext z
  have hlin : z • (Xᴴ * A * X) + Xᴴ * B * X = Xᴴ * (z • A + B) * X := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simpa only [mem_pencilNumericalRange_iff, hlin, forall_const] using
    exists_ne_zero_forall_inner_conjTranspose_mul_mul_iff (fun _ : Unit ↦ z • A + B) hX

/-- Reindexing invariance of the linear pencil numerical range along `e : m ≃ n`. -/
theorem pencilNumericalRange_submatrix_equiv (A B : Matrix n n ℂ) (e : m ≃ n) :
    pencilNumericalRange (A.submatrix e e) (B.submatrix e e) = pencilNumericalRange A B := by
  ext z
  simp only [mem_pencilNumericalRange_iff]
  have hsub : z • A.submatrix e e + B.submatrix e e = (z • A + B).submatrix e e := by
    ext i j; simp
  rw [hsub]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [forall_const] using
      exists_ne_zero_forall_inner_submatrix_imp (fun _ : Unit ↦ z • A + B) e.toEmbedding
        (by simpa using h)
  · have hrev : ((z • A + B).submatrix e e).submatrix e.symm e.symm = z • A + B := by ext; simp
    simpa only [forall_const] using
      exists_ne_zero_forall_inner_submatrix_imp
        (fun _ : Unit ↦ (z • A + B).submatrix e e) e.symm.toEmbedding (by simpa [hrev] using h)

end Pencil

/-! ### Common Isotropic Vectors -/

section CommonIsotropic

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A vector `v : EuclideanSpace ℂ n` is a common isotropic vector of a family of complex square
matrices `A : ι → Matrix n n ℂ` if `v ≠ 0` and `⟪v, (A i).toEuclideanLin v⟫_ℂ = 0` for all `i`. -/
def IsCommonIsotropicVec {ι : Type*} (A : ι → Matrix n n ℂ) (v : EuclideanSpace ℂ n) : Prop :=
  v ≠ 0 ∧ ∀ i, ⟪v, (A i).toEuclideanLin v⟫_ℂ = 0

/-- Definitional expansion of `Papers.arxiv_2205_05051.IsCommonIsotropicVec`. -/
theorem isCommonIsotropicVec_def {ι : Type*} (A : ι → Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    IsCommonIsotropicVec A v = (v ≠ 0 ∧ ∀ i, ⟪v, (A i).toEuclideanLin v⟫_ℂ = 0) := by rfl

@[simp, grind =]
theorem isCommonIsotropicVec_iff {ι : Type*} {A : ι → Matrix n n ℂ} {v : EuclideanSpace ℂ n} :
    IsCommonIsotropicVec A v ↔ v ≠ 0 ∧ ∀ i, ⟪v, (A i).toEuclideanLin v⟫_ℂ = 0 := by rfl

/-- A family of complex square matrices `A : ι → Matrix n n ℂ` has a common isotropic vector if
some nonzero vector `v : EuclideanSpace ℂ n` satisfies `⟪v, (A i) v⟫_ℂ = 0` for every `i`. -/
def HasCommonIsotropicVec {ι : Type*} (A : ι → Matrix n n ℂ) : Prop :=
  ∃ v : EuclideanSpace ℂ n, IsCommonIsotropicVec A v

/-- Definitional expansion of `Papers.arxiv_2205_05051.HasCommonIsotropicVec`. -/
theorem hasCommonIsotropicVec_def {ι : Type*} (A : ι → Matrix n n ℂ) :
    HasCommonIsotropicVec A = ∃ v : EuclideanSpace ℂ n, IsCommonIsotropicVec A v := by rfl

@[simp, grind =]
theorem hasCommonIsotropicVec_iff {ι : Type*} {A : ι → Matrix n n ℂ} :
    HasCommonIsotropicVec A ↔
      ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧ ∀ i, ⟪v, (A i).toEuclideanLin v⟫_ℂ = 0 := by rfl

/-- Unit-sphere characterization of `HasCommonIsotropicVec`. -/
theorem hasCommonIsotropicVec_iff_unit {ι : Type*} {A : ι → Matrix n n ℂ} :
    HasCommonIsotropicVec A ↔
      ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧ ∀ i, ⟪u, (A i).toEuclideanLin u⟫_ℂ = 0 :=
  exists_ne_zero_forall_inner_eq_zero_iff_unit A

/-- On an empty index type, no family of complex square matrices has a common isotropic vector. -/
theorem not_hasCommonIsotropicVec_of_isEmpty [IsEmpty n] {ι : Type*} (A : ι → Matrix n n ℂ) :
    ¬ HasCommonIsotropicVec A := by
  rintro ⟨v, hv, -⟩
  exact hv (Subsingleton.elim v 0)

/-- Specialization of `HasCommonIsotropicVec` to a pair `![A, B]`. -/
theorem hasCommonIsotropicVec_pair_iff {A B : Matrix n n ℂ} :
    HasCommonIsotropicVec ![A, B] ↔
      ∃ v : EuclideanSpace ℂ n,
        v ≠ 0 ∧ ⟪v, A.toEuclideanLin v⟫_ℂ = 0 ∧ ⟪v, B.toEuclideanLin v⟫_ℂ = 0 := by
  simp [hasCommonIsotropicVec_iff, Fin.forall_fin_two]

/-- Specialization of `HasCommonIsotropicVec` to a triple `![A, B, C]`. -/
theorem hasCommonIsotropicVec_triple_iff {A B C : Matrix n n ℂ} :
    HasCommonIsotropicVec ![A, B, C] ↔
      ∃ v : EuclideanSpace ℂ n,
        v ≠ 0 ∧ ⟪v, A.toEuclideanLin v⟫_ℂ = 0 ∧ ⟪v, B.toEuclideanLin v⟫_ℂ = 0 ∧
          ⟪v, C.toEuclideanLin v⟫_ℂ = 0 := by
  simp [hasCommonIsotropicVec_iff, Fin.forall_fin_succ]

/-- Nonsingular `*`-congruence preserves the existence of a common isotropic vector. -/
theorem hasCommonIsotropicVec_conjTranspose_mul_mul_iff {ι : Type*} (A : ι → Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : IsUnit X) :
    HasCommonIsotropicVec (fun i ↦ Xᴴ * A i * X) ↔ HasCommonIsotropicVec A :=
  exists_ne_zero_forall_inner_conjTranspose_mul_mul_iff A hX

/-- Reindexing along `e : m ≃ n` preserves the existence of a common isotropic vector. -/
theorem hasCommonIsotropicVec_submatrix_equiv_iff {ι : Type*} (A : ι → Matrix n n ℂ) (e : m ≃ n) :
    HasCommonIsotropicVec (fun i ↦ (A i).submatrix e e) ↔ HasCommonIsotropicVec A := by
  refine ⟨exists_ne_zero_forall_inner_submatrix_imp A e.toEmbedding, fun h ↦ ?_⟩
  refine exists_ne_zero_forall_inner_submatrix_imp (fun i ↦ (A i).submatrix e e)
    e.symm.toEmbedding ?_
  have hsub (i : ι) :
      ((A i).submatrix e e).submatrix e.symm.toEmbedding e.symm.toEmbedding = A i := by
    ext; simp
  simpa only [hasCommonIsotropicVec_iff, hsub] using h

/-- If the coefficient matrices `A : Fin (k + 1) → Matrix n n ℂ` have a common isotropic vector,
then the matrix polynomial `∑ j : Fin (k + 1), C (A j) * X ^ j` has numerical range `Set.univ`. -/
theorem matrixPolyNumericalRange_eq_univ_of_hasCommonIsotropicVec {k : ℕ}
    {A : Fin (k + 1) → Matrix n n ℂ} (hA : HasCommonIsotropicVec A) :
    matrixPolyNumericalRange
      (∑ j : Fin (k + 1), Polynomial.C (A j) * Polynomial.X ^ (j : ℕ)) = Set.univ := by
  obtain ⟨v, hv_ne, hv⟩ := hasCommonIsotropicVec_iff.mp hA
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ⟨v, hv_ne, ?_⟩
  rw [evalMatrixPoly_sum_fin, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, hv j, mul_zero]

/-- If `A` and `B` have a common isotropic vector, then `pencilNumericalRange A B = Set.univ`. -/
theorem pencilNumericalRange_eq_univ_of_hasCommonIsotropicVec {A B : Matrix n n ℂ}
    (h : HasCommonIsotropicVec ![A, B]) : pencilNumericalRange A B = Set.univ := by
  obtain ⟨v, hv_ne, hA, hB⟩ := hasCommonIsotropicVec_pair_iff.mp h
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_pencilNumericalRange_iff.mpr ⟨v, hv_ne, ?_⟩
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, hA, hB, mul_zero, add_zero]

/-- If `A`, `B`, and `C` have a common isotropic vector, then the quadratic matrix polynomial
`C A * X ^ 2 + C B * X + C C` has numerical range `Set.univ`. -/
theorem quadraticNumericalRange_eq_univ_of_hasCommonIsotropicVec {A B C : Matrix n n ℂ}
    (h : HasCommonIsotropicVec ![A, B, C]) :
    matrixPolyNumericalRange
      (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C C) =
      Set.univ := by
  obtain ⟨v, hv_ne, hA, hB, hC⟩ := hasCommonIsotropicVec_triple_iff.mp h
  refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_matrixPolyNumericalRange_iff.mpr ⟨v, hv_ne, ?_⟩
  simp [map_add, map_smul, inner_add_right, inner_smul_right, hA, hB, hC]

end CommonIsotropic

/-! ### Semidefiniteness and Indefiniteness Predicates -/

section SemidefiniteDefs

variable {n : Type*}

/-- A complex square matrix `A` is semidefinite if either `A` or `-A` is positive semidefinite. -/
def IsSemidefinite (A : Matrix n n ℂ) : Prop :=
  A.PosSemidef ∨ (-A).PosSemidef

/-- Definitional expansion of `Papers.arxiv_2205_05051.IsSemidefinite`. -/
theorem isSemidefinite_def (A : Matrix n n ℂ) :
    IsSemidefinite A = (A.PosSemidef ∨ (-A).PosSemidef) := by rfl

@[simp, grind =]
theorem isSemidefinite_iff {A : Matrix n n ℂ} :
    IsSemidefinite A ↔ A.PosSemidef ∨ (-A).PosSemidef := by rfl

/-- Every semidefinite matrix is Hermitian. -/
theorem IsSemidefinite.isHermitian {A : Matrix n n ℂ} (hA : IsSemidefinite A) : A.IsHermitian :=
  hA.elim Matrix.PosSemidef.isHermitian fun h ↦ neg_neg A ▸ h.isHermitian.neg

/-- Semidefiniteness is invariant under negation. -/
theorem isSemidefinite_neg_iff {A : Matrix n n ℂ} :
    IsSemidefinite (-A) ↔ IsSemidefinite A := by
  rw [isSemidefinite_iff, isSemidefinite_iff, neg_neg, or_comm]

/-- A complex square matrix `A` is indefinite if it is Hermitian and neither `A` nor `-A` is
positive semidefinite. -/
def IsIndefinite (A : Matrix n n ℂ) : Prop :=
  A.IsHermitian ∧ ¬ A.PosSemidef ∧ ¬ (-A).PosSemidef

/-- Definitional expansion of `Papers.arxiv_2205_05051.IsIndefinite`. -/
theorem isIndefinite_def (A : Matrix n n ℂ) :
    IsIndefinite A = (A.IsHermitian ∧ ¬ A.PosSemidef ∧ ¬ (-A).PosSemidef) := by rfl

@[simp, grind =]
theorem isIndefinite_iff {A : Matrix n n ℂ} :
    IsIndefinite A ↔ A.IsHermitian ∧ ¬ A.PosSemidef ∧ ¬ (-A).PosSemidef := by rfl

end SemidefiniteDefs

section SemidefiniteQuadraticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_eq_dotProduct_complex (A : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin x⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
    dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- For a Hermitian matrix `A : Matrix n n ℂ`, every quadratic form value `⟪x, A x⟫_ℂ` equals its
real part coerced to `ℂ`. -/
theorem coe_re_inner_toEuclideanLin_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) = ⟪x, A.toEuclideanLin x⟫_ℂ := by
  have hadj : star ⟪x, A.toEuclideanLin x⟫_ℂ = ⟪x, A.toEuclideanLin x⟫_ℂ := by
    calc
      star ⟪x, A.toEuclideanLin x⟫_ℂ = ⟪A.toEuclideanLin x, x⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm]
      _ = ⟪x, Aᴴ.toEuclideanLin x⟫_ℂ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      _ = ⟪x, A.toEuclideanLin x⟫_ℂ := by rw [hA.eq]
  rw [Complex.star_def] at hadj
  exact Complex.conj_eq_iff_re.mp hadj

/-- A complex square matrix `A` is positive semidefinite if and only if it is Hermitian and
`0 ≤ (⟪x, A x⟫_ℂ).re` for every `x : EuclideanSpace ℂ n`. -/
theorem posSemidef_iff_isHermitian_and_forall_re_inner_nonneg {A : Matrix n n ℂ} :
    A.PosSemidef ↔
      A.IsHermitian ∧ ∀ x : EuclideanSpace ℂ n, 0 ≤ (⟪x, A.toEuclideanLin x⟫_ℂ).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun hA ↦ ⟨fun h x ↦ ?_, fun h v ↦ ?_⟩
  · rw [inner_toEuclideanLin_eq_dotProduct_complex]
    exact (Complex.nonneg_iff.mp (h x.ofLp)).1
  · let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
    have hEq : star v ⬝ᵥ A *ᵥ v = ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) := by
      rw [coe_re_inner_toEuclideanLin_of_isHermitian hA x,
        inner_toEuclideanLin_eq_dotProduct_complex]
    rw [hEq, Complex.nonneg_iff]
    exact ⟨by simpa using h x, by simp⟩

/-- A complex square matrix `A` is indefinite if and only if it is Hermitian and its Euclidean
quadratic form assumes both strictly positive and strictly negative real values. -/
theorem isIndefinite_iff_exists_pos_neg {A : Matrix n n ℂ} :
    IsIndefinite A ↔
      A.IsHermitian ∧
        (∃ x : EuclideanSpace ℂ n, 0 < (⟪x, A.toEuclideanLin x⟫_ℂ).re) ∧
        (∃ y : EuclideanSpace ℂ n, (⟪y, A.toEuclideanLin y⟫_ℂ).re < 0) := by
  rw [isIndefinite_iff]
  refine and_congr_right fun hA ↦ ?_
  have hpos : ¬ A.PosSemidef ↔ ∃ y : EuclideanSpace ℂ n, (⟪y, A.toEuclideanLin y⟫_ℂ).re < 0 := by
    rw [posSemidef_iff_isHermitian_and_forall_re_inner_nonneg, and_iff_right hA]
    push Not; rfl
  have hneg : ¬ (-A).PosSemidef ↔ ∃ x : EuclideanSpace ℂ n, 0 < (⟪x, A.toEuclideanLin x⟫_ℂ).re := by
    rw [posSemidef_iff_isHermitian_and_forall_re_inner_nonneg, and_iff_right hA.neg]
    simp only [map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re, Left.nonneg_neg_iff]
    push Not; rfl
  rw [hpos, hneg, and_comm]

end SemidefiniteQuadraticForm

end Papers.arxiv_2205_05051
