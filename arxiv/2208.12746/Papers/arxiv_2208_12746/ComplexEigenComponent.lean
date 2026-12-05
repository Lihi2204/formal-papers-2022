module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristobal Arratia, "A geometric
   decomposition of real diagonalizable matrices with complex eigenvalues", arXiv:2208.12746
   (v1), https://arxiv.org/abs/2208.12746v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2208_12746.GeometricWedge

/-!
# Biorthogonal Spectral Theory and the Real Eigenpair Operator $M_\lambda$

This module formalizes Section "Matrix Diagonalization" and the single-pair decomposition
operator $M_\lambda$ from Section "Real Decomposition with Complex Eigenvalues" of Cristobal
Arratia, *A geometric decomposition of real diagonalizable matrices with complex eigenvalues*
(`arXiv:2208.12746v1`).

## Main declarations

- `Papers.arxiv_2208_12746.realPartVec`, `Papers.arxiv_2208_12746.imagPartVec`, and
  `Papers.arxiv_2208_12746.complexVec`: splitting complex vectors into real and imaginary parts.
- `Papers.arxiv_2208_12746.realCanonicalBlock` and
  `Papers.arxiv_2208_12746.mul_twoColMatrix_eq_twoColMatrix_mul_realCanonicalBlock`: real
  $2 \times 2$ canonical rotation-scaling block
  $\begin{pmatrix} \sigma & \omega \\ -\omega & \sigma \end{pmatrix}$.
- `Papers.arxiv_2208_12746.dotProduct_star_eq_zero_of_ne`,
  `Papers.arxiv_2208_12746.conj_biorthogonal_iff`, and
  `Papers.arxiv_2208_12746.cross_pair_biorthogonal_eq_zero`: biorthogonality between left and
  right eigenvectors.
- `Papers.arxiv_2208_12746.eq_sum_rankOne_of_biorthogonal` and
  `Papers.arxiv_2208_12746.mulVec_eq_sum_rankOne_of_biorthogonal`: biorthogonal rank-one spectral
  expansion of a diagonalizable matrix.
- `Papers.arxiv_2208_12746.complexPairNorm` and `Papers.arxiv_2208_12746.complexEigenComponent`:
  the real geometric eigenpair operator $M_\lambda$.
- `Papers.arxiv_2208_12746.complexEigenComponent_eq_rightBlade`: equality of the left-blade and
  right-blade representations of $M_\lambda$.
- `Papers.arxiv_2208_12746.complexEigenComponent_phase_invariant`,
  `Papers.arxiv_2208_12746.complexEigenComponent_conj_invariant`, and
  `Papers.arxiv_2208_12746.complexEigenComponent_transpose`: phase invariance, complex-conjugate
  invariance, and transpose/left-right interchange symmetry of $M_\lambda$.
- `Papers.arxiv_2208_12746.complexEigenComponent_mulVec_real`,
  `Papers.arxiv_2208_12746.complexEigenComponent_mulVec_imag`,
  `Papers.arxiv_2208_12746.vecMul_real_complexEigenComponent`,
  `Papers.arxiv_2208_12746.vecMul_imag_complexEigenComponent`, and
  `Papers.arxiv_2208_12746.complexEigenComponent_map_ofReal_eq`: eigenvector reproduction and
  equivalence with the complex conjugate rank-one spectral pair.

## Source correspondence

- `draftArXiv1.tex`:
  - Eqs. (1)–(6) (lines 53–93): `rightEigenvector_complexVec_iff`, `realCanonicalBlock`,
    `leftEigenvector_complexVec_iff`, `dotProduct_star_eq_zero_of_ne`,
    `eq_sum_rankOne_of_biorthogonal`, `mulVec_eq_sum_rankOne_of_biorthogonal`.
  - Eqs. (11a)–(11b) & (12a)–(12b) (`eq:biorthogonalities`, lines 168–199):
    `conj_biorthogonal_iff`, `conj_biorthogonal_of_imag_ne_zero`, `cross_pair_biorthogonal_eq_zero`.
  - Eqs. (13a)–(13b) & Eq. (14) (`eq:realDecomposition`, `eq:realDecLeftBlade`,
    `eq:realDecRightBlade`, lines 206–215): `complexPairNorm`, `complexEigenComponent`,
    `complexEigenComponent_eq_rightBlade`.
  - Lines 217–236: `complexEigenComponent_phase_invariant`,
    `complexEigenComponent_conj_invariant`, `complexEigenComponent_transpose`,
    `complexEigenComponent_normal`, `complexEigenComponent_mulVec_real`,
    `complexEigenComponent_mulVec_imag`, `vecMul_real_complexEigenComponent`,
    `vecMul_imag_complexEigenComponent`, `complexEigenComponent_map_ofReal_eq`, and
    `complexEigenComponent_mulVec_eq_zero_of_ortho`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_12746

open scoped Matrix

section ComplexSplitting

variable {n : Type*}

/-- Entrywise real part of a complex vector `v : n → ℂ`. -/
def realPartVec (v : n → ℂ) : n → ℝ :=
  fun i => (v i).re

/-- Entrywise imaginary part of a complex vector `v : n → ℂ`. -/
def imagPartVec (v : n → ℂ) : n → ℝ :=
  fun i => (v i).im

/-- Assemble a complex vector `u + i • v` from real and imaginary vector parts `u v : n → ℝ`. -/
def complexVec (u v : n → ℝ) : n → ℂ :=
  fun i => (u i : ℂ) + (v i : ℂ) * Complex.I

/-- Defining equation for `realPartVec`. -/
theorem realPartVec_def (v : n → ℂ) : realPartVec v = fun i => (v i).re := by
  unfold realPartVec
  rfl

/-- Defining equation for `imagPartVec`. -/
theorem imagPartVec_def (v : n → ℂ) : imagPartVec v = fun i => (v i).im := by
  unfold imagPartVec
  rfl

/-- Defining equation for `complexVec`. -/
theorem complexVec_def (u v : n → ℝ) :
    complexVec u v = fun i => (u i : ℂ) + (v i : ℂ) * Complex.I := by
  unfold complexVec
  rfl

/-- Entrywise evaluation of `realPartVec`. -/
@[simp, grind =]
theorem realPartVec_apply (v : n → ℂ) (i : n) : realPartVec v i = (v i).re := by
  simp [realPartVec_def]

/-- Entrywise evaluation of `imagPartVec`. -/
@[simp, grind =]
theorem imagPartVec_apply (v : n → ℂ) (i : n) : imagPartVec v i = (v i).im := by
  simp [imagPartVec_def]

/-- Entrywise evaluation of `complexVec`. -/
@[simp, grind =]
theorem complexVec_apply (u v : n → ℝ) (i : n) :
    complexVec u v i = (u i : ℂ) + (v i : ℂ) * Complex.I := by
  simp [complexVec_def]

/-- Real part of `complexVec u v` is `u`. -/
@[simp]
theorem realPartVec_complexVec (u v : n → ℝ) : realPartVec (complexVec u v) = u := by
  ext i
  simp

/-- Imaginary part of `complexVec u v` is `v`. -/
@[simp]
theorem imagPartVec_complexVec (u v : n → ℝ) : imagPartVec (complexVec u v) = v := by
  ext i
  simp

/-- Reconstructing a complex vector from its real and imaginary parts. -/
@[simp]
theorem complexVec_realPart_imagPart (v : n → ℂ) :
    complexVec (realPartVec v) (imagPartVec v) = v := by
  ext i
  simp [Complex.re_add_im]

/-- Entrywise complex conjugation of `complexVec u v` negates the imaginary part. -/
@[simp]
theorem star_complexVec (u v : n → ℝ) : star (complexVec u v) = complexVec u (-v) := by
  ext i
  simp [Complex.conj_ofReal]

/-- The real $2 \times 2$ canonical rotation-scaling block
$\begin{pmatrix} \sigma & \omega \\ -\omega & \sigma \end{pmatrix}$ associated to a complex
eigenvalue $\lambda = \sigma + i \omega$. -/
def realCanonicalBlock (σ ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![σ, ω], ![-ω, σ]]

/-- Defining equation for `realCanonicalBlock`. -/
theorem realCanonicalBlock_def (σ ω : ℝ) :
    realCanonicalBlock σ ω = Matrix.of ![![σ, ω], ![-ω, σ]] := by
  unfold realCanonicalBlock
  rfl

/-- Entry `(0, 0)` of `realCanonicalBlock σ ω` is `σ`. -/
@[simp]
theorem realCanonicalBlock_zero_zero (σ ω : ℝ) : realCanonicalBlock σ ω 0 0 = σ := by
  simp [realCanonicalBlock_def]

/-- Entry `(0, 1)` of `realCanonicalBlock σ ω` is `ω`. -/
@[simp]
theorem realCanonicalBlock_zero_one (σ ω : ℝ) : realCanonicalBlock σ ω 0 1 = ω := by
  simp [realCanonicalBlock_def]

/-- Entry `(1, 0)` of `realCanonicalBlock σ ω` is `-ω`. -/
@[simp]
theorem realCanonicalBlock_one_zero (σ ω : ℝ) : realCanonicalBlock σ ω 1 0 = -ω := by
  simp [realCanonicalBlock_def]

/-- Entry `(1, 1)` of `realCanonicalBlock σ ω` is `σ`. -/
@[simp]
theorem realCanonicalBlock_one_one (σ ω : ℝ) : realCanonicalBlock σ ω 1 1 = σ := by
  simp [realCanonicalBlock_def]

/-- The `n × 2` matrix whose columns are `b` and `p`. -/
def twoColMatrix (b p : n → ℝ) : Matrix n (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then b i else p i

/-- Defining equation for `twoColMatrix`. -/
theorem twoColMatrix_def (b p : n → ℝ) :
    twoColMatrix b p = Matrix.of fun i j => if j = 0 then b i else p i := by
  unfold twoColMatrix
  rfl

/-- Column `0` of `twoColMatrix b p` is `b`. -/
@[simp]
theorem twoColMatrix_col_zero (b p : n → ℝ) (i : n) : twoColMatrix b p i 0 = b i := by
  simp [twoColMatrix_def]

/-- Column `1` of `twoColMatrix b p` is `p`. -/
@[simp]
theorem twoColMatrix_col_one (b p : n → ℝ) (i : n) : twoColMatrix b p i 1 = p i := by
  simp [twoColMatrix_def]

end ComplexSplitting

section EigenvectorsAndBiorthogonality

variable {n : Type*} [Fintype n]

/-- A complex vector `b + i • p` is a right eigenvector of a real matrix `M` with eigenvalue
`σ + ω * I` if and only if `M *ᵥ b = σ • b - ω • p` and `M *ᵥ p = σ • p + ω • b`. -/
theorem rightEigenvector_complexVec_iff (M : Matrix n n ℝ) (σ ω : ℝ) (b p : n → ℝ) :
    (M.map Complex.ofReal) *ᵥ complexVec b p = (σ + ω * Complex.I) • complexVec b p ↔
      M *ᵥ b = σ • b - ω • p ∧ M *ᵥ p = σ • p + ω • b := by
  constructor
  · intro h
    constructor
    · ext i
      have hi := congr_arg Complex.re (congr_fun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, complexVec_apply, Pi.smul_apply,
        smul_eq_mul, Pi.sub_apply] at hi ⊢
      rw [Complex.re_sum] at hi
      simp [Complex.mul_re, Complex.mul_im] at hi
      linarith
    · ext i
      have hi := congr_arg Complex.im (congr_fun h i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, complexVec_apply, Pi.smul_apply,
        smul_eq_mul, Pi.add_apply] at hi ⊢
      rw [Complex.im_sum] at hi
      simp [Complex.mul_re, Complex.mul_im] at hi
      linarith
  · rintro ⟨hb, hp⟩
    ext i
    have hbi := congr_fun hb i
    have hpi := congr_fun hp i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, complexVec_apply, Pi.smul_apply,
      smul_eq_mul, Pi.sub_apply, Pi.add_apply] at hbi hpi ⊢
    apply Complex.ext
    · rw [Complex.re_sum]
      simp [Complex.mul_re, Complex.mul_im]
      linarith
    · rw [Complex.im_sum]
      simp [Complex.mul_re, Complex.mul_im]
      linarith

/-- Matrix-block form of the real canonical $2 \times 2$ invariant plane relation:
`M * [b p] = [b p] * [[σ, ω], [-ω, σ]]` if and only if `M *ᵥ b = σ • b - ω • p` and
`M *ᵥ p = σ • p + ω • b`. -/
theorem mul_twoColMatrix_eq_twoColMatrix_mul_realCanonicalBlock
    (M : Matrix n n ℝ) (σ ω : ℝ) (b p : n → ℝ) :
    M * twoColMatrix b p = twoColMatrix b p * realCanonicalBlock σ ω ↔
      M *ᵥ b = σ • b - ω • p ∧ M *ᵥ p = σ • p + ω • b := by
  constructor
  · intro h
    constructor
    · ext i
      have h0 := congr_fun (congr_fun h i) 0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
        mul_comm] using h0
    · ext i
      have h1 := congr_fun (congr_fun h i) 1
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm,
        mul_comm] using h1
  · rintro ⟨hb, hp⟩
    ext i j
    fin_cases j
    · have hbi := congr_fun hb i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
        mul_comm] using hbi
    · have hpi := congr_fun hp i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm,
        mul_comm] using hpi

/-- A complex vector `d + i • q` satisfies the left eigenvector equation
`(d + i • q)† * M = (σ + ω * I) • (d + i • q)†` for a real matrix `M` if and only if
`d ᵥ* M = σ • d + ω • q` and `q ᵥ* M = σ • q - ω • d`. -/
theorem leftEigenvector_complexVec_iff (M : Matrix n n ℝ) (σ ω : ℝ) (d q : n → ℝ) :
    star (complexVec d q) ᵥ* (M.map Complex.ofReal) =
        (σ + ω * Complex.I) • star (complexVec d q) ↔
      d ᵥ* M = σ • d + ω • q ∧ q ᵥ* M = σ • q - ω • d := by
  constructor
  · intro h
    constructor
    · ext j
      have hj := congr_arg Complex.re (congr_fun h j)
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, star_complexVec, complexVec_apply,
        Pi.neg_apply, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hj ⊢
      rw [Complex.re_sum] at hj
      simp [Complex.mul_re, Complex.mul_im] at hj
      linarith
    · ext j
      have hj := congr_arg Complex.im (congr_fun h j)
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, star_complexVec, complexVec_apply,
        Pi.neg_apply, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hj ⊢
      rw [Complex.im_sum] at hj
      simp [Complex.mul_re, Complex.mul_im] at hj
      linarith
  · rintro ⟨hd, hq⟩
    ext j
    have hdj := congr_fun hd j
    have hqj := congr_fun hq j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, star_complexVec, complexVec_apply,
      Pi.neg_apply, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.sub_apply] at hdj hqj ⊢
    apply Complex.ext
    · rw [Complex.re_sum]
      simp [Complex.mul_re, Complex.mul_im]
      linarith
    · rw [Complex.im_sum]
      simp [Complex.mul_re, Complex.mul_im]
      linarith

/-- Equivalence between left eigenvector `d† * A = lam • d†` and conjugate-transpose right
eigenvector `Aᴴ *ᵥ d = star lam • d`. -/
theorem leftEigenvector_iff_conjTranspose_mulVec
    (A : Matrix n n ℂ) (lam : ℂ) (d : n → ℂ) :
    star d ᵥ* A = lam • star d ↔ Aᴴ *ᵥ d = star lam • d := by
  constructor
  · intro h
    ext i
    have hi := congr_arg star (congr_fun h i)
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      mul_comm] using hi
  · intro h
    ext j
    have hj := congr_arg star (congr_fun h j)
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      mul_comm] using hj

/-- Biorthogonality of left and right eigenvectors associated to distinct eigenvalues:
if `d† * A = lam₁ • d†` and `A *ᵥ b = lam₂ • b` with `lam₁ ≠ lam₂`, then `d† ⬝ᵥ b = 0`. -/
theorem dotProduct_star_eq_zero_of_ne {A : Matrix n n ℂ} {lam₁ lam₂ : ℂ}
    {d b : n → ℂ} (hd : star d ᵥ* A = lam₁ • star d) (hb : A *ᵥ b = lam₂ • b)
    (hne : lam₁ ≠ lam₂) :
    star d ⬝ᵥ b = 0 := by
  have h1 : (star d ᵥ* A) ⬝ᵥ b = lam₁ * (star d ⬝ᵥ b) := by
    rw [hd, smul_dotProduct, smul_eq_mul]
  have h2 : star d ⬝ᵥ (A *ᵥ b) = lam₂ * (star d ⬝ᵥ b) := by
    rw [hb, dotProduct_smul, smul_eq_mul]
  have hassoc : (star d ᵥ* A) ⬝ᵥ b = star d ⬝ᵥ (A *ᵥ b) :=
    (Matrix.dotProduct_mulVec (star d) A b).symm
  have hdiff : (lam₁ - lam₂) * (star d ⬝ᵥ b) = 0 := by
    rw [sub_mul, ← h1, ← h2, hassoc, sub_self]
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-- Conjugate biorthogonality `(d*)† ⬝ᵥ b = 0` for `b = b_r + i p` and `d = d_r + i q` is
equivalent to the real system `d_r ⬝ᵥ b_r = q ⬝ᵥ p` and `q ⬝ᵥ b_r = -(d_r ⬝ᵥ p)`. -/
theorem conj_biorthogonal_iff (b p d q : n → ℝ) :
    star (star (complexVec d q)) ⬝ᵥ complexVec b p = 0 ↔
      d ⬝ᵥ b = q ⬝ᵥ p ∧ q ⬝ᵥ b = -(d ⬝ᵥ p) := by
  rw [star_star]
  have hre : (complexVec d q ⬝ᵥ complexVec b p).re = d ⬝ᵥ b - q ⬝ᵥ p := by
    simp [dotProduct, complexVec_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  have him : (complexVec d q ⬝ᵥ complexVec b p).im = q ⬝ᵥ b + d ⬝ᵥ p := by
    simp [dotProduct, complexVec_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib,
      add_comm]
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, hre, him]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨sub_eq_zero.mp h1, eq_neg_of_add_eq_zero_left h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨sub_eq_zero.mpr h1, add_eq_zero_iff_eq_neg.mpr h2⟩

/-- For a non-real eigenvalue `lam = σ + ω * I` (`ω ≠ 0`), any right eigenvector `b + i • p` and
left eigenvector `d + i • q` of a real matrix `M` automatically satisfy the conjugate
biorthogonality conditions `d ⬝ᵥ b = q ⬝ᵥ p` and `q ⬝ᵥ b = -(d ⬝ᵥ p)`. -/
theorem conj_biorthogonal_of_imag_ne_zero {M : Matrix n n ℝ} {σ ω : ℝ} {b p d q : n → ℝ}
    (hb : (M.map Complex.ofReal) *ᵥ complexVec b p = (σ + ω * Complex.I) • complexVec b p)
    (hd : star (complexVec d q) ᵥ* (M.map Complex.ofReal) =
      (σ + ω * Complex.I) • star (complexVec d q))
    (hω : ω ≠ 0) :
    d ⬝ᵥ b = q ⬝ᵥ p ∧ q ⬝ᵥ b = -(d ⬝ᵥ p) := by
  have hd_conj : star (star (complexVec d q)) ᵥ* (M.map Complex.ofReal) =
      star (σ + ω * Complex.I) • star (star (complexVec d q)) := by
    ext j
    have hj := congr_arg star (congr_fun hd j)
    simpa [Matrix.vecMul, dotProduct, Matrix.map_apply, Complex.conj_ofReal] using hj
  have hne : star (σ + ω * Complex.I) ≠ (σ + ω * Complex.I : ℂ) := by
    intro heq
    have him := congr_arg Complex.im heq
    simp at him
    have hω0 : ω = 0 := by linarith
    exact hω hω0
  exact (conj_biorthogonal_iff b p d q).mp
    (dotProduct_star_eq_zero_of_ne hd_conj hb hne)

private lemma dotProduct_complexVec (u₁ v₁ u₂ v₂ : n → ℝ) :
    complexVec u₁ v₁ ⬝ᵥ complexVec u₂ v₂ =
      ((u₁ ⬝ᵥ u₂ - v₁ ⬝ᵥ v₂ : ℝ) : ℂ) + ((u₁ ⬝ᵥ v₂ + v₁ ⬝ᵥ u₂ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [dotProduct, complexVec_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  · simp [dotProduct, complexVec_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]

/-- If `d + i • q` is orthogonal to both `b + i • p` and `(b + i • p)*` (as holds for left and
right eigenvectors belonging to distinct complex conjugate eigenvalue pairs), then all four real
cross inner products vanish. -/
theorem cross_pair_biorthogonal_eq_zero {b p d q : n → ℝ}
    (h₁ : star (complexVec d q) ⬝ᵥ complexVec b p = 0)
    (h₂ : star (star (complexVec d q)) ⬝ᵥ complexVec b p = 0) :
    d ⬝ᵥ b = 0 ∧ q ⬝ᵥ p = 0 ∧ q ⬝ᵥ b = 0 ∧ d ⬝ᵥ p = 0 := by
  rcases (conj_biorthogonal_iff b p d q).mp h₂ with ⟨hdb_qp, hqb_dp⟩
  rw [star_complexVec, dotProduct_complexVec, neg_dotProduct, neg_dotProduct] at h₁
  have h1_re : d ⬝ᵥ b + q ⬝ᵥ p = 0 := by
    have hre := congr_arg Complex.re h₁
    simp at hre
    linarith
  have h1_im : d ⬝ᵥ p - q ⬝ᵥ b = 0 := by
    have him := congr_arg Complex.im h₁
    simp at him
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Biorthogonal rank-one spectral expansion: if `{b_i}` is a basis of right eigenvectors of `A`
with eigenvalues `{lam_i}` and `{d_i}` is a biorthogonal family (`star (d_i) ⬝ᵥ b_j = 0` for
`i ≠ j` and `star (d_i) ⬝ᵥ b_i ≠ 0`), then
`A = ∑ i, (lam i / (star (d i) ⬝ᵥ b i)) • Matrix.vecMulVec (b i) (star (d i))`. -/
theorem eq_sum_rankOne_of_biorthogonal {ι : Type*} [Fintype ι]
    (A : Matrix n n ℂ) (b : Module.Basis ι ℂ (n → ℂ)) (d : ι → (n → ℂ)) (lam : ι → ℂ)
    (hb : ∀ i, A *ᵥ b i = lam i • b i)
    (hortho : ∀ i j, i ≠ j → star (d i) ⬝ᵥ b j = 0)
    (hdiag : ∀ i, star (d i) ⬝ᵥ b i ≠ 0) :
    A = ∑ i : ι, (lam i / (star (d i) ⬝ᵥ b i)) • Matrix.vecMulVec (b i) (star (d i)) := by
  classical
  have hvec : ∀ x : n → ℂ,
      A *ᵥ x = (∑ i : ι, (lam i / (star (d i) ⬝ᵥ b i)) •
        Matrix.vecMulVec (b i) (star (d i))) *ᵥ x := by
    intro x
    have hx : x = ∑ j : ι, b.repr x j • b j := (b.sum_repr x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, hb j, Matrix.mulVec_smul]
    congr 1
    rw [Matrix.sum_mulVec]
    have hterm : ∀ i : ι,
        ((lam i / (star (d i) ⬝ᵥ b i)) • Matrix.vecMulVec (b i) (star (d i))) *ᵥ b j =
          if i = j then lam j • b j else 0 := by
      intro i
      rw [Matrix.smul_mulVec]
      ext k
      have hmv : (Matrix.vecMulVec (b i) (star (d i)) *ᵥ b j) k =
          (star (d i) ⬝ᵥ b j) * b i k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun m _ => by ring)
      by_cases hij : i = j
      · subst hij
        simp only [Pi.smul_apply, smul_eq_mul, hmv, ↓reduceIte]
        rw [← mul_assoc, div_mul_cancel₀ _ (hdiag i)]
      · simp only [Pi.smul_apply, smul_eq_mul, hmv, hortho i j hij, hij, ↓reduceIte,
          Pi.zero_apply]
        ring
    simp_rw [hterm]
    simp
  ext r c
  have hcol := congr_fun (hvec (Pi.single c (1 : ℂ))) r
  simpa [Matrix.mulVec_single] using hcol

/-- Action of a biorthogonally diagonalizable matrix on a vector `x`:
`A *ᵥ x = ∑ i, (lam i * (star (d i) ⬝ᵥ x) / (star (d i) ⬝ᵥ b i)) • b i`. -/
theorem mulVec_eq_sum_rankOne_of_biorthogonal {ι : Type*} [Fintype ι]
    (A : Matrix n n ℂ) (b : Module.Basis ι ℂ (n → ℂ)) (d : ι → (n → ℂ)) (lam : ι → ℂ)
    (hb : ∀ i, A *ᵥ b i = lam i • b i)
    (hortho : ∀ i j, i ≠ j → star (d i) ⬝ᵥ b j = 0)
    (hdiag : ∀ i, star (d i) ⬝ᵥ b i ≠ 0) (x : n → ℂ) :
    A *ᵥ x = ∑ i : ι, (lam i * (star (d i) ⬝ᵥ x) / (star (d i) ⬝ᵥ b i)) • b i := by
  have hA := eq_sum_rankOne_of_biorthogonal A b d lam hb hortho hdiag
  conv_lhs => rw [hA]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec]
  ext k
  have hmv : (Matrix.vecMulVec (b i) (star (d i)) *ᵥ x) k = (star (d i) ⬝ᵥ x) * b i k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  simp only [Pi.smul_apply, smul_eq_mul, hmv]
  ring

end EigenvectorsAndBiorthogonality

section ComplexEigenComponent

variable {n : Type*} [Fintype n]

/-- The real normalization factor
$\nu = (\mathbf{d} \cdot \mathbf{b})^2 + (\mathbf{q} \cdot \mathbf{b})^2$
for a complex conjugate eigenpair. -/
def complexPairNorm (b d q : n → ℝ) : ℝ :=
  (d ⬝ᵥ b) ^ 2 + (q ⬝ᵥ b) ^ 2

/-- Defining equation for `complexPairNorm`. -/
theorem complexPairNorm_def (b d q : n → ℝ) :
    complexPairNorm b d q = (d ⬝ᵥ b) ^ 2 + (q ⬝ᵥ b) ^ 2 := by
  unfold complexPairNorm
  rfl

/-- `complexPairNorm` is always non-negative. -/
theorem complexPairNorm_nonneg (b d q : n → ℝ) : 0 ≤ complexPairNorm b d q := by
  rw [complexPairNorm_def]
  positivity

/-- Under conjugate biorthogonality `d ⬝ᵥ b = q ⬝ᵥ p` and `q ⬝ᵥ b = -(d ⬝ᵥ p)`, the complex
inner product satisfies `d† ⬝ᵥ b = 2 * (d ⬝ᵥ b) - 2 * (q ⬝ᵥ b) * I`. -/
theorem dotProduct_star_complexVec_of_biorthogonal {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p)) :
    star (complexVec d q) ⬝ᵥ complexVec b p =
      (2 * (d ⬝ᵥ b) : ℝ) - (2 * (q ⬝ᵥ b) : ℝ) * Complex.I := by
  rw [star_complexVec, dotProduct_complexVec, neg_dotProduct, neg_dotProduct, h₁,
    show d ⬝ᵥ p = -(q ⬝ᵥ b) by linarith]
  push_cast
  ring

/-- Under conjugate biorthogonality, `Complex.normSq (d† ⬝ᵥ b) = 4 * complexPairNorm b d q`. -/
theorem normSq_dotProduct_star_complexVec {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p)) :
    Complex.normSq (star (complexVec d q) ⬝ᵥ complexVec b p) =
      4 * complexPairNorm b d q := by
  rw [dotProduct_star_complexVec_of_biorthogonal h₁ h₂, complexPairNorm_def]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero]
  ring

/-- The real geometric eigenpair component $M_\lambda$ associated to a complex conjugate eigenvalue
pair $\lambda = \sigma \pm i \omega$, right eigenvector $b = \mathbf{b} + i\mathbf{p}$, and
left eigenvector $d = \mathbf{d} + i\mathbf{q}$:
$$M_\lambda = \frac{1}{\nu} (\mathbf{b} \wedge \mathbf{p})
  \left[\omega (\mathbf{d}\mathbf{d}^T + \mathbf{q}\mathbf{q}^T)
  - \sigma (\mathbf{d} \wedge \mathbf{q})\right].$$ -/
noncomputable def complexEigenComponent (σ ω : ℝ) (b p d q : n → ℝ) : Matrix n n ℝ :=
  (complexPairNorm b d q)⁻¹ •
    (outerWedge b p *
      (ω • (Matrix.vecMulVec d d + Matrix.vecMulVec q q) - σ • outerWedge d q))

/-- Defining formula for `complexEigenComponent`. -/
theorem complexEigenComponent_def (σ ω : ℝ) (b p d q : n → ℝ) :
    complexEigenComponent σ ω b p d q =
      (complexPairNorm b d q)⁻¹ •
        (outerWedge b p *
          (ω • (Matrix.vecMulVec d d + Matrix.vecMulVec q q) - σ • outerWedge d q)) := by
  unfold complexEigenComponent
  rfl

/-- Right action of `complexEigenComponent σ ω b p d q` on a vector `x`, expressed directly in
terms of real dot products and the vectors `b, p, d, q`. -/
theorem complexEigenComponent_mulVec (σ ω : ℝ) (b p d q x : n → ℝ) :
    complexEigenComponent σ ω b p d q *ᵥ x =
      (complexPairNorm b d q)⁻¹ •
        (((ω * (d ⬝ᵥ x) - σ * (q ⬝ᵥ x)) * (p ⬝ᵥ d) +
            (ω * (q ⬝ᵥ x) + σ * (d ⬝ᵥ x)) * (p ⬝ᵥ q)) • b -
          ((ω * (d ⬝ᵥ x) - σ * (q ⬝ᵥ x)) * (b ⬝ᵥ d) +
            (ω * (q ⬝ᵥ x) + σ * (d ⬝ᵥ x)) * (b ⬝ᵥ q)) • p) := by
  rw [complexEigenComponent_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hinner :
      (ω • (Matrix.vecMulVec d d + Matrix.vecMulVec q q) - σ • outerWedge d q) *ᵥ x =
        (ω * (d ⬝ᵥ x) - σ * (q ⬝ᵥ x)) • d + (ω * (q ⬝ᵥ x) + σ * (d ⬝ᵥ x)) • q := by
    ext i
    have hdd : (Matrix.vecMulVec d d *ᵥ x) i = (d ⬝ᵥ x) * d i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hqq : (Matrix.vecMulVec q q *ᵥ x) i = (q ⬝ᵥ x) * q i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, outerWedge_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdd, hqq]
    ring
  rw [hinner, outerWedge_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Equivalence of the left-blade and right-blade representations of $M_\lambda$ under
conjugate biorthogonality `d ⬝ᵥ b = q ⬝ᵥ p` and `q ⬝ᵥ b = -(d ⬝ᵥ p)`:
$$M_\lambda = \frac{1}{\nu}\left[\omega(\mathbf{b}\mathbf{b}^T + \mathbf{p}\mathbf{p}^T)
  - \sigma(\mathbf{b} \wedge \mathbf{p})\right](\mathbf{d} \wedge \mathbf{q}).$$ -/
theorem complexEigenComponent_eq_rightBlade (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p)) :
    complexEigenComponent σ ω b p d q =
      (complexPairNorm b d q)⁻¹ •
        ((ω • (Matrix.vecMulVec b b + Matrix.vecMulVec p p) - σ • outerWedge b p) *
          outerWedge d q) := by
  classical
  ext i j
  have hcol :
      complexEigenComponent σ ω b p d q *ᵥ Pi.single j (1 : ℝ) =
        ((complexPairNorm b d q)⁻¹ •
          ((ω • (Matrix.vecMulVec b b + Matrix.vecMulVec p p) - σ • outerWedge b p) *
            outerWedge d q)) *ᵥ Pi.single j (1 : ℝ) := by
    set x : n → ℝ := Pi.single j (1 : ℝ)
    rw [complexEigenComponent_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have hrhs :
        ((ω • (Matrix.vecMulVec b b + Matrix.vecMulVec p p) - σ • outerWedge b p) *ᵥ
            (outerWedge d q *ᵥ x)) =
          ((ω * (d ⬝ᵥ x) - σ * (q ⬝ᵥ x)) * (p ⬝ᵥ d) +
              (ω * (q ⬝ᵥ x) + σ * (d ⬝ᵥ x)) * (p ⬝ᵥ q)) • b -
            ((ω * (d ⬝ᵥ x) - σ * (q ⬝ᵥ x)) * (b ⬝ᵥ d) +
              (ω * (q ⬝ᵥ x) + σ * (d ⬝ᵥ x)) * (b ⬝ᵥ q)) • p := by
      ext k
      have hbb : ∀ y : n → ℝ, (Matrix.vecMulVec b b *ᵥ y) k = (b ⬝ᵥ y) * b k := by
        intro y
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      have hpp : ∀ y : n → ℝ, (Matrix.vecMulVec p p *ᵥ y) k = (p ⬝ᵥ y) * p k := by
        intro y
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, outerWedge_mulVec,
        hbb, hpp, dotProduct_sub, dotProduct_smul, smul_eq_mul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply]
      have hpd : p ⬝ᵥ d = d ⬝ᵥ p := dotProduct_comm p d
      have hpq : p ⬝ᵥ q = q ⬝ᵥ p := dotProduct_comm p q
      have hbd : b ⬝ᵥ d = d ⬝ᵥ b := dotProduct_comm b d
      have hbq : b ⬝ᵥ q = q ⬝ᵥ b := dotProduct_comm b q
      rw [hpd, hpq, hbd, hbq, h₁, h₂]
      ring
    rw [hrhs]
  have h1 := congr_fun hcol i
  simpa [Matrix.mulVec_single] using h1

/-- Complex-conjugate invariance: replacing `λ = σ + i ω` by `λ* = σ - i ω` and `(b, d)` by
`(b*, d*)` (i.e. `(ω, p, q) ↦ (-ω, -p, -q)`) leaves $M_\lambda$ unchanged. -/
theorem complexEigenComponent_conj_invariant (σ ω : ℝ) (b p d q : n → ℝ) :
    complexEigenComponent σ (-ω) b (-p) d (-q) = complexEigenComponent σ ω b p d q := by
  ext i j
  simp only [complexEigenComponent_def, complexPairNorm_def, outerWedge_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Pi.neg_apply, dotProduct, neg_mul, mul_neg]
  have hden : (∑ i : n, d i * b i) ^ 2 + (∑ x : n, -(q x * b x)) ^ 2 =
      (∑ i : n, d i * b i) ^ 2 + (∑ i : n, q i * b i) ^ 2 := by
    simp [Finset.sum_neg_distrib]
  rw [hden]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- Complex phase invariance: for biorthogonal `(b, p)` and `(d, q)`, rotating `(b, p)` by
`(cos θ, sin θ)` (`b + i p ↦ e^{i θ} (b + i p)`) and `(d, q)` by `(cos φ, sin φ)`
(`d + i q ↦ e^{i φ} (d + i q)`) leaves $M_\lambda$ unchanged. -/
theorem complexEigenComponent_phase_invariant (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p)) (θ φ : ℝ) :
    complexEigenComponent σ ω
        (Real.cos θ • b - Real.sin θ • p) (Real.sin θ • b + Real.cos θ • p)
        (Real.cos φ • d - Real.sin φ • q) (Real.sin φ • d + Real.cos φ • q) =
      complexEigenComponent σ ω b p d q := by
  have hwedge_bp :
      outerWedge (Real.cos θ • b - Real.sin θ • p) (Real.sin θ • b + Real.cos θ • p) =
        outerWedge b p := outerWedge_rotate b p θ
  have hwedge_dq :
      outerWedge (Real.cos φ • d - Real.sin φ • q) (Real.sin φ • d + Real.cos φ • q) =
        outerWedge d q := outerWedge_rotate d q φ
  have hsym_dq :
      Matrix.vecMulVec (Real.cos φ • d - Real.sin φ • q) (Real.cos φ • d - Real.sin φ • q) +
        Matrix.vecMulVec (Real.sin φ • d + Real.cos φ • q) (Real.sin φ • d + Real.cos φ • q) =
      Matrix.vecMulVec d d + Matrix.vecMulVec q q := by
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    calc
      (Real.cos φ * d i - Real.sin φ * q i) * (Real.cos φ * d j - Real.sin φ * q j) +
          (Real.sin φ * d i + Real.cos φ * q i) * (Real.sin φ * d j + Real.cos φ * q j)
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (d i * d j + q i * q j) := by ring
      _ = d i * d j + q i * q j := by rw [htrig, one_mul]
  have hnorm :
      complexPairNorm (Real.cos θ • b - Real.sin θ • p)
        (Real.cos φ • d - Real.sin φ • q) (Real.sin φ • d + Real.cos φ • q) =
      complexPairNorm b d q := by
    rw [complexPairNorm_def, complexPairNorm_def]
    set u := Real.cos θ • b - Real.sin θ • p
    have hdu : (Real.cos φ • d - Real.sin φ • q) ⬝ᵥ u =
        Real.cos φ * (d ⬝ᵥ u) - Real.sin φ * (q ⬝ᵥ u) := by
      simp [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have hqu : (Real.sin φ • d + Real.cos φ • q) ⬝ᵥ u =
        Real.sin φ * (d ⬝ᵥ u) + Real.cos φ * (q ⬝ᵥ u) := by
      simp [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hdu, hqu]
    have htrigφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have hstep1 :
        (Real.cos φ * (d ⬝ᵥ u) - Real.sin φ * (q ⬝ᵥ u)) ^ 2 +
          (Real.sin φ * (d ⬝ᵥ u) + Real.cos φ * (q ⬝ᵥ u)) ^ 2 =
        (d ⬝ᵥ u) ^ 2 + (q ⬝ᵥ u) ^ 2 := by
      calc
        (Real.cos φ * (d ⬝ᵥ u) - Real.sin φ * (q ⬝ᵥ u)) ^ 2 +
            (Real.sin φ * (d ⬝ᵥ u) + Real.cos φ * (q ⬝ᵥ u)) ^ 2
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * ((d ⬝ᵥ u) ^ 2 + (q ⬝ᵥ u) ^ 2) := by ring
        _ = (d ⬝ᵥ u) ^ 2 + (q ⬝ᵥ u) ^ 2 := by rw [htrigφ, one_mul]
    rw [hstep1]
    have hdu2 : d ⬝ᵥ u = Real.cos θ * (d ⬝ᵥ b) - Real.sin θ * (d ⬝ᵥ p) := by
      simp [u, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hqu2 : q ⬝ᵥ u = Real.cos θ * (q ⬝ᵥ b) - Real.sin θ * (q ⬝ᵥ p) := by
      simp [u, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hdu2, hqu2, h₁, h₂]
    have htrigθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc
      (Real.cos θ * (q ⬝ᵥ p) - Real.sin θ * (d ⬝ᵥ p)) ^ 2 +
          (Real.cos θ * -(d ⬝ᵥ p) - Real.sin θ * (q ⬝ᵥ p)) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((q ⬝ᵥ p) ^ 2 + (-(d ⬝ᵥ p)) ^ 2) := by ring
      _ = (q ⬝ᵥ p) ^ 2 + (-(d ⬝ᵥ p)) ^ 2 := by rw [htrigθ, one_mul]
  rw [complexEigenComponent_def, complexEigenComponent_def, hnorm, hwedge_bp, hsym_dq, hwedge_dq]

private lemma complexPairNorm_swap {b p d q : n → ℝ}
    (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p)) :
    complexPairNorm d b p = complexPairNorm b d q := by
  rw [complexPairNorm_def, complexPairNorm_def, dotProduct_comm b d, dotProduct_comm p d, h₂]
  ring

/-- Transpose symmetry: interchanging right and left eigenspace vectors `(b, p) ↔ (d, q)`
corresponds to matrix transposition and negating `ω`. -/
theorem complexEigenComponent_transpose (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p)) :
    (complexEigenComponent σ ω b p d q)ᵀ = complexEigenComponent σ (-ω) d q b p := by
  have h₁' : b ⬝ᵥ d = p ⬝ᵥ q := by
    rw [dotProduct_comm b d, dotProduct_comm p q, h₁]
  have h₂' : p ⬝ᵥ d = -(b ⬝ᵥ q) := by
    rw [dotProduct_comm p d, dotProduct_comm b q]
    linarith
  rw [complexEigenComponent_eq_rightBlade σ (-ω) h₁' h₂',
    complexEigenComponent_def, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_add, outerWedge_transpose, outerWedge_transpose,
    Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, complexPairNorm_swap h₂]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- For a real normal matrix `M` (`M * Mᵀ = Mᵀ * M`) and a non-real eigenpair
`M.map Complex.ofReal *ᵥ (b + i p) = (σ + i ω) • (b + i p)` with `ω ≠ 0`, the vector `b + i p`
is also a left eigenvector `(b + i p)† * M.map Complex.ofReal = (σ + i ω) • (b + i p)†`, so
conjugate biorthogonality yields `b ⬝ᵥ b = p ⬝ᵥ p` and `p ⬝ᵥ b = 0`. -/
theorem normal_rightEigenvector_ortho {M : Matrix n n ℝ} {σ ω : ℝ} {b p : n → ℝ}
    (hnormal : M * Mᵀ = Mᵀ * M)
    (hb : (M.map Complex.ofReal) *ᵥ complexVec b p = (σ + ω * Complex.I) • complexVec b p)
    (hω : ω ≠ 0) :
    star (complexVec b p) ᵥ* (M.map Complex.ofReal) =
        (σ + ω * Complex.I) • star (complexVec b p) ∧
      b ⬝ᵥ b = p ⬝ᵥ p ∧ p ⬝ᵥ b = 0 := by
  let A : Matrix n n ℂ := M.map Complex.ofReal
  let v : n → ℂ := complexVec b p
  let lam : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
  have hA_normal : A * Aᴴ = Aᴴ * A := by
    ext i j
    have hij := congr_arg Complex.ofReal (congr_fun (congr_fun hnormal i) j)
    simpa [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Complex.conj_ofReal] using hij
  have hvec_mul : ∀ w : n → ℂ, star (A *ᵥ w) = star w ᵥ* Aᴴ := by
    intro w
    ext k
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hvec_mulH : ∀ w : n → ℂ, star (Aᴴ *ᵥ w) = star w ᵥ* A := by
    intro w
    ext k
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hnorm_eq : ∀ w : n → ℂ,
      star (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = star (Aᴴ *ᵥ w) ⬝ᵥ (Aᴴ *ᵥ w) := by
    intro w
    calc
      star (A *ᵥ w) ⬝ᵥ (A *ᵥ w)
        = (star w ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ w) := by rw [hvec_mul]
      _ = star w ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ w)) := (Matrix.dotProduct_mulVec (star w) Aᴴ (A *ᵥ w)).symm
      _ = star w ⬝ᵥ ((Aᴴ * A) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = star w ⬝ᵥ ((A * Aᴴ) *ᵥ w) := by rw [hA_normal]
      _ = star w ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ w)) := by rw [Matrix.mulVec_mulVec]
      _ = (star w ᵥ* A) ⬝ᵥ (Aᴴ *ᵥ w) := Matrix.dotProduct_mulVec (star w) A (Aᴴ *ᵥ w)
      _ = star (Aᴴ *ᵥ w) ⬝ᵥ (Aᴴ *ᵥ w) := by rw [hvec_mulH]
  have hker : ∀ w : n → ℂ, star w ⬝ᵥ w = 0 → w = 0 := by
    intro w hw
    ext i
    have hsum_re : ∑ j' : n, ((w j').re ^ 2 + (w j').im ^ 2) = 0 := by
      have hre := congr_arg Complex.re hw
      have hterm : ∀ j' : n, (star (w j') * w j').re = (w j').re ^ 2 + (w j').im ^ 2 := by
        intro j'
        simp [Complex.mul_re]
        ring
      rw [dotProduct, Complex.re_sum, Complex.zero_re] at hre
      rw [← hre]
      exact Finset.sum_congr rfl fun j' _ => (hterm j').symm
    have hzero : (w i).re ^ 2 + (w i).im ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => by positivity).mp
        hsum_re i (Finset.mem_univ i)
    simp only [Pi.zero_apply]
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im]
  have hshift_norm :
      star (Aᴴ *ᵥ v - star lam • v) ⬝ᵥ (Aᴴ *ᵥ v - star lam • v) =
        star (A *ᵥ v - lam • v) ⬝ᵥ (A *ᵥ v - lam • v) := by
    have h1 : star (Aᴴ *ᵥ v - star lam • v) ⬝ᵥ (Aᴴ *ᵥ v - star lam • v) =
        star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) - lam * (star v ⬝ᵥ (Aᴴ *ᵥ v)) -
          star lam * (star (Aᴴ *ᵥ v) ⬝ᵥ v) + star lam * lam * (star v ⬝ᵥ v) := by
      simp only [star_sub, star_smul, star_star, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have h2 : star (A *ᵥ v - lam • v) ⬝ᵥ (A *ᵥ v - lam • v) =
        star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) - lam * (star (A *ᵥ v) ⬝ᵥ v) -
          star lam * (star v ⬝ᵥ (A *ᵥ v)) + star lam * lam * (star v ⬝ᵥ v) := by
      simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    have hcross1 : star v ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ v) ⬝ᵥ v := by
      rw [hvec_mul, Matrix.dotProduct_mulVec]
    have hcross2 : star (Aᴴ *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (A *ᵥ v) := by
      rw [hvec_mulH, Matrix.dotProduct_mulVec]
    rw [h1, h2, hnorm_eq v, hcross1, hcross2]
  have hAv_sub : A *ᵥ v - lam • v = 0 := sub_eq_zero.mpr hb
  have hAhv_sub : Aᴴ *ᵥ v - star lam • v = 0 := by
    apply hker
    rw [hshift_norm, hAv_sub, dotProduct_zero]
  have hAhv : Aᴴ *ᵥ v = star lam • v := sub_eq_zero.mp hAhv_sub
  have hleft : star v ᵥ* A = lam • star v :=
    (leftEigenvector_iff_conjTranspose_mulVec A lam v).mpr hAhv
  have hbio := conj_biorthogonal_of_imag_ne_zero hb hleft hω
  exact ⟨hleft, hbio.1, by linarith [hbio.2, dotProduct_comm b p]⟩

/-- Normal-matrix specialization: when `d = b` and `q = p` with `b ⬝ᵥ b = p ⬝ᵥ p`, `p ⬝ᵥ b = 0`,
and `b ⬝ᵥ b ≠ 0`, $M_\lambda$ reduces to
`(b ⬝ᵥ b)⁻¹ • (σ • (b bᵀ + p pᵀ) + ω • (b ∧ p))`. -/
theorem complexEigenComponent_normal (σ ω : ℝ) {b p : n → ℝ}
    (hnorm : b ⬝ᵥ b = p ⬝ᵥ p) (hortho : p ⬝ᵥ b = 0) (hne : b ⬝ᵥ b ≠ 0) :
    complexEigenComponent σ ω b p b p =
      (b ⬝ᵥ b)⁻¹ • (σ • (Matrix.vecMulVec b b + Matrix.vecMulVec p p) + ω • outerWedge b p) := by
  classical
  ext i j
  have hcol :
      complexEigenComponent σ ω b p b p *ᵥ Pi.single j (1 : ℝ) =
        ((b ⬝ᵥ b)⁻¹ •
          (σ • (Matrix.vecMulVec b b + Matrix.vecMulVec p p) + ω • outerWedge b p)) *ᵥ
            Pi.single j (1 : ℝ) := by
    set x : n → ℝ := Pi.single j (1 : ℝ)
    rw [complexEigenComponent_mulVec, complexPairNorm_def, hortho, Matrix.smul_mulVec]
    have hbp : b ⬝ᵥ p = 0 := by rw [dotProduct_comm, hortho]
    have hbb : ∀ y : n → ℝ, ∀ k : n, (Matrix.vecMulVec b b *ᵥ y) k = (b ⬝ᵥ y) * b k := by
      intro y k
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hpp : ∀ y : n → ℝ, ∀ k : n, (Matrix.vecMulVec p p *ᵥ y) k = (p ⬝ᵥ y) * p k := by
      intro y k
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    ext k
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, outerWedge_mulVec, hbb, hpp,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hbp, ← hnorm]
    have hsq : ((b ⬝ᵥ b) ^ 2 + 0 ^ 2)⁻¹ * (b ⬝ᵥ b) = (b ⬝ᵥ b)⁻¹ := by
      field_simp [hne]
      ring
    calc
      ((b ⬝ᵥ b) ^ 2 + 0 ^ 2)⁻¹ *
          (((ω * (b ⬝ᵥ x) - σ * (p ⬝ᵥ x)) * 0 + (ω * (p ⬝ᵥ x) + σ * (b ⬝ᵥ x)) * (b ⬝ᵥ b)) * b k -
            ((ω * (b ⬝ᵥ x) - σ * (p ⬝ᵥ x)) * (b ⬝ᵥ b) + (ω * (p ⬝ᵥ x) + σ * (b ⬝ᵥ x)) * 0) * p k)
        = (((b ⬝ᵥ b) ^ 2 + 0 ^ 2)⁻¹ * (b ⬝ᵥ b)) *
            ((σ * (b ⬝ᵥ x) + ω * (p ⬝ᵥ x)) * b k + (σ * (p ⬝ᵥ x) - ω * (b ⬝ᵥ x)) * p k) := by
          ring
      _ = (b ⬝ᵥ b)⁻¹ *
            (σ * ((b ⬝ᵥ x) * b k + (p ⬝ᵥ x) * p k) + ω * ((p ⬝ᵥ x) * b k - (b ⬝ᵥ x) * p k)) := by
          rw [hsq]
          ring
  have h1 := congr_fun hcol i
  simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Matrix.smul_apply, Matrix.add_apply, outerWedge_apply, smul_eq_mul] at h1 ⊢
  linarith

/-- Right action of $M_\lambda$ on the real part `b` of the right eigenvector:
`complexEigenComponent σ ω b p d q *ᵥ b = σ • b - ω • p`. -/
theorem complexEigenComponent_mulVec_real (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p))
    (hν : complexPairNorm b d q ≠ 0) :
    complexEigenComponent σ ω b p d q *ᵥ b = σ • b - ω • p := by
  rw [complexEigenComponent_mulVec]
  have hpd : p ⬝ᵥ d = -(q ⬝ᵥ b) := by
    rw [dotProduct_comm, h₂, neg_neg]
  have hpq : p ⬝ᵥ q = d ⬝ᵥ b := by
    rw [dotProduct_comm, h₁]
  have hbd : b ⬝ᵥ d = d ⬝ᵥ b := dotProduct_comm b d
  have hbq : b ⬝ᵥ q = q ⬝ᵥ b := dotProduct_comm b q
  rw [hpd, hpq, hbd, hbq]
  have hν' : (d ⬝ᵥ b) ^ 2 + (q ⬝ᵥ b) ^ 2 ≠ 0 := by
    simpa [complexPairNorm_def] using hν
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, complexPairNorm_def]
  have hnum :
      ((ω * (d ⬝ᵥ b) - σ * (q ⬝ᵥ b)) * -(q ⬝ᵥ b) +
          (ω * (q ⬝ᵥ b) + σ * (d ⬝ᵥ b)) * (d ⬝ᵥ b)) * b i -
        ((ω * (d ⬝ᵥ b) - σ * (q ⬝ᵥ b)) * (d ⬝ᵥ b) +
          (ω * (q ⬝ᵥ b) + σ * (d ⬝ᵥ b)) * (q ⬝ᵥ b)) * p i =
      ((d ⬝ᵥ b) ^ 2 + (q ⬝ᵥ b) ^ 2) * (σ * b i - ω * p i) := by ring
  rw [hnum, inv_mul_cancel_left₀ hν']

/-- Right action of $M_\lambda$ on the imaginary part `p` of the right eigenvector:
`complexEigenComponent σ ω b p d q *ᵥ p = σ • p + ω • b`. -/
theorem complexEigenComponent_mulVec_imag (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p))
    (hν : complexPairNorm b d q ≠ 0) :
    complexEigenComponent σ ω b p d q *ᵥ p = σ • p + ω • b := by
  rw [complexEigenComponent_mulVec]
  have hdp : d ⬝ᵥ p = -(q ⬝ᵥ b) := by linarith
  have hqp : q ⬝ᵥ p = d ⬝ᵥ b := h₁.symm
  have hpd : p ⬝ᵥ d = -(q ⬝ᵥ b) := by rw [dotProduct_comm, hdp]
  have hpq : p ⬝ᵥ q = d ⬝ᵥ b := by rw [dotProduct_comm, hqp]
  have hbd : b ⬝ᵥ d = d ⬝ᵥ b := dotProduct_comm b d
  have hbq : b ⬝ᵥ q = q ⬝ᵥ b := dotProduct_comm b q
  rw [hdp, hqp, hpd, hpq, hbd, hbq]
  have hν' : (d ⬝ᵥ b) ^ 2 + (q ⬝ᵥ b) ^ 2 ≠ 0 := by
    simpa [complexPairNorm_def] using hν
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, complexPairNorm_def]
  have hnum :
      ((ω * -(q ⬝ᵥ b) - σ * (d ⬝ᵥ b)) * -(q ⬝ᵥ b) +
          (ω * (d ⬝ᵥ b) + σ * -(q ⬝ᵥ b)) * (d ⬝ᵥ b)) * b i -
        ((ω * -(q ⬝ᵥ b) - σ * (d ⬝ᵥ b)) * (d ⬝ᵥ b) +
          (ω * (d ⬝ᵥ b) + σ * -(q ⬝ᵥ b)) * (q ⬝ᵥ b)) * p i =
      ((d ⬝ᵥ b) ^ 2 + (q ⬝ᵥ b) ^ 2) * (σ * p i + ω * b i) := by ring
  rw [hnum, inv_mul_cancel_left₀ hν']

/-- Left action of $M_\lambda$ on the real part `d` of the left eigenvector:
`d ᵥ* complexEigenComponent σ ω b p d q = σ • d + ω • q`. -/
theorem vecMul_real_complexEigenComponent (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p))
    (hν : complexPairNorm b d q ≠ 0) :
    d ᵥ* complexEigenComponent σ ω b p d q = σ • d + ω • q := by
  have h₁' : b ⬝ᵥ d = p ⬝ᵥ q := by rw [dotProduct_comm b d, dotProduct_comm p q, h₁]
  have h₂' : p ⬝ᵥ d = -(b ⬝ᵥ q) := by rw [dotProduct_comm p d, dotProduct_comm b q]; linarith
  have hν' : complexPairNorm d b p ≠ 0 := by
    rw [complexPairNorm_swap h₂]
    exact hν
  have ht := complexEigenComponent_mulVec_real σ (-ω) h₁' h₂' hν'
  rw [← complexEigenComponent_transpose σ ω h₁ h₂, Matrix.mulVec_transpose] at ht
  simpa [sub_eq_add_neg, neg_smul] using ht

/-- Left action of $M_\lambda$ on the imaginary part `q` of the left eigenvector:
`q ᵥ* complexEigenComponent σ ω b p d q = σ • q - ω • d`. -/
theorem vecMul_imag_complexEigenComponent (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p))
    (hν : complexPairNorm b d q ≠ 0) :
    q ᵥ* complexEigenComponent σ ω b p d q = σ • q - ω • d := by
  have h₁' : b ⬝ᵥ d = p ⬝ᵥ q := by rw [dotProduct_comm b d, dotProduct_comm p q, h₁]
  have h₂' : p ⬝ᵥ d = -(b ⬝ᵥ q) := by rw [dotProduct_comm p d, dotProduct_comm b q]; linarith
  have hν' : complexPairNorm d b p ≠ 0 := by
    rw [complexPairNorm_swap h₂]
    exact hν
  have ht := complexEigenComponent_mulVec_imag σ (-ω) h₁' h₂' hν'
  rw [← complexEigenComponent_transpose σ ω h₁ h₂, Matrix.mulVec_transpose] at ht
  simpa [sub_eq_add_neg, neg_smul] using ht

/-- Annihilation of any right vector `a` orthogonal to both `d` and `q`:
if `d ⬝ᵥ a = 0` and `q ⬝ᵥ a = 0`, then `complexEigenComponent σ ω b p d q *ᵥ a = 0`. -/
theorem complexEigenComponent_mulVec_eq_zero_of_ortho (σ ω : ℝ) (b p d q a : n → ℝ)
    (hd : d ⬝ᵥ a = 0) (hq : q ⬝ᵥ a = 0) :
    complexEigenComponent σ ω b p d q *ᵥ a = 0 := by
  simp [complexEigenComponent_mulVec, hd, hq]

/-- Annihilation of any left vector `c` orthogonal to both `b` and `p`:
if `c ⬝ᵥ b = 0` and `c ⬝ᵥ p = 0`, then `c ᵥ* complexEigenComponent σ ω b p d q = 0`. -/
theorem vecMul_complexEigenComponent_eq_zero_of_ortho (σ ω : ℝ) (b p d q c : n → ℝ)
    (hb : c ⬝ᵥ b = 0) (hp : c ⬝ᵥ p = 0) :
    c ᵥ* complexEigenComponent σ ω b p d q = 0 := by
  classical
  ext j
  have hcol :
      (c ᵥ* complexEigenComponent σ ω b p d q) j =
        c ⬝ᵥ (complexEigenComponent σ ω b p d q *ᵥ Pi.single j (1 : ℝ)) := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, complexEigenComponent_mulVec, dotProduct_smul, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, hb, hp]
  simp

/-- Complexification identity: over `ℂ`, `complexEigenComponent σ ω b p d q` equals the sum of
the two complex conjugate rank-one biorthogonal spectral projectors
`(lam / (star dc ⬝ᵥ bc)) • vecMulVec bc (star dc) +
  (star lam / (star (star dc) ⬝ᵥ star bc)) • vecMulVec (star bc) (star (star dc))`. -/
theorem complexEigenComponent_map_ofReal_eq (σ ω : ℝ) {b p d q : n → ℝ}
    (h₁ : d ⬝ᵥ b = q ⬝ᵥ p) (h₂ : q ⬝ᵥ b = -(d ⬝ᵥ p))
    (hν : complexPairNorm b d q ≠ 0) :
    let lam : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
    let bc : n → ℂ := complexVec b p
    let dc : n → ℂ := complexVec d q
    (complexEigenComponent σ ω b p d q).map Complex.ofReal =
      (lam / (star dc ⬝ᵥ bc)) • Matrix.vecMulVec bc (star dc) +
        (star lam / (star (star dc) ⬝ᵥ star bc)) •
          Matrix.vecMulVec (star bc) (star (star dc)) := by
  dsimp only
  set A : ℝ := d ⬝ᵥ b
  set B : ℝ := q ⬝ᵥ b
  have hν' : A ^ 2 + B ^ 2 ≠ 0 := by
    simpa [A, B, complexPairNorm_def] using hν
  have hdb : star (complexVec d q) ⬝ᵥ complexVec b p =
      (2 * A : ℝ) - (2 * B : ℝ) * Complex.I :=
    dotProduct_star_complexVec_of_biorthogonal h₁ h₂
  have hdb_conj : star (star (complexVec d q)) ⬝ᵥ star (complexVec b p) =
      (2 * A : ℝ) + (2 * B : ℝ) * Complex.I := by
    have hconj : star (star (complexVec d q)) ⬝ᵥ star (complexVec b p) =
        star (star (complexVec d q) ⬝ᵥ complexVec b p) := by
      simp [dotProduct, star_sum, star_mul']
    rw [hconj, hdb]
    simp [Complex.conj_ofReal]
  ext i j
  rw [hdb, hdb_conj]
  simp only [Matrix.map_apply, complexEigenComponent_def, complexPairNorm_def,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    outerWedge_apply, Matrix.vecMulVec_apply, star_complexVec, complexVec_apply,
    Pi.neg_apply, Complex.ofReal_neg, smul_eq_mul]
  have hsum_ij :
      (∑ k : n, (b i * p k - p i * b k) *
        (ω * (d k * d j + q k * q j) - σ * (d k * q j - q k * d j))) =
      ((σ * A - ω * B) * d j + (ω * A + σ * B) * q j) * b i -
        ((ω * A + σ * B) * d j + (ω * B - σ * A) * q j) * p i := by
    have hpd : p ⬝ᵥ d = -B := by rw [dotProduct_comm, h₂]; ring
    have hpq : p ⬝ᵥ q = A := by rw [dotProduct_comm, h₁]
    have hbd : b ⬝ᵥ d = A := dotProduct_comm b d
    have hbq : b ⬝ᵥ q = B := dotProduct_comm b q
    have hsplit :
        (∑ k : n, (b i * p k - p i * b k) *
            (ω * (d k * d j + q k * q j) - σ * (d k * q j - q k * d j))) =
          b i * ((ω * d j - σ * q j) * (∑ k : n, p k * d k) +
            (ω * q j + σ * d j) * (∑ k : n, p k * q k)) -
          p i * ((ω * d j - σ * q j) * (∑ k : n, b k * d k) +
            (ω * q j + σ * d j) * (∑ k : n, b k * q k)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit]
    change b i * ((ω * d j - σ * q j) * (p ⬝ᵥ d) + (ω * q j + σ * d j) * (p ⬝ᵥ q)) -
        p i * ((ω * d j - σ * q j) * (b ⬝ᵥ d) + (ω * q j + σ * d j) * (b ⬝ᵥ q)) = _
    rw [hpd, hpq, hbd, hbq]
    ring
  change (((A ^ 2 + B ^ 2)⁻¹ *
      ∑ k : n, (b i * p k - p i * b k) *
        (ω * (d k * d j + q k * q j) - σ * (d k * q j - q k * d j)) : ℝ) : ℂ) = _
  rw [hsum_ij]
  set z : ℂ :=
    (((σ : ℂ) + (ω : ℂ) * Complex.I) / ((2 * A : ℝ) - (2 * B : ℝ) * Complex.I)) *
      (((b i : ℂ) + (p i : ℂ) * Complex.I) * ((d j : ℂ) + -(q j : ℂ) * Complex.I))
  have hconj_term :
      (star ((σ : ℂ) + (ω : ℂ) * Complex.I) / ((2 * A : ℝ) + (2 * B : ℝ) * Complex.I)) *
        (((b i : ℂ) + -(p i : ℂ) * Complex.I) * ((d j : ℂ) + -(-(q j : ℂ)) * Complex.I)) =
      star z := by
    simp only [z, star_mul', star_div₀, star_add, star_sub, star_neg, Complex.conj_ofReal,
      Complex.star_def, Complex.conj_I, mul_neg, neg_neg]
    ring
  rw [hconj_term]
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.add_re]
    have hden_norm :
        Complex.normSq (((2 * A : ℝ) : ℂ) - ((2 * B : ℝ) : ℂ) * Complex.I) =
          4 * (A ^ 2 + B ^ 2) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero]
      ring
    have hz_re :
        z.re =
          (((σ * (2 * A) + ω * (-2 * B)) * (b i * d j + p i * q j) -
            (ω * (2 * A) - σ * (-2 * B)) * (p i * d j - b i * q j)) /
            (4 * (A ^ 2 + B ^ 2))) := by
      simp only [z, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, hden_norm,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, neg_zero]
      ring
    have hstar_re : (star z).re = z.re := by simp
    rw [hstar_re, hz_re]
    field_simp [hν']
    ring
  · have hstar_im : (star z).im = -z.im := by simp
    rw [Complex.ofReal_im, Complex.add_im, hstar_im, add_neg_cancel]

end ComplexEigenComponent

end Papers.arxiv_2208_12746
