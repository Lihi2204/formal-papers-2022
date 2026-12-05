module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Matrix.Order

/-!
# Symmetric-to-PSD Reductions and Orthogonal Similarity

Foundational definitions and spectral characterizations from
`paper2.tex` (Section 1, lines 62–79, and Section 2 footnote 2,
lines 112–117):

- Reductions from symmetric matrices and singular value decompositions (SVD) to positive
  semidefinite (PSD) matrices via scalar identity shifts `M + μ • 1`, Jordan–Wielandt symmetric
  block augmentation, and Gram matrices `Aᵀ * A` and `A * Aᵀ`.
- The equivalence relation `OrthogonallySimilar` of orthogonal similarity `B = Qᵀ * A * Q` with
  `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`, invariance of symmetry, PSD/PD cones, trace, determinant,
  characteristic polynomial, and sorted eigenvalues, and its spectral equivalence with equality of
  characteristic polynomials or sorted eigenvalue tuples on real symmetric matrices.

## Main declarations

- **Symmetric-to-PSD and SVD reductions**: `exists_shift_posDef`, `exists_shift_posSemidef`,
  `jordanWielandtMatrix`, `jordanWielandtMatrix_def`, `isSymm_jordanWielandtMatrix`,
  `gramLeft_posSemidef`, `gramRight_posSemidef`.
- **Orthogonal similarity**: `OrthogonallySimilar`, `orthogonallySimilar_def`,
  `orthogonallySimilar_iff`, `OrthogonallySimilar.refl`, `OrthogonallySimilar.symm`,
  `OrthogonallySimilar.trans`, `orthogonallySimilar_equivalence`,
  `OrthogonallySimilar.isHermitian`, `OrthogonallySimilar.posSemidef`,
  `OrthogonallySimilar.posDef`, `OrthogonallySimilar.det_eq`, `OrthogonallySimilar.trace_eq`,
  `OrthogonallySimilar.charpoly_eq`, `OrthogonallySimilar.eigenvalues₀_eq`,
  `orthogonallySimilar_iff_eigenvalues₀_eq`, `orthogonallySimilar_iff_charpoly_eq`,
  `OrthogonallySimilar.smul`.

## Source correspondence

- `paper2.tex`, Section 2 footnote 2 (lines 112–117):
  `exists_shift_posDef`, `exists_shift_posSemidef`, `jordanWielandtMatrix`,
  `isSymm_jordanWielandtMatrix`, `gramLeft_posSemidef`, `gramRight_posSemidef`.
- `paper2.tex`, Section 1 (lines 62–79) and Section 3
  (lines 312–315): `OrthogonallySimilar`, `orthogonallySimilar_iff_eigenvalues₀_eq`,
  `orthogonallySimilar_iff_charpoly_eq`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_00383

/-! ### 1. Symmetric-to-PSD shift and SVD reductions -/

section Reductions

private lemma isHermitian_posDef_add_smul_one_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (μ : ℝ) :
    (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef ↔ ∀ i, 0 < hM.eigenvalues i + μ := by
  have hshift : M + μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ hM.eigenvalues i + μ) := by
    have hdiag : Matrix.diagonal (fun i ↦ hM.eigenvalues i + μ) =
        Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) +
          μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_add, map_smul, map_one, ← hM.spectral_theorem]
  rw [hshift, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe, Matrix.posDef_diagonal_iff]

/-- Every real symmetric matrix becomes positive definite after adding a sufficiently large
scalar multiple of the identity matrix. -/
theorem exists_shift_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∃ μ : ℝ, (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hMH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  refine ⟨1 + ∑ j : Fin n, |hMH.eigenvalues j|,
    (isHermitian_posDef_add_smul_one_iff hMH _).mpr fun i ↦ ?_⟩
  have hle : |hMH.eigenvalues i| ≤ ∑ j : Fin n, |hMH.eigenvalues j| :=
    Finset.single_le_sum (f := fun j ↦ |hMH.eigenvalues j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  linarith [neg_abs_le (hMH.eigenvalues i)]

/-- Every real symmetric matrix becomes positive semidefinite after adding a sufficiently large
scalar multiple of the identity matrix. -/
theorem exists_shift_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∃ μ : ℝ, (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  let ⟨μ, hμ⟩ := exists_shift_posDef hM
  ⟨μ, hμ.posSemidef⟩

/-- The symmetric Jordan–Wielandt block matrix `[[0, A], [Aᵀ, 0]]` associated to a rectangular
matrix `A : Matrix (Fin m) (Fin n) ℝ`, reducing singular value decomposition to symmetric
eigendecomposition. -/
def jordanWielandtMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 A Aᵀ 0

/-- Definitional unfolding of `jordanWielandtMatrix`. -/
theorem jordanWielandtMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    jordanWielandtMatrix A = Matrix.fromBlocks 0 A Aᵀ 0 := by
  unfold jordanWielandtMatrix; rfl

/-- The Jordan–Wielandt matrix of any real rectangular matrix is symmetric. -/
theorem isSymm_jordanWielandtMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (jordanWielandtMatrix A).IsSymm := by
  simp [jordanWielandtMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]

/-- The left Gram matrix `Aᵀ * A` of any real matrix is positive semidefinite. -/
theorem gramLeft_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- The right Gram matrix `A * Aᵀ` of any real matrix is positive semidefinite. -/
theorem gramRight_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (A * Aᵀ).PosSemidef := by
  simpa using Matrix.posSemidef_self_mul_conjTranspose A

end Reductions

/-! ### 2. Orthogonal similarity and spectral characterization -/

section OrthogonallySimilar

private lemma mem_orthogonalGroup_iff_mem_unitaryGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  refine ⟨fun h ↦ Matrix.mem_unitaryGroup_iff.mpr ?_,
    fun h ↦ (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp h

private lemma orthogonalGroup_mul_transpose {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma orthogonalGroup_transpose_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

private lemma orthogonalGroup_isUnit {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : IsUnit Q :=
  ⟨⟨Q, Qᵀ, orthogonalGroup_mul_transpose hQ, orthogonalGroup_transpose_mul hQ⟩, rfl⟩

/-- Two real square matrices `A` and `B` are *orthogonally similar* if there exists an orthogonal
matrix `Q ∈ O(n)` such that `B = Qᵀ * A * Q`. -/
def OrthogonallySimilar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, B = Qᵀ * A * Q

/-- Definitional unfolding of `OrthogonallySimilar`. -/
theorem orthogonallySimilar_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    OrthogonallySimilar A B ↔ ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, B = Qᵀ * A * Q :=
  Iff.rfl

/-- Characterization of `OrthogonallySimilar`. -/
theorem orthogonallySimilar_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} :
    OrthogonallySimilar A B ↔ ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, B = Qᵀ * A * Q :=
  Iff.rfl

/-- Orthogonal similarity is reflexive. -/
@[refl, simp]
theorem OrthogonallySimilar.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OrthogonallySimilar A A :=
  ⟨1, Submonoid.one_mem _, by simp⟩

/-- Orthogonal similarity is symmetric. -/
@[symm]
theorem OrthogonallySimilar.symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) : OrthogonallySimilar B A := by
  obtain ⟨Q, hQ, rfl⟩ := h
  refine ⟨Qᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    exact orthogonalGroup_transpose_mul hQ
  · rw [Matrix.transpose_transpose]
    calc
      A = (Q * Qᵀ) * A * (Q * Qᵀ) := by
        rw [orthogonalGroup_mul_transpose hQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]

/-- Orthogonal similarity is transitive. -/
@[trans]
theorem OrthogonallySimilar.trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : OrthogonallySimilar A B) (h₂ : OrthogonallySimilar B C) :
    OrthogonallySimilar A C := by
  obtain ⟨Q₁, hQ₁, rfl⟩ := h₁
  obtain ⟨Q₂, hQ₂, rfl⟩ := h₂
  refine ⟨Q₁ * Q₂, Submonoid.mul_mem _ hQ₁ hQ₂, ?_⟩
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Orthogonal similarity is an equivalence relation on `n × n` real matrices. -/
theorem orthogonallySimilar_equivalence (n : ℕ) :
    Equivalence (fun A B : Matrix (Fin n) (Fin n) ℝ ↦ OrthogonallySimilar A B) :=
  ⟨OrthogonallySimilar.refl, OrthogonallySimilar.symm, OrthogonallySimilar.trans⟩

/-- Orthogonal similarity commutes with scalar multiplication. -/
theorem OrthogonallySimilar.smul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) (c : ℝ) : OrthogonallySimilar (c • A) (c • B) := by
  obtain ⟨Q, hQ, rfl⟩ := h
  refine ⟨Q, hQ, ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Orthogonal similarity preserves the Hermitian (symmetry) property. -/
theorem OrthogonallySimilar.isHermitian {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) (hA : A.IsHermitian) : B.IsHermitian := by
  obtain ⟨Q, _, rfl⟩ := h
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_mul Q hA

/-- Orthogonal similarity preserves positive semidefiniteness. -/
theorem OrthogonallySimilar.posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) (hA : A.PosSemidef) : B.PosSemidef := by
  obtain ⟨Q, _, rfl⟩ := h
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same Q

/-- Orthogonal similarity preserves positive definiteness. -/
theorem OrthogonallySimilar.posDef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) (hA : A.PosDef) : B.PosDef := by
  obtain ⟨Q, hQ, rfl⟩ := h
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit (orthogonalGroup_isUnit hQ))

/-- Orthogonally similar matrices have equal determinants. -/
theorem OrthogonallySimilar.det_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) : A.det = B.det := by
  obtain ⟨Q, hQ, rfl⟩ := h
  calc
    A.det = (Qᵀ * Q).det * A.det := by
      rw [orthogonalGroup_transpose_mul hQ, Matrix.det_one, one_mul]
    _ = Qᵀ.det * A.det * Q.det := by rw [Matrix.det_mul, mul_right_comm]
    _ = (Qᵀ * A * Q).det := by rw [← Matrix.det_mul, ← Matrix.det_mul]

/-- Orthogonally similar matrices have equal traces. -/
theorem OrthogonallySimilar.trace_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) : A.trace = B.trace := by
  obtain ⟨Q, hQ, rfl⟩ := h
  calc
    A.trace = (Q * Qᵀ * A).trace := by
      rw [orthogonalGroup_mul_transpose hQ, Matrix.one_mul]
    _ = (Qᵀ * A * Q).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q (Qᵀ * A)]

/-- Orthogonally similar matrices have identical characteristic polynomials. -/
theorem OrthogonallySimilar.charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) : A.charpoly = B.charpoly := by
  obtain ⟨Q, hQ, rfl⟩ := h
  calc
    A.charpoly = (Q * Qᵀ * A).charpoly := by
      rw [orthogonalGroup_mul_transpose hQ, Matrix.one_mul]
    _ = (Qᵀ * A * Q).charpoly := by
      rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm Q (Qᵀ * A)]

private lemma eigenvalues_eq_iff_eigenvalues₀_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues = hB.eigenvalues ↔ hA.eigenvalues₀ = hB.eigenvalues₀ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := congrFun h (e i)
    dsimp only [e] at hi
    simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using hi
  · rw [← e.apply_symm_apply i]
    dsimp only [e]
    simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, h]

/-- Orthogonally similar Hermitian matrices have identical sorted eigenvalue tuples. -/
theorem OrthogonallySimilar.eigenvalues₀_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar A B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  rw [← eigenvalues_eq_iff_eigenvalues₀_eq hA hB, hA.eigenvalues_eq_eigenvalues_iff]
  exact h.charpoly_eq

/-- **Spectral characterization of orthogonal similarity**: two real symmetric (Hermitian)
matrices are orthogonally similar if and only if they have the same sorted eigenvalue tuple. -/
theorem orthogonallySimilar_iff_eigenvalues₀_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    OrthogonallySimilar A B ↔ hA.eigenvalues₀ = hB.eigenvalues₀ := by
  refine ⟨fun h ↦ h.eigenvalues₀_eq hA hB, fun heig ↦ ?_⟩
  have heig' : hA.eigenvalues = hB.eigenvalues :=
    (eigenvalues_eq_iff_eigenvalues₀_eq hA hB).mpr heig
  let U₁ : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let U₂ : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  have hU₁ : U₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_iff_mem_unitaryGroup.mpr hA.eigenvectorUnitary.2
  have hU₂ : U₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_iff_mem_unitaryGroup.mpr hB.eigenvectorUnitary.2
  have hA_spec : A = U₁ * Matrix.diagonal hA.eigenvalues * U₁ᵀ := by
    simpa [U₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have hB_spec : B = U₂ * Matrix.diagonal hB.eigenvalues * U₂ᵀ := by
    simpa [U₂, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hB.spectral_theorem
  refine ⟨U₁ * U₂ᵀ, Submonoid.mul_mem _ hU₁
    ((Matrix.transpose_mem_unitaryGroup_iff (U := U₂)).mpr
      (mem_orthogonalGroup_iff_mem_unitaryGroup.mp hU₂) |>
      mem_orthogonalGroup_iff_mem_unitaryGroup.mpr), ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hA_spec, hB_spec, heig']
  calc
    U₂ * Matrix.diagonal hB.eigenvalues * U₂ᵀ
        = U₂ * (U₁ᵀ * U₁) * Matrix.diagonal hB.eigenvalues * (U₁ᵀ * U₁) * U₂ᵀ := by
          rw [orthogonalGroup_transpose_mul hU₁, Matrix.mul_one, Matrix.mul_one]
    _ = U₂ * U₁ᵀ * (U₁ * Matrix.diagonal hB.eigenvalues * U₁ᵀ) * (U₁ * U₂ᵀ) := by
          simp only [Matrix.mul_assoc]

/-- Two real symmetric (Hermitian) matrices are orthogonally similar if and only if they have
equal characteristic polynomials. -/
theorem orthogonallySimilar_iff_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    OrthogonallySimilar A B ↔ A.charpoly = B.charpoly := by
  rw [orthogonallySimilar_iff_eigenvalues₀_eq hA hB,
    ← eigenvalues_eq_iff_eigenvalues₀_eq hA hB, hA.eigenvalues_eq_eigenvalues_iff]

end OrthogonallySimilar

end Papers.arxiv_2204_00383
