/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Analysis.Matrix.PencilInertia

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Real Matrix Pencils: Spectrum, Singularity, Equivalence, and Congruence Diagonalization

Foundational spectral theory for real matrix pencils `(A, B)`: complex generalized spectrum
`\Lambda(A, B)`, singular pencils and intersecting null spaces, equivalent and congruent pencils,
simultaneous `B`-orthonormal congruence diagonalization for symmetric definite pencils
(`Aᵀ = A`, `B.PosDef`), ascending generalized eigenvalues `\lambda_k(A, B)`, and positivity under
positive semidefiniteness or positive definiteness.

## Main declarations

- **Generalized spectrum, singularity, and equivalence**:
  `Papers.arxiv_2212_03614.pencilSpectrum`,
  `Papers.arxiv_2212_03614.IsSingularPencil`,
  `Papers.arxiv_2212_03614.isSingularPencil_of_ker_nontrivial`,
  `Papers.arxiv_2212_03614.IsEquivalentPencil`,
  `Papers.arxiv_2212_03614.IsCongruentPencil`,
  `Papers.arxiv_2212_03614.pencilSpectrum_mul_mul_eq`.
- **Symmetric definite diagonalization and ordered spectrum**:
  `Papers.arxiv_2212_03614.pencilEigenvalues`,
  `Papers.arxiv_2212_03614.exists_pencilEigenpairs_basis`,
  `Papers.arxiv_2212_03614.exists_isPencilEigenbasis_diagonal`,
  `Papers.arxiv_2212_03614.PosDef.not_isSingularPencil`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_eq_of_isPencilEigenbasis`,
  `Papers.arxiv_2212_03614.pencilSpectrum_eq_ofReal_range_pencilEigenvalues`,
  `Papers.arxiv_2212_03614.pencilSpectrum_subset_nonneg_of_posSemidef`,
  `Papers.arxiv_2212_03614.pencilSpectrum_subset_pos_of_posDef`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_congruence`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Sections 3.1,
3.2, and 3.3:
- `\label{lem:classical_problem}` and Section 3.1 positivity consequences:
  `exists_pencilEigenpairs_basis`, `exists_isPencilEigenbasis_diagonal`,
  `pencilSpectrum_eq_ofReal_range_pencilEigenvalues`,
  `pencilSpectrum_subset_nonneg_of_posSemidef`, `pencilSpectrum_subset_pos_of_posDef`.
- `\label{lem:equivalent_pencils}` and Definition of equivalent/congruent pencils:
  `IsEquivalentPencil`, `IsCongruentPencil`, `pencilSpectrum_mul_mul_eq`,
  `IsEquivalentPencil.pencilSpectrum_eq`, `IsCongruentPencil.pencilSpectrum_eq`,
  `pencilEigenvalues_congruence`.
- `\label{def: singular_pencil}` and intersecting null-space remark:
  `IsSingularPencil`, `isSingularPencil_of_ker_nontrivial`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2212_03614

/-! ### 1. Complex Generalized Spectrum, Singular Pencils, and Equivalence -/

section SpectrumAndEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The generalized spectrum `\Lambda(A, B) \subseteq \mathbb{C}` of a real matrix pencil
`(A, B)`, defined as the roots `\lambda \in \mathbb{C}` of `\det(A - \lambda B) = 0`. -/
def pencilSpectrum (A B : Matrix ι ι ℝ) : Set ℂ :=
  {lam : ℂ | (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom).det = 0}

/-- Definitional unfolding of `pencilSpectrum`. -/
theorem pencilSpectrum_def (A B : Matrix ι ι ℝ) :
    pencilSpectrum A B =
      {lam : ℂ | (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom).det = 0} := by rfl

@[simp, grind =]
theorem mem_pencilSpectrum_iff {A B : Matrix ι ι ℝ} {lam : ℂ} :
    lam ∈ pencilSpectrum A B ↔
      (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom).det = 0 := by rfl

/-- Complex eigenvector characterization of `pencilSpectrum`. -/
theorem mem_pencilSpectrum_iff_exists_mulVec {A B : Matrix ι ι ℝ} {lam : ℂ} :
    lam ∈ pencilSpectrum A B ↔
      ∃ u : ι → ℂ, u ≠ 0 ∧
        A.map Complex.ofRealHom *ᵥ u = lam • (B.map Complex.ofRealHom *ᵥ u) := by
  rw [mem_pencilSpectrum_iff, Matrix.exists_mulVec_eq_zero_iff.symm]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]

/-- A real matrix pencil `(A, B)` is singular if `\det(A - \lambda B) = 0` for all
`\lambda \in \mathbb{C}`. -/
def IsSingularPencil (A B : Matrix ι ι ℝ) : Prop :=
  ∀ lam : ℂ, (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom).det = 0

/-- Definitional unfolding of `IsSingularPencil`. -/
theorem isSingularPencil_def (A B : Matrix ι ι ℝ) :
    IsSingularPencil A B =
      ∀ lam : ℂ, (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom).det = 0 := by rfl

@[simp, grind =]
theorem isSingularPencil_iff {A B : Matrix ι ι ℝ} :
    IsSingularPencil A B ↔
      ∀ lam : ℂ, (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom).det = 0 := by rfl

/-- A matrix pencil is singular if and only if its generalized spectrum is all of `ℂ`. -/
theorem isSingularPencil_iff_pencilSpectrum_eq_univ {A B : Matrix ι ι ℝ} :
    IsSingularPencil A B ↔ pencilSpectrum A B = Set.univ := by
  simp only [isSingularPencil_iff, Set.eq_univ_iff_forall, mem_pencilSpectrum_iff]

/-- Matrix pencils whose null spaces intersect nontrivially are singular. -/
theorem isSingularPencil_of_ker_nontrivial {A B : Matrix ι ι ℝ}
    (hy : ∃ y : ι → ℝ, y ≠ 0 ∧ A *ᵥ y = 0 ∧ B *ᵥ y = 0) :
    IsSingularPencil A B := by
  obtain ⟨y, hy0, hAy, hBy⟩ := hy
  intro lam
  refine (mem_pencilSpectrum_iff_exists_mulVec (A := A) (B := B) (lam := lam)).mpr ?_
  refine ⟨Complex.ofReal ∘ y, ?_, ?_⟩
  · intro h0
    apply hy0
    ext i
    exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
  · have hmul : ∀ M : Matrix ι ι ℝ,
        M.map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ y) = Complex.ofReal ∘ (M *ᵥ y) := by
      intro M
      ext i
      simp [Matrix.mulVec, dotProduct]
    rw [hmul A, hmul B, hAy, hBy]
    ext i
    simp

/-- Equivalence of matrix pencils `(A, B)` and `(A', B')`: there exist invertible `E, F` such
that `A' = E * A * F` and `B' = E * B * F`. -/
def IsEquivalentPencil (A B A' B' : Matrix ι ι ℝ) : Prop :=
  ∃ E F : Matrix ι ι ℝ, IsUnit E ∧ IsUnit F ∧ A' = E * A * F ∧ B' = E * B * F

/-- Definitional unfolding of `IsEquivalentPencil`. -/
theorem isEquivalentPencil_def (A B A' B' : Matrix ι ι ℝ) :
    IsEquivalentPencil A B A' B' =
      (∃ E F : Matrix ι ι ℝ, IsUnit E ∧ IsUnit F ∧ A' = E * A * F ∧ B' = E * B * F) := by rfl

@[simp, grind =]
theorem isEquivalentPencil_iff {A B A' B' : Matrix ι ι ℝ} :
    IsEquivalentPencil A B A' B' ↔
      ∃ E F : Matrix ι ι ℝ, IsUnit E ∧ IsUnit F ∧ A' = E * A * F ∧ B' = E * B * F := by rfl

/-- Reflexivity of pencil equivalence. -/
theorem IsEquivalentPencil.refl (A B : Matrix ι ι ℝ) : IsEquivalentPencil A B A B :=
  ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp⟩

/-- Symmetry of pencil equivalence. -/
theorem IsEquivalentPencil.symm {A B A' B' : Matrix ι ι ℝ}
    (h : IsEquivalentPencil A B A' B') : IsEquivalentPencil A' B' A B := by
  obtain ⟨E, F, hE, hF, rfl, rfl⟩ := h
  have hEd : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE
  have hFd : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  refine ⟨E⁻¹, F⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hE, Matrix.isUnit_nonsing_inv_iff.mpr hF,
    ?_, ?_⟩
  · simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul E hEd, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv F hFd, Matrix.mul_one]
  · simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul E hEd, Matrix.one_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv F hFd, Matrix.mul_one]

/-- Transitivity of pencil equivalence. -/
theorem IsEquivalentPencil.trans {A B A' B' A'' B'' : Matrix ι ι ℝ}
    (h₁ : IsEquivalentPencil A B A' B') (h₂ : IsEquivalentPencil A' B' A'' B'') :
    IsEquivalentPencil A B A'' B'' := by
  obtain ⟨E₁, F₁, hE₁, hF₁, rfl, rfl⟩ := h₁
  obtain ⟨E₂, F₂, hE₂, hF₂, rfl, rfl⟩ := h₂
  refine ⟨E₂ * E₁, F₁ * F₂, hE₂.mul hE₁, hF₁.mul hF₂, ?_, ?_⟩ <;>
    simp only [Matrix.mul_assoc]

/-- Congruence of matrix pencils `(A, B)` and `(A', B')`: there exists invertible `F` such that
`A' = Fᵀ * A * F` and `B' = Fᵀ * B * F`. -/
def IsCongruentPencil (A B A' B' : Matrix ι ι ℝ) : Prop :=
  ∃ F : Matrix ι ι ℝ, IsUnit F ∧ A' = Fᵀ * A * F ∧ B' = Fᵀ * B * F

/-- Definitional unfolding of `IsCongruentPencil`. -/
theorem isCongruentPencil_def (A B A' B' : Matrix ι ι ℝ) :
    IsCongruentPencil A B A' B' =
      (∃ F : Matrix ι ι ℝ, IsUnit F ∧ A' = Fᵀ * A * F ∧ B' = Fᵀ * B * F) := by rfl

@[simp, grind =]
theorem isCongruentPencil_iff {A B A' B' : Matrix ι ι ℝ} :
    IsCongruentPencil A B A' B' ↔
      ∃ F : Matrix ι ι ℝ, IsUnit F ∧ A' = Fᵀ * A * F ∧ B' = Fᵀ * B * F := by rfl

/-- Reflexivity of pencil congruence. -/
theorem IsCongruentPencil.refl (A B : Matrix ι ι ℝ) : IsCongruentPencil A B A B :=
  ⟨1, isUnit_one, by simp, by simp⟩

/-- Symmetry of pencil congruence. -/
theorem IsCongruentPencil.symm {A B A' B' : Matrix ι ι ℝ}
    (h : IsCongruentPencil A B A' B') : IsCongruentPencil A' B' A B := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  have hFd : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hFtd : IsUnit Fᵀ.det := by simpa only [Matrix.det_transpose] using hFd
  refine ⟨F⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hF, ?_, ?_⟩ <;>
    · rw [Matrix.transpose_nonsing_inv]
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Fᵀ hFtd, Matrix.one_mul]
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv F hFd, Matrix.mul_one]

/-- Every congruent pair of pencils is equivalent. -/
theorem IsCongruentPencil.isEquivalentPencil {A B A' B' : Matrix ι ι ℝ}
    (h : IsCongruentPencil A B A' B') : IsEquivalentPencil A B A' B' := by
  obtain ⟨F, hF, hA', hB'⟩ := h
  exact ⟨Fᵀ, F, Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hF), hF, hA', hB'⟩

/-- Left and right multiplication by invertible matrices preserves `pencilSpectrum`:
`\Lambda(A, B) = \Lambda(E A F, E B F)`. -/
theorem pencilSpectrum_mul_mul_eq {A B E F : Matrix ι ι ℝ}
    (hE : IsUnit E) (hF : IsUnit F) :
    pencilSpectrum (E * A * F) (E * B * F) = pencilSpectrum A B := by
  ext lam
  simp only [mem_pencilSpectrum_iff]
  have hmat :
      (E * A * F).map Complex.ofRealHom - lam • (E * B * F).map Complex.ofRealHom =
        E.map Complex.ofRealHom *
          (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom) *
          F.map Complex.ofRealHom := by
    simp only [Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hE_det : (E.map Complex.ofRealHom).det ≠ 0 := by
    have hdet : (E.map Complex.ofRealHom).det = Complex.ofRealHom E.det := by
      simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom E).symm
    rw [hdet]
    exact Complex.ofReal_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det E).mp hE).ne_zero
  have hF_det : (F.map Complex.ofRealHom).det ≠ 0 := by
    have hdet : (F.map Complex.ofRealHom).det = Complex.ofRealHom F.det := by
      simpa only [RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom F).symm
    rw [hdet]
    exact Complex.ofReal_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det F).mp hF).ne_zero
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_eq_zero, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim (absurd · hE_det) id) (fun h2 ↦ absurd h2 hF_det),
    fun h ↦ Or.inl (Or.inr h)⟩

/-- Equivalent pencils have identical generalized spectra. -/
theorem IsEquivalentPencil.pencilSpectrum_eq {A B A' B' : Matrix ι ι ℝ}
    (h : IsEquivalentPencil A B A' B') : pencilSpectrum A' B' = pencilSpectrum A B := by
  obtain ⟨E, F, hE, hF, rfl, rfl⟩ := h
  exact pencilSpectrum_mul_mul_eq hE hF

/-- Congruent pencils have identical generalized spectra. -/
theorem IsCongruentPencil.pencilSpectrum_eq {A B A' B' : Matrix ι ι ℝ}
    (h : IsCongruentPencil A B A' B') : pencilSpectrum A' B' = pencilSpectrum A B :=
  h.isEquivalentPencil.pencilSpectrum_eq

end SpectrumAndEquivalence

/-! ### 2. Symmetric Definite Pencils, Diagonalization, and Ascending Eigenvalues -/

section PencilEigenvalues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cfcSqrt_one_eq : CFC.sqrt (1 : Matrix ι ι ℝ) = 1 :=
  (CFC.sqrt_eq_iff (1 : Matrix ι ι ℝ) 1
    (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
    (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)).mpr (Matrix.mul_one 1)

private lemma pencilNormalized_one (A B : Matrix ι ι ℝ) :
    Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ) =
      (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by
  simp only [Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Ascending generalized eigenvalues `\lambda_1(A, B) \leq \dots \leq \lambda_n(A, B)` of a
real symmetric definite matrix pencil `(A, B)` (`Aᵀ = A`, `B` positive definite), realized via
the symmetric congruently normalized matrix `B^{-1/2} A B^{-1/2}`. -/
def pencilEigenvalues (A B : Matrix ι ι ℝ) (hA : A.IsSymm) (_hB : B.PosDef) :
    Fin (Fintype.card ι) → ℝ :=
  (Matrix.isHermitian_pencilNormalized
    (Matrix.isHermitian_iff_isSymm.mpr hA) B 1).eigenvaluesInc

/-- Definitional unfolding of `pencilEigenvalues`. -/
theorem pencilEigenvalues_def (A B : Matrix ι ι ℝ) (hA : A.IsSymm) (hB : B.PosDef) :
    pencilEigenvalues A B hA hB =
      (Matrix.isHermitian_pencilNormalized
        (Matrix.isHermitian_iff_isSymm.mpr hA) B 1).eigenvaluesInc := by rfl

/-- Generalized eigenvalues depend only on the matrices `A` and `B`, not on proof terms. -/
theorem pencilEigenvalues_congr {A₁ A₂ B₁ B₂ : Matrix ι ι ℝ}
    (hAA : A₁ = A₂) (hBB : B₁ = B₂)
    (hA₁ : A₁.IsSymm) (hB₁ : B₁.PosDef) (hA₂ : A₂.IsSymm) (hB₂ : B₂.PosDef) :
    pencilEigenvalues A₁ B₁ hA₁ hB₁ = pencilEigenvalues A₂ B₂ hA₂ hB₂ := by
  subst hAA; subst hBB; rfl

/-- Reindexing both matrices along an index equivalence `e : ι ≃ ι'` preserves
`pencilEigenvalues`. -/
theorem pencilEigenvalues_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (hAe : (A.reindex e e).IsSymm) (hBe : (B.reindex e e).PosDef) :
    pencilEigenvalues (A.reindex e e) (B.reindex e e) hAe hBe =
      fun k ↦ pencilEigenvalues A B hA hB (Fin.cast (Fintype.card_congr e.symm) k) := by
  funext k
  let S := Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ)
  have hS : S.IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B 1
  let U : Matrix ι' ι ℝ := Matrix.of fun i' j ↦ if e.symm i' = j then 1 else 0
  have hU_eq : A.reindex e e = U * A * Uᵀ := by
    ext i' j'
    simp [U, Matrix.mul_apply, Matrix.reindex_apply]
  have hBe_eq : B.reindex e e = U * B * Uᵀ := by
    ext i' j'
    simp [U, Matrix.mul_apply, Matrix.reindex_apply]
  have hUU : U * Uᵀ = 1 := by
    ext i' j'
    simp [U, Matrix.mul_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp [e.symm_apply_apply]
    · intro k' _ hk'
      have hne : e.symm k' ≠ i := fun h ↦ hk' (by rw [← h, e.apply_symm_apply])
      simp [hne]
    · simp
  have hnorm_eq :
      Matrix.pencilNormalized (A.reindex e e) (B.reindex e e) 1 = S.reindex e e := by
    let P := (CFC.sqrt B).reindex e e
    have hB_psd : B.PosSemidef := hB.posSemidef
    have hP_psd : P.PosSemidef := by
      have hsub := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).submatrix e.symm
      rwa [show (CFC.sqrt B).submatrix e.symm e.symm = P by
        ext i' j'; simp [P, Matrix.reindex_apply]] at hsub
    have hsqrt_re : CFC.sqrt (B.reindex e e) = P := by
      refine (CFC.sqrt_eq_iff (B.reindex e e) P
        (Matrix.nonneg_iff_posSemidef.mpr hBe.posSemidef)
        (Matrix.nonneg_iff_posSemidef.mpr hP_psd)).mpr ?_
      rw [show P = U * CFC.sqrt B * Uᵀ from by
        ext i' j'; simp [P, U, Matrix.mul_apply, Matrix.reindex_apply]]
      calc (U * CFC.sqrt B * Uᵀ) * (U * CFC.sqrt B * Uᵀ)
        _ = U * CFC.sqrt B * (Uᵀ * U) * CFC.sqrt B * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.sqrt B * CFC.sqrt B) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * B * Uᵀ := by rw [CFC.sqrt_mul_sqrt_self B hB_psd.nonneg]
        _ = B.reindex e e := hBe_eq.symm
    have hinv_re : (CFC.sqrt (B.reindex e e))⁻¹ = (CFC.sqrt B)⁻¹.reindex e e := by
      rw [hsqrt_re]
      have hdet : IsUnit (CFC.sqrt B).det := hB.posDef_cfcSqrt.2
      refine Matrix.inv_eq_right_inv ?_
      rw [show P = U * CFC.sqrt B * Uᵀ from by
        ext i' j'; simp [P, U, Matrix.mul_apply, Matrix.reindex_apply],
        show (CFC.sqrt B)⁻¹.reindex e e = U * (CFC.sqrt B)⁻¹ * Uᵀ from by
        ext i' j'; simp [U, Matrix.mul_apply, Matrix.reindex_apply]]
      calc (U * CFC.sqrt B * Uᵀ) * (U * (CFC.sqrt B)⁻¹ * Uᵀ)
        _ = U * CFC.sqrt B * (Uᵀ * U) * (CFC.sqrt B)⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.sqrt B * (CFC.sqrt B)⁻¹) * Uᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (1 : Matrix ι ι ℝ) * Uᵀ := by rw [Matrix.mul_nonsing_inv _ hdet]
        _ = 1 := by rw [Matrix.mul_one, hUU]
    simp only [Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hinv_re,
      show (CFC.sqrt B)⁻¹.reindex e e = U * (CFC.sqrt B)⁻¹ * Uᵀ from by
        ext i' j'; simp [U, Matrix.mul_apply, Matrix.reindex_apply],
      hU_eq, show S.reindex e e = U * S * Uᵀ from by
        ext i' j'; simp [S, U, Matrix.mul_apply, Matrix.reindex_apply]]
    calc (U * (CFC.sqrt B)⁻¹ * Uᵀ) * (U * A * Uᵀ) * (U * (CFC.sqrt B)⁻¹ * Uᵀ)
      _ = U * (CFC.sqrt B)⁻¹ * (Uᵀ * U) * A * (Uᵀ * U) * (CFC.sqrt B)⁻¹ * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * S * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one]
            simp only [S, pencilNormalized_one, Matrix.mul_assoc]
  simp only [pencilEigenvalues_def]
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hnorm_eq _ (hS.reindex e),
    hS.eigenvaluesInc_reindex e k]

/-- The ascending generalized eigenvalue enumeration `pencilEigenvalues A B hA hB` is
nondecreasing. -/
theorem pencilEigenvalues_mono {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    Monotone (pencilEigenvalues A B hA hB) :=
  (Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA)
    B 1).eigenvaluesInc_mono

/-- For the identity metric `B = 1`, `pencilEigenvalues A 1` reduces to the standard ascending
eigenvalue list `(isHermitian_iff_isSymm.mpr hA).eigenvaluesInc`. -/
@[simp, grind =]
theorem pencilEigenvalues_one_right {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (h1 : (1 : Matrix ι ι ℝ).PosDef) :
    pencilEigenvalues A 1 hA h1 = (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvaluesInc := by
  rw [pencilEigenvalues_def]
  refine Matrix.IsHermitian.eigenvaluesInc_congr ?_ _ _
  rw [pencilNormalized_one, cfcSqrt_one_eq, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- Negating `A` reverses and negates `pencilEigenvalues`. -/
theorem pencilEigenvalues_neg {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (j : Fin (Fintype.card ι)) :
    pencilEigenvalues (-A) B hA.neg hB j = -pencilEigenvalues A B hA hB j.rev := by
  rw [pencilEigenvalues_def, pencilEigenvalues_def]
  have hneg :
      Matrix.pencilNormalized (-A) B (1 : Matrix ι ι ℝ) =
        -Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ) := by
    simp only [pencilNormalized_one, Matrix.mul_neg, Matrix.neg_mul]
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hneg _
    (Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B 1).neg,
    Matrix.IsHermitian.eigenvaluesInc_neg]

/-- Simultaneous `B`-orthonormal generalized eigenbasis in sorted ascending order: if `Aᵀ = A` and
`B` is positive definite, there exists a `B`-orthonormal basis `u : Fin (Fintype.card ι) → (ι → ℝ)`
of generalized eigenvectors associated with `pencilEigenvalues A B hA hB`. -/
theorem exists_pencilEigenpairs_basis {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ u : Fin (Fintype.card ι) → (ι → ℝ),
      (∀ j k, u j ⬝ᵥ B *ᵥ u k = if j = k then 1 else 0) ∧
      (∀ k, Matrix.IsPencilEigenpair A B (pencilEigenvalues A B hA hB k) (u k)) ∧
      LinearIndependent ℝ u ∧ Submodule.span ℝ (Set.range u) = ⊤ := by
  let S := Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ)
  have hS : S.IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B 1
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  let b := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  let R := CFC.sqrt B
  have hR_det : IsUnit R.det := hB.posDef_cfcSqrt.2
  have hR_symm : Rᵀ = R :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm).eq
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let u : Fin (Fintype.card ι) → (ι → ℝ) := fun k ↦ R⁻¹ *ᵥ (b k).ofLp
  have hortho : ∀ j k, u j ⬝ᵥ B *ᵥ u k = if j = k then 1 else 0 := by
    intro j k
    have hRu : ∀ m, R *ᵥ u m = (b m).ofLp := fun m ↦ by
      simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR_det, Matrix.one_mulVec]
    calc
      u j ⬝ᵥ B *ᵥ u k
        = u j ⬝ᵥ (R * R) *ᵥ u k := by rw [hR_sq]
      _ = (Rᵀ *ᵥ u j) ⬝ᵥ (R *ᵥ u k) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (b j).ofLp ⬝ᵥ (b k).ofLp := by rw [hR_symm, hRu, hRu]
      _ = ⟪b j, b k⟫_ℝ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      _ = if j = k then 1 else 0 := by
          by_cases hjk : j = k
          · subst hjk; simp [b.orthonormal.1]
          · simp [hjk, b.orthonormal.2 hjk]
  have heig : ∀ k, Matrix.IsPencilEigenpair A B (pencilEigenvalues A B hA hB k) (u k) := by
    intro k
    refine Matrix.isPencilEigenpair_iff.mpr ⟨fun h0 ↦ ?_, ?_⟩
    · have h1 := hortho k k
      rw [h0, zero_dotProduct] at h1
      norm_num at h1
    · have hSbk : S *ᵥ (b k).ofLp = pencilEigenvalues A B hA hB k • (b k).ofLp := by
        have h1 : Matrix.toEuclideanLin S (b k) = pencilEigenvalues A B hA hB k • b k := by
          simpa only [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
            pencilEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def,
            Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq] using
            hT.apply_eigenvectorBasis finrank_euclideanSpace k.rev
        have h2 := congrArg WithLp.ofLp h1
        change (Matrix.toLpLin 2 2 S (b k)).ofLp =
          pencilEigenvalues A B hA hB k • (b k).ofLp at h2
        rwa [Matrix.toLpLin_apply, WithLp.ofLp_toLp] at h2
      have hRu : R *ᵥ u k = (b k).ofLp := by
        simp only [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hR_det, Matrix.one_mulVec]
      have hSAu : A *ᵥ u k = R *ᵥ (S *ᵥ (b k).ofLp) := by
        have hS' : S = R⁻¹ * A * R⁻¹ := by simpa only [S, R] using pencilNormalized_one A B
        calc
          A *ᵥ u k = (R * R⁻¹) *ᵥ (A *ᵥ u k) := by
              rw [Matrix.mul_nonsing_inv R hR_det, Matrix.one_mulVec]
          _ = R *ᵥ ((R⁻¹ * A * R⁻¹) *ᵥ (R *ᵥ u k)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
                Matrix.nonsing_inv_mul R hR_det, Matrix.mul_one]
          _ = R *ᵥ (S *ᵥ (b k).ofLp) := by rw [← hS', hRu]
      rw [hSAu, hSbk, Matrix.mulVec_smul, ← hRu, Matrix.mulVec_mulVec, hR_sq]
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hdot := congrArg (fun v ↦ u k ⬝ᵥ B *ᵥ v) hc
    rw [Matrix.mulVec_sum, dotProduct_sum, Matrix.mulVec_zero, dotProduct_zero] at hdot
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hortho] at hdot
    simpa using hdot
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlin, Fintype.card_fin, Module.finrank_pi]
  exact ⟨u, hortho, heig, hlin, hspan⟩

/-- Matrix diagonalization of `(A, B)`: for symmetric `A` and positive-definite `B` on `Fin n`,
there exists an invertible `U` with `Uᵀ * B * U = 1` and
`Uᵀ * A * U = diagonal (pencilEigenvalues A B hA hB ∘ Fin.cast (Fintype.card_fin n))`. -/
theorem exists_isPencilEigenbasis_diagonal {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ,
      IsUnit U ∧ Uᵀ * B * U = 1 ∧
      Uᵀ * A * U = Matrix.diagonal (fun k : Fin n ↦
        pencilEigenvalues A B hA hB (Fin.cast (Fintype.card_fin n).symm k)) := by
  obtain ⟨u, hortho, heig, -, -⟩ := exists_pencilEigenpairs_basis hA hB
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    u (Fin.cast (Fintype.card_fin n).symm j) i
  have hbasis : Matrix.IsPencilEigenbasis A B U
      (fun k : Fin n ↦ pencilEigenvalues A B hA hB (Fin.cast (Fintype.card_fin n).symm k)) := by
    refine Matrix.isPencilEigenbasis_of_mulVec_cols ?_ ?_
    · rw [Matrix.mul_assoc]; ext j k
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Matrix.one_apply, Fin.cast_inj, U] using
        hortho (Fin.cast (Fintype.card_fin n).symm j) (Fin.cast (Fintype.card_fin n).symm k)
    · intro j
      exact (Matrix.isPencilEigenpair_iff.mp (heig (Fin.cast (Fintype.card_fin n).symm j))).2
  exact ⟨U, hbasis.isUnit, (Matrix.isPencilEigenbasis_iff.mp hbasis).1,
    (Matrix.isPencilEigenbasis_iff.mp hbasis).2⟩

/-- Positive definiteness of `B` prevents `(A, B)` from being a singular pencil. -/
theorem PosDef.not_isSingularPencil {A B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ¬ IsSingularPencil A B := by
  intro hsing
  let C : Matrix ι ι ℂ := B⁻¹.map Complex.ofRealHom * A.map Complex.ofRealHom
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hchar : ∀ lam : ℂ, C.charpoly.IsRoot lam := fun lam ↦ by
    have hB1 : B⁻¹.map Complex.ofRealHom * B.map Complex.ofRealHom = (1 : Matrix ι ι ℂ) := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul B hB_det]
      ext i j; simp [Matrix.one_apply]
    have hmul :
        B⁻¹.map Complex.ofRealHom * (A.map Complex.ofRealHom - lam • B.map Complex.ofRealHom) =
          C - lam • 1 := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hB1]
    have hdet0 : (C - lam • (1 : Matrix ι ι ℂ)).det = 0 := by
      rw [← hmul, Matrix.det_mul, hsing lam, mul_zero]
    rw [Polynomial.IsRoot, Matrix.eval_charpoly,
      show Matrix.scalar ι lam - C = -(C - lam • 1) by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij],
      Matrix.det_neg, hdet0, mul_zero]
  have hfin : (Set.univ : Set ℂ).Finite :=
    (Matrix.charpoly C).roots.toFinset.finite_toSet.subset fun lam _ ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
        (Matrix.charpoly_monic C).ne_zero).mpr (hchar lam))
  exact Set.infinite_univ hfin

/-- Any `B`-orthonormal eigenbasis with monotone eigenvalues recovers `pencilEigenvalues`. -/
theorem pencilEigenvalues_eq_of_isPencilEigenbasis {n : ℕ}
    {A B U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Matrix.IsPencilEigenbasis A B U d) (hd : Monotone d) (hA : A.IsSymm) (hB : B.PosDef)
    (k : Fin (Fintype.card (Fin n))) :
    pencilEigenvalues A B hA hB k = d (Fin.cast (Fintype.card_fin n) k) := by
  let R := CFC.sqrt B
  have hR_det : IsUnit R.det := hB.posDef_cfcSqrt.2
  have hR_symm : Rᵀ = R :=
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm).eq
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let Q := R * U
  have hQ_unit : Qᴴ * Q = 1 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    calc
      (R * U)ᵀ * (R * U)
        = Uᵀ * (R * R) * U := by
            rw [Matrix.transpose_mul, hR_symm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR_sq, (Matrix.isPencilEigenbasis_iff.mp hU).1]
  have hQ_conj :
      Qᴴ * Matrix.pencilNormalized A B (1 : Matrix (Fin n) (Fin n) ℝ) * Q =
        Matrix.diagonal d := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, pencilNormalized_one]
    have hL : Qᵀ * (CFC.sqrt B)⁻¹ = Uᵀ := by
      simp only [Q, Matrix.transpose_mul, hR_symm, R, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hR_det, Matrix.mul_one]
    have hR' : (CFC.sqrt B)⁻¹ * Q = U := by
      simp only [Q, R, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR_det, Matrix.one_mul]
    calc
      Qᵀ * ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * Q
        = (Qᵀ * (CFC.sqrt B)⁻¹) * A * ((CFC.sqrt B)⁻¹ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Uᵀ * A * U := by rw [hL, hR']
      _ = Matrix.diagonal d := (Matrix.isPencilEigenbasis_iff.mp hU).2
  have hS : (Matrix.pencilNormalized A B (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B 1
  rw [pencilEigenvalues_def, ← hS.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hQ_unit k,
    Matrix.IsHermitian.eigenvaluesInc_congr hQ_conj _ (Matrix.isHermitian_diagonal d)]
  simpa using (Matrix.IsHermitian.eigenvaluesInc_diagonal hd
    (Matrix.isHermitian_diagonal d) k)

/-- For a symmetric definite pencil `(A, B)`, every generalized eigenvalue is real and
`\Lambda(A, B)` is the image of `pencilEigenvalues A B hA hB`. -/
theorem pencilSpectrum_eq_ofReal_range_pencilEigenvalues {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) :
    pencilSpectrum A B = Complex.ofReal '' Set.range (pencilEigenvalues A B hA hB) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  obtain ⟨u, hortho, heig, -, -⟩ := exists_pencilEigenpairs_basis hA hB
  let U : Matrix ι ι ℝ := Matrix.of fun i j ↦ u (e.symm j) i
  have hU :
      Matrix.IsPencilEigenbasis A B U (fun j ↦ pencilEigenvalues A B hA hB (e.symm j)) := by
    refine Matrix.isPencilEigenbasis_of_mulVec_cols ?_ ?_
    · rw [Matrix.mul_assoc]; ext j k
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
        dotProduct, Matrix.of_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq e.symm, U] using
        hortho (e.symm j) (e.symm k)
    · intro j; exact (Matrix.isPencilEigenpair_iff.mp (heig (e.symm j))).2
  have hU_unit : IsUnit U := hU.isUnit
  have hU_tr_unit : IsUnit Uᵀ := Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hU_unit)
  ext lam
  rw [← pencilSpectrum_mul_mul_eq hU_tr_unit hU_unit, mem_pencilSpectrum_iff]
  have hdiag :
      (Uᵀ * A * U).map Complex.ofRealHom - lam • (Uᵀ * B * U).map Complex.ofRealHom =
        Matrix.diagonal fun j ↦ (pencilEigenvalues A B hA hB (e.symm j) : ℂ) - lam := by
    rw [(Matrix.isPencilEigenbasis_iff.mp hU).2, (Matrix.isPencilEigenbasis_iff.mp hU).1]
    ext j k
    by_cases hjk : j = k <;> simp [hjk]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨pencilEigenvalues A B hA hB (e.symm j), ⟨e.symm j, rfl⟩, sub_eq_zero.mp hj⟩
  · rintro ⟨r, ⟨k, rfl⟩, rfl⟩
    exact ⟨e k, Finset.mem_univ _, by simp⟩

/-- If `A` is positive semidefinite and `B` is positive definite, every generalized eigenvalue of
`(A, B)` is nonnegative. -/
theorem posSemidef_pencilEigenvalues_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (hB : B.PosDef) (k : Fin (Fintype.card ι)) :
    0 ≤ pencilEigenvalues A B hA.isHermitian.isSymm hB k := by
  rw [pencilEigenvalues_def]
  have hS_psd : (Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ)).PosSemidef := by
    rw [pencilNormalized_one]
    have hinv_symm : ((CFC.sqrt B)⁻¹)ᵀ = (CFC.sqrt B)⁻¹ :=
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm.inv).eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hinv_symm] using
      hA.conjTranspose_mul_mul_same (CFC.sqrt B)⁻¹
  exact hS_psd.eigenvaluesInc_nonneg k

/-- If `A` is symmetric positive semidefinite and `B` is positive definite, then
`\Lambda(A, B) \subset [0, +\infty)`. -/
theorem pencilSpectrum_subset_nonneg_of_posSemidef {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) :
    pencilSpectrum A B ⊆ Complex.ofReal '' Set.Ici 0 := by
  rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hA.isHermitian.isSymm hB]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨_, posSemidef_pencilEigenvalues_nonneg hA hB k, rfl⟩

/-- If `A` and `B` are symmetric positive definite, every generalized eigenvalue of `(A, B)` is
strictly positive. -/
theorem posDef_pencilEigenvalues_pos {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (k : Fin (Fintype.card ι)) :
    0 < pencilEigenvalues A B hA.isHermitian.isSymm hB k := by
  obtain ⟨u, _, heig, -, -⟩ := exists_pencilEigenpairs_basis hA.isHermitian.isSymm hB
  have hk := heig k
  have hposA : 0 < u k ⬝ᵥ A *ᵥ u k := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hk.ne_zero
  have hposB : 0 < u k ⬝ᵥ B *ᵥ u k := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hk.ne_zero
  rw [hk.eq_rayleigh_div_of_posDef hB]
  exact div_pos hposA hposB

/-- If `A` and `B` are symmetric positive definite, then `\Lambda(A, B) \subset (0, +\infty)`. -/
theorem pencilSpectrum_subset_pos_of_posDef {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    pencilSpectrum A B ⊆ Complex.ofReal '' Set.Ioi 0 := by
  rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hA.isHermitian.isSymm hB]
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨_, posDef_pencilEigenvalues_pos hA hB k, rfl⟩

/-- Invertible congruence preserves ascending generalized eigenvalues:
`\lambda_k(Fᵀ A F, Fᵀ B F) = \lambda_k(A, B)`. -/
theorem pencilEigenvalues_congruence {A B F : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef)
    (hF : IsUnit F) :
    pencilEigenvalues (Fᵀ * A * F) (Fᵀ * B * F)
      ((Matrix.isHermitian_transpose_mul_mul F (Matrix.isHermitian_iff_isSymm.mpr hA)).isSymm)
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hB.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hF)) =
      pencilEigenvalues A B hA hB := by
  have hF_det : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det F).mp hF
  have hpeq : Matrix.pencilNormalized (Fᵀ * A * F) (Fᵀ * B * F) (1 : Matrix ι ι ℝ) =
      Matrix.pencilNormalized A B (1 * F) := by
    simp only [Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [pencilEigenvalues_def, pencilEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_congr hpeq _
      (Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B (1 * F))]
  exact Matrix.eigenvaluesInc_pencilNormalized_mul_of_isUnit_det
    (Matrix.isHermitian_iff_isSymm.mpr hA) hB (Z := (1 : Matrix ι ι ℝ))
    (fun _ _ h ↦ by simpa using h) hF_det

end PencilEigenvalues

end Papers.arxiv_2212_03614
