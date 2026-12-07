/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v4), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2212_03614.RowSumLumping

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Splits
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multidimensional Kronecker Lumped Preconditioners `P_{ij}` and Extensions

Formalization of multidimensional Kronecker-structured lumped mass preconditioners
`P_{ij} = P_{1,i} \otimes P_{2,j}` for `B = B_1 \otimes B_2`, multiplicative Kronecker spectra
`\Lambda(A \otimes C) = \Lambda(A)\Lambda(C)` and
`\Lambda(A_1 \otimes A_2, B_1 \otimes B_2) = \Lambda(A_1, B_1)\Lambda(A_2, B_2)`, the 2D spectral
and Loewner monotonicity theorem (`th:family_lumped_mass_prec_ext`), exact agreement `P_1 = P_{11}`
after reindexing, 3D extensions `P_{ijk}`, congruent extensions `S^T (P_{1,i} \otimes P_{2,j}) S`,
vector-PDE preconditioners `I_d \otimes P_S` and `P_S \otimes I_d`, and a `Fin 2 × Fin 2` witness.

## Main declarations

- **Kronecker spectrum and lumping compatibility**:
  `Papers.arxiv_2212_03614.matrixSpectrum`,
  `Papers.arxiv_2212_03614.matrixSpectrum_kronecker`,
  `Papers.arxiv_2212_03614.pencilSpectrum_kronecker`,
  `Papers.arxiv_2212_03614.lumpingOperator_kronecker`.
- **Two-dimensional preconditioners `P_{ij}`**:
  `Papers.arxiv_2212_03614.lumpedPrecond2D`,
  `Papers.arxiv_2212_03614.lumpedPrecond2D_of_le`,
  `Papers.arxiv_2212_03614.lumpedPrecond_one_reindex_eq_lumpedPrecond2D`,
  `Papers.arxiv_2212_03614.loewner_lumpedPrecond2D_antitone`,
  `Papers.arxiv_2212_03614.PosDef.lumpedPrecond2D`,
  `Papers.arxiv_2212_03614.pencilSpectrum_lumpedPrecond2D_subset_Ioc`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpedPrecond2D_mono`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_last_lumpedPrecond2D_eq_one`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpedPrecond2D_right_chain`.
- **Three-dimensional, congruent, and vector-PDE extensions**:
  `Papers.arxiv_2212_03614.lumpedPrecond3D`,
  `Papers.arxiv_2212_03614.lumpedPrecond3D_of_le`,
  `Papers.arxiv_2212_03614.pencilSpectrum_lumpedPrecond3D_subset_Ioc`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_lumpedPrecond3D_mono`,
  `Papers.arxiv_2212_03614.pencilEigenvalues_last_lumpedPrecond3D_eq_one`,
  `Papers.arxiv_2212_03614.congrLumpedPrecond2D`,
  `Papers.arxiv_2212_03614.pencilSpectrum_congrLumpedPrecond2D_subset_Ioc`,
  `Papers.arxiv_2212_03614.vectorPrecondLeft`,
  `Papers.arxiv_2212_03614.vectorPrecondRight`,
  `Papers.arxiv_2212_03614.pencilSpectrum_vectorPrecondLeft_eq`,
  `Papers.arxiv_2212_03614.lumpedPrecond2D_fin_two_witness`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v4`), Section 3.4:
- `\label{def:preconditioners_Pij}`: `lumpedPrecond2D`, `lumpedPrecond2D_of_le`.
- `\label{th:family_lumped_mass_prec_ext}`: `pencilSpectrum_lumpedPrecond2D_subset_Ioc`,
  `pencilEigenvalues_lumpedPrecond2D_mono`, `pencilEigenvalues_last_lumpedPrecond2D_eq_one`,
  `pencilEigenvalues_lumpedPrecond2D_right_chain`.
- Remarks and Example `\label{ex: preconditioners_Pij_2D}`: `lumpedPrecond3D`,
  `congrLumpedPrecond2D`, `lumpedPrecond_one_reindex_eq_lumpedPrecond2D`, `vectorPrecondLeft`,
  `vectorPrecondRight`.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2212_03614

/-! ### 1. Kronecker Spectra and Row-Sum Lumping Compatibility -/

section KroneckerSpectra

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- The standard complex spectrum `\Lambda(A) = \Lambda(A, I)` of a real square matrix `A`. -/
def matrixSpectrum (A : Matrix ι ι ℝ) : Set ℂ :=
  pencilSpectrum A 1

/-- Definitional unfolding of `matrixSpectrum`. -/
theorem matrixSpectrum_def (A : Matrix ι ι ℝ) :
    matrixSpectrum A = pencilSpectrum A 1 := by rfl

@[simp, grind =]
theorem mem_matrixSpectrum_iff {A : Matrix ι ι ℝ} {lam : ℂ} :
    lam ∈ matrixSpectrum A ↔
      (A.map Complex.ofRealHom - lam • (1 : Matrix ι ι ℂ)).det = 0 := by
  rw [matrixSpectrum_def, mem_pencilSpectrum_iff,
    Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]

private lemma mem_matrixSpectrum_iff_mem_roots {A : Matrix ι ι ℝ} {lam : ℂ} :
    lam ∈ matrixSpectrum A ↔ lam ∈ (A.map Complex.ofRealHom).charpoly.roots := by
  let M : Matrix ι ι ℂ := A.map Complex.ofRealHom
  have hchar : M.charpoly.IsRoot lam ↔ lam ∈ matrixSpectrum A := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, mem_matrixSpectrum_iff]
    have hsub : Matrix.scalar ι lam - M = -(M - lam • (1 : Matrix ι ι ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hsub, Matrix.det_neg, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
  rw [← hchar, Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero]

private lemma eval_multiset_prod_X_sub_C_eq_zero {s : Multiset ℂ} {z : ℂ} :
    (s.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod.eval z = 0 ↔ z ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, mul_eq_zero, ih]
      simp [sub_eq_zero]

/-- Multiplicativity of matrix spectra under Kronecker products:
`\Lambda(A \otimes C) = \Lambda(A)\Lambda(C)`. -/
theorem matrixSpectrum_kronecker (A : Matrix ι₁ ι₁ ℝ) (C : Matrix ι₂ ι₂ ℝ) :
    matrixSpectrum (A ⊗ₖ C) =
      {z : ℂ | ∃ a ∈ matrixSpectrum A, ∃ c ∈ matrixSpectrum C, z = a * c} := by
  have hkron : (A ⊗ₖ C).map Complex.ofRealHom =
      A.map Complex.ofRealHom ⊗ₖ C.map Complex.ofRealHom := by
    ext ⟨_, _⟩ ⟨_, _⟩
    simp
  have hcp := Matrix.charpoly_kronecker_of_splits
    (IsAlgClosed.splits (A.map Complex.ofRealHom).charpoly)
    (IsAlgClosed.splits (C.map Complex.ofRealHom).charpoly)
  rw [← hkron] at hcp
  ext z
  rw [mem_matrixSpectrum_iff_mem_roots,
    Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot, hcp]
  have hrew :
      (((A.map Complex.ofRealHom).charpoly.roots ×ˢ (C.map Complex.ofRealHom).charpoly.roots).map
        fun pq : ℂ × ℂ ↦ Polynomial.X - Polynomial.C (pq.1 * pq.2)) =
      (((A.map Complex.ofRealHom).charpoly.roots ×ˢ (C.map Complex.ofRealHom).charpoly.roots).map
        fun pq : ℂ × ℂ ↦ pq.1 * pq.2).map (fun a : ℂ ↦ Polynomial.X - Polynomial.C a) := by
    rw [Multiset.map_map]
    rfl
  rw [hrew, eval_multiset_prod_X_sub_C_eq_zero, Multiset.mem_map]
  constructor
  · rintro ⟨⟨a, c⟩, hac, rfl⟩
    rw [Multiset.mem_product] at hac
    exact ⟨a, mem_matrixSpectrum_iff_mem_roots.mpr hac.1,
      c, mem_matrixSpectrum_iff_mem_roots.mpr hac.2, rfl⟩
  · rintro ⟨a, ha, c, hc, rfl⟩
    exact ⟨(a, c), Multiset.mem_product.mpr ⟨mem_matrixSpectrum_iff_mem_roots.mp ha,
      mem_matrixSpectrum_iff_mem_roots.mp hc⟩, rfl⟩

/-- Reduction of a regular pencil spectrum `\Lambda(A, B)` to `\Lambda(B^{-1} A)`. -/
theorem pencilSpectrum_eq_matrixSpectrum_inv_mul {A B : Matrix ι ι ℝ} (hB : IsUnit B) :
    pencilSpectrum A B = matrixSpectrum (B⁻¹ * A) := by
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBi : IsUnit B⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hB
  rw [matrixSpectrum_def, ← pencilSpectrum_mul_mul_eq hBi isUnit_one, Matrix.mul_one,
    Matrix.mul_one, Matrix.nonsing_inv_mul B hBd]

/-- Multiplicativity of generalized pencil spectra under Kronecker products for invertible
`B_1, B_2`: `\Lambda(A_1 \otimes A_2, B_1 \otimes B_2) = \Lambda(A_1, B_1)\Lambda(A_2, B_2)`. -/
theorem pencilSpectrum_kronecker (A₁ : Matrix ι₁ ι₁ ℝ) {B₁ : Matrix ι₁ ι₁ ℝ} (hB₁ : IsUnit B₁)
    (A₂ : Matrix ι₂ ι₂ ℝ) {B₂ : Matrix ι₂ ι₂ ℝ} (hB₂ : IsUnit B₂) :
    pencilSpectrum (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) =
      {z : ℂ | ∃ a ∈ pencilSpectrum A₁ B₁, ∃ b ∈ pencilSpectrum A₂ B₂, z = a * b} := by
  have hBu : IsUnit (B₁ ⊗ₖ B₂) := Matrix.IsUnit.kronecker hB₁ hB₂
  rw [pencilSpectrum_eq_matrixSpectrum_inv_mul hBu,
    pencilSpectrum_eq_matrixSpectrum_inv_mul hB₁,
    pencilSpectrum_eq_matrixSpectrum_inv_mul hB₂,
    Matrix.inv_kronecker, ← Matrix.mul_kronecker_mul, matrixSpectrum_kronecker]

/-- The row-sum lumping operator distributes over Kronecker products:
`\mathcal{L}(B_1 \otimes B_2) = \mathcal{L}(B_1) \otimes \mathcal{L}(B_2)`. -/
theorem lumpingOperator_kronecker (B₁ : Matrix ι₁ ι₁ ℝ) (B₂ : Matrix ι₂ ι₂ ℝ) :
    lumpingOperator (B₁ ⊗ₖ B₂) = lumpingOperator B₁ ⊗ₖ lumpingOperator B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
  · subst h1; subst h2
    simp only [lumpingOperator_apply_diag, Matrix.kronecker_apply, abs_mul,
      Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  · have hne : (i₁, i₂) ≠ (j₁, j₂) := fun h ↦ h2 (congrArg Prod.snd h)
    simp [lumpingOperator_apply_ne _ hne, lumpingOperator_apply_ne _ h2]
  · have hne : (i₁, i₂) ≠ (j₁, j₂) := fun h ↦ h1 (congrArg Prod.fst h)
    simp [lumpingOperator_apply_ne _ hne, lumpingOperator_apply_ne _ h1]
  · have hne : (i₁, i₂) ≠ (j₁, j₂) := fun h ↦ h1 (congrArg Prod.fst h)
    simp [lumpingOperator_apply_ne _ hne, lumpingOperator_apply_ne _ h1]

end KroneckerSpectra

/-! ### 2. Two-Dimensional Kronecker Preconditioners `P_{ij}` -/

section Preconditioners2D

/-- Two-dimensional Kronecker lumped mass preconditioner `P_{ij} = P_{1,i} \otimes P_{2,j}` for
a Kronecker-product mass matrix `B_1 \otimes B_2`. -/
def lumpedPrecond2D {n₁ n₂ : ℕ} (i j : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  lumpedPrecond i B₁ ⊗ₖ lumpedPrecond j B₂

/-- Definitional unfolding of `lumpedPrecond2D`. -/
theorem lumpedPrecond2D_def {n₁ n₂ : ℕ} (i j : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    lumpedPrecond2D i j B₁ B₂ = lumpedPrecond i B₁ ⊗ₖ lumpedPrecond j B₂ := by rfl

@[simp, grind =]
theorem lumpedPrecond2D_apply {n₁ n₂ : ℕ} (i j : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (p q : Fin n₁ × Fin n₂) :
    lumpedPrecond2D i j B₁ B₂ p q = lumpedPrecond i B₁ p.1 q.1 * lumpedPrecond j B₂ p.2 q.2 := by
  rw [lumpedPrecond2D_def, Matrix.kronecker_apply]

/-- For `0 < n₁, 0 < n₂`, `n₁ ≤ i`, and `n₂ ≤ j`, `P_{ij} = B_1 \otimes B_2` (in particular,
`P_{nn} = B_1 \otimes B_2`). -/
theorem lumpedPrecond2D_of_le {n₁ n₂ i j : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hi : n₁ ≤ i) (hj : n₂ ≤ j) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    lumpedPrecond2D i j B₁ B₂ = B₁ ⊗ₖ B₂ := by
  rw [lumpedPrecond2D_def, lumpedPrecond_of_le hn₁ hi B₁, lumpedPrecond_of_le hn₂ hj B₂]

/-- Symmetry preservation for `lumpedPrecond2D`. -/
theorem isSymm_lumpedPrecond2D {n₁ n₂ : ℕ} (i j : ℕ) {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) :
    (lumpedPrecond2D i j B₁ B₂).IsSymm :=
  ((Matrix.isHermitian_iff_isSymm.mpr (isSymm_lumpedPrecond i hB₁)).kronecker
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_lumpedPrecond j hB₂))).isSymm

/-- Positive definiteness of `P_{ij}` whenever `B_1` and `B_2` are positive definite. -/
theorem PosDef.lumpedPrecond2D {n₁ n₂ : ℕ} (i j : ℕ) {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ}
    {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    (lumpedPrecond2D i j B₁ B₂).PosDef :=
  (PosDef.lumpedPrecond i hB₁).kronecker (PosDef.lumpedPrecond j hB₂)

/-- Entrywise nonnegativity of `P_{ij}` when `B_1` and `B_2` are entrywise nonnegative. -/
theorem lumpedPrecond2D_nonneg_of_nonneg {n₁ n₂ : ℕ} (i j : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : ∀ p q, 0 ≤ B₁ p q) (hB₂ : ∀ p q, 0 ≤ B₂ p q) (p q : Fin n₁ × Fin n₂) :
    0 ≤ lumpedPrecond2D i j B₁ B₂ p q := by
  rw [lumpedPrecond2D_apply]
  exact mul_nonneg (lumpedPrecond_nonneg_of_nonneg i hB₁ p.1 q.1)
    (lumpedPrecond_nonneg_of_nonneg j hB₂ p.2 q.2)

/-- Coincidence `P_1 = P_{11}` for positive-definite `B_1, B_2` under the flattening equivalence
`finProdFinEquiv : Fin n₁ × Fin n₂ ≃ Fin (n₁ * n₂)`. -/
theorem lumpedPrecond_one_reindex_eq_lumpedPrecond2D {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    lumpedPrecond 1 ((B₁ ⊗ₖ B₂).reindex finProdFinEquiv finProdFinEquiv) =
      (lumpedPrecond2D 1 1 B₁ B₂).reindex finProdFinEquiv finProdFinEquiv := by
  have hdiag : ∀ p : Fin (n₁ * n₂),
      0 ≤ ((B₁ ⊗ₖ B₂).reindex finProdFinEquiv finProdFinEquiv) p p := fun p ↦ by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact mul_nonneg (hB₁.diag_pos (i := (finProdFinEquiv.symm p).1)).le
      (hB₂.diag_pos (i := (finProdFinEquiv.symm p).2)).le
  rw [lumpedPrecond_one_of_diag_nonneg hdiag]
  have hlump_re : lumpingOperator ((B₁ ⊗ₖ B₂).reindex finProdFinEquiv finProdFinEquiv) =
      (lumpingOperator (B₁ ⊗ₖ B₂)).reindex finProdFinEquiv finProdFinEquiv := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp_rw [lumpingOperator_apply_diag, Matrix.reindex_apply, Matrix.submatrix_apply,
        lumpingOperator_apply_diag]
      exact finProdFinEquiv.symm.sum_comp (fun x ↦ |(B₁ ⊗ₖ B₂) (finProdFinEquiv.symm p) x|)
    · have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
        fun h ↦ hpq (finProdFinEquiv.symm.injective h)
      rw [lumpingOperator_apply_ne _ hpq, Matrix.reindex_apply, Matrix.submatrix_apply,
        lumpingOperator_apply_ne _ hne]
  rw [hlump_re, lumpingOperator_kronecker, lumpedPrecond2D_def,
    lumpedPrecond_one_of_posDef hB₁, lumpedPrecond_one_of_posDef hB₂]

private lemma kronecker_sub_kronecker {ι₁ ι₂ : Type*}
    (A₁ A₂ : Matrix ι₁ ι₁ ℝ) (B₁ B₂ : Matrix ι₂ ι₂ ℝ) :
    A₁ ⊗ₖ B₁ - A₂ ⊗ₖ B₂ = (A₁ - A₂) ⊗ₖ B₁ + A₂ ⊗ₖ (B₁ - B₂) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply]
  ring

/-- **Loewner monotonicity of the 2D Kronecker preconditioner family**: if `B_1, B_2` are symmetric
positive definite and `s ≤ i`, `q ≤ j`, then `P_{ij} \preceq P_{sq}` and
`B_1 \otimes B_2 \preceq P_{ij}`. -/
theorem loewner_lumpedPrecond2D_antitone {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {s i q j : ℕ} (hsi : s ≤ i) (hqj : q ≤ j) :
    lumpedPrecond2D i j B₁ B₂ ≤ lumpedPrecond2D s q B₁ B₂ ∧
      B₁ ⊗ₖ B₂ ≤ lumpedPrecond2D i j B₁ B₂ := by
  have h1 := loewner_lumpedPrecond_antitone hB₁.isHermitian.isSymm hsi
  have h2 := loewner_lumpedPrecond_antitone hB₂.isHermitian.isSymm hqj
  have h1self := (loewner_lumpedPrecond_antitone hB₁.isHermitian.isSymm (le_refl i)).2
  have h2self := (loewner_lumpedPrecond_antitone hB₂.isHermitian.isSymm (le_refl j)).2
  constructor
  · rw [Matrix.le_iff, lumpedPrecond2D_def, lumpedPrecond2D_def, kronecker_sub_kronecker]
    exact ((Matrix.le_iff.mp h1.1).kronecker (PosDef.lumpedPrecond q hB₂).posSemidef).add
      ((PosDef.lumpedPrecond i hB₁).posSemidef.kronecker (Matrix.le_iff.mp h2.1))
  · rw [Matrix.le_iff, lumpedPrecond2D_def, kronecker_sub_kronecker]
    exact ((Matrix.le_iff.mp h1self).kronecker (PosDef.lumpedPrecond j hB₂).posSemidef).add
      (hB₁.posSemidef.kronecker (Matrix.le_iff.mp h2self))

/-- Spectral enclosure for 2D Kronecker lumped mass preconditioners: for symmetric
positive-definite `B_1, B_2`, `\Lambda(B_1 \otimes B_2, P_{ij}) \subset (0, 1]`. -/
theorem pencilSpectrum_lumpedPrecond2D_subset_Ioc {n₁ n₂ : ℕ} (i j : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    pencilSpectrum (B₁ ⊗ₖ B₂) (lumpedPrecond2D i j B₁ B₂) ⊆ Complex.ofReal '' Set.Ioc 0 1 := by
  rw [lumpedPrecond2D_def, pencilSpectrum_kronecker B₁ (PosDef.lumpedPrecond i hB₁).isUnit
    B₂ (PosDef.lumpedPrecond j hB₂).isUnit]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨r₁, hr₁, rfl⟩ := pencilSpectrum_lumpedPrecond_subset_Ioc i hB₁ ha
  obtain ⟨r₂, hr₂, rfl⟩ := pencilSpectrum_lumpedPrecond_subset_Ioc j hB₂ hb
  refine ⟨r₁ * r₂, ⟨mul_pos hr₁.1 hr₂.1, (mul_le_of_le_one_left hr₂.1.le hr₁.2).trans hr₂.2⟩,
    by simp⟩

/-- Eigenvalue monotonicity for 2D Kronecker lumped mass preconditioners: for `s ≤ i` and `q ≤ j`,
`\lambda_k(B_1 \otimes B_2, P_{sq}) \leq \lambda_k(B_1 \otimes B_2, P_{ij})` for all `k`. -/
theorem pencilEigenvalues_lumpedPrecond2D_mono {n₁ n₂ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {s i q j : ℕ} (hsi : s ≤ i) (hqj : q ≤ j)
    (k : Fin (Fintype.card (Fin n₁ × Fin n₂))) :
    pencilEigenvalues (B₁ ⊗ₖ B₂) (lumpedPrecond2D s q B₁ B₂)
        (hB₁.kronecker hB₂).isHermitian.isSymm (PosDef.lumpedPrecond2D s q hB₁ hB₂) k ≤
      pencilEigenvalues (B₁ ⊗ₖ B₂) (lumpedPrecond2D i j B₁ B₂)
        (hB₁.kronecker hB₂).isHermitian.isSymm (PosDef.lumpedPrecond2D i j hB₁ hB₂) k :=
  loewner_imp_pencilEigenvalues_le (hB₁.kronecker hB₂)
    (PosDef.lumpedPrecond2D i j hB₁ hB₂) (PosDef.lumpedPrecond2D s q hB₁ hB₂)
    (loewner_lumpedPrecond2D_antitone hB₁ hB₂ hsi hqj).1 k

/-- For `s ≤ i` and `q ≤ j` on nonempty factor sizes, `\lambda_{n_1 n_2}(P_{ij}, P_{sq}) \leq 1`. -/
theorem pencilEigenvalues_last_lumpedPrecond2D_pair_le_one {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (hn₂ : 0 < n₂) {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {s i q j : ℕ} (hsi : s ≤ i) (hqj : q ≤ j) :
    pencilEigenvalues (lumpedPrecond2D i j B₁ B₂) (lumpedPrecond2D s q B₁ B₂)
        (PosDef.lumpedPrecond2D i j hB₁ hB₂).isHermitian.isSymm
        (PosDef.lumpedPrecond2D s q hB₁ hB₂)
        ⟨Fintype.card (Fin n₁ × Fin n₂) - 1,
          Nat.sub_lt (by simpa [Fintype.card_prod] using Nat.mul_pos hn₁ hn₂) Nat.one_pos⟩ ≤ 1 := by
  have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
  let last : Fin (Fintype.card (Fin n₁ × Fin n₂)) :=
    ⟨Fintype.card (Fin n₁ × Fin n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmem : ((pencilEigenvalues (lumpedPrecond2D i j B₁ B₂) (lumpedPrecond2D s q B₁ B₂)
      (PosDef.lumpedPrecond2D i j hB₁ hB₂).isHermitian.isSymm
      (PosDef.lumpedPrecond2D s q hB₁ hB₂) last : ℝ) : ℂ) ∈
      pencilSpectrum (lumpedPrecond2D i j B₁ B₂) (lumpedPrecond2D s q B₁ B₂) := by
    rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues
      (PosDef.lumpedPrecond2D i j hB₁ hB₂).isHermitian.isSymm
      (PosDef.lumpedPrecond2D s q hB₁ hB₂)]
    exact ⟨_, ⟨last, rfl⟩, rfl⟩
  obtain ⟨r, hr, hcr⟩ := ((loewner_iff_pencilSpectrum_subset_Ioc
    (PosDef.lumpedPrecond2D i j hB₁ hB₂) (PosDef.lumpedPrecond2D s q hB₁ hB₂)).2.mp
    (loewner_lumpedPrecond2D_antitone hB₁ hB₂ hsi hqj).1) hmem
  exact Complex.ofReal_injective hcr ▸ hr.2

private lemma kronecker_mulVec_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (C : Matrix ι₂ ι₂ ℝ) :
    (A ⊗ₖ C) *ᵥ (fun _ : ι₁ × ι₂ ↦ (1 : ℝ)) =
      fun p ↦ (A *ᵥ (fun _ ↦ 1)) p.1 * (C *ᵥ (fun _ ↦ 1)) p.2 := by
  ext ⟨p, q⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, mul_one,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Unit largest generalized eigenvalue for 2D Kronecker lumped mass preconditioners: if `B_1` and
`B_2` are entrywise nonnegative symmetric positive-definite matrices of positive sizes `n_1, n_2`,
then `\lambda_{n_1 n_2}(B_1 \otimes B_2, P_{ij}) = 1`. -/
theorem pencilEigenvalues_last_lumpedPrecond2D_eq_one {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (i j : ℕ) {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    (hnn₁ : ∀ p q, 0 ≤ B₁ p q) (hnn₂ : ∀ p q, 0 ≤ B₂ p q) :
    pencilEigenvalues (B₁ ⊗ₖ B₂) (lumpedPrecond2D i j B₁ B₂)
        (hB₁.kronecker hB₂).isHermitian.isSymm (PosDef.lumpedPrecond2D i j hB₁ hB₂)
        ⟨Fintype.card (Fin n₁ × Fin n₂) - 1,
          Nat.sub_lt (by simpa [Fintype.card_prod] using Nat.mul_pos hn₁ hn₂) Nat.one_pos⟩ = 1 := by
  have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
  refine pencilEigenvalues_last_eq_one_of_le_of_mulVec_one (hB₁.kronecker hB₂)
    (PosDef.lumpedPrecond2D i j hB₁ hB₂)
    (loewner_lumpedPrecond2D_antitone hB₁ hB₂ (le_refl i) (le_refl j)).2 ?_
  rw [lumpedPrecond2D_def, kronecker_mulVec_one, kronecker_mulVec_one,
    lumpedPrecond_mulVec_one_of_nonneg i hnn₁, lumpedPrecond_mulVec_one_of_nonneg j hnn₂]

/-- Monotonicity of `\lambda_k(A, P_{ij})` for arbitrary SPD `A` whenever `s ≤ i` and `q ≤ j`. -/
theorem pencilEigenvalues_lumpedPrecond2D_right_mono {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA : A.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) {s i q j : ℕ} (hsi : s ≤ i)
    (hqj : q ≤ j) (k : Fin (Fintype.card (Fin n₁ × Fin n₂))) :
    pencilEigenvalues A (lumpedPrecond2D s q B₁ B₂)
        hA.isHermitian.isSymm (PosDef.lumpedPrecond2D s q hB₁ hB₂) k ≤
      pencilEigenvalues A (lumpedPrecond2D i j B₁ B₂)
        hA.isHermitian.isSymm (PosDef.lumpedPrecond2D i j hB₁ hB₂) k :=
  loewner_imp_pencilEigenvalues_le hA (PosDef.lumpedPrecond2D i j hB₁ hB₂)
    (PosDef.lumpedPrecond2D s q hB₁ hB₂)
    (loewner_lumpedPrecond2D_antitone hB₁ hB₂ hsi hqj).1 k

/-- Two-dimensional monotonic spectral convergence chain for `1 ≤ i ≤ n₁` and `1 ≤ j ≤ n₂`:
`\lambda_k(A, \mathcal{L}(B_1 \otimes B_2)) = \lambda_k(A, P_{11}) \leq \lambda_k(A, P_{ij})
  \leq \lambda_k(A, P_{n_1 n_2}) = \lambda_k(A, B_1 \otimes B_2)`. -/
theorem pencilEigenvalues_lumpedPrecond2D_right_chain {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA : A.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n₁) (hj1 : 1 ≤ j) (hjn : j ≤ n₂)
    (k : Fin (Fintype.card (Fin n₁ × Fin n₂))) :
    pencilEigenvalues A (lumpingOperator (B₁ ⊗ₖ B₂)) hA.isHermitian.isSymm
        (PosDef.lumpingOperator (hB₁.kronecker hB₂)) k =
      pencilEigenvalues A (lumpedPrecond2D 1 1 B₁ B₂) hA.isHermitian.isSymm
        (PosDef.lumpedPrecond2D 1 1 hB₁ hB₂) k ∧
    pencilEigenvalues A (lumpedPrecond2D 1 1 B₁ B₂) hA.isHermitian.isSymm
        (PosDef.lumpedPrecond2D 1 1 hB₁ hB₂) k ≤
      pencilEigenvalues A (lumpedPrecond2D i j B₁ B₂) hA.isHermitian.isSymm
        (PosDef.lumpedPrecond2D i j hB₁ hB₂) k ∧
    pencilEigenvalues A (lumpedPrecond2D i j B₁ B₂) hA.isHermitian.isSymm
        (PosDef.lumpedPrecond2D i j hB₁ hB₂) k ≤
      pencilEigenvalues A (lumpedPrecond2D n₁ n₂ B₁ B₂) hA.isHermitian.isSymm
        (PosDef.lumpedPrecond2D n₁ n₂ hB₁ hB₂) k ∧
    pencilEigenvalues A (lumpedPrecond2D n₁ n₂ B₁ B₂) hA.isHermitian.isSymm
        (PosDef.lumpedPrecond2D n₁ n₂ hB₁ hB₂) k =
      pencilEigenvalues A (B₁ ⊗ₖ B₂) hA.isHermitian.isSymm (hB₁.kronecker hB₂) k := by
  have hn₁ : 0 < n₁ := by omega
  have hn₂ : 0 < n₂ := by omega
  have h11 : lumpingOperator (B₁ ⊗ₖ B₂) = lumpedPrecond2D 1 1 B₁ B₂ := by
    rw [lumpingOperator_kronecker, lumpedPrecond2D_def,
      lumpedPrecond_one_of_posDef hB₁, lumpedPrecond_one_of_posDef hB₂]
  have hnn : lumpedPrecond2D n₁ n₂ B₁ B₂ = B₁ ⊗ₖ B₂ :=
    lumpedPrecond2D_of_le hn₁ hn₂ (le_refl n₁) (le_refl n₂) B₁ B₂
  exact ⟨congrFun (pencilEigenvalues_congr rfl h11 hA.isHermitian.isSymm
      (PosDef.lumpingOperator (hB₁.kronecker hB₂)) hA.isHermitian.isSymm
      (PosDef.lumpedPrecond2D 1 1 hB₁ hB₂)) k,
    pencilEigenvalues_lumpedPrecond2D_right_mono hA hB₁ hB₂ hi1 hj1 k,
    pencilEigenvalues_lumpedPrecond2D_right_mono hA hB₁ hB₂ hin hjn k,
    congrFun (pencilEigenvalues_congr rfl hnn hA.isHermitian.isSymm
      (PosDef.lumpedPrecond2D n₁ n₂ hB₁ hB₂) hA.isHermitian.isSymm (hB₁.kronecker hB₂)) k⟩

end Preconditioners2D

/-! ### 3. 3D, Congruence, and Vector-PDE Extensions -/

section Extensions

/-- Three-dimensional Kronecker lumped mass preconditioner
`P_{ijk} = P_{1,i} \otimes P_{2,j} \otimes P_{3,k}`. -/
def lumpedPrecond3D {n₁ n₂ n₃ : ℕ} (i j k : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (B₃ : Matrix (Fin n₃) (Fin n₃) ℝ) :
    Matrix ((Fin n₁ × Fin n₂) × Fin n₃) ((Fin n₁ × Fin n₂) × Fin n₃) ℝ :=
  lumpedPrecond2D i j B₁ B₂ ⊗ₖ lumpedPrecond k B₃

/-- Definitional unfolding of `lumpedPrecond3D`. -/
theorem lumpedPrecond3D_def {n₁ n₂ n₃ : ℕ} (i j k : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (B₃ : Matrix (Fin n₃) (Fin n₃) ℝ) :
    lumpedPrecond3D i j k B₁ B₂ B₃ = lumpedPrecond2D i j B₁ B₂ ⊗ₖ lumpedPrecond k B₃ := by rfl

/-- When `n₁ ≤ i`, `n₂ ≤ j`, and `n₃ ≤ k`, the 3D preconditioner recovers the exact Kronecker
product `P_{ijk} = (B_1 \otimes B_2) \otimes B_3`. -/
theorem lumpedPrecond3D_of_le {n₁ n₂ n₃ i j k : ℕ}
    (hi : n₁ ≤ i) (hj : n₂ ≤ j) (hk : n₃ ≤ k)
    (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ)
    (B₃ : Matrix (Fin n₃) (Fin n₃) ℝ) :
    lumpedPrecond3D i j k B₁ B₂ B₃ = (B₁ ⊗ₖ B₂) ⊗ₖ B₃ := by
  rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
  · exact Subsingleton.elim _ _
  rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
  · exact Subsingleton.elim _ _
  rcases Nat.eq_zero_or_pos n₃ with rfl | hn₃
  · exact Subsingleton.elim _ _
  rw [lumpedPrecond3D_def, lumpedPrecond2D_of_le hn₁ hn₂ hi hj B₁ B₂,
    lumpedPrecond_of_le hn₃ hk B₃]

/-- Positive definiteness of `P_{ijk}` whenever `B_1, B_2, B_3` are positive definite. -/
theorem PosDef.lumpedPrecond3D {n₁ n₂ n₃ : ℕ} (i j k : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    {B₃ : Matrix (Fin n₃) (Fin n₃) ℝ} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hB₃ : B₃.PosDef) :
    (lumpedPrecond3D i j k B₁ B₂ B₃).PosDef :=
  (PosDef.lumpedPrecond2D i j hB₁ hB₂).kronecker (PosDef.lumpedPrecond k hB₃)

/-- Spectral enclosure `\Lambda(B_1 \otimes B_2 \otimes B_3, P_{ijk}) \subset (0, 1]`. -/
theorem pencilSpectrum_lumpedPrecond3D_subset_Ioc {n₁ n₂ n₃ : ℕ} (i j k : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    {B₃ : Matrix (Fin n₃) (Fin n₃) ℝ} (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hB₃ : B₃.PosDef) :
    pencilSpectrum ((B₁ ⊗ₖ B₂) ⊗ₖ B₃) (lumpedPrecond3D i j k B₁ B₂ B₃) ⊆
      Complex.ofReal '' Set.Ioc 0 1 := by
  rw [lumpedPrecond3D_def, pencilSpectrum_kronecker (B₁ ⊗ₖ B₂)
    (PosDef.lumpedPrecond2D i j hB₁ hB₂).isUnit B₃ (PosDef.lumpedPrecond k hB₃).isUnit]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨r₁, hr₁, rfl⟩ := pencilSpectrum_lumpedPrecond2D_subset_Ioc i j hB₁ hB₂ ha
  obtain ⟨r₂, hr₂, rfl⟩ := pencilSpectrum_lumpedPrecond_subset_Ioc k hB₃ hb
  refine ⟨r₁ * r₂, ⟨mul_pos hr₁.1 hr₂.1, (mul_le_of_le_one_left hr₂.1.le hr₁.2).trans hr₂.2⟩,
    by simp⟩

/-- Three-dimensional Loewner monotonicity: `s ≤ i`, `q ≤ j`, `t ≤ k` implies
`P_{ijk} \preceq P_{sqt}` and `B_1 \otimes B_2 \otimes B_3 \preceq P_{ijk}`. -/
theorem loewner_lumpedPrecond3D_antitone {n₁ n₂ n₃ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    {B₃ : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hB₃ : B₃.PosDef)
    {s i q j t k : ℕ} (hsi : s ≤ i) (hqj : q ≤ j) (htk : t ≤ k) :
    lumpedPrecond3D i j k B₁ B₂ B₃ ≤ lumpedPrecond3D s q t B₁ B₂ B₃ ∧
      (B₁ ⊗ₖ B₂) ⊗ₖ B₃ ≤ lumpedPrecond3D i j k B₁ B₂ B₃ := by
  have h12 := loewner_lumpedPrecond2D_antitone hB₁ hB₂ hsi hqj
  have h3 := loewner_lumpedPrecond_antitone hB₃.isHermitian.isSymm htk
  have h12self := (loewner_lumpedPrecond2D_antitone hB₁ hB₂ (le_refl i) (le_refl j)).2
  have h3self := (loewner_lumpedPrecond_antitone hB₃.isHermitian.isSymm (le_refl k)).2
  constructor
  · rw [Matrix.le_iff, lumpedPrecond3D_def, lumpedPrecond3D_def, kronecker_sub_kronecker]
    exact ((Matrix.le_iff.mp h12.1).kronecker (PosDef.lumpedPrecond t hB₃).posSemidef).add
      ((PosDef.lumpedPrecond2D i j hB₁ hB₂).posSemidef.kronecker (Matrix.le_iff.mp h3.1))
  · rw [Matrix.le_iff, lumpedPrecond3D_def, kronecker_sub_kronecker]
    exact ((Matrix.le_iff.mp h12self).kronecker (PosDef.lumpedPrecond k hB₃).posSemidef).add
      ((hB₁.kronecker hB₂).posSemidef.kronecker (Matrix.le_iff.mp h3self))

/-- Three-dimensional generalized eigenvalue monotonicity under `P_{ijk}`. -/
theorem pencilEigenvalues_lumpedPrecond3D_mono {n₁ n₂ n₃ : ℕ}
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    {B₃ : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hB₃ : B₃.PosDef)
    {s i q j t k : ℕ} (hsi : s ≤ i) (hqj : q ≤ j) (htk : t ≤ k)
    (m : Fin (Fintype.card ((Fin n₁ × Fin n₂) × Fin n₃))) :
    pencilEigenvalues ((B₁ ⊗ₖ B₂) ⊗ₖ B₃) (lumpedPrecond3D s q t B₁ B₂ B₃)
        ((hB₁.kronecker hB₂).kronecker hB₃).isHermitian.isSymm
        (PosDef.lumpedPrecond3D s q t hB₁ hB₂ hB₃) m ≤
      pencilEigenvalues ((B₁ ⊗ₖ B₂) ⊗ₖ B₃) (lumpedPrecond3D i j k B₁ B₂ B₃)
        ((hB₁.kronecker hB₂).kronecker hB₃).isHermitian.isSymm
        (PosDef.lumpedPrecond3D i j k hB₁ hB₂ hB₃) m :=
  loewner_imp_pencilEigenvalues_le ((hB₁.kronecker hB₂).kronecker hB₃)
    (PosDef.lumpedPrecond3D i j k hB₁ hB₂ hB₃) (PosDef.lumpedPrecond3D s q t hB₁ hB₂ hB₃)
    (loewner_lumpedPrecond3D_antitone hB₁ hB₂ hB₃ hsi hqj htk).1 m

/-- Unit largest generalized eigenvalue for 3D Kronecker lumped mass preconditioners: if `B_1`,
`B_2`, and `B_3` are entrywise nonnegative symmetric positive-definite matrices of positive sizes
`n_1, n_2, n_3`, then `\lambda_{n_1 n_2 n_3}((B_1 \otimes B_2) \otimes B_3, P_{ijk}) = 1`. -/
theorem pencilEigenvalues_last_lumpedPrecond3D_eq_one {n₁ n₂ n₃ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃) (i j k : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    {B₃ : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hB₃ : B₃.PosDef)
    (hnn₁ : ∀ p q, 0 ≤ B₁ p q) (hnn₂ : ∀ p q, 0 ≤ B₂ p q) (hnn₃ : ∀ p q, 0 ≤ B₃ p q) :
    pencilEigenvalues ((B₁ ⊗ₖ B₂) ⊗ₖ B₃) (lumpedPrecond3D i j k B₁ B₂ B₃)
        ((hB₁.kronecker hB₂).kronecker hB₃).isHermitian.isSymm
        (PosDef.lumpedPrecond3D i j k hB₁ hB₂ hB₃)
        ⟨Fintype.card ((Fin n₁ × Fin n₂) × Fin n₃) - 1,
          Nat.sub_lt (by
            simpa [Fintype.card_prod] using Nat.mul_pos (Nat.mul_pos hn₁ hn₂) hn₃)
            Nat.one_pos⟩ = 1 := by
  have : Nonempty ((Fin n₁ × Fin n₂) × Fin n₃) := ⟨((⟨0, hn₁⟩, ⟨0, hn₂⟩), ⟨0, hn₃⟩)⟩
  refine pencilEigenvalues_last_eq_one_of_le_of_mulVec_one
    ((hB₁.kronecker hB₂).kronecker hB₃)
    (PosDef.lumpedPrecond3D i j k hB₁ hB₂ hB₃)
    (loewner_lumpedPrecond3D_antitone hB₁ hB₂ hB₃ (le_refl i) (le_refl j) (le_refl k)).2 ?_
  rw [lumpedPrecond3D_def, lumpedPrecond2D_def, kronecker_mulVec_one, kronecker_mulVec_one,
    kronecker_mulVec_one, kronecker_mulVec_one,
    lumpedPrecond_mulVec_one_of_nonneg i hnn₁,
    lumpedPrecond_mulVec_one_of_nonneg j hnn₂,
    lumpedPrecond_mulVec_one_of_nonneg k hnn₃]

/-- Congruent Kronecker lumped preconditioner `S^T (P_{1,i} \otimes P_{2,j}) S` for
`B = S^T (B_1 \otimes B_2) S`. -/
def congrLumpedPrecond2D {n₁ n₂ : ℕ} (S : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)
    (i j : ℕ) (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ :=
  Sᵀ * lumpedPrecond2D i j B₁ B₂ * S

/-- Definitional unfolding of `congrLumpedPrecond2D`. -/
theorem congrLumpedPrecond2D_def {n₁ n₂ : ℕ}
    (S : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) (i j : ℕ)
    (B₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (B₂ : Matrix (Fin n₂) (Fin n₂) ℝ) :
    congrLumpedPrecond2D S i j B₁ B₂ = Sᵀ * lumpedPrecond2D i j B₁ B₂ * S := by rfl

/-- Positive definiteness of `congrLumpedPrecond2D` for invertible `S` and positive-definite
`B_1, B_2`. -/
theorem PosDef.congrLumpedPrecond2D {n₁ n₂ : ℕ}
    {S : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hS : IsUnit S) (i j : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    (congrLumpedPrecond2D S i j B₁ B₂).PosDef := by
  simpa only [congrLumpedPrecond2D_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (PosDef.lumpedPrecond2D i j hB₁ hB₂).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hS)

/-- Invertible congruence preserves the spectral enclosure `\Lambda(B, P_{ij}) \subset (0, 1]`. -/
theorem pencilSpectrum_congrLumpedPrecond2D_subset_Ioc {n₁ n₂ : ℕ}
    {S : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hS : IsUnit S) (i j : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    pencilSpectrum (Sᵀ * (B₁ ⊗ₖ B₂) * S) (congrLumpedPrecond2D S i j B₁ B₂) ⊆
      Complex.ofReal '' Set.Ioc 0 1 := by
  have hcong : IsCongruentPencil (B₁ ⊗ₖ B₂) (lumpedPrecond2D i j B₁ B₂)
      (Sᵀ * (B₁ ⊗ₖ B₂) * S) (congrLumpedPrecond2D S i j B₁ B₂) :=
    isCongruentPencil_iff.mpr ⟨S, hS, rfl, rfl⟩
  rw [hcong.pencilSpectrum_eq]
  exact pencilSpectrum_lumpedPrecond2D_subset_Ioc i j hB₁ hB₂

/-- Invertible congruence preserves ascending eigenvalues of `(S^T B S, S^T P_{ij} S)`. -/
theorem pencilEigenvalues_congrLumpedPrecond2D_eq {n₁ n₂ : ℕ}
    {S : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hS : IsUnit S) (i j : ℕ)
    {B₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {B₂ : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) :
    pencilEigenvalues (Sᵀ * (B₁ ⊗ₖ B₂) * S) (congrLumpedPrecond2D S i j B₁ B₂)
        (Matrix.isHermitian_transpose_mul_mul S
          (hB₁.kronecker hB₂).isHermitian).isSymm
        (PosDef.congrLumpedPrecond2D hS i j hB₁ hB₂) =
      pencilEigenvalues (B₁ ⊗ₖ B₂) (lumpedPrecond2D i j B₁ B₂)
        (hB₁.kronecker hB₂).isHermitian.isSymm (PosDef.lumpedPrecond2D i j hB₁ hB₂) :=
  pencilEigenvalues_congruence (hB₁.kronecker hB₂).isHermitian.isSymm
    (PosDef.lumpedPrecond2D i j hB₁ hB₂) hS

/-- Left-ordered vector-PDE preconditioner `P_V = I_d \otimes P_S` matching block-diagonal
component ordering. -/
def vectorPrecondLeft (d : ℕ) {ι : Type*} (P_S : Matrix ι ι ℝ) :
    Matrix (Fin d × ι) (Fin d × ι) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ P_S

/-- Definitional unfolding of `vectorPrecondLeft`. -/
theorem vectorPrecondLeft_def (d : ℕ) {ι : Type*} (P_S : Matrix ι ι ℝ) :
    vectorPrecondLeft d P_S = (1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ P_S := by rfl

/-- Right-ordered vector-PDE preconditioner `P_V = P_S \otimes I_d`. -/
def vectorPrecondRight (d : ℕ) {ι : Type*} (P_S : Matrix ι ι ℝ) :
    Matrix (ι × Fin d) (ι × Fin d) ℝ :=
  P_S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `vectorPrecondRight`. -/
theorem vectorPrecondRight_def (d : ℕ) {ι : Type*} (P_S : Matrix ι ι ℝ) :
    vectorPrecondRight d P_S = P_S ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Positive definiteness carries over from `P_S` to `I_d \otimes P_S` and `P_S \otimes I_d`. -/
theorem PosDef.vectorPrecond {d : ℕ} {ι : Type*} [Finite ι]
    {P_S : Matrix ι ι ℝ} (hP : P_S.PosDef) :
    (vectorPrecondLeft d P_S).PosDef ∧ (vectorPrecondRight d P_S).PosDef :=
  ⟨Matrix.PosDef.one.kronecker hP, hP.kronecker Matrix.PosDef.one⟩

/-- Loewner ordering `M_S \preceq P_S` carries over to `I_d \otimes M_S \preceq I_d \otimes P_S`
and `M_S \otimes I_d \preceq P_S \otimes I_d`. -/
theorem loewner_vectorPrecond {d : ℕ} {ι : Type*} [Finite ι]
    {M_S P_S : Matrix ι ι ℝ} (hle : M_S ≤ P_S) :
    vectorPrecondLeft d M_S ≤ vectorPrecondLeft d P_S ∧
      vectorPrecondRight d M_S ≤ vectorPrecondRight d P_S := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hsub : (P_S - M_S).PosSemidef := Matrix.le_iff.mp hle
  constructor
  · rw [Matrix.le_iff, vectorPrecondLeft_def, vectorPrecondLeft_def, kronecker_sub_kronecker,
      sub_self, Matrix.zero_kronecker, zero_add]
    exact h1.kronecker hsub
  · rw [Matrix.le_iff, vectorPrecondRight_def, vectorPrecondRight_def, kronecker_sub_kronecker,
      sub_self, Matrix.kronecker_zero, add_zero]
    exact hsub.kronecker h1

/-- For `0 < d`, `I_d \otimes P_S` and `P_S \otimes I_d` preserve the generalized spectrum
`\Lambda(M_S, P_S)`. -/
theorem pencilSpectrum_vectorPrecondLeft_eq {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M_S P_S : Matrix ι ι ℝ} (hP : P_S.PosDef) :
    pencilSpectrum (vectorPrecondLeft d M_S) (vectorPrecondLeft d P_S) =
      pencilSpectrum M_S P_S := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [vectorPrecondLeft_def, vectorPrecondLeft_def,
    pencilSpectrum_kronecker 1 isUnit_one M_S hP.isUnit]
  have hspec1 : pencilSpectrum (1 : Matrix (Fin d) (Fin d) ℝ) 1 = {1} := by
    rw [← matrixSpectrum_def]
    ext z
    simp only [mem_matrixSpectrum_iff, Set.mem_singleton_iff]
    rw [Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℂ) - z • (1 : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal fun _ : Fin d ↦ (1 : ℂ) - z := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_eq_zero_iff hd.ne', sub_eq_zero, eq_comm]
  rw [hspec1]
  ext z
  simp

/-- Same spectral preservation for `P_S \otimes I_d` when `0 < d`. -/
theorem pencilSpectrum_vectorPrecondRight_eq {d : ℕ} (hd : 0 < d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M_S P_S : Matrix ι ι ℝ} (hP : P_S.PosDef) :
    pencilSpectrum (vectorPrecondRight d M_S) (vectorPrecondRight d P_S) =
      pencilSpectrum M_S P_S := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [vectorPrecondRight_def, vectorPrecondRight_def,
    pencilSpectrum_kronecker M_S hP.isUnit 1 isUnit_one]
  have hspec1 : pencilSpectrum (1 : Matrix (Fin d) (Fin d) ℝ) 1 = {1} := by
    rw [← matrixSpectrum_def]
    ext z
    simp only [mem_matrixSpectrum_iff, Set.mem_singleton_iff]
    rw [Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
    have hdiag : (1 : Matrix (Fin d) (Fin d) ℂ) - z • (1 : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal fun _ : Fin d ↦ (1 : ℂ) - z := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_eq_zero_iff hd.ne', sub_eq_zero, eq_comm]
  rw [hspec1]
  ext z
  simp

end Extensions

/-! ### 4. Concrete `Fin 2 × Fin 2` Witness -/

section Witness

private lemma finTwo_offDiagOne_posDef_2d :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hsum : star x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) *ᵥ x =
        (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Concrete `Fin 2 × Fin 2` witness for the 2D Kronecker lumped mass preconditioners on
non-diagonal nonnegative SPD matrices `B_1, B_2`: strict separation `P_{11} ≠ P_{12}`,
`P_{12} ≠ P_{22}`, `P_{22} = B_1 ⊗ₖ B_2`, `\Lambda(B, P_{12}) ⊂ (0, 1]`,
`\lambda_4(B, P_{12}) = 1`, and eigenvalue ordering `\lambda_k(A, P_{11}) ≤ \lambda_k(A, P_{12})
≤ \lambda_k(A, B)`. -/
theorem lumpedPrecond2D_fin_two_witness :
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    ∃ (hB₁ : B₁.PosDef) (hA : A.PosDef),
      lumpedPrecond2D 1 1 B₁ B₁ ≠ lumpedPrecond2D 1 2 B₁ B₁ ∧
      lumpedPrecond2D 1 2 B₁ B₁ ≠ lumpedPrecond2D 2 2 B₁ B₁ ∧
      lumpedPrecond2D 2 2 B₁ B₁ = B₁ ⊗ₖ B₁ ∧
      pencilSpectrum (B₁ ⊗ₖ B₁) (lumpedPrecond2D 1 2 B₁ B₁) ⊆ Complex.ofReal '' Set.Ioc 0 1 ∧
      pencilEigenvalues (B₁ ⊗ₖ B₁) (lumpedPrecond2D 1 2 B₁ B₁)
        (hB₁.kronecker hB₁).isHermitian.isSymm (PosDef.lumpedPrecond2D 1 2 hB₁ hB₁)
        ⟨3, by decide⟩ = 1 ∧
      ∀ k : Fin (Fintype.card (Fin 2 × Fin 2)),
        pencilEigenvalues A (lumpedPrecond2D 1 1 B₁ B₁) hA.isHermitian.isSymm
            (PosDef.lumpedPrecond2D 1 1 hB₁ hB₁) k ≤
          pencilEigenvalues A (lumpedPrecond2D 1 2 B₁ B₁) hA.isHermitian.isSymm
            (PosDef.lumpedPrecond2D 1 2 hB₁ hB₁) k ∧
        pencilEigenvalues A (lumpedPrecond2D 1 2 B₁ B₁) hA.isHermitian.isSymm
            (PosDef.lumpedPrecond2D 1 2 hB₁ hB₁) k ≤
          pencilEigenvalues A (B₁ ⊗ₖ B₁) hA.isHermitian.isSymm (hB₁.kronecker hB₁) k := by
  intro B₁ A
  have hB₁ : B₁.PosDef := finTwo_offDiagOne_posDef_2d
  have hA : A.PosDef := Matrix.PosDef.one
  have hnn : ∀ p q, 0 ≤ B₁ p q := fun p q ↦ by by_cases h : p = q <;> simp [B₁, h]
  have h11_12 : lumpedPrecond2D 1 1 B₁ B₁ ≠ lumpedPrecond2D 1 2 B₁ B₁ := fun h ↦ by
    have he := congr_fun₂ h (0, 0) (0, 1)
    simp [lumpedPrecond2D_apply, lumpedPrecond_apply, bandedDiagPart_apply, B₁,
      Nat.dist_eq_max_sub_min] at he
    norm_num at he
  have h12_22 : lumpedPrecond2D 1 2 B₁ B₁ ≠ lumpedPrecond2D 2 2 B₁ B₁ := fun h ↦ by
    have he := congr_fun₂ h (0, 0) (1, 0)
    simp [lumpedPrecond2D_apply, lumpedPrecond_apply, bandedDiagPart_apply, B₁,
      Nat.dist_eq_max_sub_min] at he
  have h22 : lumpedPrecond2D 2 2 B₁ B₁ = B₁ ⊗ₖ B₁ :=
    lumpedPrecond2D_of_le (by decide) (by decide) (le_refl 2) (le_refl 2) B₁ B₁
  have hchain (k : Fin (Fintype.card (Fin 2 × Fin 2))) :=
    pencilEigenvalues_lumpedPrecond2D_right_chain hA hB₁ hB₁
      (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) k
  exact ⟨hB₁, hA, h11_12, h12_22, h22,
    pencilSpectrum_lumpedPrecond2D_subset_Ioc 1 2 hB₁ hB₁,
    pencilEigenvalues_last_lumpedPrecond2D_eq_one (by decide) (by decide) 1 2 hB₁ hB₁ hnn hnn,
    fun k ↦ ⟨(hchain k).2.1, (hchain k).2.2.1.trans_eq (hchain k).2.2.2⟩⟩

end Witness

end Papers.arxiv_2212_03614
