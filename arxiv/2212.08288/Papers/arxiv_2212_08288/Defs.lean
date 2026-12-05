module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Ibrahim Halil Gümüş,
   Mohammad Sababheh, "Further Properties of PPT and Hyponormal Matrices", arXiv:2212.08288,
   https://arxiv.org/abs/2212.08288v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandt
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.BlockMajorization
import PaperLib.Analysis.Matrix.BlockPerturbation
import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Definitions and Matrix Calculus Utilities for `arxiv-2212.08288`

Formalizes the core Section 1 matrix classes (`IsPPTBlock`, `IsHyponormal`, `IsSemiHyponormal`,
`IsAlphaBetaNormal`), canonical Loewner order, Euclidean operator norm, continuous functional
calculus, and unitary polar decomposition utilities on `Matrix n n ℂ`.

## Main declarations

* `Papers.arxiv_2212_08288.IsPPTBlock` and its `@[simp]`/`_def` API bridging `Matrix.IsPPT`
* `Papers.arxiv_2212_08288.IsHyponormal`, `Papers.arxiv_2212_08288.IsSemiHyponormal`,
  `Papers.arxiv_2212_08288.IsAlphaBetaNormal`
* `Papers.arxiv_2212_08288.exists_unitary_polar_decomp`,
  `Papers.arxiv_2212_08288.abs_conjTranspose_eq_unitary_conj`
* Canonical Loewner order, block-diagonal norm, and CFC power helpers

## Source correspondence

Section 1 of Hamid Reza Moradi, Ibrahim Halil Gümüş, and Mohammad Sababheh,
*Further Properties of PPT and Hyponormal Matrices* (`arXiv:2212.08288v1`).

## Formalization notes

None in this module (compiled statement discrepancies are documented in `BlockPPT.lean`,
`AlphaBetaBounds.lean`, and `Papers/arxiv_2212_08288/README.md`).
-/

public section

noncomputable section

open Finset Filter Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix
export PaperLib.Matrix (partialTransposeLeft IsPPT)
end Matrix

namespace Papers.arxiv_2212_08288

/-! ### 1. Bipartite Block Partial Transpose and Matrix Classes -/

section Definitions

variable {n : Type*}

/-- Canonical index equivalence between `Fin 2 × n` and `n ⊕ n`. -/
def finTwoProdEquivSum : Fin 2 × n ≃ n ⊕ n where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun i ↦ (0, i)) (fun i ↦ (1, i))
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> rfl

/-- Embeds a `2 × 2` block matrix `Matrix.fromBlocks A B C D` into the bipartite square matrix
type `Matrix (Fin 2 × n) (Fin 2 × n) ℂ` for use with `Matrix.IsPPT`. -/
def blockMatrixAsBipartite (A B C D : Matrix n n ℂ) : Matrix (Fin 2 × n) (Fin 2 × n) ℂ :=
  (Matrix.fromBlocks A B C D).submatrix finTwoProdEquivSum finTwoProdEquivSum

@[simp]
lemma blockMatrixAsBipartite_apply (A B C D : Matrix n n ℂ) (p q : Fin 2 × n) :
    blockMatrixAsBipartite A B C D p q =
      Matrix.fromBlocks A B C D (finTwoProdEquivSum p) (finTwoProdEquivSum q) := by rfl

lemma partialTransposeLeft_blockMatrixAsBipartite (A X B : Matrix n n ℂ) :
    (blockMatrixAsBipartite A Xᴴ X B).partialTransposeLeft =
      blockMatrixAsBipartite A X Xᴴ B := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp [blockMatrixAsBipartite, finTwoProdEquivSum]

lemma blockMatrixAsBipartite_posSemidef_iff (A B C D : Matrix n n ℂ) :
    (blockMatrixAsBipartite A B C D).PosSemidef ↔ (Matrix.fromBlocks A B C D).PosSemidef := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix finTwoProdEquivSum⟩
  have heq : Matrix.fromBlocks A B C D =
      (blockMatrixAsBipartite A B C D).submatrix finTwoProdEquivSum.symm
        finTwoProdEquivSum.symm := by
    ext i j
    simp [blockMatrixAsBipartite]
  rw [heq]
  exact h.submatrix finTwoProdEquivSum.symm

/-- The block matrix `[A, Xᴴ; X, B]` is **positive partial transpose (PPT)** (`IsPPTBlock`) if its
bipartite representation `blockMatrixAsBipartite A Xᴴ X B` satisfies `Matrix.IsPPT`. -/
def IsPPTBlock (A B X : Matrix n n ℂ) : Prop :=
  (blockMatrixAsBipartite A Xᴴ X B).IsPPT

lemma isPPTBlock_def (A B X : Matrix n n ℂ) :
    IsPPTBlock A B X ↔ (blockMatrixAsBipartite A Xᴴ X B).IsPPT := Iff.rfl

@[simp]
theorem isPPTBlock_iff {A B X : Matrix n n ℂ} :
    IsPPTBlock A B X ↔
      (Matrix.fromBlocks A Xᴴ X B).PosSemidef ∧ (Matrix.fromBlocks A X Xᴴ B).PosSemidef := by
  rw [isPPTBlock_def, PaperLib.Matrix.isPPT_def, partialTransposeLeft_blockMatrixAsBipartite,
    blockMatrixAsBipartite_posSemidef_iff, blockMatrixAsBipartite_posSemidef_iff]

theorem isPPTBlock_conjTranspose_iff {A B X : Matrix n n ℂ} :
    IsPPTBlock A B Xᴴ ↔ IsPPTBlock A B X := by
  simp [Matrix.conjTranspose_conjTranspose, and_comm]

theorem IsPPTBlock.posSemidef {A B X : Matrix n n ℂ} (h : IsPPTBlock A B X) :
    (Matrix.fromBlocks A Xᴴ X B).PosSemidef :=
  (isPPTBlock_iff.mp h).1

theorem IsPPTBlock.posSemidef_transpose {A B X : Matrix n n ℂ}
    (h : IsPPTBlock A B X) : (Matrix.fromBlocks A X Xᴴ B).PosSemidef :=
  (isPPTBlock_iff.mp h).2

theorem IsPPTBlock.of_posSemidef {A B X : Matrix n n ℂ}
    (h1 : (Matrix.fromBlocks A Xᴴ X B).PosSemidef)
    (h2 : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : IsPPTBlock A B X :=
  isPPTBlock_iff.mpr ⟨h1, h2⟩

variable [Fintype n] [DecidableEq n]

/-- A square complex matrix `T` is **hyponormal** if `|T^*|^2 ≤ |T|^2` in the Loewner order. -/
def IsHyponormal (T : Matrix n n ℂ) : Prop :=
  CFC.sqrt (T * Tᴴ) ^ 2 ≤ CFC.sqrt (Tᴴ * T) ^ 2

theorem isHyponormal_def (T : Matrix n n ℂ) :
    IsHyponormal T ↔ CFC.sqrt (T * Tᴴ) ^ 2 ≤ CFC.sqrt (Tᴴ * T) ^ 2 := Iff.rfl

@[simp]
theorem isHyponormal_iff {T : Matrix n n ℂ} : IsHyponormal T ↔ T * Tᴴ ≤ Tᴴ * T := by
  have h1 : (T * Tᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Tᴴ
  rw [isHyponormal_def, sq, sq, CFC.sqrt_mul_sqrt_self _ h1.nonneg,
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg]

/-- A square complex matrix `T` is **semi-hyponormal** if `|T^*| ≤ |T|` in the Loewner order. -/
def IsSemiHyponormal (T : Matrix n n ℂ) : Prop :=
  CFC.sqrt (T * Tᴴ) ≤ CFC.sqrt (Tᴴ * T)

theorem isSemiHyponormal_def (T : Matrix n n ℂ) :
    IsSemiHyponormal T ↔ CFC.sqrt (T * Tᴴ) ≤ CFC.sqrt (Tᴴ * T) := by rfl

/-- Every hyponormal matrix is semi-hyponormal (via Löwner–Heinz at exponent `1 / 2`). -/
theorem IsHyponormal.isSemiHyponormal {T : Matrix n n ℂ} (hT : IsHyponormal T) :
    IsSemiHyponormal T := by
  have h1 : (T * Tᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Tᴴ
  rw [isSemiHyponormal_def, CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow]
  exact h1.rpow_le_rpow_of_mem_Icc_zero_one ⟨by norm_num, by norm_num⟩ (isHyponormal_iff.mp hT)

/-- Every normal matrix (`IsStarNormal T`) is semi-hyponormal. -/
theorem isSemiHyponormal_of_isStarNormal {T : Matrix n n ℂ} (hT : IsStarNormal T) :
    IsSemiHyponormal T := by
  rw [isSemiHyponormal_def]
  have hcomm : T * Tᴴ = Tᴴ * T := by
    simpa [Matrix.star_eq_conjTranspose] using hT.star_comm_self.symm.eq
  rw [hcomm]

/-- A square complex matrix `T` is **(α, β)-normal** if `0 ≤ α ≤ 1 ≤ β` and
`α^2 • |T|^2 ≤ |T^*|^2 ≤ β^2 • |T|^2` in the Loewner order. -/
def IsAlphaBetaNormal (α β : ℝ) (T : Matrix n n ℂ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ 1 ≤ β ∧
    (α ^ 2) • (CFC.sqrt (Tᴴ * T) ^ 2) ≤ CFC.sqrt (T * Tᴴ) ^ 2 ∧
    CFC.sqrt (T * Tᴴ) ^ 2 ≤ (β ^ 2) • (CFC.sqrt (Tᴴ * T) ^ 2)

theorem isAlphaBetaNormal_def (α β : ℝ) (T : Matrix n n ℂ) :
    IsAlphaBetaNormal α β T ↔
      0 ≤ α ∧ α ≤ 1 ∧ 1 ≤ β ∧
        (α ^ 2) • (CFC.sqrt (Tᴴ * T) ^ 2) ≤ CFC.sqrt (T * Tᴴ) ^ 2 ∧
        CFC.sqrt (T * Tᴴ) ^ 2 ≤ (β ^ 2) • (CFC.sqrt (Tᴴ * T) ^ 2) := by rfl

@[simp]
theorem isAlphaBetaNormal_iff {α β : ℝ} {T : Matrix n n ℂ} :
    IsAlphaBetaNormal α β T ↔
      0 ≤ α ∧ α ≤ 1 ∧ 1 ≤ β ∧
        (α ^ 2) • (Tᴴ * T) ≤ T * Tᴴ ∧ T * Tᴴ ≤ (β ^ 2) • (Tᴴ * T) := by
  have h1 : (T * Tᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Tᴴ
  have hsq1 : CFC.sqrt (Tᴴ * T) ^ 2 = Tᴴ * T := by
    rw [sq, CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg]
  have hsq2 : CFC.sqrt (T * Tᴴ) ^ 2 = T * Tᴴ := by
    rw [sq, CFC.sqrt_mul_sqrt_self _ h1.nonneg]
  rw [isAlphaBetaNormal_def, hsq1, hsq2]

end Definitions

/-! ### 2. Loewner Order, L2 Operator Norm, and CFC Helpers -/

section Helpers

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem conjugate_le_conjugate (C : Matrix n n ℂ) {A B : Matrix n n ℂ} (hab : A ≤ B) :
    C * A * Cᴴ ≤ C * B * Cᴴ := by
  rw [Matrix.le_iff] at hab ⊢
  have hsub : C * B * Cᴴ - C * A * Cᴴ = C * (B - A) * Cᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  exact hsub ▸ hab.mul_mul_conjTranspose_same C

theorem unitary_conj_le_iff {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {A B : Matrix n n ℂ} : U * A * Uᴴ ≤ U * B * Uᴴ ↔ A ≤ B := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨fun h ↦ ?_, fun h ↦ conjugate_le_conjugate U h⟩
  have h1 := conjugate_le_conjugate Uᴴ h
  rwa [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hUU,
    Matrix.one_mul, Matrix.mul_assoc A, hUU, Matrix.mul_one, ← Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, Matrix.mul_assoc B, hUU, Matrix.mul_one] at h1

theorem l2_opNorm_unitary_mul {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : ‖U * A‖ = ‖A‖ := by
  let u : Matrix.unitaryGroup n ℂ := ⟨U, hU⟩
  exact CStarRing.norm_coe_unitary_mul u A

theorem l2_opNorm_mul_unitary {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : ‖A * U‖ = ‖A‖ := by
  let u : Matrix.unitaryGroup n ℂ := ⟨U, hU⟩
  exact CStarRing.norm_mul_coe_unitary A u

theorem l2_opNorm_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix n n ℂ) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hUh : Uᴴ ∈ Matrix.unitaryGroup n ℂ := (star ⟨U, hU⟩ : Matrix.unitaryGroup n ℂ).2
  rw [l2_opNorm_mul_unitary hUh, l2_opNorm_unitary_mul hU]

theorem fromBlocks_diag_unitary_right {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.fromBlocks (1 : Matrix n n ℂ) 0 0 U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
  simp [hUU, Matrix.fromBlocks_one]

theorem fromBlocks_diag_unitary_left {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Matrix.fromBlocks U 0 0 (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup (n ⊕ n) ℂ := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
  simp [hUU, Matrix.fromBlocks_one]

theorem l2_opNorm_le_of_le {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hab : A ≤ B) :
    ‖A‖ ≤ ‖B‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim A 0]
  · have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hab)
    rw [hA.l2_opNorm_eq_eigenvalues₀_zero, hB.l2_opNorm_eq_eigenvalues₀_zero]
    exact hA.isHermitian.eigenvalues₀_le_of_le hB.isHermitian hab ⟨0, Fintype.card_pos⟩

theorem posSemidef_le_l2_opNorm_smul_one {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A ≤ ‖A‖ • (1 : Matrix n n ℂ) := by
  rcases eq_or_lt_of_le (norm_nonneg A) with h0 | hpos
  · have hA0 : A = 0 := norm_eq_zero.mp h0.symm
    rw [← h0, hA0, zero_smul]
  · have hdiv : (‖A‖⁻¹ • A).PosSemidef := hA.smul (inv_nonneg.mpr hpos.le)
    have hnorm : ‖‖A‖⁻¹ • A‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := hdiv.l2_opNorm_le_one_iff.mp hnorm
    have hle' := smul_le_smul_of_nonneg_left hle hpos.le
    simpa [smul_smul, mul_inv_cancel₀ hpos.ne'] using hle'

omit [Fintype n] in
private lemma posSemidef_diagonal_ofReal {f : n → ℝ}
    (hf : ∀ i, 0 ≤ f i) : (Matrix.diagonal fun i ↦ (f i : ℂ)).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨hf i, rfl⟩

private lemma rpow_diagonal_ofReal_complex {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    (Matrix.diagonal fun i ↦ (d i : ℂ)) ^ t = Matrix.diagonal fun i ↦ ((d i ^ t : ℝ) : ℂ) := by
  simpa using Matrix.rpow_diagonal_ofReal (𝕜 := ℂ) hd t

theorem isHermitian_neg_norm_le_and_le_norm {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    -(‖H‖ • (1 : Matrix n n ℂ)) ≤ H ∧ H ≤ ‖H‖ • (1 : Matrix n n ℂ) := by
  set r : ℝ := ‖H‖
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hspec : H = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have h0 := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have heig : ∀ i, |hH.eigenvalues i| ≤ r := fun i ↦ by
    change |hH.eigenvalues i| ≤ ‖H‖
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  have h1eq : r • (1 : Matrix n n ℂ) =
      U * Matrix.diagonal (fun _ : n ↦ (r : ℂ)) * Uᴴ := by
    have hd : Matrix.diagonal (fun _ : n ↦ (r : ℂ)) = r • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  constructor
  · rw [← sub_nonneg, hspec, h1eq, sub_neg_eq_add, Matrix.le_iff]
    have hadd : U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ +
        U * Matrix.diagonal (fun _ : n ↦ (r : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i + r : ℝ) : ℂ)) * Uᴴ := by
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [sub_zero, hadd]
    have hdiag := posSemidef_diagonal_ofReal (f := fun i ↦ hH.eigenvalues i + r) fun i ↦ by
      linarith [(abs_le.mp (heig i)).1]
    exact hdiag.mul_mul_conjTranspose_same U
  · rw [hspec, h1eq, Matrix.le_iff]
    have hsub : U * Matrix.diagonal (fun _ : n ↦ (r : ℂ)) * Uᴴ -
        U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ =
        U * Matrix.diagonal (fun i ↦ ((r - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    have hdiag := posSemidef_diagonal_ofReal (f := fun i ↦ r - hH.eigenvalues i) fun i ↦ by
      linarith [(abs_le.mp (heig i)).2]
    exact hdiag.mul_mul_conjTranspose_same U

theorem l2_opNorm_fromBlocks_diag_eq (A B : Matrix n n ℂ) :
    ‖Matrix.fromBlocks A 0 0 B‖ = max ‖A‖ ‖B‖ := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks A 0 0 B
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg A)) fun x ↦ ?_
    let x₁ : EuclideanSpace ℂ n := WithLp.toLp 2 (x ∘ Sum.inl)
    let x₂ : EuclideanSpace ℂ n := WithLp.toLp 2 (x ∘ Sum.inr)
    have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x₁, x₂]
    have hMx : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x =
        WithLp.toLp 2 (Sum.elim (A *ᵥ x₁.ofLp) (B *ᵥ x₂.ofLp)) := by
      ext (i | i) <;> simp [M, Matrix.fromBlocks_mulVec, x₁, x₂, Matrix.toLpLin_apply]
    have hMx_sq : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ ^ 2 =
        ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ x₁.ofLp)‖ ^ 2 +
          ‖(EuclideanSpace.equiv n ℂ).symm (B *ᵥ x₂.ofLp)‖ ^ 2 := by
      rw [hMx]; simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hA := A.l2_opNorm_mulVec x₁
    have hB := B.l2_opNorm_mulVec x₂
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (le_max_of_le_left (norm_nonneg A)) (norm_nonneg x))).mp ?_
    rw [mul_pow, hx_sq, hMx_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hA 2,
      pow_le_pow_left₀ (norm_nonneg _) hB 2,
      pow_le_pow_left₀ (norm_nonneg A) (le_max_left ‖A‖ ‖B‖) 2,
      pow_le_pow_left₀ (norm_nonneg B) (le_max_right ‖A‖ ‖B‖) 2,
      sq_nonneg ‖x₁‖, sq_nonneg ‖x₂‖]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x₁ ↦ ?_
    let x : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim x₁.ofLp (0 : n → ℂ))
    have hx : ‖x‖ = ‖x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x]
    have hMx : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x₁‖ ≤
        ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hmul : M *ᵥ x.ofLp = Sum.elim (A *ᵥ x₁.ofLp) (0 : n → ℂ) := by
        ext (i | i) <;> simp [M, Matrix.fromBlocks_mulVec, x]
      simp [Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hmul]
    exact hMx.trans ((M.l2_opNorm_mulVec x).trans_eq (by rw [hx]))
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x₂ ↦ ?_
    let x : EuclideanSpace ℂ (n ⊕ n) := WithLp.toLp 2 (Sum.elim (0 : n → ℂ) x₂.ofLp)
    have hx : ‖x‖ = ‖x₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, x]
    have hMx : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B x₂‖ ≤
        ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hmul : M *ᵥ x.ofLp = Sum.elim (0 : n → ℂ) (B *ᵥ x₂.ofLp) := by
        ext (i | i) <;> simp [M, Matrix.fromBlocks_mulVec, x]
      simp [Matrix.toLpLin_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, hmul]
    exact hMx.trans ((M.l2_opNorm_mulVec x).trans_eq (by rw [hx]))

end Helpers

section ClassicalCFC

variable {n : Type*} [Fintype n]

local instance instNonUnitalCFCMatrix {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical
  infer_instance

theorem hermitian_le_abs {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H ≤ CFC.sqrt (Hᴴ * H) := by
  classical
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hH.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hspec : H = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have h0 := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hsq : Hᴴ * H = U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hD_self : Matrix.diagonal (star fun i ↦ (hH.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
      congr 1; ext i; simp
    rw [hD_self]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc Uᴴ, hUU', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr 2; ext i; rw [← Complex.ofReal_mul, ← pow_two]
  have hrpow : CFC.sqrt (Hᴴ * H) =
      U * Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    have hD := posSemidef_diagonal_ofReal fun i ↦ sq_nonneg (hH.eigenvalues i)
    rw [CFC.sqrt_eq_rpow, hsq, hD.rpow_unitary_conj hU,
      rpow_diagonal_ofReal_complex (fun i ↦ sq_nonneg _)]
    congr 3; funext i; congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [hrpow]
  conv_lhs => rw [hspec]
  rw [unitary_conj_le_iff hU, Matrix.le_iff]
  have hsub : Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| : ℝ) : ℂ)) -
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i ↦ ((|hH.eigenvalues i| - hH.eigenvalues i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  exact posSemidef_diagonal_ofReal fun i ↦ sub_nonneg.mpr (le_abs_self _)

end ClassicalCFC

section Helpers2

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma rpow_two_eq_sq {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A ^ (2 : ℝ) = A ^ 2 := by
  rw [← show ((2 : ℕ) : ℝ) = 2 by norm_num, CFC.rpow_natCast A 2 hA.nonneg]

theorem sqrt_sq_eq_self {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    CFC.sqrt (A ^ 2) = A := by
  rw [CFC.sqrt_eq_rpow, ← rpow_two_eq_sq hA,
    CFC.rpow_rpow_of_exponent_nonneg A 2 (1 / 2) (by norm_num) (by norm_num) hA.nonneg,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, CFC.rpow_one A hA.nonneg]

theorem posSemidef_rpow_smul {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c)
    (t : ℝ) : (c • A) ^ t = c ^ t • A ^ t := by
  let U : Matrix n n ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ Matrix.unitaryGroup n ℂ := hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
  have hD := posSemidef_diagonal_ofReal fun i ↦ hA.eigenvalues_nonneg i
  have hcD := posSemidef_diagonal_ofReal fun i ↦ mul_nonneg hc.le (hA.eigenvalues_nonneg i)
  have hfn1 : c • (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) =
      fun i ↦ ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    ext i; simp [Complex.real_smul]
  have hcA : c • A =
      U * Matrix.diagonal (fun i ↦ ((c * hA.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul, hfn1]
  rw [hcA, hcD.rpow_unitary_conj hU]
  conv_rhs => rw [hspec]
  have hfn2 : (fun i ↦ (((c * hA.isHermitian.eigenvalues i) ^ t : ℝ) : ℂ)) =
      c ^ t • fun i ↦ ((hA.isHermitian.eigenvalues i ^ t : ℝ) : ℂ) := by
    ext i
    simp [Complex.real_smul, Real.mul_rpow hc.le (hA.eigenvalues_nonneg i)]
  rw [hD.rpow_unitary_conj hU,
    rpow_diagonal_ofReal_complex (fun i ↦ mul_nonneg hc.le (hA.eigenvalues_nonneg i)),
    rpow_diagonal_ofReal_complex (fun i ↦ hA.eigenvalues_nonneg i), ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.diagonal_smul, hfn2]

theorem posSemidef_weightedGeometricMean_smul {A B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    Matrix.weightedGeometricMean t (c • A) (d • B) =
      (c ^ (1 - t) * d ^ t) • Matrix.weightedGeometricMean t A B := by
  have hA2 : (A ^ (-(1 : ℝ) / 2)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := -(1 : ℝ) / 2))).isHermitian
  have hmid : (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)).PosSemidef := by
    simpa only [hA2.eq] using hB.mul_mul_conjTranspose_same (A ^ (-(1 : ℝ) / 2))
  rw [Matrix.weightedGeometricMean_def, Matrix.weightedGeometricMean_def,
    posSemidef_rpow_smul hA hc, posSemidef_rpow_smul hA hc]
  have hinner : c ^ (-(1 : ℝ) / 2) • A ^ (-(1 : ℝ) / 2) * (d • B) *
      (c ^ (-(1 : ℝ) / 2) • A ^ (-(1 : ℝ) / 2)) =
      (c⁻¹ * d) • (A ^ (-(1 : ℝ) / 2) * B * A ^ (-(1 : ℝ) / 2)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
    rw [mul_left_comm, ← Real.rpow_add hc, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring,
      Real.rpow_neg_one, mul_comm]
  rw [hinner, posSemidef_rpow_smul hmid (mul_pos (inv_pos.mpr hc) hd)]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1
  rw [Real.mul_rpow (inv_pos.mpr hc).le hd.le, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  calc _ = (c ^ ((1 : ℝ) / 2) * c ^ ((1 : ℝ) / 2) * c ^ (-t)) * d ^ t := by ring
    _ = c ^ (1 - t) * d ^ t := by rw [← Real.rpow_add hc, ← Real.rpow_add hc]; congr 2; ring

end Helpers2

/-! ### 3. Unitary Polar Decomposition and Eigenvalue/Kernel Properties -/

section PolarDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma polar_of_svd {W V : Matrix n n ℂ} {d : n → ℝ} (hd : ∀ j, 0 ≤ d j)
    (hW : W ∈ Matrix.unitaryGroup n ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ)
    {X : Matrix n n ℂ} (hX : X = W * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Vᴴ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, X = U * CFC.sqrt (Xᴴ * X) := by
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hXhX : Xᴴ * X = V * Matrix.diagonal (fun j ↦ ((d j ^ 2 : ℝ) : ℂ)) * Vᴴ := by
    conv_lhs => rw [hX]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    have hD_self : Matrix.diagonal (star fun j ↦ (d j : ℂ)) =
        Matrix.diagonal (fun j ↦ (d j : ℂ)) := by
      congr 1; ext j; simp
    rw [hD_self]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc Wᴴ, hWW, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    congr 2; ext j; rw [← Complex.ofReal_mul, ← pow_two]
  have hsqrt : CFC.sqrt (Xᴴ * X) = V * Matrix.diagonal (fun j ↦ (d j : ℂ)) * Vᴴ := by
    have hD2 := posSemidef_diagonal_ofReal fun j ↦ sq_nonneg (d j)
    rw [CFC.sqrt_eq_rpow, hXhX, hD2.rpow_unitary_conj hV,
      rpow_diagonal_ofReal_complex (fun j ↦ sq_nonneg (d j))]
    congr 3; funext j; congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (hd j)]
  have hUV_mem : W * Vᴴ ∈ Matrix.unitaryGroup n ℂ := by
    have hWW1 : W * Wᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV,
      Matrix.one_mul, hWW1]
  refine ⟨W * Vᴴ, hUV_mem, ?_⟩
  calc X = (W * Matrix.diagonal (fun j ↦ (d j : ℂ))) * Vᴴ := hX
    _ = W * (1 * (Matrix.diagonal (fun j ↦ (d j : ℂ)) * Vᴴ)) := by
      simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = W * ((Vᴴ * V) * (Matrix.diagonal (fun j ↦ (d j : ℂ)) * Vᴴ)) := by rw [hVV]
    _ = (W * Vᴴ) * CFC.sqrt (Xᴴ * X) := by
      rw [hsqrt]; simp only [Matrix.mul_assoc]

/-- Every square complex matrix `X` admits a unitary polar decomposition `X = U * |X|` with
`U ∈ Matrix.unitaryGroup n ℂ`. -/
theorem exists_unitary_polar_decomp (X : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, X = U * CFC.sqrt (Xᴴ * X) := by
  obtain ⟨W, hW, V, hV, hX⟩ := Matrix.exists_mem_unitaryGroup_eq_mul_diagonal_singularValues X
  exact polar_of_svd (fun j ↦ LinearMap.singularValues_nonneg _ _) hW hV hX

theorem abs_conjTranspose_eq_unitary_conj {X U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    CFC.sqrt (X * Xᴴ) = U * CFC.sqrt (Xᴴ * X) * Uᴴ := by
  have hsq : CFC.sqrt (Xᴴ * X) ^ 2 = Xᴴ * X := by
    rw [sq, CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
  have hXXh : X * Xᴴ = U * (Xᴴ * X) * Uᴴ := by
    conv_lhs => rw [hX]
    rw [Matrix.conjTranspose_mul,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))).isHermitian.eq,
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1; rw [← Matrix.mul_assoc, ← sq, hsq]
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, hXXh,
    (Matrix.posSemidef_conjTranspose_mul_self X).rpow_unitary_conj hU]

theorem conjTranspose_unitary_mul_polar {X U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    Uᴴ * X = CFC.sqrt (Xᴴ * X) := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  conv_lhs => rw [hX]
  rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]

theorem conjTranspose_mul_unitary_of_polar {X U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    Xᴴ * U = CFC.sqrt (Xᴴ * X) := by
  have h := congrArg Matrix.conjTranspose (conjTranspose_unitary_mul_polar hU hX)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))).isHermitian.eq] at h

theorem self_mul_conjTranspose_unitary_of_polar {X U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    X * Uᴴ = CFC.sqrt (X * Xᴴ) := by
  rw [abs_conjTranspose_eq_unitary_conj hU hX]
  conv_lhs => rw [hX]

theorem unitary_mul_conjTranspose_of_polar {X U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hX : X = U * CFC.sqrt (Xᴴ * X)) :
    U * Xᴴ = CFC.sqrt (X * Xᴴ) := by
  have h := congrArg Matrix.conjTranspose (self_mul_conjTranspose_unitary_of_polar hU hX)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X * Xᴴ))).isHermitian.eq] at h

theorem eigenvalues₀_abs_conjTranspose_eq (X : Matrix n n ℂ) :
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X * Xᴴ))).isHermitian.eigenvalues₀ =
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))).isHermitian.eigenvalues₀ := by
  obtain ⟨U, hU, hX⟩ := exists_unitary_polar_decomp X
  have heq := abs_conjTranspose_eq_unitary_conj hU hX
  have hUh_mul : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hS1 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))).isHermitian
  have hS2 := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (X * Xᴴ))).isHermitian
  ext j
  have h0 := Matrix.IsHermitian.eigenvalues₀_conjTranspose_mul_mul_of_unitary hS1 hUh_mul j
  have hcongr := Matrix.IsHermitian.eigenvalues₀_congr
    (heq.trans (by rw [Matrix.conjTranspose_conjTranspose]))
    hS2 (Matrix.isHermitian_conjTranspose_mul_mul Uᴴ hS1)
  rw [congrFun hcongr j, h0]

end PolarDecomposition

section ClassicalCFCBlocks

variable {n : Type*} [Fintype n]

local instance instNonUnitalCFCMatrixBlocks {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical
  infer_instance

theorem fromBlocks_zero_le_fromBlocks_abs (X : Matrix n n ℂ) :
    Matrix.fromBlocks 0 Xᴴ X 0 ≤
      Matrix.fromBlocks (CFC.sqrt (Xᴴ * X)) 0 0 (CFC.sqrt (X * Xᴴ)) := by
  classical
  let H : Matrix (n ⊕ n) (n ⊕ n) ℂ := Matrix.fromBlocks 0 Xᴴ X 0
  have hH : H.IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by simp) Matrix.isHermitian_zero
  have hH2 : H ^ 2 = Matrix.fromBlocks (Xᴴ * X) 0 0 (X * Xᴴ) := by
    rw [sq, Matrix.fromBlocks_multiply]
    simp
  have h1 : (X * Xᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Xᴴ
  have hdiag : (Matrix.fromBlocks (CFC.sqrt (Xᴴ * X)) 0 0 (CFC.sqrt (X * Xᴴ))) ^ 2 = Hᴴ * H := by
    rw [hH.eq, ← sq, hH2, sq, Matrix.fromBlocks_multiply]
    simp [CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self X).nonneg,
      CFC.sqrt_mul_sqrt_self _ h1.nonneg]
  have hpos : (Matrix.fromBlocks (CFC.sqrt (Xᴴ * X)) 0 0 (CFC.sqrt (X * Xᴴ))).PosSemidef :=
    Matrix.posSemidef_fromBlocks_zero_iff.mpr
      ⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
       Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)⟩
  have hsqrt_eq : CFC.sqrt (Hᴴ * H) =
      Matrix.fromBlocks (CFC.sqrt (Xᴴ * X)) 0 0 (CFC.sqrt (X * Xᴴ)) := by
    rw [← hdiag, sqrt_sq_eq_self hpos]
  simpa only [hsqrt_eq] using hermitian_le_abs hH

end ClassicalCFCBlocks

/-! ### 4. `(α, β)`-Normal Matrix Properties -/

section AlphaBetaHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem IsAlphaBetaNormal.abs_le {α β : ℝ} {T : Matrix n n ℂ} (hT : IsAlphaBetaNormal α β T) :
    α • CFC.sqrt (Tᴴ * T) ≤ CFC.sqrt (T * Tᴴ) ∧
      CFC.sqrt (T * Tᴴ) ≤ β • CFC.sqrt (Tᴴ * T) := by
  obtain ⟨hα0, _, hβ1, h1, h2⟩ := isAlphaBetaNormal_iff.mp hT
  have h1' : ((α ^ 2) • (Tᴴ * T)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self T).smul (sq_nonneg α)
  have hTT' : (T * Tᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      Matrix.posSemidef_conjTranspose_mul_self Tᴴ
  have hr1 := h1'.rpow_le_rpow_of_mem_Icc_zero_one (q := (1 : ℝ) / 2) ⟨by norm_num, by norm_num⟩ h1
  have hr2 := hTT'.rpow_le_rpow_of_mem_Icc_zero_one (q := (1 : ℝ) / 2) ⟨by norm_num, by norm_num⟩ h2
  have hsmul1 : ((α ^ 2) • (Tᴴ * T)) ^ ((1 : ℝ) / 2) = α • CFC.sqrt (Tᴴ * T) := by
    rcases eq_or_lt_of_le hα0 with rfl | hαpos
    · rw [zero_pow two_ne_zero, zero_smul, zero_smul]
      change CFC.rpow (0 : Matrix n n ℂ) ((1 : ℝ) / 2) = 0
      exact CFC.zero_rpow (by norm_num)
    · rw [posSemidef_rpow_smul (Matrix.posSemidef_conjTranspose_mul_self T) (sq_pos_of_pos hαpos),
        ← CFC.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hα0]
  have hsmul2 : ((β ^ 2) • (Tᴴ * T)) ^ ((1 : ℝ) / 2) = β • CFC.sqrt (Tᴴ * T) := by
    have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    rw [posSemidef_rpow_smul (Matrix.posSemidef_conjTranspose_mul_self T) (sq_pos_of_pos hβpos),
      ← CFC.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq hβpos.le]
  rw [hsmul1, ← CFC.sqrt_eq_rpow] at hr1
  rw [← CFC.sqrt_eq_rpow, hsmul2] at hr2
  exact ⟨hr1, hr2⟩

theorem IsAlphaBetaNormal.ker_abs_eq {α β : ℝ} {T : Matrix n n ℂ}
    (hT : IsAlphaBetaNormal α β T) (hα : 0 < α) (x : n → ℂ) :
    CFC.sqrt (Tᴴ * T) *ᵥ x = 0 ↔ CFC.sqrt (T * Tᴴ) *ᵥ x = 0 := by
  have hpos1 := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Tᴴ * T))
  have hpos2 := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (T * Tᴴ))
  have hT_ab := isAlphaBetaNormal_iff.mp hT
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hT_ab.2.2.1
  have hzero_iff : ∀ {M : Matrix n n ℂ}, M.PosSemidef →
      (M *ᵥ x = 0 ↔ RCLike.re (star x ⬝ᵥ M *ᵥ x) = 0) := fun {M} hM ↦ by
    refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
    have hMsqrt : M = CFC.sqrt M * CFC.sqrt M :=
      (CFC.sqrt_mul_sqrt_self M hM.nonneg).symm
    have hS : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
    have hdot : star (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
      rw [Matrix.star_mulVec, hS.isHermitian.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, ← hMsqrt]
    have h0 : RCLike.re (star (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x)) = 0 := by rw [hdot, h]
    have hnorm : ∀ i, ‖(CFC.sqrt M *ᵥ x) i‖ ^ 2 = 0 := fun i ↦ by
      have hre : RCLike.re (star (CFC.sqrt M *ᵥ x) ⬝ᵥ (CFC.sqrt M *ᵥ x)) =
          ∑ j, ‖(CFC.sqrt M *ᵥ x) j‖ ^ 2 := by
        simp only [dotProduct, RCLike.re_to_complex, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hre] at h0
      exact le_antisymm ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(CFC.sqrt M *ᵥ x) j‖)
        (Finset.mem_univ i)).trans_eq h0) (sq_nonneg _)
    have hSx : CFC.sqrt M *ᵥ x = 0 := by
      ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm i))
    rw [hMsqrt, ← Matrix.mulVec_mulVec, hSx, Matrix.mulVec_zero]
  rw [hzero_iff hpos1, hzero_iff hpos2]
  have ⟨hl, hr⟩ := hT.abs_le
  have hre1 : α * RCLike.re (star x ⬝ᵥ CFC.sqrt (Tᴴ * T) *ᵥ x) ≤
      RCLike.re (star x ⬝ᵥ CFC.sqrt (T * Tᴴ) *ᵥ x) := by
    have := (Matrix.le_iff.mp hl).re_dotProduct_nonneg x
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.real_smul] using this
  have hre2 : RCLike.re (star x ⬝ᵥ CFC.sqrt (T * Tᴴ) *ᵥ x) ≤
      β * RCLike.re (star x ⬝ᵥ CFC.sqrt (Tᴴ * T) *ᵥ x) := by
    have := (Matrix.le_iff.mp hr).re_dotProduct_nonneg x
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      Complex.real_smul] using this
  constructor <;> intro h
  · rw [h, mul_zero] at hre2
    exact le_antisymm hre2 (hpos2.re_dotProduct_nonneg x)
  · rw [h] at hre1
    have hnn := hpos1.re_dotProduct_nonneg x
    nlinarith

end AlphaBetaHelpers

end Papers.arxiv_2212_08288
