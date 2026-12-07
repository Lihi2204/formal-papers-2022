module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Esmaeilbeig, Kumar Vijay Mishra,
   Arian Eamaz, Mojtaba Soltanalian, "Cramer-Rao Lower Bound Optimization for Hidden Moving
   Target Sensing via Multi-IRS-Aided Radar", arXiv:2210.05812 (v3),
   https://arxiv.org/abs/2210.05812, DOI: https://doi.org/10.1109/LSP.2022.3224681. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05812.FisherInformation
public import PaperLib.Analysis.Matrix.SchurLoewner
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur-Complement A-Optimality Bound and White-Noise FIM Factorizations

This module formalizes the first half of Section IV (`\label{sec_4}`, lines 350–398) of
Esmaeilbeig, Mishra, Eamaz, and Soltanalian (`arXiv:2210.05812v3`):

1. **Schur-complement A-optimality trace lower bound** (`\label{sec_4}`, line 371, citing
   Bobrovsky–Mayer-Wolf–Zakai 1987, Proposition 1): for any positive-definite real block matrix
   `F = fromBlocks F_αα F_αν F_ανᵀ F_νν`,
   `Tr(F_αα⁻¹) + Tr(F_νν⁻¹) ≤ Tr(F⁻¹)`.
2. **White-noise (`R = σ² I_N`) Hadamard–Gram FIM block factorizations** (`\label{eq:f1}` and
   `\label{eq:f2}`, lines 390–397): expressing `F_{α̃,α̃}(h)` and `F_{ν,ν}(h)` in terms of the
   channel outer-product transpose `(h hᴴ)ᵀ`, the Doppler Gram matrices `G` and `Ġ`, and the
   selection block matrix `Z`, proving equivalence with the direct sensing-matrix forms and with
   Section III's `fimAlphaAlpha` and `fimNuNu`, and establishing unconditional positive
   semidefiniteness.

## Main declarations

- `Papers.arxiv_2210_05812.trace_inv_fromBlocks_ge`: Schur-complement trace lower bound
  `F_αα⁻¹.trace + F_νν⁻¹.trace ≤ (fromBlocks F_αα F_αν F_ανᵀ F_νν)⁻¹.trace`.
- `Papers.arxiv_2210_05812.selectionBlockMatrix`,
  `Papers.arxiv_2210_05812.dopplerGramMatrix`,
  `Papers.arxiv_2210_05812.dopplerDerivGramMatrix`,
  `Papers.arxiv_2210_05812.channelOuterTranspose`: matrix building blocks `\mathbf{Z}`,
  `\mathbf{G}`, `\dot{\mathbf{G}}`, and `(\mathbf{h}\mathbf{h}^{\mathrm{H}})^{\top}`.
- `Papers.arxiv_2210_05812.whiteNoiseFimAlphaAlpha`,
  `Papers.arxiv_2210_05812.whiteNoiseFimAlphaAlpha_eq`,
  `Papers.arxiv_2210_05812.whiteNoiseFimAlphaAlpha_eq_sensingMatrix`,
  `Papers.arxiv_2210_05812.whiteNoiseFimAlphaAlpha_eq_fimAlphaAlpha`,
  `Papers.arxiv_2210_05812.whiteNoiseFimNuNu`,
  `Papers.arxiv_2210_05812.whiteNoiseFimNuNu_eq`,
  `Papers.arxiv_2210_05812.whiteNoiseFimNuNu_eq_sensingDerivMatrix`,
  `Papers.arxiv_2210_05812.whiteNoiseFimNuNu_eq_fimNuNu`: white-noise FIM blocks and their
  Hadamard–Gram, sensing-matrix, and general-FIM identities.
- `Papers.arxiv_2210_05812.whiteNoiseFimAlphaAlpha_posSemidef`,
  `Papers.arxiv_2210_05812.whiteNoiseFimNuNu_posSemidef`: unconditional positive
  semidefiniteness.

## Source correspondence

Corresponds to `CRLB_IRS.tex` (`\label{sec_4}`, lines 350–398):
- Line 371 (`\label{Neg2}`, lines 373–378): `trace_inv_fromBlocks_ge`.
- Lines 390–397: `selectionBlockMatrix`, `dopplerGramMatrix`,
  `dopplerDerivGramMatrix`, `channelOuterTranspose`, `whiteNoiseFimAlphaAlpha`,
  `whiteNoiseFimAlphaAlpha_eq`, `whiteNoiseFimNuNu`, `whiteNoiseFimNuNu_eq`.

## Formalization Notes

In `CRLB_IRS.tex` line 396, the identity matrix in
`\boldsymbol{\alpha} \otimes \mathbf{I}` is written `\mathbf{I}_K` rather than
`\mathbf{I}_{K+1}` (matching `\boldsymbol{\nu} \in \mathbb{R}^{K+1}` at line 220). We formalize
`\label{eq:f2}` with the exact `(K + 1)` dimension.
-/

public section

open Complex Matrix
open scoped BigOperators MatrixOrder Kronecker

namespace Papers.arxiv_2210_05812

/-! ### 1. Schur-Complement A-Optimality Trace Lower Bound -/

private lemma trace_le_trace_of_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} (h : A ≤ B) :
    A.trace ≤ B.trace := by
  have hnonneg : 0 ≤ (B - A).trace := (Matrix.le_iff.mp h).trace_nonneg
  rw [Matrix.trace_sub, sub_nonneg] at hnonneg
  exact hnonneg

private lemma trace_fromBlocks_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- **Schur-complement A-optimality trace lower bound** (`\label{sec_4}`, line 371, citing
Bobrovsky–Mayer-Wolf–Zakai 1987, Proposition 1): for any positive-definite real block matrix
`F = fromBlocks F_αα F_αν F_ανᵀ F_νν`, the sum of traces of the inverse diagonal blocks lower-bounds
the trace of `F⁻¹`: `Tr(F_αα⁻¹) + Tr(F_νν⁻¹) ≤ Tr(F⁻¹)`. -/
theorem trace_inv_fromBlocks_ge {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (F_αα : Matrix m m ℝ) (F_αν : Matrix m n ℝ) (F_νν : Matrix n n ℝ)
    (hF : (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν).PosDef) :
    F_αα⁻¹.trace + F_νν⁻¹.trace ≤ (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν)⁻¹.trace := by
  have hF_αα : F_αα.PosDef := by
    simpa only [show (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν).submatrix Sum.inl Sum.inl = F_αα from
      rfl] using hF.submatrix Sum.inl_injective
  have hF_νν : F_νν.PosDef := by
    simpa only [show (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν).submatrix Sum.inr Sum.inr = F_νν from
      rfl] using hF.submatrix Sum.inr_injective
  have hF_H : (Matrix.fromBlocks F_αα F_αν F_ανᴴ F_νν).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hF
  have hS₁_pos : (Matrix.schurComplement F_αα F_αν F_νν).PosDef :=
    Matrix.posDef_schurComplement_of_fromBlocks hF_H
  have hF_swap : (Matrix.fromBlocks F_νν F_ανᵀ F_αν F_αα).PosDef := by
    rw [← Matrix.fromBlocks_submatrix_sum_swap_sum_swap F_αα F_αν F_ανᵀ F_νν]
    exact hF.submatrix fun x y h ↦ by cases x <;> cases y <;> simp_all
  have hF_swap_H : (Matrix.fromBlocks F_νν F_ανᵀ (F_ανᵀ)ᴴ F_αα).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hF_swap
  have hS₂_pos : (Matrix.schurComplement F_νν F_ανᵀ F_αα).PosDef :=
    Matrix.posDef_schurComplement_of_fromBlocks hF_swap_H
  have hS₁_le : Matrix.schurComplement F_αα F_αν F_νν ≤ F_αα := by
    rw [Matrix.le_iff, Matrix.schurComplement_eq_sub_transpose, sub_sub_cancel]
    have hpsd : ((F_ανᵀ)ᵀ * F_νν⁻¹ * F_ανᵀ).PosSemidef :=
      hF_νν.inv.posSemidef.conjTranspose_mul_mul_same F_ανᵀ
    simpa only [transpose_transpose] using hpsd
  have hS₂_le : Matrix.schurComplement F_νν F_ανᵀ F_αα ≤ F_νν := by
    rw [Matrix.le_iff, Matrix.schurComplement_eq_sub_transpose, sub_sub_cancel]
    have hpsd : (F_ανᵀ * F_αα⁻¹ * F_αν).PosSemidef :=
      hF_αα.inv.posSemidef.conjTranspose_mul_mul_same F_αν
    exact hpsd
  have htr₁ : F_αα⁻¹.trace ≤ (Matrix.schurComplement F_αα F_αν F_νν)⁻¹.trace :=
    trace_le_trace_of_le (hS₁_pos.inv_le_inv hS₁_le)
  have htr₂ : F_νν⁻¹.trace ≤ (Matrix.schurComplement F_νν F_ανᵀ F_αα)⁻¹.trace :=
    trace_le_trace_of_le (hS₂_pos.inv_le_inv hS₂_le)
  let _ : Invertible F_αα := hF_αα.isUnit.invertible
  let _ : Invertible F_νν := hF_νν.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν) := hF.isUnit.invertible
  have hS₁_eq : F_αα - F_αν * ⅟F_νν * F_ανᵀ = Matrix.schurComplement F_αα F_αν F_νν := by
    rw [Matrix.schurComplement_eq_sub_transpose, Matrix.invOf_eq_nonsing_inv]
  have hS₂_eq : F_νν - F_ανᵀ * ⅟F_αα * F_αν = Matrix.schurComplement F_νν F_ανᵀ F_αα := by
    rw [Matrix.schurComplement_eq_sub_transpose, Matrix.invOf_eq_nonsing_inv, transpose_transpose]
  let _ : Invertible (F_αα - F_αν * ⅟F_νν * F_ανᵀ) :=
    (hS₁_eq ▸ hS₁_pos.isUnit).invertible
  let _ : Invertible (F_νν - F_ανᵀ * ⅟F_αα * F_αν) :=
    (hS₂_eq ▸ hS₂_pos.isUnit).invertible
  have hinv₂₂ := Matrix.invOf_fromBlocks₂₂_eq F_αα F_αν F_ανᵀ F_νν
  have hinv₁₁ := Matrix.invOf_fromBlocks₁₁_eq F_αα F_αν F_ανᵀ F_νν
  have hdiag₂₂ : ⅟F_νν + ⅟F_νν * F_ανᵀ * ⅟(F_αα - F_αν * ⅟F_νν * F_ανᵀ) * F_αν * ⅟F_νν =
      ⅟(F_νν - F_ανᵀ * ⅟F_αα * F_αν) := by
    have hblk := congrArg (fun M : Matrix (m ⊕ n) (m ⊕ n) ℝ ↦ M.submatrix Sum.inr Sum.inr)
      (hinv₂₂.symm.trans hinv₁₁)
    ext i j
    exact congrFun₂ hblk i j
  have hinv_eq : (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν)⁻¹ =
      Matrix.fromBlocks (⅟(F_αα - F_αν * ⅟F_νν * F_ανᵀ))
        (-(⅟(F_αα - F_αν * ⅟F_νν * F_ανᵀ) * F_αν * ⅟F_νν))
        (-(⅟F_νν * F_ανᵀ * ⅟(F_αα - F_αν * ⅟F_νν * F_ανᵀ)))
        (⅟(F_νν - F_ανᵀ * ⅟F_αα * F_αν)) := by
    rw [← Matrix.invOf_eq_nonsing_inv, hinv₂₂, hdiag₂₂]
  have htr_inv : (Matrix.fromBlocks F_αα F_αν F_ανᵀ F_νν)⁻¹.trace =
      (Matrix.schurComplement F_αα F_αν F_νν)⁻¹.trace +
        (Matrix.schurComplement F_νν F_ανᵀ F_αα)⁻¹.trace := by
    rw [hinv_eq, trace_fromBlocks_eq,
      Matrix.invOf_eq_nonsing_inv (A := F_αα - F_αν * ⅟F_νν * F_ανᵀ),
      Matrix.invOf_eq_nonsing_inv (A := F_νν - F_ανᵀ * ⅟F_αα * F_αν),
      hS₁_eq, hS₂_eq]
  linarith

/-! ### 2. White-Noise Hadamard–Gram FIM Block Factorizations -/

/-- Selection block matrix `\mathbf{Z} = [\mathbf{e}_0\mathbf{e}_0^{\top}, \ldots,
\mathbf{e}_K\mathbf{e}_K^{\top}]` of size `(K + 1) × (K + 1)²` (`\label{sec_4}`, line 391). -/
def selectionBlockMatrix (K : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1) × Fin (K + 1)) ℂ :=
  fun i (j, k) ↦ if i = j ∧ j = k then 1 else 0

/-- Definitional expansion of `selectionBlockMatrix`. -/
lemma selectionBlockMatrix_def (K : ℕ) :
    selectionBlockMatrix K = fun i (j, k) ↦ if i = j ∧ j = k then 1 else 0 := by
  unfold selectionBlockMatrix; rfl

/-- Entrywise evaluation of `selectionBlockMatrix`. -/
@[simp, grind =]
lemma selectionBlockMatrix_apply (K : ℕ) (i j k : Fin (K + 1)) :
    selectionBlockMatrix K i (j, k) = if i = j ∧ j = k then 1 else 0 := by
  unfold selectionBlockMatrix; rfl

/-- Weighted Doppler Gram matrix
`\mathbf{G} = \mathbf{P}(\boldsymbol{\nu})^{\mathrm{H}} \mathrm{Diag}(\mathbf{x})
\mathrm{Diag}(\mathbf{x}) \mathbf{P}(\boldsymbol{\nu})` (`\label{sec_4}`, line 392). -/
noncomputable def dopplerGramMatrix {N K : ℕ} (x : Fin N → ℝ) (ν : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  (dopplerMatrix N K ν)ᴴ * Matrix.diagonal (fun n ↦ (x n : ℂ)) *
    Matrix.diagonal (fun n ↦ (x n : ℂ)) * dopplerMatrix N K ν

/-- Definitional expansion of `dopplerGramMatrix`. -/
lemma dopplerGramMatrix_def {N K : ℕ} (x : Fin N → ℝ) (ν : Fin (K + 1) → ℝ) :
    dopplerGramMatrix x ν =
      (dopplerMatrix N K ν)ᴴ * Matrix.diagonal (fun n ↦ (x n : ℂ)) *
        Matrix.diagonal (fun n ↦ (x n : ℂ)) * dopplerMatrix N K ν := by
  unfold dopplerGramMatrix; rfl

/-- Entrywise sum expansion of `dopplerGramMatrix`. -/
lemma dopplerGramMatrix_apply {N K : ℕ} (x : Fin N → ℝ) (ν : Fin (K + 1) → ℝ)
    (i j : Fin (K + 1)) :
    dopplerGramMatrix x ν i j =
      ∑ n : Fin N, star (dopplerMatrix N K ν n i) * (x n : ℂ) * (x n : ℂ) *
        dopplerMatrix N K ν n j := by
  rw [dopplerGramMatrix_def]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Weighted Doppler derivative Gram matrix
`\dot{\mathbf{G}} = \dot{\mathbf{P}}(\boldsymbol{\nu})^{\mathrm{H}} \mathrm{Diag}(\mathbf{x})
\mathrm{Diag}(\mathbf{x}) \dot{\mathbf{P}}(\boldsymbol{\nu})` (`\label{sec_4}`, line 393). -/
noncomputable def dopplerDerivGramMatrix {N K : ℕ} (x : Fin N → ℝ) (ν : Fin (K + 1) → ℝ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  (dopplerDerivMatrix N K ν)ᴴ * Matrix.diagonal (fun n ↦ (x n : ℂ)) *
    Matrix.diagonal (fun n ↦ (x n : ℂ)) * dopplerDerivMatrix N K ν

/-- Definitional expansion of `dopplerDerivGramMatrix`. -/
lemma dopplerDerivGramMatrix_def {N K : ℕ} (x : Fin N → ℝ) (ν : Fin (K + 1) → ℝ) :
    dopplerDerivGramMatrix x ν =
      (dopplerDerivMatrix N K ν)ᴴ * Matrix.diagonal (fun n ↦ (x n : ℂ)) *
        Matrix.diagonal (fun n ↦ (x n : ℂ)) * dopplerDerivMatrix N K ν := by
  unfold dopplerDerivGramMatrix; rfl

/-- Entrywise sum expansion of `dopplerDerivGramMatrix`. -/
lemma dopplerDerivGramMatrix_apply {N K : ℕ} (x : Fin N → ℝ) (ν : Fin (K + 1) → ℝ)
    (i j : Fin (K + 1)) :
    dopplerDerivGramMatrix x ν i j =
      ∑ n : Fin N, star (dopplerDerivMatrix N K ν n i) * (x n : ℂ) * (x n : ℂ) *
        dopplerDerivMatrix N K ν n j := by
  rw [dopplerDerivGramMatrix_def]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Channel outer-product transpose `(\mathbf{h} \mathbf{h}^{\mathrm{H}})^{\top}` (`\label{eq:f1}`
and `\label{eq:f2}`, lines 395–396). -/
def channelOuterTranspose {K : ℕ} (h : Fin (K + 1) → ℂ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ :=
  (Matrix.replicateCol (Fin 1) h * (Matrix.replicateCol (Fin 1) h)ᴴ)ᵀ

/-- Definitional expansion of `channelOuterTranspose`. -/
lemma channelOuterTranspose_def {K : ℕ} (h : Fin (K + 1) → ℂ) :
    channelOuterTranspose h =
      (Matrix.replicateCol (Fin 1) h * (Matrix.replicateCol (Fin 1) h)ᴴ)ᵀ := by
  unfold channelOuterTranspose; rfl

/-- Entrywise evaluation of `channelOuterTranspose`:
`[(\mathbf{h} \mathbf{h}^{\mathrm{H}})^{\top}]_{i, j} = h_j \overline{h_i}`. -/
@[simp, grind =]
lemma channelOuterTranspose_apply {K : ℕ} (h : Fin (K + 1) → ℂ) (i j : Fin (K + 1)) :
    channelOuterTranspose h i j = h j * star (h i) := by
  rw [channelOuterTranspose_def]
  simp [Matrix.transpose_apply, Matrix.mul_apply]

/-- Square `2 × 2` reindexing of `[1, \mathrm{j}]^{\mathrm{H}} \otimes [1, \mathrm{j}]`
(`Fin 2 × Fin 1` and `Fin 1 × Fin 2` identified with `Fin 2`). -/
def rowOneIKroneckerSq : Matrix (Fin 2) (Fin 2) ℂ :=
  (rowOneIᴴ ⊗ₖ rowOneI).submatrix (fun i ↦ (i, 0)) (fun j ↦ (0, j))

/-- Definitional expansion of `rowOneIKroneckerSq`. -/
lemma rowOneIKroneckerSq_def :
    rowOneIKroneckerSq = (rowOneIᴴ ⊗ₖ rowOneI).submatrix (fun i ↦ (i, 0)) (fun j ↦ (0, j)) := by
  unfold rowOneIKroneckerSq; rfl

/-- Entrywise evaluation of `rowOneIKroneckerSq`. -/
@[simp, grind =]
lemma rowOneIKroneckerSq_apply (i j : Fin 2) :
    rowOneIKroneckerSq i j = star (rowOneI 0 i) * rowOneI 0 j := by
  rw [rowOneIKroneckerSq_def]
  simp [conjTranspose_apply]

/-- Hadamard–selection factorization of the sensing derivative matrix:
`\dot{\mathbf{A}} = ((\mathbf{x}\mathbf{h}^{\top}) \odot \dot{\mathbf{P}}(\boldsymbol{\nu}))
\mathbf{Z}`. -/
theorem sensingDerivMatrix_eq_hadamard_mul_selectionBlockMatrix {N K : ℕ} (x : Fin N → ℂ)
    (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    sensingDerivMatrix x h ν =
      Matrix.hadamard (Matrix.replicateCol (Fin 1) x * Matrix.replicateRow (Fin 1) h)
        (dopplerDerivMatrix N K ν) * selectionBlockMatrix K := by
  ext n ⟨j, k⟩
  simp only [sensingDerivMatrix_apply, sensingDerivCol_apply, Matrix.mul_apply,
    Matrix.hadamard_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    dopplerDerivMatrix_apply, selectionBlockMatrix_apply, Finset.univ_unique, Finset.sum_singleton]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  · simp [hjk]

/-- Hadamard–Gram identity for the sensing Gram matrix:
`(\mathbf{h}\mathbf{h}^{\mathrm{H}})^{\top} \odot \mathbf{G} = \mathbf{A}^{\mathrm{H}}\mathbf{A}`.
-/
theorem hadamard_channelOuterTranspose_dopplerGramMatrix_eq {N K : ℕ} (x : Fin N → ℝ)
    (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    Matrix.hadamard (channelOuterTranspose h) (dopplerGramMatrix x ν) =
      (sensingMatrix (fun n ↦ (x n : ℂ)) h ν)ᴴ * sensingMatrix (fun n ↦ (x n : ℂ)) h ν := by
  ext i j
  simp only [Matrix.hadamard_apply, channelOuterTranspose_apply, dopplerGramMatrix_apply,
    Matrix.mul_apply, conjTranspose_apply, sensingMatrix_apply, sensingCol_apply,
    dopplerMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
  ring

/-- Selection-sandwiched Hadamard–Gram identity for the sensing derivative Gram matrix:
`\mathbf{Z}^{\mathrm{H}}((\mathbf{h}\mathbf{h}^{\mathrm{H}})^{\top} \odot \dot{\mathbf{G}})
\mathbf{Z} = \dot{\mathbf{A}}^{\mathrm{H}}\dot{\mathbf{A}}`. -/
theorem selectionBlockMatrix_hadamard_dopplerDerivGramMatrix_eq {N K : ℕ} (x : Fin N → ℝ)
    (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    (selectionBlockMatrix K)ᴴ *
        Matrix.hadamard (channelOuterTranspose h) (dopplerDerivGramMatrix x ν) *
        selectionBlockMatrix K =
      (sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν)ᴴ *
        sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν := by
  have hbase :
      Matrix.hadamard (channelOuterTranspose h) (dopplerDerivGramMatrix x ν) =
        (Matrix.hadamard (Matrix.replicateCol (Fin 1) (fun n ↦ (x n : ℂ)) *
            Matrix.replicateRow (Fin 1) h) (dopplerDerivMatrix N K ν))ᴴ *
          Matrix.hadamard (Matrix.replicateCol (Fin 1) (fun n ↦ (x n : ℂ)) *
            Matrix.replicateRow (Fin 1) h) (dopplerDerivMatrix N K ν) := by
    ext i j
    simp only [Matrix.hadamard_apply, channelOuterTranspose_apply, dopplerDerivGramMatrix_apply,
      Matrix.mul_apply, conjTranspose_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      dopplerDerivMatrix_apply, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
    ring
  rw [hbase, sensingDerivMatrix_eq_hadamard_mul_selectionBlockMatrix, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- White-noise (`\mathbf{R} = \sigma^2 \mathbf{I}_N`) FIM block
`\mathbf{F}_{\tilde{\boldsymbol{\alpha}},\tilde{\boldsymbol{\alpha}}}(\mathbf{h})`
(`\label{eq:f1}`, line 395). -/
noncomputable def whiteNoiseFimAlphaAlpha {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    Matrix (Fin 2 × Fin (K + 1)) (Fin 2 × Fin (K + 1)) ℝ :=
  (2 / σ ^ 2) •
    (rowOneIKroneckerSq ⊗ₖ
      Matrix.hadamard (channelOuterTranspose h) (dopplerGramMatrix x ν)).map Complex.re

/-- Definitional expansion of `whiteNoiseFimAlphaAlpha`. -/
lemma whiteNoiseFimAlphaAlpha_def {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) :
    whiteNoiseFimAlphaAlpha σ x h ν =
      (2 / σ ^ 2) •
        (rowOneIKroneckerSq ⊗ₖ
          Matrix.hadamard (channelOuterTranspose h) (dopplerGramMatrix x ν)).map Complex.re := by
  unfold whiteNoiseFimAlphaAlpha; rfl

/-- Explicit Kronecker expansion of `whiteNoiseFimAlphaAlpha` (`\label{eq:f1}`, line 395). -/
theorem whiteNoiseFimAlphaAlpha_eq {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (h : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) :
    whiteNoiseFimAlphaAlpha σ x h ν =
      (2 / σ ^ 2) •
        (((rowOneIᴴ ⊗ₖ rowOneI).submatrix (fun i ↦ (i, 0)) (fun j ↦ (0, j))) ⊗ₖ
          Matrix.hadamard (channelOuterTranspose h) (dopplerGramMatrix x ν)).map Complex.re := by
  rw [whiteNoiseFimAlphaAlpha_def, rowOneIKroneckerSq_def]

/-- Equivalence of `whiteNoiseFimAlphaAlpha` with the sensing-matrix FIM formula
`\frac{2}{\sigma^2} \Re\{([1,\mathrm{j}]^{\mathrm{H}} \otimes [1,\mathrm{j}]) \otimes
(\mathbf{A}^{\mathrm{H}}\mathbf{A})\}` (`\label{eq:submatrices-tilde-alpha}`, line 238). -/
theorem whiteNoiseFimAlphaAlpha_eq_sensingMatrix {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    whiteNoiseFimAlphaAlpha σ x h ν =
      (2 / σ ^ 2) •
        (rowOneIKroneckerSq ⊗ₖ
          ((sensingMatrix (fun n ↦ (x n : ℂ)) h ν)ᴴ *
            sensingMatrix (fun n ↦ (x n : ℂ)) h ν)).map Complex.re := by
  rw [whiteNoiseFimAlphaAlpha_def, hadamard_channelOuterTranspose_dopplerGramMatrix_eq]

private lemma inv_smul_one_complex_wn {N : ℕ} (c : ℂ) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ = c⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma rowOneI_conjTranspose_mul_self_eq :
    rowOneIᴴ * rowOneI = rowOneIKroneckerSq := by
  ext i j
  simp [Matrix.mul_apply, conjTranspose_apply, rowOneIKroneckerSq_apply]

/-- Bridge between Section IV's white-noise block `whiteNoiseFimAlphaAlpha` and
Section III's general FIM block `fimAlphaAlpha` evaluated at `\mathbf{R} = \sigma^2 \mathbf{I}_N`.
-/
theorem whiteNoiseFimAlphaAlpha_eq_fimAlphaAlpha {N K : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (x : Fin N → ℝ) (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    Matrix.reindex (sumFinTwoEquiv (Fin (K + 1))) (sumFinTwoEquiv (Fin (K + 1)))
        (whiteNoiseFimAlphaAlpha σ x h ν) =
      fimAlphaAlpha (fun n ↦ (x n : ℂ)) h ν
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hc : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hσ)
  rw [fimAlphaAlpha_eq_kronecker, whiteNoiseFimAlphaAlpha_eq_sensingMatrix,
    rowOneI_conjTranspose_mul_self_eq, inv_smul_one_complex_wn _ hc]
  congr 1
  ext p q
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.kronecker_smul,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

/-- White-noise (`\mathbf{R} = \sigma^2 \mathbf{I}_N`) FIM block
`\mathbf{F}_{\boldsymbol{\nu},\boldsymbol{\nu}}(\mathbf{h})` (`\label{eq:f2}`, line 396). -/
noncomputable def whiteNoiseFimNuNu {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) : Matrix (Fin 1 × Fin (K + 1)) (Fin 1 × Fin (K + 1)) ℝ :=
  (2 / σ ^ 2) •
    (((Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))ᴴ *
      (selectionBlockMatrix K)ᴴ *
      Matrix.hadamard (channelOuterTranspose h) (dopplerDerivGramMatrix x ν) *
      selectionBlockMatrix K *
      (Matrix.replicateCol (Fin 1) α ⊗ₖ
        (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)))).map Complex.re

/-- Definitional expansion of `whiteNoiseFimNuNu`. -/
lemma whiteNoiseFimNuNu_def {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) :
    whiteNoiseFimNuNu σ x h α ν =
      (2 / σ ^ 2) •
        (((Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))ᴴ *
          (selectionBlockMatrix K)ᴴ *
          Matrix.hadamard (channelOuterTranspose h) (dopplerDerivGramMatrix x ν) *
          selectionBlockMatrix K *
          (Matrix.replicateCol (Fin 1) α ⊗ₖ
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)))).map Complex.re := by
  unfold whiteNoiseFimNuNu; rfl

/-- Explicit Hadamard–Gram expansion of `whiteNoiseFimNuNu` (`\label{eq:f2}`, line 396). -/
theorem whiteNoiseFimNuNu_eq {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ) (h α : Fin (K + 1) → ℂ)
    (ν : Fin (K + 1) → ℝ) :
    whiteNoiseFimNuNu σ x h α ν =
      (2 / σ ^ 2) •
        (((Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))ᴴ *
          (selectionBlockMatrix K)ᴴ *
          Matrix.hadamard (channelOuterTranspose h) (dopplerDerivGramMatrix x ν) *
          selectionBlockMatrix K *
          (Matrix.replicateCol (Fin 1) α ⊗ₖ
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)))).map Complex.re := by
  rw [whiteNoiseFimNuNu_def]

/-- Equivalence of `whiteNoiseFimNuNu` with the sensing-derivative FIM formula
`\frac{2}{\sigma^2} \Re\{(\boldsymbol{\alpha} \otimes \mathbf{I}_{K+1})^{\mathrm{H}}
(\dot{\mathbf{A}}^{\mathrm{H}}\dot{\mathbf{A}})
(\boldsymbol{\alpha} \otimes \mathbf{I}_{K+1})\}` (`\label{eq:submatrices-nu-nu}`, line 243). -/
theorem whiteNoiseFimNuNu_eq_sensingDerivMatrix {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    whiteNoiseFimNuNu σ x h α ν =
      (2 / σ ^ 2) •
        (((Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))ᴴ *
          ((sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν)ᴴ *
            sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν) *
          (Matrix.replicateCol (Fin 1) α ⊗ₖ
            (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)))).map Complex.re := by
  rw [whiteNoiseFimNuNu_def, ← selectionBlockMatrix_hadamard_dopplerDerivGramMatrix_eq]
  simp only [Matrix.mul_assoc]

/-- Bridge between Section IV's white-noise block `whiteNoiseFimNuNu` and
Section III's general FIM block `fimNuNu` evaluated at `\mathbf{R} = \sigma^2 \mathbf{I}_N`. -/
theorem whiteNoiseFimNuNu_eq_fimNuNu {N K : ℕ} {σ : ℝ} (hσ : σ ≠ 0) (x : Fin N → ℝ)
    (h α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    Matrix.reindex (unitProdEquiv (Fin (K + 1))) (unitProdEquiv (Fin (K + 1)))
        (whiteNoiseFimNuNu σ x h α ν) =
      fimNuNu (fun n ↦ (x n : ℂ)) h α ν
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  have hc : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hσ)
  rw [fimNuNu_eq_kronecker, whiteNoiseFimNuNu_eq_sensingDerivMatrix,
    inv_smul_one_complex_wn _ hc]
  congr 1
  ext p q
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

/-! ### 3. Unconditional Positive Semidefiniteness -/

private lemma isHermitian_re_kronecker_rowOneIKroneckerSq {ι : Type*}
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    ((rowOneIKroneckerSq ⊗ₖ M).map Complex.re).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hMij : M j i = star (M i j) := by
    simpa [conjTranspose_apply] using (congrFun₂ hM.eq j i).symm
  simp only [conjTranspose_apply, star_trivial, Matrix.map_apply, Matrix.kronecker_apply,
    rowOneIKroneckerSq_apply, hMij]
  have hconj : star (star (rowOneI 0 a) * rowOneI 0 b * M i j) =
      star (rowOneI 0 b) * rowOneI 0 a * star (M i j) := by
    simp only [star_mul, star_star]
    ring
  rw [← hconj, RCLike.star_def, Complex.conj_re]

private lemma dotProduct_re_kronecker_rowOneIKroneckerSq {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (u : Fin 2 × ι → ℝ) :
    u ⬝ᵥ (((rowOneIKroneckerSq ⊗ₖ M).map Complex.re) *ᵥ u) =
      (∑ i : ι, ∑ j : ι,
        star ((u (0, i) : ℂ) + Complex.I * (u (1, i) : ℂ)) * M i j *
          ((u (0, j) : ℂ) + Complex.I * (u (1, j) : ℂ))).re := by
  have h0 : rowOneI 0 0 = 1 := by simp [rowOneI_def]
  have h1 : rowOneI 0 1 = Complex.I := by simp [rowOneI_def]
  simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.kronecker_apply, rowOneIKroneckerSq_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, h0, h1, Complex.star_def, Complex.conj_I]
  simp only [Finset.mul_sum, mul_add]
  rw [← Finset.sum_add_distrib, Complex.re_sum]
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
  ring

private lemma isHermitian_re_conjTranspose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (B : Matrix m n ℂ) : ((Bᴴ * B).map Complex.re).IsHermitian := by
  cases nonempty_fintype n
  ext i j
  have hB : (Bᴴ * B).IsHermitian := isHermitian_conjTranspose_mul_self B
  have hji : (Bᴴ * B) j i = star ((Bᴴ * B) i j) := by
    simpa [conjTranspose_apply] using (congrFun₂ hB.eq j i).symm
  simp only [conjTranspose_apply, star_trivial, Matrix.map_apply, hji, RCLike.star_def,
    Complex.conj_re]

private lemma posSemidef_re_conjTranspose_mul_self {m n : Type*} [Fintype m] [Finite n]
    (B : Matrix m n ℂ) : ((Bᴴ * B).map Complex.re).PosSemidef := by
  cases nonempty_fintype n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_re_conjTranspose_mul_self B) fun u ↦ ?_
  have heq : u ⬝ᵥ (((Bᴴ * B).map Complex.re) *ᵥ u) =
      ∑ k : m, ‖(B *ᵥ fun j ↦ (u j : ℂ)) k‖ ^ 2 := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : (∑ y : n, ∑ x : n, ∑ i : m, u x * ((star (B i x) * B i y).re * u y)) =
        ∑ y : n, ∑ i : m, ∑ x : n, u x * ((star (B i x) * B i y).re * u y) := by
      refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ ↦ ?_
    have hnorm : ‖∑ j : n, B k j * (u j : ℂ)‖ ^ 2 =
        (∑ j : n, ∑ i : n, (u i : ℂ) * (star (B k i) * B k j * (u j : ℂ))).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
      ring
    rw [hnorm, Complex.re_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  simp only [star_trivial]
  rw [heq]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- The white-noise FIM block `whiteNoiseFimAlphaAlpha` is unconditionally positive semidefinite. -/
theorem whiteNoiseFimAlphaAlpha_posSemidef {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    (whiteNoiseFimAlphaAlpha σ x h ν).PosSemidef := by
  rw [whiteNoiseFimAlphaAlpha_eq_sensingMatrix]
  set A := sensingMatrix (fun n ↦ (x n : ℂ)) h ν
  have hinner : ((rowOneIKroneckerSq ⊗ₖ (Aᴴ * A)).map Complex.re).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_re_kronecker_rowOneIKroneckerSq (isHermitian_conjTranspose_mul_self A))
      fun u ↦ ?_
    simp only [star_trivial]
    rw [dotProduct_re_kronecker_rowOneIKroneckerSq]
    let z : Fin (K + 1) → ℂ := fun i ↦ (u (0, i) : ℂ) + Complex.I * (u (1, i) : ℂ)
    have hsum : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1), star (z i) * (Aᴴ * A) i j * z j).re =
        ∑ n : Fin N, ‖(A *ᵥ z) n‖ ^ 2 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, mulVec, dotProduct, Finset.mul_sum,
        Finset.sum_mul, Complex.re_sum]
      rw [Finset.sum_comm]
      have hinner :
          (∑ j : Fin (K + 1), ∑ i : Fin (K + 1), ∑ n : Fin N,
            (star (z i) * (star (A n i) * A n j) * z j).re) =
          ∑ n : Fin N, ∑ j : Fin (K + 1), ∑ i : Fin (K + 1),
            (star (z i) * (star (A n i) * A n j) * z j).re := by
        have h1 :
            (∑ j : Fin (K + 1), ∑ i : Fin (K + 1), ∑ n : Fin N,
              (star (z i) * (star (A n i) * A n j) * z j).re) =
            ∑ j : Fin (K + 1), ∑ n : Fin N, ∑ i : Fin (K + 1),
              (star (z i) * (star (A n i) * A n j) * z j).re := by
          refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
        rw [h1, Finset.sum_comm]
      rw [hinner]
      refine Finset.sum_congr (M := ℝ) rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, RCLike.star_def,
        Complex.conj_re, Complex.conj_im, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    exact Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  exact hinner.smul (by positivity : 0 ≤ 2 / σ ^ 2)

/-- The white-noise FIM block `whiteNoiseFimNuNu` is unconditionally positive semidefinite. -/
theorem whiteNoiseFimNuNu_posSemidef {N K : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h α : Fin (K + 1) → ℂ) (ν : Fin (K + 1) → ℝ) :
    (whiteNoiseFimNuNu σ x h α ν).PosSemidef := by
  rw [whiteNoiseFimNuNu_eq_sensingDerivMatrix]
  set B := sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν *
    (Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))
  have hB : Bᴴ * B =
      (Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ))ᴴ *
        ((sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν)ᴴ *
          sensingDerivMatrix (fun n ↦ (x n : ℂ)) h ν) *
        (Matrix.replicateCol (Fin 1) α ⊗ₖ (1 : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ)) := by
    simp only [B, conjTranspose_mul, Matrix.mul_assoc]
  rw [← hB]
  exact (posSemidef_re_conjTranspose_mul_self B).smul (by positivity : 0 ≤ 2 / σ ^ 2)

end Papers.arxiv_2210_05812
