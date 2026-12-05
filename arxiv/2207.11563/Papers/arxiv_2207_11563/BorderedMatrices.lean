/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sona Pavlikova, Daniel Sevcovic, "On the
   Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph
   theory", arXiv:2207.11563 (v1), https://arxiv.org/abs/2207.11563. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2207_11563.GraphPseudoInverse

/-!
# Bordered Block Matrices, Bipartite Signature, and Uniform Pendant-Vertex Pseudo-Inversion

This module formalizes the bordered block matrix theory and uniform pendant-vertex graph
applications from Section 3 of `arXiv:2207.11563v1` (`paper-bw.tex`,
`ll. 824–912`):
* In `namespace Papers.«arxiv-2207.11563»`: bordered symmetric block matrices
  `borderedBlockMatrix B k = fromBlocks 0 (borderedBlockK m k) (borderedBlockK m k)ᵀ B`, block
  compatibility, closed-form Moore–Penrose pseudoinverse for `1 ≤ k`, full spectral
  characterization and spectral symmetry equivalence, positive and negative pseudo-invertibility
  under signability of `B`, and concrete disproofs of two overclaimed statements in Proposition
  `\label{borderedmatrix}`.
* In `namespace Papers.«arxiv-2207.11563».Graph`: the signed-adjacency characterization of
  bipartite simple graphs and positive/negative pseudo-invertibility of uniform pendant-vertex
  graphs `G_B^{k,1} = G.attachPendants (fun _ ↦ k)` for `1 ≤ k`.

## Main declarations

* `Papers.«arxiv-2207.11563».allOnes`, `Papers.«arxiv-2207.11563».borderedBlockK`,
  `Papers.«arxiv-2207.11563».borderedBlockMatrix`,
  `Papers.«arxiv-2207.11563».isSymm_borderedBlockMatrix`,
  `Papers.«arxiv-2207.11563».isBlockCompatible_borderedBlockK`,
  `Papers.«arxiv-2207.11563».pinv_borderedBlockMatrix`.
* `Papers.«arxiv-2207.11563».mem_spectrum_borderedBlockMatrix_iff_of_ne_zero`,
  `Papers.«arxiv-2207.11563».mem_spectrum_borderedBlockMatrix_iff_exists_sqrt_of_ne_zero`,
  `Papers.«arxiv-2207.11563».zero_mem_spectrum_borderedBlockMatrix_iff`,
  `Papers.«arxiv-2207.11563».mem_spectrum_borderedBlockMatrix_iff`,
  `Papers.«arxiv-2207.11563».spectrum_symm_borderedBlockMatrix_iff`.
* `Papers.«arxiv-2207.11563».isNegPseudoInvertible_borderedBlockMatrix_of_exists_sign`,
  `Papers.«arxiv-2207.11563».isNegPseudoInvertible_borderedBlockMatrix_of_nonneg`,
  `Papers.«arxiv-2207.11563».isPosPseudoInvertible_borderedBlockMatrix_of_exists_sign`.
* `Papers.«arxiv-2207.11563».erratum_borderedmatrix_one_k_zero_notMem_spectrum`,
  `Papers.«arxiv-2207.11563».erratum_borderedmatrix_one_k_zero_notMem_spectrum_fin_two`,
  `Papers.«arxiv-2207.11563».erratum_borderedmatrix_neg_pseudoInvertible_fails`,
  `Papers.«arxiv-2207.11563».erratum_borderedmatrix_neg_pseudoInvertible_fails_fin_two`.
* `Papers.«arxiv-2207.11563».Graph.isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos`,
  `Papers.«arxiv-2207.11563».Graph.attachPendantsConstEquiv`,
  `Papers.«arxiv-2207.11563».Graph.adjMatrix_attachPendants_const_submatrix`,
  `Papers.«arxiv-2207.11563».Graph.isNegPseudoInvertible_attachPendants_const`,
  `Papers.«arxiv-2207.11563».Graph.isPosPseudoInvertible_attachPendants_const_of_exists_sign`,
  `Papers.«arxiv-2207.11563».Graph.isPosPseudoInvertible_attachPendants_const_of_isBipartite`.

## Source correspondence & errata

Corresponds to `arXiv:2207.11563v1` (`paper-bw.tex`):
* Proposition `\label{borderedmatrix}` (`ll. 828–889`), bipartite remark (`ll. 892–897`), and
  Proposition `\label{graphpendantvertices}` (`ll. 900–906`).
* Genuine errata disproved in Proposition `\label{borderedmatrix}` (even for `1 ≤ k`, `m ≥ 1`):
  1. `\label{borderedmatrix}` (`l. 835`) claims `0 ∈ spectrum ℝ (borderedBlockMatrix B k)` for all
     `k` and all `m ≥ 1`; in fact `0 ∈ spectrum ℝ (borderedBlockMatrix B k) ↔ 2 ≤ k ∧ Nonempty m`,
     so `0 ∉ spectrum ℝ (borderedBlockMatrix B 1)` for every `B` (disproved for `B = 1` on `Fin 1`
     and `B = (SimpleGraph.pathGraph 2).adjMatrix ℝ` on `Fin 2`).
  2. `\label{borderedmatrix}` (`l. 838`) claims `borderedBlockMatrix B k` is negatively
     pseudo-invertible for every symmetric invertible `B` without signability hypotheses on `B`;
     this fails whenever `B` has negative entries that cannot be signed nonnegative (disproved for
     `k = 1, B = -1` on `Fin 1` and `k = 2, B = -1` on `Fin 2`).
-/

public section

/-! ### 1. Bordered Block Matrices (`\label{borderedmatrix}`) -/

namespace Papers.arxiv_2207_11563

open Matrix
open scoped Kronecker Matrix Papers.arxiv_2207_11563

section BorderedDefs

/-- The `k × k` all-ones real matrix. -/
def allOnes (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `allOnes`. -/
theorem allOnes_def (k : ℕ) : allOnes k = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entrywise evaluation of `allOnes`. -/
@[simp, grind =]
theorem allOnes_apply (k : ℕ) (i j : Fin k) : allOnes k i j = 1 := by rfl

/-- The `(Fin k × m) × m` vertical stack `(I, …, I)ᵀ` of `k` copies of the identity matrix. -/
def borderedBlockK (m : Type*) [DecidableEq m] (k : ℕ) : Matrix (Fin k × m) m ℝ :=
  Matrix.of fun p j ↦ if p.2 = j then 1 else 0

/-- Definitional expansion of `borderedBlockK`. -/
theorem borderedBlockK_def (m : Type*) [DecidableEq m] (k : ℕ) :
    borderedBlockK m k = Matrix.of fun p j ↦ if p.2 = j then 1 else 0 := by rfl

variable {m : Type*} [DecidableEq m]

/-- Entrywise evaluation of `borderedBlockK`. -/
@[simp, grind =]
theorem borderedBlockK_apply (k : ℕ) (p : Fin k × m) (j : m) :
    borderedBlockK m k p j = if p.2 = j then 1 else 0 := by rfl

/-- The bordered block matrix `fromBlocks 0 (borderedBlockK m k) (borderedBlockK m k)ᵀ B`. -/
def borderedBlockMatrix (B : Matrix m m ℝ) (k : ℕ) :
    Matrix ((Fin k × m) ⊕ m) ((Fin k × m) ⊕ m) ℝ :=
  fromBlocks 0 (borderedBlockK m k) (borderedBlockK m k)ᵀ B

/-- Definitional expansion of `borderedBlockMatrix`. -/
theorem borderedBlockMatrix_def (B : Matrix m m ℝ) (k : ℕ) :
    borderedBlockMatrix B k = fromBlocks 0 (borderedBlockK m k) (borderedBlockK m k)ᵀ B := by rfl

/-- Top-left block entry of `borderedBlockMatrix`. -/
@[simp, grind =]
theorem borderedBlockMatrix_apply_inl_inl (B : Matrix m m ℝ) (k : ℕ) (p q : Fin k × m) :
    borderedBlockMatrix B k (Sum.inl p) (Sum.inl q) = 0 := by rfl

/-- Top-right block entry of `borderedBlockMatrix`. -/
@[simp, grind =]
theorem borderedBlockMatrix_apply_inl_inr (B : Matrix m m ℝ) (k : ℕ) (p : Fin k × m) (j : m) :
    borderedBlockMatrix B k (Sum.inl p) (Sum.inr j) = if p.2 = j then 1 else 0 := by rfl

/-- Bottom-left block entry of `borderedBlockMatrix`. -/
@[simp, grind =]
theorem borderedBlockMatrix_apply_inr_inl (B : Matrix m m ℝ) (k : ℕ) (i : m) (q : Fin k × m) :
    borderedBlockMatrix B k (Sum.inr i) (Sum.inl q) = if q.2 = i then 1 else 0 := by rfl

/-- Bottom-right block entry of `borderedBlockMatrix`. -/
@[simp, grind =]
theorem borderedBlockMatrix_apply_inr_inr (B : Matrix m m ℝ) (k : ℕ) (i j : m) :
    borderedBlockMatrix B k (Sum.inr i) (Sum.inr j) = B i j := by rfl

/-- If `B` is symmetric, then `borderedBlockMatrix B k` is symmetric. -/
theorem isSymm_borderedBlockMatrix {B : Matrix m m ℝ} (hB : B.IsSymm) (k : ℕ) :
    (borderedBlockMatrix B k).IsSymm := by
  rw [IsSymm, borderedBlockMatrix_def, fromBlocks_transpose, transpose_zero, transpose_transpose,
    hB.eq]

end BorderedDefs

section BorderedAlgebra

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma borderedBlockK_transpose_mul_self (k : ℕ) :
    (borderedBlockK m k)ᵀ * borderedBlockK m k = (k : ℝ) • (1 : Matrix m m ℝ) := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, borderedBlockK_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have hs : ∀ _ : Fin k,
        ∑ x : m, (if x = i then (1 : ℝ) else 0) * (if x = i then 1 else 0) = 1 :=
      fun _ ↦ by
        rw [Finset.sum_eq_single i] <;> simp +contextual
    rw [Finset.sum_congr rfl fun r _ ↦ hs r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · simp only [hij, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxi : x = i <;> simp [hxi, hij]

private lemma borderedBlockK_mul_mul_transpose (k : ℕ) (X : Matrix m m ℝ) :
    borderedBlockK m k * X * (borderedBlockK m k)ᵀ = allOnes k ⊗ₖ X := by
  ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  simp only [Matrix.mul_apply, borderedBlockK_apply, transpose_apply, kronecker_apply,
    allOnes_apply, one_mul]
  rw [Finset.sum_eq_single a₂]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single a₁] <;> simp +contextual [ne_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma allOnes_mul_allOnes (k : ℕ) : allOnes k * allOnes k = (k : ℝ) • allOnes k := by
  ext i j
  simp [Matrix.mul_apply]

private lemma allOnes_kronecker_mul_borderedBlockK (k : ℕ) (X : Matrix m m ℝ) :
    (allOnes k ⊗ₖ X) * borderedBlockK m k = (k : ℝ) • (borderedBlockK m k * X) := by
  rw [← borderedBlockK_mul_mul_transpose, Matrix.mul_assoc, borderedBlockK_transpose_mul_self,
    Matrix.mul_smul, Matrix.mul_one]

private lemma borderedBlockK_transpose_mul_allOnes_kronecker (k : ℕ) (X : Matrix m m ℝ) :
    (borderedBlockK m k)ᵀ * (allOnes k ⊗ₖ X) = (k : ℝ) • (X * (borderedBlockK m k)ᵀ) := by
  rw [← borderedBlockK_mul_mul_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    borderedBlockK_transpose_mul_self, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

/-- `borderedBlockK m k` is `(0, B)`-compatible whenever `IsUnit B`. -/
theorem isBlockCompatible_borderedBlockK {B : Matrix m m ℝ} (k : ℕ) (hu : IsUnit B) :
    IsBlockCompatible (0 : Matrix (Fin k × m) (Fin k × m) ℝ) B (borderedBlockK m k) := by
  have hL : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hu)
  rw [isBlockCompatible_iff, IsUnit.pinv_eq_inv hu, hL, sub_self, Matrix.mul_zero]
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext ⟨i, _⟩
    exact Fin.elim0 i
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hS : genSchurComplement₂₂ (0 : Matrix (Fin k × m) (Fin k × m) ℝ) (borderedBlockK m k)
      (borderedBlockK m k)ᵀ B⁻¹ = -(allOnes k ⊗ₖ B⁻¹) := by
    rw [genSchurComplement₂₂_def, borderedBlockK_mul_mul_transpose, zero_sub]
  have hBinv : B⁻¹.pinv = B :=
    (IsUnit.pinv_eq_inv (isUnit_iff_exists_inv.mpr ⟨B, hL⟩)).trans (inv_eq_right_inv hL)
  have hSpinv : (-(allOnes k ⊗ₖ B⁻¹)).pinv = -(((k : ℝ) ^ 2)⁻¹ • (allOnes k ⊗ₖ B)) := by
    rw [pinv_neg, pinv_kronecker, hBinv,
      show (allOnes k).pinv = ((k : ℝ) ^ 2)⁻¹ • allOnes k by
        simpa only [allOnes_def] using pinv_const_ones k,
      smul_kronecker]
  rw [hS, hSpinv, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_smul, ← mul_kronecker_mul,
    allOnes_mul_allOnes, hL, smul_kronecker, smul_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, allOnes_kronecker_mul_borderedBlockK, Matrix.mul_one, smul_smul,
    show ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) * (k : ℝ) = 1 by field_simp, one_smul, sub_self]

/-- **Closed-form Moore–Penrose pseudoinverse** of `borderedBlockMatrix B k` for `1 ≤ k`. -/
theorem pinv_borderedBlockMatrix (B : Matrix m m ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (borderedBlockMatrix B k).pinv =
      ((k : ℝ) ^ 2)⁻¹ • fromBlocks (-(allOnes k ⊗ₖ B)) ((k : ℝ) • borderedBlockK m k)
        ((k : ℝ) • (borderedBlockK m k)ᵀ) 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let G := ((k : ℝ) ^ 2)⁻¹ • fromBlocks (-(allOnes k ⊗ₖ B)) ((k : ℝ) • borderedBlockK m k)
    ((k : ℝ) • (borderedBlockK m k)ᵀ) 0
  let P : Matrix ((Fin k × m) ⊕ m) ((Fin k × m) ⊕ m) ℝ :=
    fromBlocks ((k : ℝ)⁻¹ • (allOnes k ⊗ₖ (1 : Matrix m m ℝ))) 0 0 1
  have hKK := borderedBlockK_transpose_mul_self (m := m) k
  have hKKT : borderedBlockK m k * (borderedBlockK m k)ᵀ = allOnes k ⊗ₖ (1 : Matrix m m ℝ) := by
    simpa only [Matrix.mul_one] using borderedBlockK_mul_mul_transpose k (1 : Matrix m m ℝ)
  have hJ1 : (allOnes k ⊗ₖ (1 : Matrix m m ℝ)) * borderedBlockK m k =
      (k : ℝ) • borderedBlockK m k := by
    simpa only [Matrix.mul_one] using allOnes_kronecker_mul_borderedBlockK k (1 : Matrix m m ℝ)
  have hsq : ((k : ℝ) ^ 2)⁻¹ • fromBlocks ((k : ℝ) • (allOnes k ⊗ₖ (1 : Matrix m m ℝ)))
      (0 : Matrix (Fin k × m) m ℝ) (0 : Matrix m (Fin k × m) ℝ)
      (((k : ℝ) * (k : ℝ)) • (1 : Matrix m m ℝ)) = P := by
    ext (p | i) (q | j) <;> [simp [P]; simp [P]; simp [P];
      (by_cases hij : i = j <;> simp [P, hij])] <;> field_simp
  have hMG : borderedBlockMatrix B k * G = P := by
    dsimp only [G]
    rw [Matrix.mul_smul, borderedBlockMatrix_def, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, neg_zero, smul_zero,
      Matrix.mul_smul, Matrix.mul_neg, hKK, hKKT, borderedBlockK_transpose_mul_allOnes_kronecker,
      smul_smul, neg_add_cancel]
    exact hsq
  have hGM : G * borderedBlockMatrix B k = P := by
    dsimp only [G]
    rw [Matrix.smul_mul, borderedBlockMatrix_def, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.smul_mul,
      Matrix.neg_mul, hKK, hKKT, allOnes_kronecker_mul_borderedBlockK, smul_smul, neg_add_cancel]
    exact hsq
  have hHerm : (borderedBlockMatrix B k * G).IsHermitian := by
    rw [hMG]
    refine IsHermitian.fromBlocks ?_ conjTranspose_zero isHermitian_one
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_kronecker,
      show (allOnes k)ᵀ = allOnes k from by ext i j; simp [transpose_apply, allOnes_apply],
      transpose_one]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, hHerm, by rwa [hGM, ← hMG]⟩
  · rw [hMG, borderedBlockMatrix_def]
    dsimp only [P]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul,
      Matrix.smul_mul, hJ1, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  · rw [hGM]
    dsimp only [P, G]
    rw [Matrix.mul_smul, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_neg,
      show (allOnes k ⊗ₖ (1 : Matrix m m ℝ)) * (allOnes k ⊗ₖ B) = (k : ℝ) • (allOnes k ⊗ₖ B) by
        rw [← mul_kronecker_mul, allOnes_mul_allOnes, Matrix.one_mul, smul_kronecker],
      Matrix.mul_smul, hJ1, smul_smul, inv_mul_cancel₀ hk0, one_smul]
    congr 1
    ext (p | i) (q | j) <;> simp

end BorderedAlgebra

section BorderedSpectrum

variable {m : Type*} [Fintype m] [DecidableEq m]

@[instance_reducible]
private noncomputable def invertibleSmulOne {n : Type*} [Fintype n] [DecidableEq n]
    (lam : ℝ) (hlam : lam ≠ 0) : Invertible (lam • (1 : Matrix n n ℝ)) :=
  invertibleOfLeftInverse _ (lam⁻¹ • (1 : Matrix n n ℝ)) (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hlam,
      one_smul])

/-- For `lam ≠ 0`, `lam ∈ spectrum ℝ (borderedBlockMatrix B k)` iff `lam - k/lam ∈ spectrum ℝ B`. -/
theorem mem_spectrum_borderedBlockMatrix_iff_of_ne_zero (B : Matrix m m ℝ) (k : ℕ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    lam ∈ spectrum ℝ (borderedBlockMatrix B k) ↔ lam - (k : ℝ) / lam ∈ spectrum ℝ B := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  refine not_congr ?_
  let instInv := invertibleSmulOne (n := Fin k × m) lam hlam
  have hsub : lam • (1 : Matrix ((Fin k × m) ⊕ m) ((Fin k × m) ⊕ m) ℝ) - borderedBlockMatrix B k =
      fromBlocks (lam • 1) (-borderedBlockK m k) (-(borderedBlockK m k)ᵀ) (lam • 1 - B) := by
    ext (p | i) (q | j) <;>
      [by_cases h : p = q <;> simp [borderedBlockMatrix_def, h];
       simp [borderedBlockMatrix_def];
       simp [borderedBlockMatrix_def];
       by_cases h : i = j <;> simp [borderedBlockMatrix_def, h]]
  rw [hsub, isUnit_fromBlocks_iff_of_invertible₁₁,
    show ⅟(lam • (1 : Matrix (Fin k × m) (Fin k × m) ℝ)) = lam⁻¹ • 1 from invOf_eq_left_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hlam,
        one_smul])]
  suffices hschur : (lam • (1 : Matrix m m ℝ) - B) -
      (-(borderedBlockK m k)ᵀ) * (lam⁻¹ • (1 : Matrix (Fin k × m) (Fin k × m) ℝ)) *
        (-borderedBlockK m k) =
      (lam - (k : ℝ) / lam) • (1 : Matrix m m ℝ) - B by
    rw [hschur]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    borderedBlockK_transpose_mul_self, div_eq_mul_inv]
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> ring

/-- For `lam ≠ 0`, `lam ∈ spectrum ℝ (borderedBlockMatrix B k)` iff `lam = (μ ± √(μ^2 + 4*k))/2`. -/
theorem mem_spectrum_borderedBlockMatrix_iff_exists_sqrt_of_ne_zero (B : Matrix m m ℝ) (k : ℕ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    lam ∈ spectrum ℝ (borderedBlockMatrix B k) ↔ ∃ μ ∈ spectrum ℝ B,
      lam = (μ + √(μ ^ 2 + 4 * k)) / 2 ∨ lam = (μ - √(μ ^ 2 + 4 * k)) / 2 := by
  rw [mem_spectrum_borderedBlockMatrix_iff_of_ne_zero B k hlam]
  constructor
  · intro hmem
    refine ⟨lam - (k : ℝ) / lam, hmem, ?_⟩
    rw [show (lam - (k : ℝ) / lam) ^ 2 + 4 * (k : ℝ) = (lam + (k : ℝ) / lam) ^ 2 by
      field_simp; ring]
    rcases le_or_gt 0 (lam + (k : ℝ) / lam) with hpos | hneg
    · left
      rw [Real.sqrt_sq hpos]
      ring
    · right
      rw [← neg_sq (lam + (k : ℝ) / lam), Real.sqrt_sq (neg_pos.mpr hneg).le]
      ring
  · rintro ⟨μ, hmem, hEq⟩
    have h2sq : (2 * lam - μ) ^ 2 = μ ^ 2 + 4 * (k : ℝ) := by
      rcases hEq with hEq | hEq
      · rw [show 2 * lam - μ = √(μ ^ 2 + 4 * (k : ℝ)) by rw [hEq]; ring,
          Real.sq_sqrt (by positivity)]
      · rw [show 2 * lam - μ = -√(μ ^ 2 + 4 * (k : ℝ)) by rw [hEq]; ring, neg_sq,
          Real.sq_sqrt (by positivity)]
    have hquad : lam ^ 2 - μ * lam - (k : ℝ) = 0 := by linarith
    rwa [show lam - (k : ℝ) / lam = μ by field_simp; linarith]

/-- For `1 ≤ k`, `0 ∈ spectrum ℝ (borderedBlockMatrix B k)` iff `2 ≤ k ∧ Nonempty m`. -/
theorem zero_mem_spectrum_borderedBlockMatrix_iff (B : Matrix m m ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 ∈ spectrum ℝ (borderedBlockMatrix B k) ↔ 2 ≤ k ∧ Nonempty m := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub,
    show IsUnit (-borderedBlockMatrix B k) ↔ IsUnit (borderedBlockMatrix B k) from
      ⟨fun h ↦ by simpa using h.neg, IsUnit.neg⟩,
    isUnit_iff_isUnit_det]
  constructor
  · intro hnot
    by_contra hcon
    rw [not_and_or, not_le, not_nonempty_iff] at hcon
    rcases hcon with hk1 | hem
    · obtain rfl : k = 1 := by omega
      have hMN : borderedBlockMatrix B 1 * (borderedBlockMatrix B 1).pinv = 1 := by
        rw [pinv_borderedBlockMatrix B (by decide)]
        simp only [Nat.cast_one, one_pow, inv_one, one_smul, borderedBlockMatrix_def,
          fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
        have h1 : borderedBlockK m 1 * (borderedBlockK m 1)ᵀ = 1 := by
          ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
          rw [Fin.eq_zero r₁, Fin.eq_zero r₂]
          have h0 := congrFun₂ (borderedBlockK_mul_mul_transpose (m := m) 1 1) (0, a₁) (0, a₂)
          simpa [Matrix.one_apply, allOnes_apply] using h0
        rw [h1,
          show (borderedBlockK m 1)ᵀ * borderedBlockK m 1 = 1 by
            simpa using borderedBlockK_transpose_mul_self (m := m) 1,
          Matrix.mul_neg, borderedBlockK_transpose_mul_allOnes_kronecker, Nat.cast_one, one_smul,
          neg_add_cancel, fromBlocks_one]
      exact hnot ((isUnit_iff_isUnit_det _).mp (isUnit_iff_exists_inv.mpr ⟨_, hMN⟩))
    · have : IsEmpty ((Fin k × m) ⊕ m) := inferInstance
      exact hnot (by simp)
  · rintro ⟨hk2, ⟨x₀⟩⟩ hdet
    let r0 : Fin k := ⟨0, by omega⟩
    let r1 : Fin k := ⟨1, by omega⟩
    have hr01 : r0 ≠ r1 := fun h ↦ by
      have := congrArg Fin.val h
      simp [r0, r1] at this
    let v : (Fin k × m) ⊕ m → ℝ := fun
      | Sum.inl (r, y) => if r = r0 ∧ y = x₀ then 1 else if r = r1 ∧ y = x₀ then -1 else 0
      | Sum.inr _ => 0
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (Sum.inl (r0, x₀))
      simp [v] at this
    refine hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero ?_)
    ext (⟨r, a⟩ | j)
    · simp [mulVec, dotProduct, v]
    · simp only [mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        borderedBlockMatrix_apply_inr_inl, borderedBlockMatrix_apply_inr_inr]
      have hR : ∑ y : m, B j y * v (Sum.inr y) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by simp [v]
      rw [hR, add_zero, Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = x₀
      · subst hy
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩)]
        have htail : ∑ r ∈ (Finset.univ.erase r0).erase r1,
            (if y = j then (1 : ℝ) else 0) * v (Sum.inl (r, y)) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            simp [v, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
              (Finset.mem_erase.mp hr).1]
        rw [htail, add_zero]
        simp [v, hr01.symm]
      · exact Finset.sum_eq_zero fun r _ ↦ by simp [v, hy]

/-- Full spectrum characterization of `borderedBlockMatrix B k` when `1 ≤ k`. -/
theorem mem_spectrum_borderedBlockMatrix_iff (B : Matrix m m ℝ) {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) :
    lam ∈ spectrum ℝ (borderedBlockMatrix B k) ↔
      (lam = 0 ∧ 2 ≤ k ∧ Nonempty m) ∨
        ∃ μ ∈ spectrum ℝ B,
          lam = (μ + √(μ ^ 2 + 4 * k)) / 2 ∨ lam = (μ - √(μ ^ 2 + 4 * k)) / 2 := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [zero_mem_spectrum_borderedBlockMatrix_iff B hk]
    simp only [true_and, iff_self_or]
    rintro ⟨μ, _, h⟩
    have hgt : |μ| < √(μ ^ 2 + 4 * (k : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg μ)
        (by linarith [show (0 : ℝ) < 4 * (k : ℝ) by positivity])
    rcases h with h | h <;> linarith [neg_abs_le μ, le_abs_self μ]
  · rw [mem_spectrum_borderedBlockMatrix_iff_exists_sqrt_of_ne_zero B k hlam]
    simp [hlam]

/-- **Spectral symmetry equivalence** for `borderedBlockMatrix B k`. -/
theorem spectrum_symm_borderedBlockMatrix_iff (B : Matrix m m ℝ) (k : ℕ) :
    (∀ lam, lam ∈ spectrum ℝ (borderedBlockMatrix B k) ↔
        -lam ∈ spectrum ℝ (borderedBlockMatrix B k)) ↔
      (∀ μ, μ ∈ spectrum ℝ B ↔ -μ ∈ spectrum ℝ B) := by
  constructor
  · intro hsym μ
    have step : ∀ {x : ℝ}, x ∈ spectrum ℝ B → -x ∈ spectrum ℝ B := by
      intro x hx
      by_cases hx0 : x = 0
      · simpa [hx0] using hx
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using (mem_spectrum_borderedBlockMatrix_iff_of_ne_zero B 0 (neg_ne_zero.mpr hx0)).mp
          ((hsym x).mp ((mem_spectrum_borderedBlockMatrix_iff_of_ne_zero B 0 hx0).mpr
            (by simpa using hx)))
      · let lam : ℝ := (x + √(x ^ 2 + 4 * k)) / 2
        have hgt : |x| < √(x ^ 2 + 4 * (k : ℝ)) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg x)
            (by linarith [show (0 : ℝ) < 4 * (k : ℝ) by positivity])
        have hlam_ne : lam ≠ 0 := (show 0 < lam by dsimp [lam]; linarith [neg_abs_le x]).ne'
        have hret := (mem_spectrum_borderedBlockMatrix_iff_of_ne_zero B k
          (neg_ne_zero.mpr hlam_ne)).mp ((hsym lam).mp
            ((mem_spectrum_borderedBlockMatrix_iff_exists_sqrt_of_ne_zero B k hlam_ne).mpr
              ⟨x, hx, Or.inl rfl⟩))
        have h2sq : (2 * lam - x) ^ 2 = x ^ 2 + 4 * (k : ℝ) := by
          rw [show 2 * lam - x = √(x ^ 2 + 4 * (k : ℝ)) by dsimp [lam]; ring,
            Real.sq_sqrt (by positivity)]
        have hquad : lam ^ 2 - x * lam - (k : ℝ) = 0 := by linarith
        rwa [show -lam - (k : ℝ) / -lam = -(lam - (k : ℝ) / lam) by field_simp [hlam_ne]; ring,
          show lam - (k : ℝ) / lam = x by field_simp; linarith] at hret
    exact ⟨step, fun h ↦ by simpa only [neg_neg] using step h⟩
  · intro hsym lam
    by_cases hlam : lam = 0
    · simp [hlam]
    · rw [mem_spectrum_borderedBlockMatrix_iff_of_ne_zero B k hlam,
        mem_spectrum_borderedBlockMatrix_iff_of_ne_zero B k (neg_ne_zero.mpr hlam),
        show (-lam - (k : ℝ) / -lam) = -(lam - (k : ℝ) / lam) by field_simp; ring]
      exact hsym (lam - (k : ℝ) / lam)

end BorderedSpectrum

section BorderedSignability

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma borderedBlockMatrix_pinv_diag_conj_apply {B : Matrix m m ℝ} {k : ℕ} (hk : 1 ≤ k)
    (sB : m → ℝ) (hsB : Discrepancy.IsSignVector sB) (σ : ℝ) (u v : (Fin k × m) ⊕ m) :
    (diagonal (Sum.elim (fun p : Fin k × m ↦ sB p.2) (fun j ↦ σ * sB j)) *
        (borderedBlockMatrix B k).pinv *
        diagonal (Sum.elim (fun p : Fin k × m ↦ sB p.2) (fun j ↦ σ * sB j))) u v =
      match u, v with
      | Sum.inl (_, a₁), Sum.inl (_, a₂) =>
          -(((k : ℝ) ^ 2)⁻¹ * (diagonal sB * B * diagonal sB) a₁ a₂)
      | Sum.inl (_, a₁), Sum.inr j => if a₁ = j then σ * ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) else 0
      | Sum.inr i, Sum.inl (_, a₂) => if a₂ = i then σ * ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) else 0
      | Sum.inr _, Sum.inr _ => 0 := by
  rw [mul_diagonal, diagonal_mul, pinv_borderedBlockMatrix B hk]
  rcases u with ⟨r₁, a₁⟩ | i <;> rcases v with ⟨r₂, a₂⟩ | j
  · simp [Matrix.smul_apply, allOnes_apply, mul_diagonal, diagonal_mul]
    ring
  · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, fromBlocks_apply₁₂,
      borderedBlockK_apply, smul_eq_mul]
    split_ifs with ha <;> [subst ha; simp]
    have hsq : sB a₁ * sB a₁ = 1 := by rcases hsB a₁ with h | h <;> simp [h]
    linear_combination σ * ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) * hsq
  · simp only [Sum.elim_inr, Sum.elim_inl, Matrix.smul_apply, fromBlocks_apply₂₁,
      transpose_apply, borderedBlockK_apply, smul_eq_mul]
    split_ifs with ha <;> [subst ha; simp]
    have hsq : sB a₂ * sB a₂ = 1 := by rcases hsB a₂ with h | h <;> simp [h]
    linear_combination σ * ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) * hsq
  · simp

/-- If `1 ≤ k`, `B.IsSymm`, and `B` is signable to `≥ 0`, `borderedBlockMatrix B k` is neg-pinv. -/
theorem isNegPseudoInvertible_borderedBlockMatrix_of_exists_sign {B : Matrix m m ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hB : B.IsSymm) (hs : ∃ sB : m → ℝ, Discrepancy.IsSignVector sB ∧
      ∀ i j, 0 ≤ (diagonal sB * B * diagonal sB) i j) :
    IsNegPseudoInvertible (borderedBlockMatrix B k) := by
  obtain ⟨sB, hsB, hBnn⟩ := hs
  refine isNegPseudoInvertible_iff.mpr ⟨isSymm_borderedBlockMatrix hB k,
    Sum.elim (fun p : Fin k × m ↦ sB p.2) (fun j ↦ -1 * sB j),
    (fun x ↦ match x with | Sum.inl p => hsB p.2 | Sum.inr j => by simpa using hsB.neg j),
    fun u v ↦ ?_⟩
  rw [borderedBlockMatrix_pinv_diag_conj_apply hk sB hsB (-1)]
  have hck : 0 ≤ ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) := by positivity
  rcases u with ⟨_, a₁⟩ | i <;> rcases v with ⟨_, a₂⟩ | j <;>
    first
    | exact neg_nonpos.mpr (mul_nonneg (by positivity) (hBnn a₁ a₂))
    | (dsimp only; split_ifs <;> linarith)
    | exact le_rfl

/-- Specialization when `B` is entrywise nonnegative. -/
theorem isNegPseudoInvertible_borderedBlockMatrix_of_nonneg {B : Matrix m m ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hB : B.IsSymm) (hnn : ∀ i j, 0 ≤ B i j) :
    IsNegPseudoInvertible (borderedBlockMatrix B k) :=
  isNegPseudoInvertible_borderedBlockMatrix_of_exists_sign hk hB ⟨fun _ ↦ 1,
    Discrepancy.isSignVector_const_one m, fun i j ↦ by simpa [diagonal_one] using hnn i j⟩

/-- If `1 ≤ k`, `B.IsSymm`, and `B` is signable to `≤ 0`, `borderedBlockMatrix B k` is pos-pinv. -/
theorem isPosPseudoInvertible_borderedBlockMatrix_of_exists_sign {B : Matrix m m ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hB : B.IsSymm) (hs : ∃ sNeg : m → ℝ, Discrepancy.IsSignVector sNeg ∧
      ∀ i j, (diagonal sNeg * B * diagonal sNeg) i j ≤ 0) :
    IsPosPseudoInvertible (borderedBlockMatrix B k) := by
  obtain ⟨sNeg, hsNeg, hBnp⟩ := hs
  refine isPosPseudoInvertible_iff.mpr ⟨isSymm_borderedBlockMatrix hB k,
    Sum.elim (fun p : Fin k × m ↦ sNeg p.2) (fun j ↦ 1 * sNeg j),
    (fun x ↦ match x with | Sum.inl p => hsNeg p.2 | Sum.inr j => by simpa using hsNeg j),
    fun u v ↦ ?_⟩
  rw [borderedBlockMatrix_pinv_diag_conj_apply hk sNeg hsNeg 1]
  have hck : 0 ≤ ((k : ℝ) ^ 2)⁻¹ * (k : ℝ) := by positivity
  rcases u with ⟨_, a₁⟩ | i <;> rcases v with ⟨_, a₂⟩ | j <;>
    first
    | (rw [neg_nonneg]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hBnp a₁ a₂))
    | (dsimp only; split_ifs <;> linarith)
    | exact le_rfl

end BorderedSignability

section BorderedErrata

/-- **Erratum disproof (`0 ∈ spectrum` at `k = 1`, `Fin 1`)**: for `k = 1` and `B = 1` on `Fin 1`,
`B` is symmetric and invertible, yet `0 ∉ spectrum ℝ (borderedBlockMatrix B 1)`. -/
theorem erratum_borderedmatrix_one_k_zero_notMem_spectrum :
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    B.IsSymm ∧ IsUnit B ∧ 0 ∉ spectrum ℝ (borderedBlockMatrix B 1) :=
  ⟨isSymm_one, isUnit_one, by
    rw [zero_mem_spectrum_borderedBlockMatrix_iff (1 : Matrix (Fin 1) (Fin 1) ℝ) (by decide)]
    omega⟩

/-- **Erratum disproof (`0 ∈ spectrum` at `k = 1`, `Fin 2`)**: for `k = 1` and
`B = (SimpleGraph.pathGraph 2).adjMatrix ℝ` on `Fin 2` (a nontrivial 2-vertex connected graph),
`B` is symmetric and invertible, yet `0 ∉ spectrum ℝ (borderedBlockMatrix B 1)`. -/
theorem erratum_borderedmatrix_one_k_zero_notMem_spectrum_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (SimpleGraph.pathGraph 2).adjMatrix ℝ
    B.IsSymm ∧ IsUnit B ∧ 0 ∉ spectrum ℝ (borderedBlockMatrix B 1) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := (SimpleGraph.pathGraph 2).adjMatrix ℝ
  have hBsq : B * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, Matrix.mul_apply,
        Fin.sum_univ_two]
  refine ⟨(SimpleGraph.pathGraph 2).isSymm_adjMatrix, isUnit_iff_exists_inv.mpr ⟨B, hBsq⟩, ?_⟩
  rw [zero_mem_spectrum_borderedBlockMatrix_iff B (by decide)]
  omega

/-- **Erratum disproof (negative pseudo-invertibility without signability, `k = 1`, `Fin 1`)**:
for `k = 1` and `B = -1` on `Fin 1`, `B` is symmetric and invertible, yet
`borderedBlockMatrix B 1` is not negatively pseudo-invertible. -/
theorem erratum_borderedmatrix_neg_pseudoInvertible_fails :
    let B : Matrix (Fin 1) (Fin 1) ℝ := -1
    B.IsSymm ∧ IsUnit B ∧ ¬ IsNegPseudoInvertible (borderedBlockMatrix B 1) := by
  refine ⟨isSymm_one.neg, isUnit_one.neg, fun hneg ↦ ?_⟩
  obtain ⟨_, s, hs, hnp⟩ := isNegPseudoInvertible_iff.mp hneg
  have h00 := hnp (Sum.inl (0, 0)) (Sum.inl (0, 0))
  have hp : (borderedBlockMatrix (-1 : Matrix (Fin 1) (Fin 1) ℝ) 1).pinv
      (Sum.inl (0, 0)) (Sum.inl (0, 0)) = 1 := by
    rw [pinv_borderedBlockMatrix (-1 : Matrix (Fin 1) (Fin 1) ℝ) (by decide)]
    simp [allOnes_apply]
  have hsq : s (Sum.inl (0, 0)) * s (Sum.inl (0, 0)) = 1 := by
    rcases hs (Sum.inl (0, 0)) with h | h <;> simp [h]
  rw [mul_diagonal, diagonal_mul, hp] at h00
  nlinarith

/-- **Erratum disproof (negative pseudo-invertibility without signability, `k = 2`, `Fin 2`)**:
for `k = 2` and `B = -1` on `Fin 2` (a nontrivial 2-vertex singular bordered matrix), `B` is
symmetric and invertible, yet `borderedBlockMatrix B 2` is not negatively pseudo-invertible. -/
theorem erratum_borderedmatrix_neg_pseudoInvertible_fails_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := -1
    B.IsSymm ∧ IsUnit B ∧ ¬ IsNegPseudoInvertible (borderedBlockMatrix B 2) := by
  refine ⟨isSymm_one.neg, isUnit_one.neg, fun hneg ↦ ?_⟩
  obtain ⟨_, s, hs, hnp⟩ := isNegPseudoInvertible_iff.mp hneg
  have h00 := hnp (Sum.inl (0, 0)) (Sum.inl (0, 0))
  have hp : (borderedBlockMatrix (-1 : Matrix (Fin 2) (Fin 2) ℝ) 2).pinv
      (Sum.inl (0, 0)) (Sum.inl (0, 0)) = 1 / 4 := by
    rw [pinv_borderedBlockMatrix (-1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide)]
    simp only [Matrix.smul_apply, fromBlocks_apply₁₁, Matrix.neg_apply, kronecker_apply,
      allOnes_apply, Matrix.one_apply, ↓reduceIte, mul_neg, mul_one, neg_neg, smul_eq_mul]
    norm_num
  have hsq : s (Sum.inl (0, 0)) * s (Sum.inl (0, 0)) = 1 := by
    rcases hs (Sum.inl (0, 0)) with h | h <;> simp [h]
  rw [mul_diagonal, diagonal_mul, hp] at h00
  nlinarith

end BorderedErrata

end Papers.arxiv_2207_11563

/-! ### 2. Bipartite Signature Remark and Pendant Vertices (`G_B^{k,1}`) -/

namespace Papers.arxiv_2207_11563.Graph

open SimpleGraph
open scoped Kronecker Matrix Papers.arxiv_2207_11563

section BipartiteSignature

/-- `G` is bipartite iff `∃ s : V → ℝ`, `IsSignVector s` and `D_s * G.adjMatrix ℝ * D_s ≤ 0`. -/
theorem isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsBipartite ↔ ∃ s : V → ℝ, Discrepancy.IsSignVector s ∧
      ∀ i j, (Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s) i j ≤ 0 := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v ↦ if c v = 0 then 1 else -1, fun v ↦ by dsimp only; split_ifs <;> simp, ?_⟩
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hadj : G.Adj i j
    · have hne := c.valid hadj
      simp only [adjMatrix_apply, hadj, ↓reduceIte, mul_one]
      have hi : c i = 0 ∨ c i = 1 := by omega
      have hj : c j = 0 ∨ c j = 1 := by omega
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> simp [hi, hj] at hne ⊢
    · simp [adjMatrix_apply, hadj]
  · rintro ⟨s, hs, hnp⟩
    refine ⟨Coloring.mk (fun v ↦ if s v = 1 then (0 : Fin 2) else 1) ?_⟩
    intro u v huv heq
    have huv_le := hnp u v
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at huv_le
    simp only [adjMatrix_apply, huv, ↓reduceIte, mul_one] at huv_le
    rcases hs u with hu | hu <;> rcases hs v with hv | hv <;>
      [(rw [hu, hv] at huv_le; linarith);
       (simp [hu, hv] at heq; norm_num at heq);
       (simp [hu, hv] at heq; norm_num at heq);
       (rw [hu, hv] at huv_le; linarith)]

end BipartiteSignature

section PendantVertices

/-- Canonical vertex equivalence `(Fin k × V) ⊕ V ≃ V ⊕ Σ _ : V, Fin k`. -/
def attachPendantsConstEquiv (V : Type*) (k : ℕ) :
    (Fin k × V) ⊕ V ≃ V ⊕ Σ _ : V, Fin k where
  toFun
    | Sum.inl (i, w) => Sum.inr ⟨w, i⟩
    | Sum.inr w => Sum.inl w
  invFun
    | Sum.inl w => Sum.inr w
    | Sum.inr ⟨w, i⟩ => Sum.inl (i, w)
  left_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Evaluation of `attachPendantsConstEquiv` on `Sum.inl`. -/
@[simp, grind =]
theorem attachPendantsConstEquiv_apply_inl (V : Type*) (k : ℕ) (p : Fin k × V) :
    attachPendantsConstEquiv V k (Sum.inl p) = Sum.inr ⟨p.2, p.1⟩ := by rfl

/-- Evaluation of `attachPendantsConstEquiv` on `Sum.inr`. -/
@[simp, grind =]
theorem attachPendantsConstEquiv_apply_inr (V : Type*) (k : ℕ) (w : V) :
    attachPendantsConstEquiv V k (Sum.inr w) = Sum.inl w := by rfl

/-- Evaluation of `(attachPendantsConstEquiv V k).symm` on `Sum.inl`. -/
@[simp, grind =]
theorem attachPendantsConstEquiv_symm_apply_inl (V : Type*) (k : ℕ) (w : V) :
    (attachPendantsConstEquiv V k).symm (Sum.inl w) = Sum.inr w := by rfl

/-- Evaluation of `(attachPendantsConstEquiv V k).symm` on `Sum.inr`. -/
@[simp, grind =]
theorem attachPendantsConstEquiv_symm_apply_inr (V : Type*) (k : ℕ) (p : Σ _ : V, Fin k) :
    (attachPendantsConstEquiv V k).symm (Sum.inr p) = Sum.inl (p.2, p.1) := by rfl

/-- Reindexing `(G.attachPendants (fun _ ↦ k)).adjMatrix ℝ` yields `borderedBlockMatrix`. -/
theorem adjMatrix_attachPendants_const_submatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ((G.attachPendants (fun _ ↦ k)).adjMatrix ℝ).submatrix
        (attachPendantsConstEquiv V k) (attachPendantsConstEquiv V k) =
      borderedBlockMatrix (G.adjMatrix ℝ) k := by
  ext (⟨i, u⟩ | u) (⟨j, v⟩ | v) <;> simp [adjMatrix_apply, eq_comm]

/-- **Uniform pendant-vertex negative pseudo-invertibility** for `1 ≤ k`. -/
theorem isNegPseudoInvertible_attachPendants_const {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    IsNegPseudoInvertible (G.attachPendants (fun _ ↦ k)) := by
  rw [isNegPseudoInvertible_def,
    ← isNegPseudoInvertible_submatrix_equiv_iff (attachPendantsConstEquiv V k),
    adjMatrix_attachPendants_const_submatrix]
  exact isNegPseudoInvertible_borderedBlockMatrix_of_nonneg hk G.isSymm_adjMatrix
    fun i j ↦ by simp only [adjMatrix_apply]; split_ifs <;> norm_num

/-- **Uniform pendant-vertex positive pseudo-invertibility** under signability to `≤ 0`. -/
theorem isPosPseudoInvertible_attachPendants_const_of_exists_sign {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hs : ∃ s : V → ℝ, Discrepancy.IsSignVector s ∧
      ∀ i j, (Matrix.diagonal s * G.adjMatrix ℝ * Matrix.diagonal s) i j ≤ 0) :
    IsPosPseudoInvertible (G.attachPendants (fun _ ↦ k)) := by
  rw [isPosPseudoInvertible_def,
    ← isPosPseudoInvertible_submatrix_equiv_iff (attachPendantsConstEquiv V k),
    adjMatrix_attachPendants_const_submatrix]
  exact isPosPseudoInvertible_borderedBlockMatrix_of_exists_sign hk G.isSymm_adjMatrix hs

/-- If `G` is bipartite and `1 ≤ k`, `G.attachPendants (fun _ ↦ k)` is pos-pseudo-invertible. -/
theorem isPosPseudoInvertible_attachPendants_const_of_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) {k : ℕ}
    (hk : 1 ≤ k) : IsPosPseudoInvertible (G.attachPendants (fun _ ↦ k)) :=
  isPosPseudoInvertible_attachPendants_const_of_exists_sign G hk <|
    (isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos G).mp hG

end PendantVertices

end Papers.arxiv_2207_11563.Graph
