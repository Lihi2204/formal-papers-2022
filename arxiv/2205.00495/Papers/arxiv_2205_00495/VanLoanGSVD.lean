module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2205_00495.GeneralizedCharPoly
public import Papers.arxiv_2205_00495.HermiteConvolution

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Generalized Singular Value Decomposition and Squared GSV Matrix

This module formalizes Section 4.1 of Adam W. Marcus,
*Finite Free Point Processes* (`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Van Loan and Paige--Saunders GSVDs (`IsPseudoDiag`, `IsVanLoanGSVD`,
   `exists_isVanLoanGSVD`, `exists_paigeSaundersFullColRankGSVD`)**: full-column-rank generalized
   singular value decompositions, cosine--sine Pythagorean identity $c_j^2 + s_j^2 = 1$, and
   standard SVD recovery when $M_2 = I_k$ (`vanLoanGSVD_svd_recovery`) together with a $2 \times 2$
   counterexample (`counterexample_vanLoanGSVD_svd_recovery_without_transpose`) to the untransposed
   display.
2. **Squared GSV matrix (`gsvdMatrix`)**: positive semidefiniteness, symmetry, characteristic
   polynomial agreement with $C^{\mathsf{T}} C$, determinant identities `\label{eq:pregsvdcp}` and
   `\label{eq:gsvdcp}` (`eval_detSubCharPoly_gsvdMatrix`, `det_smul_add_sub_left`,
   `det_smul_gram_add_sub_eq_eval_genCharPoly`), and right-multiplication invariance under
   invertible matrices (`detSubCharPoly_gsvdMatrix_mul_right`).

## Main declarations

- `Papers.arxiv_2205_00495.IsPseudoDiag`, `Papers.arxiv_2205_00495.pseudoDiagEntry`,
  `Papers.arxiv_2205_00495.IsVanLoanGSVD`, `Papers.arxiv_2205_00495.exists_isVanLoanGSVD`,
  `Papers.arxiv_2205_00495.exists_paigeSaundersFullColRankGSVD`,
  `Papers.arxiv_2205_00495.vanLoanGSVD_svd_recovery`,
  `Papers.arxiv_2205_00495.counterexample_vanLoanGSVD_svd_recovery_without_transpose`
- `Papers.arxiv_2205_00495.gsvdMatrix`, `Papers.arxiv_2205_00495.posSemidef_gsvdMatrix`,
  `Papers.arxiv_2205_00495.isSymm_gsvdMatrix`,
  `Papers.arxiv_2205_00495.eval_detSubCharPoly_gsvdMatrix`,
  `Papers.arxiv_2205_00495.det_smul_add_sub_left`,
  `Papers.arxiv_2205_00495.det_smul_gram_add_sub_eq_eval_genCharPoly`,
  `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_eq_of_isVanLoanGSVD`,
  `Papers.arxiv_2205_00495.detSubCharPoly_gsvdMatrix_mul_right`

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`),
Section 4.1:
- Van Loan GSVD and SVD recovery (lines 1031--1063): `IsPseudoDiag`, `IsVanLoanGSVD`,
  `exists_isVanLoanGSVD`, `exists_paigeSaundersFullColRankGSVD`, `vanLoanGSVD_svd_recovery`,
  `counterexample_vanLoanGSVD_svd_recovery_without_transpose`.
- `\label{eq:W}`, `\label{eq:gsvdcp}`: `gsvdMatrix`,
  `posSemidef_gsvdMatrix`, `isSymm_gsvdMatrix`, `eval_detSubCharPoly_gsvdMatrix`,
  `det_smul_add_sub_left`, `det_smul_gram_add_sub_eq_eval_genCharPoly`,
  `detSubCharPoly_gsvdMatrix_eq_of_isVanLoanGSVD`, `detSubCharPoly_gsvdMatrix_mul_right`.

## Formalization Notes

- **Section 4.1 (`\label{sec:gsvd}`, `arXiv:2205.00495v1`, `main.super.tex` line 1062)**: solving
  $I_k = U_2 S H$ gives $H = S^{-1} U_2^{\mathsf{T}}$ and $M_1 = U_1 C S^{-1} U_2^{\mathsf{T}}$
  (`vanLoanGSVD_svd_recovery`), whereas line 1062 omits the transpose on $U_2$
  (`counterexample_vanLoanGSVD_svd_recovery_without_transpose`).
-/

public section

namespace Papers.arxiv_2205_00495

open scoped Matrix MatrixOrder Polynomial

section VanLoanGSVD

/-- Rectangular real matrix `A` is pseudo-diagonal if off-diagonal entries `(i.1 ≠ j.1)` vanish. -/
def IsPseudoDiag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → A i j = 0

/-- Definitional unfolding of `IsPseudoDiag`. -/
theorem isPseudoDiag_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPseudoDiag A ↔ ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → A i j = 0 := by rfl

@[simp, grind =]
theorem isPseudoDiag_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    IsPseudoDiag A ↔ ∀ (i : Fin m) (j : Fin n), i.1 ≠ j.1 → A i j = 0 := by rfl

/-- The `j`-th main-diagonal entry of `A : Matrix (Fin m) (Fin k) ℝ`, or `0` when `m ≤ j.1`. -/
def pseudoDiagEntry {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) : ℝ :=
  if h : j.1 < m then A ⟨j.1, h⟩ j else 0

/-- Definitional unfolding of `pseudoDiagEntry`. -/
theorem pseudoDiagEntry_def {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    pseudoDiagEntry A = fun j ↦ if h : j.1 < m then A ⟨j.1, h⟩ j else 0 := by rfl

@[simp, grind =]
theorem pseudoDiagEntry_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) :
    pseudoDiagEntry A j = if h : j.1 < m then A ⟨j.1, h⟩ j else 0 := by rfl

/-- Gram matrix of a pseudo-diagonal matrix is diagonal with squared `pseudoDiagEntry` entries. -/
theorem IsPseudoDiag.transpose_mul_self {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    (hA : IsPseudoDiag A) : Aᵀ * A = Matrix.diagonal fun j ↦ (pseudoDiagEntry A j) ^ 2 := by
  ext j₁ j₂; rw [Matrix.mul_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp only [Matrix.diagonal_apply_eq, Matrix.transpose_apply, pseudoDiagEntry_apply]
    split_ifs with hlt
    · rw [Finset.sum_eq_single ⟨j₁.1, hlt⟩]
      · ring
      · intro i _ hi; rw [hA i j₁ fun heq ↦ hi (Fin.ext heq), zero_mul]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    · rw [zero_pow two_ne_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hA i j₁ (by omega), zero_mul]
  · rw [Matrix.diagonal_apply_ne _ hj]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi1 : i.1 = j₁.1
    · rw [Matrix.transpose_apply, hA i j₂ fun h2 ↦ hj (Fin.ext (hi1.symm.trans h2)), mul_zero]
    · rw [Matrix.transpose_apply, hA i j₁ hi1, zero_mul]

/-- Full-column-rank Van Loan GSVD of `(M₁, M₂)`: `M₁ = U₁ * C * H` and `M₂ = U₂ * S * H` with
orthogonal `U₁, U₂`, pseudo-diagonal `C, S` satisfying `Cᵀ * C + Sᵀ * S = 1`, and unit `H`. -/
def IsVanLoanGSVD {n₁ n₂ k : ℕ} (M₁ : Matrix (Fin n₁) (Fin k) ℝ)
    (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (C : Matrix (Fin n₁) (Fin k) ℝ)
    (S : Matrix (Fin n₂) (Fin k) ℝ) (H : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  U₁ ∈ Matrix.orthogonalGroup (Fin n₁) ℝ ∧ U₂ ∈ Matrix.orthogonalGroup (Fin n₂) ℝ ∧
    IsPseudoDiag C ∧ IsPseudoDiag S ∧ Cᵀ * C + Sᵀ * S = 1 ∧ IsUnit H ∧
    M₁ = U₁ * C * H ∧ M₂ = U₂ * S * H

/-- Definitional unfolding of `IsVanLoanGSVD`. -/
theorem isVanLoanGSVD_def {n₁ n₂ k : ℕ} (M₁ : Matrix (Fin n₁) (Fin k) ℝ)
    (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (C : Matrix (Fin n₁) (Fin k) ℝ)
    (S : Matrix (Fin n₂) (Fin k) ℝ) (H : Matrix (Fin k) (Fin k) ℝ) :
    IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H ↔
      U₁ ∈ Matrix.orthogonalGroup (Fin n₁) ℝ ∧ U₂ ∈ Matrix.orthogonalGroup (Fin n₂) ℝ ∧
        IsPseudoDiag C ∧ IsPseudoDiag S ∧ Cᵀ * C + Sᵀ * S = 1 ∧ IsUnit H ∧
        M₁ = U₁ * C * H ∧ M₂ = U₂ * S * H := by rfl

@[simp, grind =]
theorem isVanLoanGSVD_iff {n₁ n₂ k : ℕ} (M₁ : Matrix (Fin n₁) (Fin k) ℝ)
    (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (C : Matrix (Fin n₁) (Fin k) ℝ)
    (S : Matrix (Fin n₂) (Fin k) ℝ) (H : Matrix (Fin k) (Fin k) ℝ) :
    IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H ↔
      U₁ ∈ Matrix.orthogonalGroup (Fin n₁) ℝ ∧ U₂ ∈ Matrix.orthogonalGroup (Fin n₂) ℝ ∧
        IsPseudoDiag C ∧ IsPseudoDiag S ∧ Cᵀ * C + Sᵀ * S = 1 ∧ IsUnit H ∧
        M₁ = U₁ * C * H ∧ M₂ = U₂ * S * H := by rfl

/-- Cosine--sine Pythagorean identity `(pseudoDiagEntry C j)^2 + (pseudoDiagEntry S j)^2 = 1`. -/
theorem IsVanLoanGSVD.pseudoDiagEntry_sq_add_sq {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {U₁ U₂ C S H}
    (h : IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H) (j : Fin k) :
    (pseudoDiagEntry C j) ^ 2 + (pseudoDiagEntry S j) ^ 2 = 1 := by
  rw [isVanLoanGSVD_iff] at h; rcases h with ⟨_, _, hC, hS, hCS, _, _, _⟩
  have hdiag := congr_fun (congr_fun hCS j) j
  rwa [Matrix.add_apply, hC.transpose_mul_self, hS.transpose_mul_self,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hdiag

/-- Direct diagonal cosine--sine identity $c_j^2 + s_j^2 = 1$ when `j.1 < n₁` and `j.1 < n₂`. -/
theorem IsVanLoanGSVD.diag_sq_add_sq {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {U₁ U₂ C S H}
    (h : IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H) (j : Fin k) (h₁ : j.1 < n₁) (h₂ : j.1 < n₂) :
    (C ⟨j.1, h₁⟩ j) ^ 2 + (S ⟨j.1, h₂⟩ j) ^ 2 = 1 := by
  simpa [pseudoDiagEntry_apply, h₁, h₂] using h.pseudoDiagEntry_sq_add_sq j

/-- Under `IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H`, the combined Gram matrix equals `Hᵀ * H`. -/
theorem IsVanLoanGSVD.gram_add_eq {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {U₁ U₂ C S H}
    (h : IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H) : M₁ᵀ * M₁ + M₂ᵀ * M₂ = Hᵀ * H := by
  rw [isVanLoanGSVD_iff] at h; rcases h with ⟨hU₁, hU₂, _, _, hCS, _, rfl, rfl⟩
  have h1 : (U₁ * C * H)ᵀ * (U₁ * C * H) = Hᵀ * (Cᵀ * C) * H := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᵀ U₁ (C * H),
      (Matrix.mem_orthogonalGroup_iff' (Fin n₁) ℝ).mp hU₁, Matrix.one_mul]
  have h2 : (U₂ * S * H)ᵀ * (U₂ * S * H) = Hᵀ * (Sᵀ * S) * H := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂ᵀ U₂ (S * H),
      (Matrix.mem_orthogonalGroup_iff' (Fin n₂) ℝ).mp hU₂, Matrix.one_mul]
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hCS, Matrix.mul_one]

/-- The combined Gram matrix `M₁ᵀ * M₁ + M₂ᵀ * M₂` is always positive semidefinite. -/
theorem posSemidef_gram_add {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosSemidef := by
  rw [← Matrix.transpose_stackRows_mul_stackRows, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (Matrix.stackRows M₁ M₂)

/-- `Matrix.stackRows M₁ M₂` has rank `k` iff `M₁ᵀ * M₁ + M₂ᵀ * M₂` is positive definite. -/
theorem rank_stackRows_eq_iff_posDef {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    (Matrix.stackRows M₁ M₂).rank = k ↔ (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef := by
  let G := M₁ᵀ * M₁ + M₂ᵀ * M₂
  have hrank : G.rank = (Matrix.stackRows M₁ M₂).rank := by
    dsimp only [G]; rw [← Matrix.transpose_stackRows_mul_stackRows,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.rank_conjTranspose_mul_self]
  rw [← hrank, (posSemidef_gram_add M₁ M₂).posDef_iff_mulVec_injective]
  change G.rank = k ↔ Function.Injective G.mulVecLin
  have hfin : Module.finrank ℝ (Fin k → ℝ) = k := by simp
  rw [Matrix.rank]
  exact ⟨fun h ↦ LinearMap.injective_iff_surjective.mpr
    (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans hfin.symm))),
    fun hinj ↦ (LinearMap.finrank_range_of_inj hinj).trans hfin⟩

/-- Every `IsVanLoanGSVD` implies positive definiteness of `M₁ᵀ * M₁ + M₂ᵀ * M₂`. -/
theorem IsVanLoanGSVD.posDef_gram_add {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {U₁ U₂ C S H}
    (h : IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H) : (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef := by
  rw [(posSemidef_gram_add M₁ M₂).posDef_iff_isUnit, h.gram_add_eq]
  rw [isVanLoanGSVD_iff] at h; rcases h with ⟨_, _, _, _, _, hH, _, _⟩
  rw [Matrix.isUnit_iff_isUnit_det] at hH ⊢
  rw [Matrix.det_mul, Matrix.det_transpose]; exact hH.mul hH

/-- Symmetric swap of a Van Loan GSVD between `(M₁, M₂)` and `(M₂, M₁)`. -/
theorem IsVanLoanGSVD.symm {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {U₁ U₂ C S H}
    (h : IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H) : IsVanLoanGSVD M₂ M₁ U₂ U₁ S C H := by
  rw [isVanLoanGSVD_iff] at h ⊢; rcases h with ⟨hU₁, hU₂, hC, hS, hCS, hH, hM₁, hM₂⟩
  exact ⟨hU₂, hU₁, hS, hC, add_comm (Cᵀ * C) (Sᵀ * S) ▸ hCS, hH, hM₂, hM₁⟩

private theorem exists_orth_mul_pseudoDiag_of_gram_diag {n k : ℕ} (hk : k ≤ n)
    (B : Matrix (Fin n) (Fin k) ℝ) {s : Fin k → ℝ} (hs_nonneg : ∀ j, 0 ≤ s j)
    (hgram : Bᵀ * B = Matrix.diagonal fun j ↦ (s j) ^ 2) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin k) ℝ),
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ IsPseudoDiag S ∧ (∀ i j, 0 ≤ S i j) ∧
      (∀ j : Fin k, pseudoDiagEntry S j = s j) ∧ B = U * S := by
  let colVec : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun r ↦ B r j
  have hinner : ∀ j₁ j₂ : Fin k,
      inner ℝ (colVec j₁) (colVec j₂) = if j₁ = j₂ then (s j₁) ^ 2 else 0 := fun j₁ j₂ ↦ by
    have hmul : inner ℝ (colVec j₁) (colVec j₂) = (Bᵀ * B) j₁ j₂ := by
      simp [colVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]
    rw [hmul, congr_fun (congr_fun hgram j₁) j₂]; by_cases h12 : j₁ = j₂ <;> simp [h12]
  let idxSet : Set (Fin n) := {i : Fin n | ∃ h : i.1 < k, s ⟨i.1, h⟩ ≠ 0}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if h : i.1 < k then (s ⟨i.1, h⟩)⁻¹ • colVec ⟨i.1, h⟩ else 0
  have hv_orth : Orthonormal ℝ (idxSet.domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨i₁, h₁, hs₁⟩ ⟨i₂, h₂, hs₂⟩
    simp only [Set.domRestrict_apply, v, h₁, h₂, ↓reduceDIte, Subtype.mk.injEq,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hinner]
    by_cases heq : i₁ = i₂
    · subst heq; simp only [↓reduceIte]; field_simp [hs₁]
    · simp [heq, show (⟨i₁.1, h₁⟩ : Fin k) ≠ ⟨i₂.1, h₂⟩ from fun h ↦
        heq (Fin.ext (Fin.mk.inj_iff.mp h))]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) hv_orth
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ (b c).ofLp r
  have hU_mem : U ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext c₁ c₂; rw [Matrix.mul_apply]
    have hbc := (orthonormal_iff_ite.mp b.orthonormal) c₁ c₂
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hbc
    simpa [U, dotProduct, Matrix.one_apply, mul_comm] using hbc
  let S : Matrix (Fin n) (Fin k) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then s j else 0
  refine ⟨U, S, hU_mem, fun i j hij ↦ by simp [S, hij],
    fun i j ↦ by simp only [S, Matrix.of_apply]; split_ifs; exacts [hs_nonneg j, le_refl 0],
    fun j ↦ by simp [pseudoDiagEntry_apply, lt_of_lt_of_le j.2 hk, S], ?_⟩
  ext r j; have hjlt : j.1 < n := lt_of_lt_of_le j.2 hk
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, hjlt⟩]
  · simp only [U, S, Matrix.of_apply, ↓reduceIte]
    by_cases hsj : s j = 0
    · rw [hsj, mul_zero]
      have hnrm : inner ℝ (colVec j) (colVec j) = 0 := by rw [hinner j j]; simp [hsj]
      exact congr_fun (congrArg WithLp.ofLp (inner_self_eq_zero.mp hnrm)) r
    · have hbj := hb ⟨j.1, hjlt⟩ ⟨j.2, by simpa using hsj⟩
      simp only [v, j.2, ↓reduceDIte] at hbj
      have hbj_r := congr_fun (congrArg WithLp.ofLp hbj) r
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, colVec] at hbj_r
      rw [hbj_r]; field_simp [hsj]
  · intro i _ hi; simp [S, show i.1 ≠ j.1 from fun heq ↦ hi (Fin.ext heq)]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Existence of the Van Loan full-column-rank GSVD under `(M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef` and
`k ≤ n₁ ∨ k ≤ n₂`, with nonnegative entries in `C` and `S`. -/
theorem exists_isVanLoanGSVD_of_posDef {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hk : k ≤ n₁ ∨ k ≤ n₂) (hG : (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef) :
    ∃ U₁ U₂ C S H, IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H ∧ (∀ i j, 0 ≤ C i j) ∧ (∀ i j, 0 ≤ S i j) := by
  suffices haux : ∀ {m₁ m₂ : ℕ} (A₁ : Matrix (Fin m₁) (Fin k) ℝ)
      (A₂ : Matrix (Fin m₂) (Fin k) ℝ), k ≤ m₂ → (A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef →
      ∃ U₁ U₂ C S H, IsVanLoanGSVD A₁ A₂ U₁ U₂ C S H ∧ (∀ i j, 0 ≤ C i j) ∧ (∀ i j, 0 ≤ S i j) by
    rcases hk with hk₁ | hk₂
    · obtain ⟨U₂, U₁, S, C, H, hdecomp, hS_nn, hC_nn⟩ :=
        haux M₂ M₁ hk₁ (add_comm (M₁ᵀ * M₁) (M₂ᵀ * M₂) ▸ hG)
      exact ⟨U₁, U₂, C, S, H, hdecomp.symm, hC_nn, hS_nn⟩
    · exact haux M₁ M₂ hk₂ hG
  intro m₁ m₂ A₁ A₂ hkm₂ hpos
  let G := A₁ᵀ * A₁ + A₂ᵀ * A₂; let H₀ := CFC.sqrt G
  have hH₀_symm : H₀ᵀ = H₀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hH₀_sq : H₀ * H₀ = G :=
    CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hpos.posSemidef)
  have hG_det_ne : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hpos.isUnit).ne_zero
  have hH₀_det : IsUnit H₀.det := isUnit_iff_ne_zero.mpr
    (mul_ne_zero_iff.mp (by rw [← Matrix.det_mul, hH₀_sq]; exact hG_det_ne)).1
  have hH₀_mul_inv : H₀ * H₀⁻¹ = 1 := Matrix.mul_nonsing_inv H₀ hH₀_det
  have hH₀_inv_mul : H₀⁻¹ * H₀ = 1 := Matrix.nonsing_inv_mul H₀ hH₀_det
  have hH₀_inv_symm : (H₀⁻¹)ᵀ = H₀⁻¹ := by rw [Matrix.transpose_nonsing_inv, hH₀_symm]
  let Q₁ := A₁ * H₀⁻¹; let Q₂ := A₂ * H₀⁻¹
  have hQ_gram : Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂ = 1 := by
    dsimp only [Q₁, Q₂]; simp only [Matrix.transpose_mul, hH₀_inv_symm, Matrix.mul_assoc]
    calc H₀⁻¹ * (A₁ᵀ * (A₁ * H₀⁻¹)) + H₀⁻¹ * (A₂ᵀ * (A₂ * H₀⁻¹))
        = H₀⁻¹ * ((H₀ * H₀) * H₀⁻¹) := by
          rw [hH₀_sq]; dsimp only [G]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_assoc H₀ H₀ H₀⁻¹, hH₀_mul_inv, Matrix.mul_one, hH₀_inv_mul]
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD Q₁
  rw [Matrix.FullSVD.isFullSVD_iff, Matrix.FullSVD.eval_def] at hD
  rcases hD with ⟨hU₁, hV, hs_nn, _, hQ₁_eq⟩; let C := D.sigmaMatrix
  have hC_diag : IsPseudoDiag C := fun i j hij ↦ by simp [C, Matrix.FullSVD.sigmaMatrix_apply, hij]
  have hC_nn : ∀ i j, 0 ≤ C i j := fun i j ↦ by
    simp only [C, Matrix.FullSVD.sigmaMatrix_apply]; split_ifs; exacts [hs_nn _, le_refl 0]
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hV
  have hQ₁V_gram : (Q₁ * D.V)ᵀ * (Q₁ * D.V) = Cᵀ * C := by
    have hQ₁V : Q₁ * D.V = D.U * C := by rw [hQ₁_eq, Matrix.mul_assoc, hVtV, Matrix.mul_one]
    rw [hQ₁V, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᵀ D.Uᵀ (D.U * C)]
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc D.Uᵀ D.U C,
      (Matrix.mem_orthogonalGroup_iff' (Fin m₁) ℝ).mp hU₁]
  have hQ₂V_gram : (Q₂ * D.V)ᵀ * (Q₂ * D.V) = 1 - Cᵀ * C := by
    refine eq_sub_of_add_eq' (hQ₁V_gram ▸ ?_)
    calc (Q₁ * D.V)ᵀ * (Q₁ * D.V) + (Q₂ * D.V)ᵀ * (Q₂ * D.V)
        = D.Vᵀ * (Q₁ᵀ * Q₁ + Q₂ᵀ * Q₂) * D.V := by
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQ_gram, Matrix.mul_one, hVtV]
  have hle_one : ∀ j : Fin k, (pseudoDiagEntry C j) ^ 2 ≤ 1 := fun j ↦ by
    have hentry := congr_fun (congr_fun hQ₂V_gram j) j
    rw [hC_diag.transpose_mul_self, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq, Matrix.mul_apply] at hentry
    have hsum_nn : 0 ≤ ∑ i : Fin m₂, ((Q₂ * D.V)ᵀ j i * (Q₂ * D.V) i j) :=
      Finset.sum_nonneg fun i _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _
    linarith
  let s : Fin k → ℝ := fun j ↦ Real.sqrt (1 - (pseudoDiagEntry C j) ^ 2)
  have hs_sq : ∀ j, (s j) ^ 2 = 1 - (pseudoDiagEntry C j) ^ 2 := fun j ↦
    Real.sq_sqrt (sub_nonneg.mpr (hle_one j))
  have hB_diag : (Q₂ * D.V)ᵀ * (Q₂ * D.V) = Matrix.diagonal fun j ↦ (s j) ^ 2 := by
    rw [hQ₂V_gram, hC_diag.transpose_mul_self]; ext i j
    by_cases hij : i = j <;> simp [hij, hs_sq]
  obtain ⟨U₂, S, hU₂, hS_diag, hS_nn, hS_entry, hQ₂V_eq⟩ :=
    exists_orth_mul_pseudoDiag_of_gram_diag hkm₂ (Q₂ * D.V) (fun _ ↦ Real.sqrt_nonneg _) hB_diag
  have hCS : Cᵀ * C + Sᵀ * S = 1 := by
    rw [hC_diag.transpose_mul_self, hS_diag.transpose_mul_self]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [hS_entry, hs_sq]; ring
    · simp [hij]
  let H := D.Vᵀ * H₀
  have hA₁ : A₁ = D.U * C * H := by
    calc A₁ = Q₁ * H₀ := by dsimp only [Q₁]; rw [Matrix.mul_assoc, hH₀_inv_mul, Matrix.mul_one]
      _ = D.U * C * H := by rw [hQ₁_eq, Matrix.mul_assoc (D.U * C) D.Vᵀ H₀]
  have hA₂ : A₂ = U₂ * S * H := by
    have hQ₂ : Q₂ = U₂ * S * D.Vᵀ := by
      rw [← Matrix.mul_one Q₂, ← hVVt, ← Matrix.mul_assoc Q₂ D.V D.Vᵀ, hQ₂V_eq]
    calc A₂ = Q₂ * H₀ := by dsimp only [Q₂]; rw [Matrix.mul_assoc, hH₀_inv_mul, Matrix.mul_one]
      _ = U₂ * S * H := by rw [hQ₂, Matrix.mul_assoc (U₂ * S) D.Vᵀ H₀]
  exact ⟨D.U, U₂, C, S, H, (isVanLoanGSVD_iff _ _ _ _ _ _ _).mpr
    ⟨hU₁, hU₂, hC_diag, hS_diag, hCS,
      IsUnit.mul ⟨⟨D.Vᵀ, D.V, hVtV, hVVt⟩, rfl⟩ ((Matrix.isUnit_iff_isUnit_det H₀).mpr hH₀_det),
      hA₁, hA₂⟩, hC_nn, hS_nn⟩

/-- Existence of the Van Loan GSVD when `(Matrix.stackRows M₁ M₂).rank = k` (`k ≤ n₁ ∨ k ≤ n₂`). -/
theorem exists_isVanLoanGSVD {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hk : k ≤ n₁ ∨ k ≤ n₂) (hrank : (Matrix.stackRows M₁ M₂).rank = k) :
    ∃ U₁ U₂ C S H, IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H := by
  obtain ⟨U₁, U₂, C, S, H, h, _, _⟩ :=
    exists_isVanLoanGSVD_of_posDef hk ((rank_stackRows_eq_iff_posDef M₁ M₂).mp hrank)
  exact ⟨U₁, U₂, C, S, H, h⟩

/-- Unconditional full-column-rank Paige--Saunders GSVD for arbitrary `(n₁, n₂, k)` when
`(Matrix.stackRows M₁ M₂).rank = k`. -/
theorem exists_paigeSaundersFullColRankGSVD {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hrank : (Matrix.stackRows M₁ M₂).rank = k) :
    ∃ (r s : ℕ) (β γ : Fin s → ℝ) (U₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
      (U₂ : Matrix (Fin n₂) (Fin n₂) ℝ) (H : Matrix (Fin k) (Fin k) ℝ),
      U₁ ∈ Matrix.orthogonalGroup (Fin n₁) ℝ ∧ U₂ ∈ Matrix.orthogonalGroup (Fin n₂) ℝ ∧
      IsUnit H ∧ r + s ≤ k ∧ r + s ≤ n₁ ∧ k - r ≤ n₂ ∧
      (∀ i : Fin s, 0 < β i ∧ β i < 1 ∧ 0 < γ i ∧ γ i < 1 ∧ β i ^ 2 + γ i ^ 2 = 1) ∧
      (Matrix.gsvdSigmaB n₁ k r s β)ᵀ * Matrix.gsvdSigmaB n₁ k r s β +
        (Matrix.gsvdSigmaC n₂ k r s γ)ᵀ * Matrix.gsvdSigmaC n₂ k r s γ = 1 ∧
      M₁ = U₁ * Matrix.gsvdSigmaB n₁ k r s β * H ∧
      M₂ = U₂ * Matrix.gsvdSigmaC n₂ k r s γ * H := by
  have hps := Matrix.exists_paigeSaundersGSVD_equivM M₁ M₂ᵀ
  dsimp only at hps; rw [Matrix.transpose_transpose] at hps
  obtain ⟨hk_le, r, s, β, γ, U₁, U₂, M, hU₁, hU₂, hM, hrsk, hrsn₁, hkrn₂, hbg, _, _, hB, hC⟩ := hps
  have hpadB : Matrix.padColsZero hk_le
      (Matrix.gsvdSigmaB n₁ (Matrix.stackRows M₁ M₂).rank r s β) =
      Matrix.gsvdSigmaB n₁ k r s β := by
    ext i j; simp [Matrix.padColsZero_apply, Matrix.gsvdSigmaB_apply, hrank, j.2]
  have hpadC : Matrix.padColsZero hk_le
      (Matrix.gsvdSigmaC n₂ (Matrix.stackRows M₁ M₂).rank r s γ) =
      Matrix.gsvdSigmaC n₂ k r s γ := by
    ext i j; simp [Matrix.padColsZero_apply, Matrix.gsvdSigmaC_apply, hrank, j.2]
  rw [hpadB] at hB; rw [hpadC] at hC; rw [hrank] at hrsk hkrn₂
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hM₁_eq : M₁ = U₁ * Matrix.gsvdSigmaB n₁ k r s β * M⁻¹ := by
    calc M₁ = (U₁ * U₁ᵀ) * M₁ * (M * M⁻¹) := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin n₁) ℝ).mp hU₁, Matrix.one_mul,
            Matrix.mul_nonsing_inv M hM_det, Matrix.mul_one]
      _ = U₁ * (U₁ᵀ * M₁ * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U₁ * Matrix.gsvdSigmaB n₁ k r s β * M⁻¹ := by rw [hB]
  have hM₂_eq : M₂ = U₂ * Matrix.gsvdSigmaC n₂ k r s γ * M⁻¹ := by
    calc M₂ = (U₂ * U₂ᵀ) * M₂ * (M * M⁻¹) := by
          rw [(Matrix.mem_orthogonalGroup_iff (Fin n₂) ℝ).mp hU₂, Matrix.one_mul,
            Matrix.mul_nonsing_inv M hM_det, Matrix.mul_one]
      _ = U₂ * (U₂ᵀ * M₂ * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U₂ * Matrix.gsvdSigmaC n₂ k r s γ * M⁻¹ := by rw [hC]
  exact ⟨r, s, β, γ, U₁, U₂, M⁻¹, hU₁, hU₂,
    ⟨⟨M⁻¹, M, Matrix.nonsing_inv_mul M hM_det, Matrix.mul_nonsing_inv M hM_det⟩, rfl⟩,
    hrsk, hrsn₁, hkrn₂, hbg,
    Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC hrsn₁ hkrn₂ (fun i ↦ (hbg i).2.2.2.2),
    hM₁_eq, hM₂_eq⟩

/-- Sharpness of `k ≤ n₁ ∨ k ≤ n₂` for unshifted `IsPseudoDiag` when `(n₁, n₂, k) = (1, 1, 2)`. -/
theorem not_exists_isVanLoanGSVD_fin_one_fin_one_fin_two :
    let M₁ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]; let M₂ : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    (Matrix.stackRows M₁ M₂).rank = 2 ∧ ¬ ∃ U₁ U₂ C S H, IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H := by
  intro M₁ M₂; refine ⟨?_, fun ⟨_, _, _, _, _, h⟩ ↦ ?_⟩
  · rw [rank_stackRows_eq_iff_posDef]
    have hsum : M₁ᵀ * M₁ + M₂ᵀ * M₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₁, M₂, Matrix.mul_apply]
    rw [hsum]; exact Matrix.PosDef.one
  · have hsq := h.pseudoDiagEntry_sq_add_sq 1; simp [pseudoDiagEntry_apply] at hsq

/-- Standard SVD recovery when `M₂ = 1`: `M₁ = U₁ * C * S⁻¹ * U₂ᵀ`. -/
theorem vanLoanGSVD_svd_recovery {n₁ k : ℕ} {M₁ : Matrix (Fin n₁) (Fin k) ℝ}
    {U₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {U₂ : Matrix (Fin k) (Fin k) ℝ}
    {C : Matrix (Fin n₁) (Fin k) ℝ} {S H : Matrix (Fin k) (Fin k) ℝ}
    (h : IsVanLoanGSVD M₁ (1 : Matrix (Fin k) (Fin k) ℝ) U₁ U₂ C S H) (hS : IsUnit S) :
    M₁ = U₁ * C * S⁻¹ * U₂ᵀ := by
  rw [isVanLoanGSVD_iff] at h; rcases h with ⟨_, hU₂, _, _, _, _, hM₁, hM₂⟩
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hH_eq : H = S⁻¹ * U₂ᵀ := by
    calc H = (S⁻¹ * S) * H := by rw [Matrix.nonsing_inv_mul S hS_det, Matrix.one_mul]
      _ = S⁻¹ * ((U₂ᵀ * U₂) * (S * H)) := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hU₂, Matrix.one_mul, Matrix.mul_assoc]
      _ = S⁻¹ * U₂ᵀ := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₂ S H, ← hM₂,
        Matrix.mul_one]
  rw [hM₁, hH_eq, ← Matrix.mul_assoc (U₁ * C) S⁻¹ U₂ᵀ]

/-- Genuine $2 \times 2$ counterexample showing the untransposed formula `M₁ = U₁ * C * S⁻¹ * U₂`
fails when `U₂` is a non-symmetric orthogonal rotation. -/
theorem counterexample_vanLoanGSVD_svd_recovery_without_transpose :
    ∃ (M₁ U₁ U₂ C S H : Matrix (Fin 2) (Fin 2) ℝ),
      IsVanLoanGSVD M₁ 1 U₁ U₂ C S H ∧ IsUnit S ∧ M₁ ≠ U₁ * C * S⁻¹ * U₂ := by
  let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1; let U₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 0; 0, 4 / 5]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 0; 0, 3 / 5]
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 5 / 4; -5 / 3, 0]; let M₁ := U₁ * C * H
  refine ⟨M₁, U₁, U₂, C, S, H, ?_, ?_, ?_⟩
  · rw [isVanLoanGSVD_iff]; refine ⟨Submonoid.one_mem _, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [U₂, Matrix.mul_apply, Fin.sum_univ_two]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [C]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [S]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, S, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; norm_num [H, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [U₂, S, H, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; norm_num [S, Matrix.det_fin_two]
  · intro heq
    have hSin : S⁻¹ = !![5 / 4, 0; 0, 5 / 3] := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_two])
    have h01 := congr_fun (congr_fun heq 0) 1; rw [hSin] at h01
    norm_num [M₁, U₁, U₂, C, H, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Squared generalized singular value matrix $W = (W_1 + W_2)^{-1/2} W_1 (W_1 + W_2)^{-1/2}$. -/
noncomputable def gsvdMatrix {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹ * (M₁ᵀ * M₁) * (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹

/-- Definitional unfolding of `gsvdMatrix`. -/
theorem gsvdMatrix_def {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    gsvdMatrix M₁ M₂ = (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹ * (M₁ᵀ * M₁) *
      (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹ := by rfl

private theorem cfc_sqrt_gram_symm {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))ᵀ = CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq

/-- `gsvdMatrix M₁ M₂` factors as `(M₁ * sq⁻¹)ᵀ * (M₁ * sq⁻¹)`. -/
theorem gsvdMatrix_eq_transpose_mul_self {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    gsvdMatrix M₁ M₂ = (M₁ * (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹)ᵀ *
      (M₁ * (CFC.sqrt (M₁ᵀ * M₁ + M₂ᵀ * M₂))⁻¹) := by
  rw [gsvdMatrix_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, cfc_sqrt_gram_symm]
  simp only [Matrix.mul_assoc]

/-- `gsvdMatrix M₁ M₂` is positive semidefinite. -/
theorem posSemidef_gsvdMatrix {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    (gsvdMatrix M₁ M₂).PosSemidef := by
  rw [gsvdMatrix_eq_transpose_mul_self, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `gsvdMatrix M₁ M₂` is symmetric. -/
theorem isSymm_gsvdMatrix {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) :
    (gsvdMatrix M₁ M₂).IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_gsvdMatrix M₁ M₂).isHermitian

/-- Normalized pencil determinant expression for $\det(x I_k - W)$ under
`(M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef`. -/
theorem eval_detSubCharPoly_gsvdMatrix {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    (hpos : (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef) (x : ℝ) :
    (detSubCharPoly (gsvdMatrix M₁ M₂)).eval x =
      ((M₁ᵀ * M₁ + M₂ᵀ * M₂).det)⁻¹ * (x • (M₁ᵀ * M₁ + M₂ᵀ * M₂) - M₁ᵀ * M₁).det := by
  let G := M₁ᵀ * M₁ + M₂ᵀ * M₂; let sq := CFC.sqrt G
  have hsq_sq : sq * sq = G :=
    CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hpos.posSemidef)
  have hsq_det : IsUnit sq.det := isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp
    (by
      rw [← Matrix.det_mul, hsq_sq]
      exact ((Matrix.isUnit_iff_isUnit_det G).mp hpos.isUnit).ne_zero)).1
  have hpen : x • (1 : Matrix (Fin k) (Fin k) ℝ) - gsvdMatrix M₁ M₂ =
      sq⁻¹ * (x • G - M₁ᵀ * M₁) * sq⁻¹ := by
    rw [gsvdMatrix_def]; change x • (1 : Matrix (Fin k) (Fin k) ℝ) - sq⁻¹ * (M₁ᵀ * M₁) * sq⁻¹ = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; rw [← hsq_sq, ← Matrix.mul_assoc sq⁻¹ sq sq, Matrix.nonsing_inv_mul sq hsq_det,
      Matrix.one_mul, Matrix.mul_nonsing_inv sq hsq_det]
  rw [eval_detSubCharPoly, hpen, Matrix.det_mul, Matrix.det_mul]
  have hdetG : G.det = sq.det * sq.det := by rw [← hsq_sq, Matrix.det_mul]
  change sq⁻¹.det * (x • G - M₁ᵀ * M₁).det * sq⁻¹.det = G.det⁻¹ * (x • G - M₁ᵀ * M₁).det
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hdetG, mul_inv]; ring

/-- Algebraic pencil determinant identity for $(x - 1) W_1 + x W_2$ without invertibility
assumptions. -/
theorem det_smul_add_sub_left {k : ℕ} (W₁ W₂ : Matrix (Fin k) (Fin k) ℝ) (x : ℝ) :
    (x • (W₁ + W₂) - W₁).det = ((x - 1) • W₁ + x • W₂).det := by congr 1; module

/-- Evaluation of `genCharPoly M₁ M₂` at `![0, x - 1, x]` equals the GSVD pencil determinant. -/
theorem det_smul_gram_add_sub_eq_eval_genCharPoly {n₁ n₂ k : ℕ}
    (M₁ : Matrix (Fin n₁) (Fin k) ℝ) (M₂ : Matrix (Fin n₂) (Fin k) ℝ) (x : ℝ) :
    (x • (M₁ᵀ * M₁ + M₂ᵀ * M₂) - M₁ᵀ * M₁).det =
      MvPolynomial.eval ![0, x - 1, x] (genCharPoly M₁ M₂) := by
  rw [det_smul_add_sub_left, eval_genCharPoly_spec_gsvd]

/-- Under `IsVanLoanGSVD`, `gsvdMatrix M₁ M₂` and `Cᵀ * C` share the same `detSubCharPoly`. -/
theorem detSubCharPoly_gsvdMatrix_eq_of_isVanLoanGSVD {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ} {U₁ U₂ C S H}
    (h : IsVanLoanGSVD M₁ M₂ U₁ U₂ C S H) :
    detSubCharPoly (gsvdMatrix M₁ M₂) = detSubCharPoly (Cᵀ * C) := by
  have hpos := h.posDef_gram_add; have hgram := h.gram_add_eq
  rw [isVanLoanGSVD_iff] at h; rcases h with ⟨hU₁, _, _, _, _, _, hM₁, _⟩
  have hM₁_gram : M₁ᵀ * M₁ = Hᵀ * (Cᵀ * C) * H := by
    rw [hM₁]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᵀ U₁ (C * H),
      (Matrix.mem_orthogonalGroup_iff' (Fin n₁) ℝ).mp hU₁, Matrix.one_mul]
  have hdet_ne : (Hᵀ * H).det ≠ 0 :=
    hgram ▸ ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero
  apply Polynomial.funext; intro x
  rw [eval_detSubCharPoly_gsvdMatrix hpos x, eval_detSubCharPoly, hgram, hM₁_gram]
  have hfactor : x • (Hᵀ * H) - Hᵀ * (Cᵀ * C) * H =
      Hᵀ * (x • (1 : Matrix (Fin k) (Fin k) ℝ) - Cᵀ * C) * H := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hH_det : H.det ≠ 0 := fun h0 ↦ hdet_ne (by simp [Matrix.det_mul, h0])
  simp only [hfactor, Matrix.det_mul, Matrix.det_transpose]
  field_simp [hH_det]

/-- Right-multiplication invariance of `detSubCharPoly (gsvdMatrix M₁ M₂)` under invertible `R`. -/
theorem detSubCharPoly_gsvdMatrix_mul_right {n₁ n₂ k : ℕ}
    {M₁ : Matrix (Fin n₁) (Fin k) ℝ} {M₂ : Matrix (Fin n₂) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hpos : (M₁ᵀ * M₁ + M₂ᵀ * M₂).PosDef) (hR : IsUnit R) :
    detSubCharPoly (gsvdMatrix (M₁ * R) (M₂ * R)) = detSubCharPoly (gsvdMatrix M₁ M₂) := by
  let G := M₁ᵀ * M₁ + M₂ᵀ * M₂
  have hG' : (M₁ * R)ᵀ * (M₁ * R) + (M₂ * R)ᵀ * (M₂ * R) = Rᵀ * G * R := by
    dsimp only [G]
    simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hR_det : R.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
  have hG_det : G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det G).mp hpos.isUnit).ne_zero
  have hpos' : ((M₁ * R)ᵀ * (M₁ * R) + (M₂ * R)ᵀ * (M₂ * R)).PosDef := by
    rw [(posSemidef_gram_add (M₁ * R) (M₂ * R)).posDef_iff_det_ne_zero, hG',
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hR_det hG_det) hR_det
  apply Polynomial.funext; intro x
  rw [eval_detSubCharPoly_gsvdMatrix hpos' x, eval_detSubCharPoly_gsvdMatrix hpos x, hG']
  have hpen : x • (Rᵀ * G * R) - (M₁ * R)ᵀ * (M₁ * R) = Rᵀ * (x • G - M₁ᵀ * M₁) * R := by
    simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  rw [hpen, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  change (R.det * G.det * R.det)⁻¹ * (R.det * (x • G - M₁ᵀ * M₁).det * R.det) =
    G.det⁻¹ * (x • G - M₁ᵀ * M₁).det
  field_simp [hR_det, hG_det]

end VanLoanGSVD

end Papers.arxiv_2205_00495
