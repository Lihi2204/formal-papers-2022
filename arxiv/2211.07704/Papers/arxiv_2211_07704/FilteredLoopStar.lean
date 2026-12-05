/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Merlini, Clément Henry, Davide
   Consoli, Lyes Rahmouni, Alexandre Dély, Francesco P. Andriulli, "Laplacian Filtered Loop-Star
   Decompositions and Quasi-Helmholtz Laplacian Filters: Definitions, Analysis, and Efficient
   Algorithms", arXiv:2211.07704 (v1), https://arxiv.org/abs/2211.07704v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2211_07704.Projectors

import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Laplacian Filtered Loop–Star Decompositions and Quasi-Helmholtz Laplacian Filters

This module formalizes Sections III and IV, together with the simply-connected normalized-projector
complementarity proofs in Appendix A, of `arXiv:2211.07704v1` in
Lean with standard axioms:

1. **SVD-truncated filtered Gram/Laplacian operators (`filteredGram`)**: for any rectangular matrix
   `X : Matrix (Fin N) (Fin N_x) ℝ` and filtering index `n : ℕ`, we reindex
   `(isHermitian_gram X).eigenvalues₀` into genuinely nonincreasing (`Antitone`) order
   `gramEigenvalues X` (`gramEigenvalues_antitone`) with aligned orthogonal eigenvector matrix
   `gramEigenUnitary X`, define the diagonal singular tail mask `filteredSingularDiag X n` and
   `filteredGram X n := V_X * diagonal (filteredSingularDiag X n ^ 2) *
   V_Xᵀ`, and prove SVD-eigenbasis independence across spectral gaps
   (`filteredGram_eq_of_orthogonal_diag_of_gap`), symmetry, positive semidefiniteness, unfiltered
   recovery, the product min-index law, closed-form Moore–Penrose
   pseudoinverse `(filteredGram X n).pinv`, and exact rank `(filteredGram X n).rank =
   X.rank - (N_x - n)`.
2. **Standard filtered Loop–Star matrices (`filteredLoopStar`)**: `X_n := X * (Xᵀ * X).pinv *
   filteredGram X n`, proving mutual orthogonality
   `(filteredLoopStar Σ n)ᵀ * filteredLoopStar Λ m = 0`, the min-index
   Gram law `(X_m)ᵀ * X_n = (X_{min n m})ᵀ * X_{min n m}`, mutual orthogonality of disjoint
   filtered bands `(X_m - X_n)ᵀ * (X_p - X_q) = 0` for `m ≤ n ≤ p ≤ q`, and exact rank
   `(filteredLoopStar X n).rank = X.rank - (N_x - n)`.
3. **Gram-normalized Loop–Star matrices for inhomogeneous meshes**: primal/dual Gram-normalized
   EFIE operators (`normalizedEFIE`), primal normalized matrices `Σ̃ = G^{-1/2} Σ G_p^{1/2}`
   and `Λ̃ = G^{1/2} Λ G_λ^{-1/2}`, dual normalized
   Star/Loop matrices `Σ̃_d = 𝔾^{1/2} Σ 𝔾_{λ̃}^{-1/2}` and `Λ̃_d = 𝔾^{-1/2} Λ 𝔾_{p̃}^{1/2}`, their
   exact $L^2$-orthogonality `Λ̃ᵀ * Σ̃ = 0` and `Σ̃_dᵀ * Λ̃_d = 0`, rank preservation `Σ̃.rank =
   Σ.rank` and `Λ̃.rank = Λ.rank`, and all
   filtered normalized min-index and band-orthogonality identities
   (`\label{propertiesfirst}`–`\label{propertieslast}`).
4. **Quasi-Helmholtz Laplacian filters (standard and Gram-normalized)**: projector equivalence
   `X_n * (X_nᵀ * X_n).pinv * X_nᵀ = X * (filteredGram X n).pinv * Xᵀ`, standard filters `P_n^Σ`,
   `P_n^{ΛH}`, `ℙ_n^Λ`, `ℙ_n^{ΣH}`, unfiltered
   convergence (`n = N_X`), symmetry, idempotency (`\label{eq:proj1}`–`\label{eq:proj4}`),
   min-index product laws, cross orthogonality `P_m^Σ * P_n^{ΛH} = 0` and `ℙ_m^Λ * ℙ_n^{ΣH} = 0`,
   disjoint-band orthogonality `(P_m - P_n) * (P_p - P_q) = 0`,
   simply-connected normalized complementarity `P̃^Σ = 1 - P̃^Λ` and `ℙ̃^Λ = 1 - ℙ̃^Σ`, and
   concrete spectral instantiations on `tetrahedronMesh` and
   `octahedronMesh`.

## Main declarations

- `Papers.arxiv_2211_07704.gramEigenvalues`, `Papers.arxiv_2211_07704.gramEigenvalues_antitone`,
  `Papers.arxiv_2211_07704.filteredSingularDiag`, `Papers.arxiv_2211_07704.filteredGram`,
  `Papers.arxiv_2211_07704.filteredGram_eq_of_orthogonal_diag_of_gap`,
  `Papers.arxiv_2211_07704.filteredGram_mul_filteredGram`,
  `Papers.arxiv_2211_07704.pinv_filteredGram`, `Papers.arxiv_2211_07704.rank_filteredGram`.
- `Papers.arxiv_2211_07704.filteredLoopStar`,
  `Papers.arxiv_2211_07704.filteredLoopStar_transpose_mul_of_ortho`,
  `Papers.arxiv_2211_07704.filteredLoopStar_transpose_mul_self_min`,
  `Papers.arxiv_2211_07704.filteredLoopStar_sub_transpose_mul_sub_eq_zero`,
  `Papers.arxiv_2211_07704.rank_filteredLoopStar`.
- `Papers.arxiv_2211_07704.normalizedEFIE`, `Papers.arxiv_2211_07704.primalNormStar`,
  `Papers.arxiv_2211_07704.primalNormLoop`, `Papers.arxiv_2211_07704.dualNormStar`,
  `Papers.arxiv_2211_07704.dualNormLoop`.
- `Papers.arxiv_2211_07704.starFilter`, `Papers.arxiv_2211_07704.primalLoopHarmonicFilter`,
  `Papers.arxiv_2211_07704.dualLoopFilter`, `Papers.arxiv_2211_07704.dualStarHarmonicFilter`,
  `Papers.arxiv_2211_07704.rank_starFilter`,
  `Papers.arxiv_2211_07704.primalNormComplementarity_of_rank_sum`,
  `Papers.arxiv_2211_07704.dualNormComplementarity_of_rank_sum`,
  `Papers.arxiv_2211_07704.gramEigenvalues_tetrahedronMesh_starMatrix`,
  `Papers.arxiv_2211_07704.gramEigenvalues_octahedronMesh_starMatrix`,
  `Papers.arxiv_2211_07704.octahedronMesh_starFilter_ranks`.

## Source correspondence

- `\label{sec:filtered_LS_bases}` (`LapFiltersTAP.tex`, lines 684–811):
  - `\label{eq:svd}`, `\label{eq:svdX}`: `gramEigenvalues`,
    `filteredSingularDiag`, `filteredGram`, `filteredGram_mul_filteredGram`.
  - `\label{eq:filtered1}`, `\label{eq:orthdiffLambda}`:
    `filteredLoopStar` and its orthogonality/band/rank theorems.
  - `\label{eq:normLS1}`, `\label{propertiesfirst}`–`\label{propertieslast}`
    : `normalizedEFIE`, `primalNormStar`, `primalNormLoop`, `dualNormStar`, `dualNormLoop`.
- `\label{sec:projector_filters}` (`LapFiltersTAP.tex`, lines 812–955) and
  `\label{app:complementarity}` (`LapFiltersTAP.tex`, lines 1396–1429):
  - `\label{eq:defLamH}`, `\label{eq:proj1}`–`\label{eq:proj4}`,
    `\label{eq:lasteq}`: `starFilter`, `primalLoopHarmonicFilter`, `dualLoopFilter`,
    `dualStarHarmonicFilter`, `primalNormStarFilter`, `primalNormLoopHarmonicFilter`,
    `dualNormLoopFilter`, `dualNormStarHarmonicFilter`,
    `primalNormComplementarity_of_rank_sum`, `dualNormComplementarity_of_rank_sum`.

## Formalization Notes

None. Note on 1-based vs 0-based indexing: in `\label{eq:def_L}`, indices run `1 ≤ i ≤ N_x` and the
tail condition `i > N_x - n` retains the last `n` diagonal entries `i ∈ {N_x - n + 1, ..., N_x}`.
On 0-based `i : Fin N_x`, the identical `n`-element tail set is `N_x - n ≤ i.val` (equivalently
`N_x ≤ i.val + n`). Note also that in the multi-line display after `\label{eq:proj4}`
(lines 881–884), the intermediate RHS writes subscript `n` on `P_m^Σ`'s expansion instead of `m`,
and in `\label{eq:passagesmin}` (lines 731–734) the intermediate steps write `L_{X, n}` in place of
`L_{X, n}^2`; both endpoint identities hold unconditionally (`filteredGram_mul_filteredGram`,
`starFilter_mul_primalLoopHarmonicFilter_of_ortho`).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2211_07704

/-! ### 1. SVD-truncated filtered Gram / Laplacian operators -/

section FilteredGram

variable {N N_x : ℕ}

/-- Symmetry/Hermitian witness `(Xᵀ * X).IsHermitian` for any real rectangular matrix `X`. -/
lemma isHermitian_gram (X : Matrix (Fin N) (Fin N_x) ℝ) : (Xᵀ * X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private noncomputable def finEigenEquiv (k : ℕ) : Fin k ≃ Fin k :=
  (finCongr (Fintype.card_fin k)).symm.trans (Fintype.equivOfCardEq (Fintype.card_fin _))

/-- Orthogonal eigenvector matrix `V_X ∈ O(N_x)` diagonalizing `Xᵀ * X` with columns ordered so
that the diagonal entries `gramEigenvalues X` are in nonincreasing (`Antitone`) order. -/
noncomputable def gramEigenUnitary (X : Matrix (Fin N) (Fin N_x) ℝ) :
    Matrix (Fin N_x) (Fin N_x) ℝ :=
  ((isHermitian_gram X).eigenvectorUnitary : Matrix (Fin N_x) (Fin N_x) ℝ).submatrix
    (Equiv.refl _) (finEigenEquiv N_x)

theorem gramEigenUnitary_def (X : Matrix (Fin N) (Fin N_x) ℝ) :
    gramEigenUnitary X =
      ((isHermitian_gram X).eigenvectorUnitary : Matrix (Fin N_x) (Fin N_x) ℝ).submatrix
        (Equiv.refl _)
        ((finCongr (Fintype.card_fin N_x)).symm.trans
          (Fintype.equivOfCardEq (Fintype.card_fin _))) := by rfl

/-- Ordered Gram eigenvalues `σ_{X, i}^2 ≥ 0` of `Xᵀ * X` on `Fin N_x` in nonincreasing
(`Antitone`) order. -/
noncomputable def gramEigenvalues (X : Matrix (Fin N) (Fin N_x) ℝ) (i : Fin N_x) : ℝ :=
  (isHermitian_gram X).eigenvalues₀ ((finCongr (Fintype.card_fin N_x)).symm i)

theorem gramEigenvalues_def (X : Matrix (Fin N) (Fin N_x) ℝ) (i : Fin N_x) :
    gramEigenvalues X i =
      (isHermitian_gram X).eigenvalues₀ ((finCongr (Fintype.card_fin N_x)).symm i) := by rfl

private lemma gramEigenvalues_eq_eigenvalues_equiv (X : Matrix (Fin N) (Fin N_x) ℝ) (i : Fin N_x) :
    gramEigenvalues X i = (isHermitian_gram X).eigenvalues (finEigenEquiv N_x i) := by
  rw [gramEigenvalues_def, Matrix.IsHermitian.eigenvalues, finEigenEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- Nonincreasing (`Antitone`) ordering `i ≤ j → gramEigenvalues X j ≤ gramEigenvalues X i` of
`gramEigenvalues X`, matching the paper's decreasing singular-value convention. -/
theorem gramEigenvalues_antitone (X : Matrix (Fin N) (Fin N_x) ℝ) :
    Antitone (gramEigenvalues X) := by
  intro i j hij
  exact (isHermitian_gram X).eigenvalues₀_antitone hij

/-- Nonnegativity `0 ≤ gramEigenvalues X i` of the eigenvalues of `Xᵀ * X`. -/
theorem gramEigenvalues_nonneg (X : Matrix (Fin N) (Fin N_x) ℝ) (i : Fin N_x) :
    0 ≤ gramEigenvalues X i := by
  rw [gramEigenvalues_eq_eigenvalues_equiv]
  have hpsd : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact hpsd.eigenvalues_nonneg _

/-- Orthogonality `V_Xᵀ * V_X = 1` and `V_X * V_Xᵀ = 1` of `gramEigenUnitary X`. -/
theorem gramEigenUnitary_orthogonal (X : Matrix (Fin N) (Fin N_x) ℝ) :
    (gramEigenUnitary X)ᵀ * gramEigenUnitary X = 1 ∧
      gramEigenUnitary X * (gramEigenUnitary X)ᵀ = 1 := by
  let U : Matrix (Fin N_x) (Fin N_x) ℝ := (isHermitian_gram X).eigenvectorUnitary
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self (isHermitian_gram X).eigenvectorUnitary
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self (isHermitian_gram X).eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  refine ⟨?_, ?_⟩
  · change (U.submatrix (Equiv.refl _) (finEigenEquiv N_x))ᵀ *
        U.submatrix (Equiv.refl _) (finEigenEquiv N_x) = 1
    rw [Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv Uᵀ U _ (Equiv.refl _) _, h1, Matrix.submatrix_one_equiv]
  · change U.submatrix (Equiv.refl _) (finEigenEquiv N_x) *
        (U.submatrix (Equiv.refl _) (finEigenEquiv N_x))ᵀ = 1
    rw [Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv U Uᵀ _ (finEigenEquiv N_x) _, h2, Equiv.coe_refl,
      Matrix.submatrix_id_id]

@[simp, grind =]
theorem gramEigenUnitary_transpose_mul_self (X : Matrix (Fin N) (Fin N_x) ℝ) :
    (gramEigenUnitary X)ᵀ * gramEigenUnitary X = 1 :=
  (gramEigenUnitary_orthogonal X).1

@[simp, grind =]
theorem gramEigenUnitary_mul_transpose_self (X : Matrix (Fin N) (Fin N_x) ℝ) :
    gramEigenUnitary X * (gramEigenUnitary X)ᵀ = 1 :=
  (gramEigenUnitary_orthogonal X).2

/-- Spectral decomposition `Xᵀ * X = V_X * diagonal (gramEigenvalues X) * V_Xᵀ`. -/
theorem gram_eq_spectral (X : Matrix (Fin N) (Fin N_x) ℝ) :
    Xᵀ * X = gramEigenUnitary X * Matrix.diagonal (gramEigenvalues X) * (gramEigenUnitary X)ᵀ := by
  let U : Matrix (Fin N_x) (Fin N_x) ℝ := (isHermitian_gram X).eigenvectorUnitary
  have hspec : Xᵀ * X = U * Matrix.diagonal (isHermitian_gram X).eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using (isHermitian_gram X).spectral_theorem
  have hdiag : Matrix.diagonal (gramEigenvalues X) =
      (Matrix.diagonal (isHermitian_gram X).eigenvalues).submatrix
        (finEigenEquiv N_x) (finEigenEquiv N_x) := by
    ext i j
    simp [Matrix.diagonal_apply, (finEigenEquiv N_x).injective.eq_iff,
      gramEigenvalues_eq_eigenvalues_equiv]
  change Xᵀ * X = U.submatrix (Equiv.refl _) (finEigenEquiv N_x) *
      Matrix.diagonal (gramEigenvalues X) * (U.submatrix (Equiv.refl _) (finEigenEquiv N_x))ᵀ
  rw [hdiag, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv U _ _ (finEigenEquiv N_x) _,
    Matrix.submatrix_mul_equiv _ Uᵀ _ (finEigenEquiv N_x) _, Equiv.coe_refl,
    Matrix.submatrix_id_id, ← hspec]

/-- Uniqueness of nonincreasing Gram eigenvalues: if `Xᵀ * X = V * diagonal d * Vᵀ` for an
orthogonal matrix `V` (`Vᵀ * V = 1`) and an `Antitone` vector `d : Fin N_x → ℝ`, then
`gramEigenvalues X = d`. -/
theorem gramEigenvalues_eq_of_orthogonal_diag (X : Matrix (Fin N) (Fin N_x) ℝ)
    {V : Matrix (Fin N_x) (Fin N_x) ℝ} (hVtV : Vᵀ * V = 1)
    {d : Fin N_x → ℝ} (hd : Antitone d)
    (hspec : Xᵀ * X = V * Matrix.diagonal d * Vᵀ) :
    gramEigenvalues X = d := by
  have hcp : (Xᵀ * X).charpoly = (Matrix.diagonal d).charpoly := by
    rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVtV, Matrix.one_mul]
  have hroots : (Xᵀ * X).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [hcp, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort_eig := (isHermitian_gram X).sort_roots_charpoly_eq_eigenvalues₀
  have hre : ((Xᵀ * X).charpoly.roots.map RCLike.re) = (Xᵀ * X).charpoly.roots := by simp
  rw [hre, hroots] at hsort_eig
  have hsort_d : (Multiset.map d Finset.univ.val).sort (· ≥ ·) = List.ofFn d := by
    rw [Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hd.sortedGE_ofFn
  have hlist_eq : List.ofFn (gramEigenvalues X) = List.ofFn (isHermitian_gram X).eigenvalues₀ := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
    simp [List.getElem_ofFn, gramEigenvalues_def]
  exact List.ofFn_inj.mp (hlist_eq.trans (hsort_eig.symm.trans hsort_d))

/-- Diagonal singular-value filter entries `[L_{X, n}]_{i, i}`: equal to
`σ_{X, i} = √(gramEigenvalues X i)` on the trailing `n` indices `N_x - n ≤ i.val` (matching the
1-based condition `i > N_x - n`), and `0` otherwise. -/
noncomputable def filteredSingularDiag (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) (i : Fin N_x) : ℝ :=
  if N_x - n ≤ (i : ℕ) then Real.sqrt (gramEigenvalues X i) else 0

theorem filteredSingularDiag_def (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) (i : Fin N_x) :
    filteredSingularDiag X n i =
      if N_x - n ≤ (i : ℕ) then Real.sqrt (gramEigenvalues X i) else 0 := by rfl

/-- Squared diagonal filter entries `[L_{X, n}^2]_{i, i}` equal `gramEigenvalues X i` when
`N_x - n ≤ i.val` and `0` otherwise. -/
theorem filteredSingularDiag_sq (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) (i : Fin N_x) :
    filteredSingularDiag X n i ^ 2 = if N_x - n ≤ (i : ℕ) then gramEigenvalues X i else 0 := by
  rw [filteredSingularDiag_def]
  split_ifs
  · exact Real.sq_sqrt (gramEigenvalues_nonneg X i)
  · ring

/-- Pointwise product law `L_{X, n}^2 * L_{X, m}^2 = (L_{X, min n m}^2)^2`. -/
theorem filteredSingularDiag_sq_mul (X : Matrix (Fin N) (Fin N_x) ℝ) (n m : ℕ) (i : Fin N_x) :
    filteredSingularDiag X n i ^ 2 * filteredSingularDiag X m i ^ 2 =
      (filteredSingularDiag X (min n m) i ^ 2) ^ 2 := by
  rw [filteredSingularDiag_sq, filteredSingularDiag_sq, filteredSingularDiag_sq]
  have hiff : (N_x - n ≤ (i : ℕ) ∧ N_x - m ≤ (i : ℕ)) ↔ N_x - min n m ≤ (i : ℕ) := by omega
  by_cases h : N_x - min n m ≤ (i : ℕ)
  · obtain ⟨hn, hm⟩ := hiff.mpr h
    rw [ite_eq_left hn, ite_eq_left hm, ite_eq_left h, sq]
  · rw [ite_eq_right h, zero_pow two_ne_zero]
    by_cases hn : N_x - n ≤ (i : ℕ)
    · have hm : ¬ N_x - m ≤ (i : ℕ) := fun hm' ↦ h (hiff.mp ⟨hn, hm'⟩)
      rw [ite_eq_right hm, mul_zero]
    · rw [ite_eq_right hn, zero_mul]

/-- Filtered Gram / graph-Laplacian matrix `(Xᵀ * X)_n := V_X * diagonal (L_{X, n}^2) * V_Xᵀ`. -/
noncomputable def filteredGram (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    Matrix (Fin N_x) (Fin N_x) ℝ :=
  gramEigenUnitary X * Matrix.diagonal (fun i ↦ filteredSingularDiag X n i ^ 2) *
    (gramEigenUnitary X)ᵀ

theorem filteredGram_def (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    filteredGram X n =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦ filteredSingularDiag X n i ^ 2) *
        (gramEigenUnitary X)ᵀ := by rfl

private lemma conj_gram_diag_eq {k : ℕ} (V : Matrix (Fin k) (Fin k) ℝ) {d₁ d₂ : Fin k → ℝ}
    (hd : ∀ i, d₁ i = d₂ i) :
    V * Matrix.diagonal d₁ * Vᵀ = V * Matrix.diagonal d₂ * Vᵀ := by
  rw [show d₁ = d₂ from funext hd]

/-- At `n = 0`, `filteredGram X 0 = 0`. -/
@[simp, grind =]
theorem filteredGram_zero (X : Matrix (Fin N) (Fin N_x) ℝ) : filteredGram X 0 = 0 := by
  rw [filteredGram_def]
  have hdiag : (fun i : Fin N_x ↦ filteredSingularDiag X 0 i ^ 2) = fun _ ↦ 0 := by
    funext i; rw [filteredSingularDiag_sq, Nat.sub_zero, ite_eq_right (not_le_of_gt i.isLt)]
  rw [hdiag, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- When `N_x ≤ n` (in particular at the unfiltered index `n = N_x`),
`filteredGram X n = Xᵀ * X`. -/
theorem filteredGram_of_le (X : Matrix (Fin N) (Fin N_x) ℝ) {n : ℕ} (hn : N_x ≤ n) :
    filteredGram X n = Xᵀ * X := by
  rw [filteredGram_def, gram_eq_spectral X]
  exact conj_gram_diag_eq (gramEigenUnitary X) fun i ↦ by
    rw [filteredSingularDiag_sq, Nat.sub_eq_zero_of_le hn, ite_eq_left (Nat.zero_le _)]

/-- Unfiltered recovery `(Xᵀ * X)_{N_x} = Xᵀ * X`. -/
@[simp, grind =]
theorem filteredGram_full (X : Matrix (Fin N) (Fin N_x) ℝ) : filteredGram X N_x = Xᵀ * X :=
  filteredGram_of_le X le_rfl

/-- Symmetry of `filteredGram X n`. -/
@[simp]
theorem filteredGram_transpose (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredGram X n)ᵀ = filteredGram X n := by
  rw [filteredGram_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `filteredGram X n`. -/
theorem filteredGram_posSemidef (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredGram X n).PosSemidef := by
  let L := gramEigenUnitary X * Matrix.diagonal (filteredSingularDiag X n)
  have heq : L * Lᴴ = filteredGram X n := by
    dsimp [L]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.diagonal_transpose, filteredGram_def]
    calc gramEigenUnitary X * Matrix.diagonal (filteredSingularDiag X n) *
          (Matrix.diagonal (filteredSingularDiag X n) * (gramEigenUnitary X)ᵀ)
        = gramEigenUnitary X * (Matrix.diagonal (filteredSingularDiag X n) *
            Matrix.diagonal (filteredSingularDiag X n)) * (gramEigenUnitary X)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = gramEigenUnitary X * Matrix.diagonal (fun i ↦ filteredSingularDiag X n i ^ 2) *
            (gramEigenUnitary X)ᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact conj_gram_diag_eq _ fun i ↦ (sq _).symm
  rw [← heq]
  exact Matrix.posSemidef_self_mul_conjTranspose L

private lemma conj_orthogonal_diag_mul {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hVtV : Vᵀ * V = 1) (d₁ d₂ : Fin k → ℝ) :
    (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Vᵀ := by
  calc (V * Matrix.diagonal d₁ * Vᵀ) * (V * Matrix.diagonal d₂ * Vᵀ)
      = V * Matrix.diagonal d₁ * (Vᵀ * V) * Matrix.diagonal d₂ * Vᵀ := by
          simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal d₁ * Matrix.diagonal d₂ * Vᵀ := by rw [hVtV, Matrix.mul_one]
    _ = V * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Vᵀ := by rw [Matrix.diagonal_mul_diagonal]

/-- Min-index product law for filtered Gram operators:
`(Xᵀ * X)_n * (Xᵀ * X)_m = ((Xᵀ * X)_{min n m}) ^ 2`. -/
theorem filteredGram_mul_filteredGram (X : Matrix (Fin N) (Fin N_x) ℝ) (n m : ℕ) :
    filteredGram X n * filteredGram X m =
      filteredGram X (min n m) * filteredGram X (min n m) := by
  rw [filteredGram_def, filteredGram_def, filteredGram_def,
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
  exact conj_gram_diag_eq _ fun i ↦ by rw [filteredSingularDiag_sq_mul, sq]

private lemma isMoorePenroseInverse_conj_orthogonal_diagonal {k : ℕ}
    {V : Matrix (Fin k) (Fin k) ℝ} (hVtV : Vᵀ * V = 1) (d : Fin k → ℝ) :
    Matrix.IsMoorePenroseInverse (V * Matrix.diagonal d * Vᵀ)
      (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ) := by
  have h1 : (V * Matrix.diagonal d * Vᵀ) * (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ) *
      (V * Matrix.diagonal d * Vᵀ) = V * Matrix.diagonal d * Vᵀ := by
    rw [conj_orthogonal_diag_mul hVtV d fun i ↦ (d i)⁻¹,
      conj_orthogonal_diag_mul hVtV (fun i ↦ d i * (d i)⁻¹) d]
    exact conj_gram_diag_eq V fun i ↦ by by_cases hi : d i = 0 <;> simp [hi, mul_inv_cancel₀]
  have h2 : (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ) * (V * Matrix.diagonal d * Vᵀ) *
      (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ) =
      V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ := by
    rw [conj_orthogonal_diag_mul hVtV (fun i ↦ (d i)⁻¹) d,
      conj_orthogonal_diag_mul hVtV (fun i ↦ (d i)⁻¹ * d i) fun i ↦ (d i)⁻¹]
    exact conj_gram_diag_eq V fun i ↦ by by_cases hi : d i = 0 <;> simp [hi, inv_mul_cancel₀]
  have h3 : ((V * Matrix.diagonal d * Vᵀ) *
      (V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ)).IsHermitian := by
    rw [conj_orthogonal_diag_mul hVtV, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have h4 : ((V * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Vᵀ) *
      (V * Matrix.diagonal d * Vᵀ)).IsHermitian := by
    rw [conj_orthogonal_diag_mul hVtV, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  exact ⟨h1, h2, h3, h4⟩

/-- Closed-form spectral Moore–Penrose pseudoinverse of `Xᵀ * X`:
`(Xᵀ * X)⁺ = V_X * diagonal (gramEigenvalues X)⁻¹ * V_Xᵀ`. -/
theorem pinv_gram_eq_spectral (X : Matrix (Fin N) (Fin N_x) ℝ) :
    (Xᵀ * X).pinv =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦ (gramEigenvalues X i)⁻¹) *
        (gramEigenUnitary X)ᵀ := by
  rw [gram_eq_spectral X]
  exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_conj_orthogonal_diagonal
      (gramEigenUnitary_transpose_mul_self X) (gramEigenvalues X))).symm

/-- Closed-form spectral Moore–Penrose pseudoinverse of `filteredGram X n`:
`((Xᵀ * X)_n)⁺ = V_X * diagonal ((L_{X, n}^2)⁻¹) * V_Xᵀ`. -/
theorem pinv_filteredGram (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredGram X n).pinv =
      gramEigenUnitary X * Matrix.diagonal (fun i ↦ (filteredSingularDiag X n i ^ 2)⁻¹) *
        (gramEigenUnitary X)ᵀ := by
  rw [filteredGram_def]
  exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_conj_orthogonal_diagonal
      (gramEigenUnitary_transpose_mul_self X)
      (fun i ↦ filteredSingularDiag X n i ^ 2))).symm

/-- Symmetry of `(filteredGram X n).pinv`. -/
@[simp]
theorem pinv_filteredGram_transpose (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredGram X n).pinvᵀ = (filteredGram X n).pinv := by
  rw [pinv_filteredGram, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Commutation and absorption `(Xᵀ * X)⁺ * (Xᵀ * X) * (Xᵀ * X)_n = (Xᵀ * X)_n`. -/
theorem pinv_gram_mul_gram_mul_filteredGram (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (Xᵀ * X).pinv * (Xᵀ * X) * filteredGram X n = filteredGram X n := by
  conv_lhs => rw [pinv_gram_eq_spectral X, gram_eq_spectral X, filteredGram_def]
  rw [conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X), filteredGram_def]
  exact conj_gram_diag_eq _ fun i ↦ by
    rw [filteredSingularDiag_sq]
    split_ifs with h
    · by_cases hi : gramEigenvalues X i = 0
      · simp [hi]
      · rw [inv_mul_cancel₀ hi, one_mul]
    · simp

/-- Commutation `(Xᵀ * X)_m * (Xᵀ * X)⁺ = (Xᵀ * X)⁺ * (Xᵀ * X)_m`. -/
theorem filteredGram_mul_pinv_gram (X : Matrix (Fin N) (Fin N_x) ℝ) (m : ℕ) :
    filteredGram X m * (Xᵀ * X).pinv = (Xᵀ * X).pinv * filteredGram X m := by
  rw [filteredGram_def, pinv_gram_eq_spectral X,
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
  exact conj_gram_diag_eq _ fun i ↦ mul_comm _ _

/-- Absorption `((Xᵀ * X)_m)⁺ * (Xᵀ * X) * ((Xᵀ * X)_n)⁺ = ((Xᵀ * X)_{min m n})⁺`. -/
theorem pinv_filteredGram_mul_gram_mul_pinv_filteredGram
    (X : Matrix (Fin N) (Fin N_x) ℝ) (m n : ℕ) :
    (filteredGram X m).pinv * (Xᵀ * X) * (filteredGram X n).pinv =
      (filteredGram X (min m n)).pinv := by
  rw [pinv_filteredGram, gram_eq_spectral X, pinv_filteredGram, pinv_filteredGram,
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
  refine conj_gram_diag_eq _ fun i ↦ ?_
  rw [filteredSingularDiag_sq, filteredSingularDiag_sq, filteredSingularDiag_sq]
  have hiff : (N_x - m ≤ (i : ℕ) ∧ N_x - n ≤ (i : ℕ)) ↔ N_x - min m n ≤ (i : ℕ) := by omega
  by_cases h : N_x - min m n ≤ (i : ℕ)
  · obtain ⟨hm, hn⟩ := hiff.mpr h
    rw [ite_eq_left hm, ite_eq_left hn, ite_eq_left h]
    by_cases hi : gramEigenvalues X i = 0
    · simp [hi]
    · rw [inv_mul_cancel₀ hi, one_mul]
  · rw [ite_eq_right h, inv_zero]
    by_cases hm : N_x - m ≤ (i : ℕ)
    · have hn : ¬ N_x - n ≤ (i : ℕ) := fun hn' ↦ h (hiff.mp ⟨hm, hn'⟩)
      rw [ite_eq_right hn, inv_zero, mul_zero]
    · rw [ite_eq_right hm, inv_zero, zero_mul, zero_mul]

/-- Exact absorption `((Xᵀ * X)_n)⁺ * (Xᵀ * X)_n * (Xᵀ * X)⁺ = ((Xᵀ * X)_n)⁺`. -/
theorem pinv_filteredGram_mul_filteredGram_mul_pinv_gram (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredGram X n).pinv * filteredGram X n * (Xᵀ * X).pinv = (filteredGram X n).pinv := by
  rw [pinv_filteredGram, filteredGram_def, pinv_gram_eq_spectral X,
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
    conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
  refine conj_gram_diag_eq _ fun i ↦ ?_
  rw [filteredSingularDiag_sq]
  split_ifs with h
  · by_cases hi : gramEigenvalues X i = 0
    · simp [hi]
    · rw [inv_mul_cancel₀ hi, one_mul]
  · simp

/-- Eigenbasis independence of `filteredGram X n` across any spectral gap: for any orthogonal matrix
`V` (`Vᵀ * V = 1`, `V * Vᵀ = 1`) and `Antitone` vector `d : Fin N_x → ℝ` diagonalizing `Xᵀ * X`
whose leading `N_x - n` entries are distinct from its trailing `n` entries, `filteredGram X n`
agrees with `V * diagonal (if N_x - n ≤ i then d i else 0) * Vᵀ`. -/
theorem filteredGram_eq_of_orthogonal_diag_of_gap (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ)
    {V : Matrix (Fin N_x) (Fin N_x) ℝ} (hVtV : Vᵀ * V = 1) (hVVt : V * Vᵀ = 1)
    {d : Fin N_x → ℝ} (hd : Antitone d)
    (hspec : Xᵀ * X = V * Matrix.diagonal d * Vᵀ)
    (hgap : ∀ i j : Fin N_x, (i : ℕ) < N_x - n → N_x - n ≤ (j : ℕ) → d i ≠ d j) :
    filteredGram X n =
      V * Matrix.diagonal (fun i : Fin N_x ↦ if N_x - n ≤ (i : ℕ) then d i else 0) * Vᵀ := by
  have hdeq : gramEigenvalues X = d := gramEigenvalues_eq_of_orthogonal_diag X hVtV hd hspec
  let W : Matrix (Fin N_x) (Fin N_x) ℝ := Vᵀ * gramEigenUnitary X
  have hVW : V * W = gramEigenUnitary X := by
    dsimp [W]; rw [← Matrix.mul_assoc, hVVt, Matrix.one_mul]
  have hcomm_full : Matrix.diagonal d * W = W * Matrix.diagonal d := by
    calc Matrix.diagonal d * W
        = (Vᵀ * V) * Matrix.diagonal d * (Vᵀ * gramEigenUnitary X) := by
            rw [hVtV, Matrix.one_mul]
      _ = Vᵀ * (V * Matrix.diagonal d * Vᵀ) * gramEigenUnitary X := by
            simp only [Matrix.mul_assoc]
      _ = Vᵀ * (gramEigenUnitary X * Matrix.diagonal d * (gramEigenUnitary X)ᵀ) *
            gramEigenUnitary X := by rw [← hspec, gram_eq_spectral X, hdeq]
      _ = W * Matrix.diagonal d * ((gramEigenUnitary X)ᵀ * gramEigenUnitary X) := by
            simp only [W, Matrix.mul_assoc]
      _ = W * Matrix.diagonal d := by rw [gramEigenUnitary_transpose_mul_self, Matrix.mul_one]
  have hent : ∀ i j : Fin N_x, (d i - d j) * W i j = 0 := fun i j ↦ by
    have hij := congrArg (fun M ↦ M i j) hcomm_full
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    linarith
  let dt : Fin N_x → ℝ := fun i ↦ if N_x - n ≤ (i : ℕ) then d i else 0
  have hcomm_trunc : Matrix.diagonal dt * W = W * Matrix.diagonal dt := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp [dt]
    by_cases hi : N_x - n ≤ (i : ℕ) <;> by_cases hj : N_x - n ≤ (j : ℕ)
    · rw [ite_eq_left hi, ite_eq_left hj]; linarith [hent i j]
    · have hw0 := (mul_eq_zero.mp (hent i j)).resolve_left
        (sub_ne_zero.mpr (hgap j i (lt_of_not_ge hj) hi).symm)
      simp [hi, hj, hw0]
    · have hw0 := (mul_eq_zero.mp (hent i j)).resolve_left
        (sub_ne_zero.mpr (hgap i j (lt_of_not_ge hi) hj))
      simp [hi, hj, hw0]
    · simp [hi, hj]
  have hsq_eq : (fun i : Fin N_x ↦ filteredSingularDiag X n i ^ 2) = dt := by
    funext i; rw [filteredSingularDiag_sq, hdeq]
  rw [filteredGram_def, hsq_eq]
  calc gramEigenUnitary X * Matrix.diagonal dt * (gramEigenUnitary X)ᵀ
      = (V * W) * Matrix.diagonal dt * (gramEigenUnitary X)ᵀ := by rw [hVW]
    _ = V * (W * Matrix.diagonal dt) * (gramEigenUnitary X)ᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal dt * W) * (gramEigenUnitary X)ᵀ := by rw [← hcomm_trunc]
    _ = V * Matrix.diagonal dt * (W * (gramEigenUnitary X)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal dt * Vᵀ := by
          have hW : W * (gramEigenUnitary X)ᵀ = Vᵀ := by
            dsimp [W]
            rw [Matrix.mul_assoc, gramEigenUnitary_mul_transpose_self, Matrix.mul_one]
          rw [hW]

private lemma rank_conj_gramEigenUnitary (X : Matrix (Fin N) (Fin N_x) ℝ) (d : Fin N_x → ℝ) :
    (gramEigenUnitary X * Matrix.diagonal d * (gramEigenUnitary X)ᵀ).rank =
      (Finset.univ.filter (fun i : Fin N_x ↦ d i ≠ 0)).card := by
  let U := gramEigenUnitary X
  have hle1 : (U * Matrix.diagonal d * Uᵀ).rank ≤ (Matrix.diagonal d).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : (Matrix.diagonal d).rank ≤ (U * Matrix.diagonal d * Uᵀ).rank := by
    have hid : Matrix.diagonal d = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by
      calc Matrix.diagonal d
          = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
              rw [gramEigenUnitary_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hid]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [le_antisymm hle1 hle2, Matrix.rank_diagonal]
  classical
  exact Fintype.card_subtype (fun i : Fin N_x ↦ d i ≠ 0)

/-- Exact rank formula for `filteredGram X n`: since `gramEigenvalues X` is nonincreasing and
nonnegative, its `X.rank` strictly positive entries occupy `0 ≤ i.val < X.rank`, so retaining
`N_x - n ≤ i.val` leaves `X.rank - (N_x - n)` nonzero modes. -/
theorem rank_filteredGram (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredGram X n).rank = X.rank - (N_x - n) := by
  classical
  let S : Finset (Fin N_x) := Finset.univ.filter (fun i : Fin N_x ↦ gramEigenvalues X i ≠ 0)
  have hS_card : S.card = X.rank := by
    have h1 := rank_conj_gramEigenUnitary X (gramEigenvalues X)
    rw [← gram_eq_spectral X, Matrix.rank_transpose_mul_self] at h1
    exact h1.symm
  have hS_le : S.card ≤ N_x :=
    (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
  have hS_down : ∀ i j : Fin N_x, i ≤ j → j ∈ S → i ∈ S := by
    intro i j hij hj
    rw [Finset.mem_filter] at hj ⊢
    have hj_pos : 0 < gramEigenvalues X j :=
      lt_of_le_of_ne (gramEigenvalues_nonneg X j) hj.2.symm
    exact ⟨Finset.mem_univ i, (lt_of_lt_of_le hj_pos (gramEigenvalues_antitone X hij)).ne'⟩
  have hS_sub : S ⊆ Finset.univ.filter (fun i : Fin N_x ↦ (i : ℕ) < S.card) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    let T : Finset (Fin N_x) := Finset.univ.filter (fun j : Fin N_x ↦ (j : ℕ) ≤ (i : ℕ))
    have hTS : T ⊆ S := fun j hj ↦ hS_down j i (Finset.mem_filter.mp hj).2 hi
    have hT_card : T.card = (i : ℕ) + 1 := by
      have hbij : T = (Finset.range ((i : ℕ) + 1)).attach.image
          (fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) i.isLt⟩) := by
        ext j
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.1, Nat.lt_succ_of_le hj, Fin.ext rfl⟩,
          fun ⟨m, hm, hmj⟩ ↦ by subst hmj; dsimp; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
        Subtype.ext (Fin.mk.inj hab)), Finset.card_attach, Finset.card_range]
    have hle := Finset.card_le_card hTS
    omega
  have hinit_card : (Finset.univ.filter (fun i : Fin N_x ↦ (i : ℕ) < S.card)).card = S.card := by
    have hbij : Finset.univ.filter (fun i : Fin N_x ↦ (i : ℕ) < S.card) =
        (Finset.range S.card).attach.image
          (fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) hS_le⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨m, hm, hmj⟩ ↦ by subst hmj; exact hm⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
      Subtype.ext (Fin.mk.inj hab)), Finset.card_attach, Finset.card_range]
  have hS_eq : S = Finset.univ.filter (fun i : Fin N_x ↦ (i : ℕ) < X.rank) := by
    rw [← hS_card]
    exact Finset.eq_of_subset_of_card_le hS_sub (by rw [hinit_card])
  rw [filteredGram_def, rank_conj_gramEigenUnitary]
  have hfilt_eq : Finset.univ.filter (fun i : Fin N_x ↦ filteredSingularDiag X n i ^ 2 ≠ 0) =
      Finset.univ.filter (fun i : Fin N_x ↦ N_x - n ≤ (i : ℕ) ∧ (i : ℕ) < X.rank) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, filteredSingularDiag_sq]
    by_cases h : N_x - n ≤ (i : ℕ)
    · rw [ite_eq_left h]
      have hmem : gramEigenvalues X i ≠ 0 ↔ i ∈ S := by simp [S]
      rw [hmem, hS_eq]; simp [h]
    · simp [h]
  rw [hfilt_eq]
  have hico : Finset.univ.filter (fun i : Fin N_x ↦ N_x - n ≤ (i : ℕ) ∧ (i : ℕ) < X.rank) =
      (Finset.Ico (N_x - n) X.rank).attach.image
        (fun m ↦ ⟨m.1, lt_of_lt_of_le (Finset.mem_Ico.mp m.2).2 (hS_card ▸ hS_le)⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨m, hm, hmj⟩ ↦ by subst hmj; exact hm⟩
  rw [hico, Finset.card_image_of_injective _ (fun a b hab ↦
    Subtype.ext (Fin.mk.inj hab)), Finset.card_attach, Nat.card_Ico]

end FilteredGram

/-! ### 2. Standard filtered Loop–Star matrices and disjoint-band orthogonality -/

section FilteredLoopStar

variable {N N_x N_y : ℕ}

/-- Filtered Loop-to-RWG or Star-to-RWG transformation matrix
`X_n := X * (Xᵀ * X)⁺ * (Xᵀ * X)_n`. -/
noncomputable def filteredLoopStar (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N_x) ℝ :=
  X * (Xᵀ * X).pinv * filteredGram X n

theorem filteredLoopStar_def (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    filteredLoopStar X n = X * (Xᵀ * X).pinv * filteredGram X n := by rfl

/-- At `n = 0`, `filteredLoopStar X 0 = 0`. -/
@[simp, grind =]
theorem filteredLoopStar_zero (X : Matrix (Fin N) (Fin N_x) ℝ) : filteredLoopStar X 0 = 0 := by
  rw [filteredLoopStar_def, filteredGram_zero, Matrix.mul_zero]

/-- Unfiltered recovery `X_{N_x} = X` when `n = N_x` (and generally when `N_x ≤ n`). -/
theorem filteredLoopStar_of_le (X : Matrix (Fin N) (Fin N_x) ℝ) {n : ℕ} (hn : N_x ≤ n) :
    filteredLoopStar X n = X := by
  rw [filteredLoopStar_def, filteredGram_of_le X hn]
  have h := Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose X
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  calc X * (Xᵀ * X).pinv * (Xᵀ * X)
      = (X * (Xᵀ * X).pinv * Xᵀ) * X := by simp only [Matrix.mul_assoc]
    _ = X * X.pinv * X := by rw [h]
    _ = X := Matrix.mul_pinv_mul_self X

@[simp, grind =]
theorem filteredLoopStar_full (X : Matrix (Fin N) (Fin N_x) ℝ) : filteredLoopStar X N_x = X :=
  filteredLoopStar_of_le X le_rfl

private lemma pinv_gram_transpose {k : ℕ} (A : Matrix (Fin N) (Fin k) ℝ) :
    (Aᵀ * A).pinvᵀ = (Aᵀ * A).pinv := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.pinv_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Mutual coefficient-orthogonality `(Y_n)ᵀ * X_m = 0` for all `n, m` whenever `Yᵀ * X = 0`. -/
theorem filteredLoopStar_transpose_mul_of_ortho {Y : Matrix (Fin N) (Fin N_y) ℝ}
    {X : Matrix (Fin N) (Fin N_x) ℝ} (hortho : Yᵀ * X = 0) (n m : ℕ) :
    (filteredLoopStar Y n)ᵀ * filteredLoopStar X m = 0 := by
  rw [filteredLoopStar_def, filteredLoopStar_def, Matrix.transpose_mul, Matrix.transpose_mul,
    filteredGram_transpose, pinv_gram_transpose Y]
  calc filteredGram Y n * ((Yᵀ * Y).pinv * Yᵀ) * (X * (Xᵀ * X).pinv * filteredGram X m)
      = filteredGram Y n * (Yᵀ * Y).pinv * ((Yᵀ * X) * ((Xᵀ * X).pinv * filteredGram X m)) := by
          simp only [Matrix.mul_assoc]
    _ = filteredGram Y n * (Yᵀ * Y).pinv *
          ((0 : Matrix (Fin N_y) (Fin N_x) ℝ) * ((Xᵀ * X).pinv * filteredGram X m)) := by
          rw [hortho]
    _ = 0 := by rw [Matrix.zero_mul, Matrix.mul_zero]

private lemma filteredLoopStar_transpose_mul_reduce (X : Matrix (Fin N) (Fin N_x) ℝ)
    (a b : ℕ) :
    (filteredLoopStar X a)ᵀ * filteredLoopStar X b =
      (Xᵀ * X).pinv * (filteredGram X a * filteredGram X b) := by
  have hsym : (Xᵀ * X) * (Xᵀ * X).pinv = (Xᵀ * X).pinv * (Xᵀ * X) := by
    rw [pinv_gram_eq_spectral X, gram_eq_spectral X,
      conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
      conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
    exact conj_gram_diag_eq _ fun i ↦ mul_comm _ _
  rw [filteredLoopStar_def, filteredLoopStar_def, Matrix.transpose_mul, Matrix.transpose_mul,
    filteredGram_transpose, pinv_gram_transpose X]
  have hassoc :
      filteredGram X a * ((Xᵀ * X).pinv * Xᵀ) * (X * (Xᵀ * X).pinv * filteredGram X b) =
        (filteredGram X a * (Xᵀ * X).pinv) * ((Xᵀ * X) * (Xᵀ * X).pinv * filteredGram X b) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hsym, pinv_gram_mul_gram_mul_filteredGram, filteredGram_mul_pinv_gram,
    Matrix.mul_assoc]

/-- Min-index Gram identity `(X_m)ᵀ * X_n = (X_{min n m})ᵀ * X_{min n m}`. -/
theorem filteredLoopStar_transpose_mul_self_min (X : Matrix (Fin N) (Fin N_x) ℝ) (m n : ℕ) :
    (filteredLoopStar X m)ᵀ * filteredLoopStar X n =
      (filteredLoopStar X (min n m))ᵀ * filteredLoopStar X (min n m) := by
  rw [filteredLoopStar_transpose_mul_reduce X m n,
    filteredLoopStar_transpose_mul_reduce X (min n m) (min n m),
    filteredGram_mul_filteredGram, min_comm]

/-- Disjoint-band orthogonality of filtered Loop or Star basis differences
`(X_m - X_n)ᵀ * (X_p - X_q) = 0` whenever `m ≤ n`, `n ≤ p`, and `p ≤ q`. -/
theorem filteredLoopStar_sub_transpose_mul_sub_eq_zero (X : Matrix (Fin N) (Fin N_x) ℝ)
    {m n p q : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) (hpq : p ≤ q) :
    (filteredLoopStar X m - filteredLoopStar X n)ᵀ *
      (filteredLoopStar X p - filteredLoopStar X q) = 0 := by
  have hmp : min p m = m := min_eq_right (hmn.trans hnp)
  have hmq : min q m = m := min_eq_right ((hmn.trans hnp).trans hpq)
  have hnp' : min p n = n := min_eq_right hnp
  have hnq : min q n = n := min_eq_right (hnp.trans hpq)
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    filteredLoopStar_transpose_mul_self_min X m p, hmp,
    filteredLoopStar_transpose_mul_self_min X m q, hmq, sub_self,
    filteredLoopStar_transpose_mul_self_min X n p, hnp',
    filteredLoopStar_transpose_mul_self_min X n q, hnq, sub_self, sub_self]

/-- Exact rank formula `(filteredLoopStar X n).rank = X.rank - (N_x - n)` for all `n : ℕ`. -/
theorem rank_filteredLoopStar (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    (filteredLoopStar X n).rank = X.rank - (N_x - n) := by
  have hle1 : (filteredLoopStar X n).rank ≤ (filteredGram X n).rank := by
    rw [filteredLoopStar_def]; exact Matrix.rank_mul_le_right _ _
  have hrec : Xᵀ * filteredLoopStar X n = filteredGram X n := by
    have hsym : (Xᵀ * X) * (Xᵀ * X).pinv = (Xᵀ * X).pinv * (Xᵀ * X) := by
      rw [pinv_gram_eq_spectral X, gram_eq_spectral X,
        conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
        conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
      exact conj_gram_diag_eq _ fun i ↦ mul_comm _ _
    calc Xᵀ * (X * (Xᵀ * X).pinv * filteredGram X n)
        = ((Xᵀ * X) * (Xᵀ * X).pinv) * filteredGram X n := by simp only [Matrix.mul_assoc]
      _ = (Xᵀ * X).pinv * (Xᵀ * X) * filteredGram X n := by rw [hsym]
      _ = filteredGram X n := pinv_gram_mul_gram_mul_filteredGram X n
  have hle2 : (filteredGram X n).rank ≤ (filteredLoopStar X n).rank := by
    rw [← hrec]; exact Matrix.rank_mul_le_right _ _
  rw [le_antisymm hle1 hle2, rank_filteredGram]

end FilteredLoopStar

/-! ### 3. Gram-normalized Loop–Star matrices for inhomogeneous meshes -/

section GramNormalizedLoopStar

variable {N N_S N_L : ℕ}

/-- Gram-normalized EFIE operator `T̃ := G^{-1/2} * T * G^{-1/2}`, using `CFC.sqrt G` mapped to
`ℂ` for real positive-definite RWG Gram matrix `G`. -/
noncomputable def normalizedEFIE (G : Matrix (Fin N) (Fin N) ℝ) (T : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  let Ginv2 : Matrix (Fin N) (Fin N) ℂ := ((CFC.sqrt G)⁻¹).map Complex.ofReal
  Ginv2 * T * Ginv2

theorem normalizedEFIE_def (G : Matrix (Fin N) (Fin N) ℝ) (T : Matrix (Fin N) (Fin N) ℂ) :
    normalizedEFIE G T =
      let Ginv2 : Matrix (Fin N) (Fin N) ℂ := ((CFC.sqrt G)⁻¹).map Complex.ofReal
      Ginv2 * T * Ginv2 := by rfl

/-- Additivity of `normalizedEFIE`: `T̃ = T̃_s + T̃_h` when `T = T_s + T_h`. -/
theorem normalizedEFIE_add (G : Matrix (Fin N) (Fin N) ℝ)
    (T_s T_h : Matrix (Fin N) (Fin N) ℂ) :
    normalizedEFIE G (T_s + T_h) = normalizedEFIE G T_s + normalizedEFIE G T_h := by
  rw [normalizedEFIE_def, normalizedEFIE_def, normalizedEFIE_def]
  simp only [Matrix.mul_add, Matrix.add_mul]

/-- Primal Gram-normalized Star matrix `Σ̃ := G^{-1/2} * Σ * G_p^{1/2}`. -/
noncomputable def primalNormStar (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) :
    Matrix (Fin N) (Fin N_S) ℝ :=
  (CFC.sqrt G)⁻¹ * Smat * CFC.sqrt G_p

theorem primalNormStar_def (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) :
    primalNormStar G Smat G_p = (CFC.sqrt G)⁻¹ * Smat * CFC.sqrt G_p := by rfl

/-- Primal Gram-normalized Loop matrix `Λ̃ := G^{1/2} * Λ * G_λ^{-1/2}`. -/
noncomputable def primalNormLoop (G : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) :
    Matrix (Fin N) (Fin N_L) ℝ :=
  CFC.sqrt G * Lmat * (CFC.sqrt G_lam)⁻¹

theorem primalNormLoop_def (G : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) :
    primalNormLoop G Lmat G_lam = CFC.sqrt G * Lmat * (CFC.sqrt G_lam)⁻¹ := by rfl

/-- Dual Gram-normalized Star matrix `Σ̃_d := 𝔾^{1/2} * Σ * 𝔾_{λ̃}^{-1/2}`. -/
noncomputable def dualNormStar (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Gd_lam : Matrix (Fin N_S) (Fin N_S) ℝ) :
    Matrix (Fin N) (Fin N_S) ℝ :=
  primalNormLoop Gd Smat Gd_lam

theorem dualNormStar_def (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Gd_lam : Matrix (Fin N_S) (Fin N_S) ℝ) :
    dualNormStar Gd Smat Gd_lam = primalNormLoop Gd Smat Gd_lam := by rfl

/-- Dual Gram-normalized Loop matrix `Λ̃_d := 𝔾^{-1/2} * Λ * 𝔾_{p̃}^{1/2}`. -/
noncomputable def dualNormLoop (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) :
    Matrix (Fin N) (Fin N_L) ℝ :=
  primalNormStar Gd Lmat Gd_p

theorem dualNormLoop_def (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) :
    dualNormLoop Gd Lmat Gd_p = primalNormStar Gd Lmat Gd_p := by rfl

/-- Primal Gram-normalized Loop–Star orthogonality `Λ̃ᵀ * Σ̃ = 0`. -/
theorem primalNormLoop_transpose_mul_primalNormStar
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0)
    (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) :
    (primalNormLoop G Lmat G_lam)ᵀ * primalNormStar G Smat G_p = 0 := by
  have hsym : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hG.posDef_cfc_sqrt.isHermitian.eq]
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  rw [primalNormLoop_def, primalNormStar_def, Matrix.transpose_mul, Matrix.transpose_mul, hsym]
  calc (CFC.sqrt G_lam)⁻¹ᵀ * (Lmatᵀ * CFC.sqrt G) * ((CFC.sqrt G)⁻¹ * Smat * CFC.sqrt G_p)
      = (CFC.sqrt G_lam)⁻¹ᵀ * Lmatᵀ * (CFC.sqrt G * (CFC.sqrt G)⁻¹) * Smat * CFC.sqrt G_p := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt G_lam)⁻¹ᵀ * (Lmatᵀ * Smat) * CFC.sqrt G_p := by
          rw [hG.cfc_sqrt_mul_inv_cfc_sqrt, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hortho', Matrix.mul_zero, Matrix.zero_mul]

/-- Dual Gram-normalized Star–Loop orthogonality `Σ̃_dᵀ * Λ̃_d = 0`. -/
theorem dualNormStar_transpose_mul_dualNormLoop
    {Gd : Matrix (Fin N) (Fin N) ℝ} (hGd : Gd.PosDef)
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    (hortho : Smatᵀ * Lmat = 0)
    (Gd_lam : Matrix (Fin N_S) (Fin N_S) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) :
    (dualNormStar Gd Smat Gd_lam)ᵀ * dualNormLoop Gd Lmat Gd_p = 0 := by
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  exact primalNormLoop_transpose_mul_primalNormStar hGd hortho' Gd_p Gd_lam

private lemma rank_mul_left_of_isUnit {l m : ℕ} {P : Matrix (Fin l) (Fin l) ℝ}
    (hP : IsUnit P) (A : Matrix (Fin l) (Fin m) ℝ) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsUnit Q) : (P * A * Q).rank = A.rank := by
  have h1 : (P * A * Q).rank ≤ A.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have h2 : A.rank ≤ (P * A * Q).rank := by
    have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
    have hA : A = P⁻¹ * (P * A * Q) * Q⁻¹ := by
      calc A = (P⁻¹ * P) * A * (Q * Q⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_nonsing_inv _ hQdet,
                Matrix.one_mul, Matrix.mul_one]
        _ = P⁻¹ * (P * A * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hA]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm h1 h2

/-- Rank preservation `rank(Σ̃) = rank(Σ)` when `G` and `G_p` are positive definite. -/
theorem rank_primalNormStar {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) {G_p : Matrix (Fin N_S) (Fin N_S) ℝ} (hGp : G_p.PosDef) :
    (primalNormStar G Smat G_p).rank = Smat.rank := by
  have h1 : IsUnit (CFC.sqrt G)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact (isUnit_iff_ne_zero.mpr hG.posDef_cfc_sqrt.det_pos.ne').ringInverse
  have h2 : IsUnit (CFC.sqrt G_p) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hGp.posDef_cfc_sqrt.det_pos.ne')
  exact rank_mul_left_of_isUnit h1 Smat h2

/-- Rank preservation `rank(Λ̃) = rank(Λ)` when `G` and `G_λ` are positive definite. -/
theorem rank_primalNormLoop {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    {G_lam : Matrix (Fin N_L) (Fin N_L) ℝ} (hGlam : G_lam.PosDef) :
    (primalNormLoop G Lmat G_lam).rank = Lmat.rank := by
  have h1 : IsUnit (CFC.sqrt G) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG.posDef_cfc_sqrt.det_pos.ne')
  have h2 : IsUnit (CFC.sqrt G_lam)⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
    exact (isUnit_iff_ne_zero.mpr hGlam.posDef_cfc_sqrt.det_pos.ne').ringInverse
  exact rank_mul_left_of_isUnit h1 Lmat h2

end GramNormalizedLoopStar

/-! ### 4. Quasi-Helmholtz Laplacian filters (standard and Gram-normalized) -/

section QuasiHelmholtzFilters

variable {N N_x N_S N_L : ℕ}

/-- Projector identity: replacing `X` with `filteredLoopStar X n` in `X * (Xᵀ * X)⁺ * Xᵀ` yields
`X * ((Xᵀ * X)_n)⁺ * Xᵀ`. -/
theorem filteredLoopStar_projector_eq (X : Matrix (Fin N) (Fin N_x) ℝ) (n : ℕ) :
    starProjector (filteredLoopStar X n) = X * (filteredGram X n).pinv * Xᵀ := by
  have hgram : (filteredLoopStar X n)ᵀ * filteredLoopStar X n =
      (Xᵀ * X).pinv * (filteredGram X n * filteredGram X n) :=
    filteredLoopStar_transpose_mul_reduce X n n
  have hgram_spec : (filteredLoopStar X n)ᵀ * filteredLoopStar X n =
      gramEigenUnitary X * Matrix.diagonal (fun i : Fin N_x ↦
        if N_x - n ≤ (i : ℕ) then gramEigenvalues X i else 0) * (gramEigenUnitary X)ᵀ := by
    rw [hgram, pinv_gram_eq_spectral X, filteredGram_def,
      conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
      conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
    refine conj_gram_diag_eq _ fun i ↦ ?_
    rw [filteredSingularDiag_sq]
    split_ifs with h
    · by_cases hi : gramEigenvalues X i = 0
      · simp [hi]
      · rw [← mul_assoc, inv_mul_cancel₀ hi, one_mul]
    · simp
  have hpinv_gram : ((filteredLoopStar X n)ᵀ * filteredLoopStar X n).pinv =
      (filteredGram X n).pinv := by
    rw [hgram_spec, pinv_filteredGram]
    have hmp := (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr
      (isMoorePenroseInverse_conj_orthogonal_diagonal
        (gramEigenUnitary_transpose_mul_self X) (fun i : Fin N_x ↦
          if N_x - n ≤ (i : ℕ) then gramEigenvalues X i else 0))).symm
    rw [hmp]
    exact conj_gram_diag_eq _ fun i ↦ by rw [filteredSingularDiag_sq]
  have hmid : (Xᵀ * X).pinv * filteredGram X n * (filteredGram X n).pinv * filteredGram X n *
      (Xᵀ * X).pinv = (filteredGram X n).pinv := by
    have h1 := pinv_filteredGram_mul_filteredGram_mul_pinv_gram X n
    have h2 : (filteredGram X n).pinv * filteredGram X n * (filteredGram X n).pinv =
        (filteredGram X n).pinv :=
      (Matrix.isMoorePenroseInverse_pinv (filteredGram X n)).isOuterInverse
    calc (Xᵀ * X).pinv * filteredGram X n * (filteredGram X n).pinv * filteredGram X n *
          (Xᵀ * X).pinv
        = (Xᵀ * X).pinv * ((filteredGram X n * (filteredGram X n).pinv) *
            filteredGram X n * (Xᵀ * X).pinv) := by simp only [Matrix.mul_assoc]
      _ = (Xᵀ * X).pinv * (filteredGram X n * (Xᵀ * X).pinv) := by
            rw [Matrix.mul_pinv_mul_self]
      _ = (filteredGram X n * (Xᵀ * X).pinv) * (Xᵀ * X).pinv := by
            rw [← Matrix.mul_assoc, ← filteredGram_mul_pinv_gram]
      _ = (filteredGram X n).pinv := by
            conv_rhs => rw [pinv_filteredGram]
            rw [pinv_gram_eq_spectral X, filteredGram_def,
              conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X),
              conj_orthogonal_diag_mul (gramEigenUnitary_transpose_mul_self X)]
            exact conj_gram_diag_eq _ fun i ↦ by
              rw [filteredSingularDiag_sq]
              split_ifs with h
              · by_cases hi : gramEigenvalues X i = 0
                · simp [hi]
                · field_simp [hi]
              · simp
  rw [starProjector_def, hpinv_gram, filteredLoopStar_def, Matrix.transpose_mul,
    Matrix.transpose_mul, filteredGram_transpose, pinv_gram_transpose X]
  calc X * (Xᵀ * X).pinv * filteredGram X n * (filteredGram X n).pinv *
        (filteredGram X n * ((Xᵀ * X).pinv * Xᵀ))
      = X * ((Xᵀ * X).pinv * filteredGram X n * (filteredGram X n).pinv * filteredGram X n *
          (Xᵀ * X).pinv) * Xᵀ := by simp only [Matrix.mul_assoc]
    _ = X * (filteredGram X n).pinv * Xᵀ := by rw [hmid]

/-- Primal Star Laplacian filter `P_n^Σ := Σ * ((Σᵀ * Σ)_n)⁺ * Σᵀ`. -/
noncomputable def starFilter (Smat : Matrix (Fin N) (Fin N_S) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Smat * (filteredGram Smat n).pinv * Smatᵀ

theorem starFilter_def (Smat : Matrix (Fin N) (Fin N_S) ℝ) (n : ℕ) :
    starFilter Smat n = Smat * (filteredGram Smat n).pinv * Smatᵀ := by rfl

/-- Primal Loop-plus-Harmonic Laplacian filter
`P_n^{ΛH} := Λ * ((Λᵀ * Λ)_n)⁺ * Λᵀ + I - P^Σ - ℙ^Λ`. -/
noncomputable def primalLoopHarmonicFilter (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Lmat * (filteredGram Lmat n).pinv * Lmatᵀ + harmonicProjector Smat Lmat

theorem primalLoopHarmonicFilter_def (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) :
    primalLoopHarmonicFilter Smat Lmat n =
      Lmat * (filteredGram Lmat n).pinv * Lmatᵀ + harmonicProjector Smat Lmat := by rfl

/-- Dual Loop Laplacian filter `ℙ_n^Λ := Λ * ((Λᵀ * Λ)_n)⁺ * Λᵀ`. -/
noncomputable def dualLoopFilter (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  starFilter Lmat n

theorem dualLoopFilter_def (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) :
    dualLoopFilter Lmat n = Lmat * (filteredGram Lmat n).pinv * Lmatᵀ := by rfl

/-- Dual Star-plus-Harmonic Laplacian filter
`ℙ_n^{ΣH} := Σ * ((Σᵀ * Σ)_n)⁺ * Σᵀ + I - ℙ^Λ - P^Σ`. -/
noncomputable def dualStarHarmonicFilter (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  starFilter Smat n + harmonicProjector Smat Lmat

theorem dualStarHarmonicFilter_def (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) :
    dualStarHarmonicFilter Smat Lmat n =
      starFilter Smat n + harmonicProjector Smat Lmat := by rfl

/-- Unfiltered convergence `P_{N_S}^Σ = P^Σ`. -/
@[simp, grind =]
theorem starFilter_full (Smat : Matrix (Fin N) (Fin N_S) ℝ) :
    starFilter Smat N_S = starProjector Smat := by
  rw [starFilter_def, filteredGram_full, ← starProjector_def]

/-- Unfiltered convergence `ℙ_{N_L}^Λ = ℙ^Λ`. -/
@[simp, grind =]
theorem dualLoopFilter_full (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualLoopFilter Lmat N_L = dualLoopProjector Lmat := by
  rw [dualLoopFilter_def, filteredGram_full, ← dualLoopProjector_def]

/-- Unfiltered convergence `P_{N_L}^{ΛH} = P^{ΛH}`. -/
@[simp, grind =]
theorem primalLoopHarmonicFilter_full (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    primalLoopHarmonicFilter Smat Lmat N_L = primalLoopHarmonicProjector Smat := by
  rw [primalLoopHarmonicFilter_def, filteredGram_full, ← dualLoopProjector_def,
    harmonicProjector_def, primalLoopHarmonicProjector_def]
  abel

/-- Unfiltered convergence `ℙ_{N_S}^{ΣH} = ℙ^{ΣH}`. -/
@[simp, grind =]
theorem dualStarHarmonicFilter_full (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) :
    dualStarHarmonicFilter Smat Lmat N_S = dualStarHarmonicProjector Lmat := by
  rw [dualStarHarmonicFilter_def, starFilter_full, harmonicProjector_def,
    dualStarHarmonicProjector_def]
  abel

/-- Symmetry of `starFilter`. -/
@[simp]
theorem starFilter_transpose (Smat : Matrix (Fin N) (Fin N_S) ℝ) (n : ℕ) :
    (starFilter Smat n)ᵀ = starFilter Smat n := by
  rw [starFilter_def, ← filteredLoopStar_projector_eq, starProjector_transpose]

/-- Positive semidefiniteness of `starFilter`. -/
theorem starFilter_posSemidef (Smat : Matrix (Fin N) (Fin N_S) ℝ) (n : ℕ) :
    (starFilter Smat n).PosSemidef := by
  rw [starFilter_def, ← filteredLoopStar_projector_eq]
  exact starProjector_posSemidef _

/-- Min-index product law for `starFilter`: `P_m^Σ * P_n^Σ = P_{min m n}^Σ`. -/
theorem starFilter_mul_starFilter (Smat : Matrix (Fin N) (Fin N_S) ℝ) (m n : ℕ) :
    starFilter Smat m * starFilter Smat n = starFilter Smat (min m n) := by
  rw [starFilter_def, starFilter_def, starFilter_def]
  calc (Smat * (filteredGram Smat m).pinv * Smatᵀ) *
        (Smat * (filteredGram Smat n).pinv * Smatᵀ)
      = Smat * ((filteredGram Smat m).pinv * (Smatᵀ * Smat) * (filteredGram Smat n).pinv) *
          Smatᵀ := by simp only [Matrix.mul_assoc]
    _ = Smat * (filteredGram Smat (min m n)).pinv * Smatᵀ := by
          rw [pinv_filteredGram_mul_gram_mul_pinv_filteredGram]

/-- Idempotency of `starFilter`: `P_n^Σ * P_n^Σ = P_n^Σ`. -/
@[simp, grind =]
theorem starFilter_mul_self (Smat : Matrix (Fin N) (Fin N_S) ℝ) (n : ℕ) :
    starFilter Smat n * starFilter Smat n = starFilter Smat n := by
  rw [starFilter_mul_starFilter, min_self]

/-- Idempotency of `dualLoopFilter`: `ℙ_n^Λ * ℙ_n^Λ = ℙ_n^Λ`. -/
@[simp, grind =]
theorem dualLoopFilter_mul_self (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (n : ℕ) :
    dualLoopFilter Lmat n * dualLoopFilter Lmat n = dualLoopFilter Lmat n :=
  starFilter_mul_self Lmat n

/-- Disjoint-band orthogonality `(P_m^Σ - P_n^Σ) * (P_p^Σ - P_q^Σ) = 0` for `m ≤ n ≤ p ≤ q`. -/
theorem starFilter_sub_mul_sub_eq_zero (Smat : Matrix (Fin N) (Fin N_S) ℝ)
    {m n p q : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) (hpq : p ≤ q) :
    (starFilter Smat m - starFilter Smat n) * (starFilter Smat p - starFilter Smat q) = 0 := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    starFilter_mul_starFilter, min_eq_left (hmn.trans hnp),
    starFilter_mul_starFilter, min_eq_left ((hmn.trans hnp).trans hpq), sub_self,
    starFilter_mul_starFilter, min_eq_left hnp,
    starFilter_mul_starFilter, min_eq_left (hnp.trans hpq), sub_self, sub_self]

/-- Disjoint-band orthogonality `(ℙ_m^Λ - ℙ_n^Λ) * (ℙ_p^Λ - ℙ_q^Λ) = 0` for `m ≤ n ≤ p ≤ q`. -/
theorem dualLoopFilter_sub_mul_sub_eq_zero (Lmat : Matrix (Fin N) (Fin N_L) ℝ)
    {m n p q : ℕ} (hmn : m ≤ n) (hnp : n ≤ p) (hpq : p ≤ q) :
    (dualLoopFilter Lmat m - dualLoopFilter Lmat n) *
      (dualLoopFilter Lmat p - dualLoopFilter Lmat q) = 0 :=
  starFilter_sub_mul_sub_eq_zero Lmat hmn hnp hpq

section OrthogonalFilters

variable {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}

/-- Cross-annihilation `P_m^Σ * ℙ_n^Λ = 0` under `Σᵀ * Λ = 0`. -/
theorem starFilter_mul_dualLoopFilter_of_ortho (hortho : Smatᵀ * Lmat = 0) (m n : ℕ) :
    starFilter Smat m * dualLoopFilter Lmat n = 0 := by
  rw [starFilter_def, dualLoopFilter_def]
  calc (Smat * (filteredGram Smat m).pinv * Smatᵀ) *
        (Lmat * (filteredGram Lmat n).pinv * Lmatᵀ)
      = Smat * (filteredGram Smat m).pinv * (Smatᵀ * Lmat) *
          (filteredGram Lmat n).pinv * Lmatᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hortho, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- Idempotency of `primalLoopHarmonicFilter`: `P_n^{ΛH} * P_n^{ΛH} = P_n^{ΛH}`. -/
theorem primalLoopHarmonicFilter_mul_self_of_ortho (hortho : Smatᵀ * Lmat = 0) (n : ℕ) :
    primalLoopHarmonicFilter Smat Lmat n * primalLoopHarmonicFilter Smat Lmat n =
      primalLoopHarmonicFilter Smat Lmat n := by
  have hLP : (Lmat * (filteredGram Lmat n).pinv * Lmatᵀ) * harmonicProjector Smat Lmat = 0 := by
    rw [Matrix.mul_assoc, loop_transpose_mul_harmonicProjector_of_ortho hortho, Matrix.mul_zero]
  have hPL : harmonicProjector Smat Lmat * (Lmat * (filteredGram Lmat n).pinv * Lmatᵀ) = 0 := by
    have htr := congrArg Matrix.transpose hLP
    rw [Matrix.transpose_mul, harmonicProjector_transpose, ← starFilter_def,
      starFilter_transpose, starFilter_def, Matrix.transpose_zero] at htr
    exact htr
  rw [primalLoopHarmonicFilter_def]
  have hidem := dualLoopFilter_mul_self Lmat n
  rw [dualLoopFilter_def] at hidem
  noncomm_ring [hidem, harmonicProjector_mul_self_of_ortho hortho, hLP, hPL]

/-- Idempotency of `dualStarHarmonicFilter`: `ℙ_n^{ΣH} * ℙ_n^{ΣH} = ℙ_n^{ΣH}`. -/
theorem dualStarHarmonicFilter_mul_self_of_ortho (hortho : Smatᵀ * Lmat = 0) (n : ℕ) :
    dualStarHarmonicFilter Smat Lmat n * dualStarHarmonicFilter Smat Lmat n =
      dualStarHarmonicFilter Smat Lmat n := by
  have hSP : starFilter Smat n * harmonicProjector Smat Lmat = 0 := by
    rw [starFilter_def, Matrix.mul_assoc, star_transpose_mul_harmonicProjector_of_ortho hortho,
      Matrix.mul_zero]
  have hPS : harmonicProjector Smat Lmat * starFilter Smat n = 0 := by
    have htr := congrArg Matrix.transpose hSP
    rwa [Matrix.transpose_mul, harmonicProjector_transpose, starFilter_transpose,
      Matrix.transpose_zero] at htr
  rw [dualStarHarmonicFilter_def]
  noncomm_ring [starFilter_mul_self Smat n, harmonicProjector_mul_self_of_ortho hortho, hSP, hPS]

/-- Mutual orthogonality `P_m^Σ * P_n^{ΛH} = 0` for all `m, n`. -/
theorem starFilter_mul_primalLoopHarmonicFilter_of_ortho (hortho : Smatᵀ * Lmat = 0) (m n : ℕ) :
    starFilter Smat m * primalLoopHarmonicFilter Smat Lmat n = 0 := by
  rw [primalLoopHarmonicFilter_def, ← dualLoopFilter_def, Matrix.mul_add,
    starFilter_mul_dualLoopFilter_of_ortho hortho, zero_add, starFilter_def, Matrix.mul_assoc,
    star_transpose_mul_harmonicProjector_of_ortho hortho, Matrix.mul_zero]

/-- Mutual orthogonality `ℙ_m^Λ * ℙ_n^{ΣH} = 0` for all `m, n`. -/
theorem dualLoopFilter_mul_dualStarHarmonicFilter_of_ortho (hortho : Smatᵀ * Lmat = 0) (m n : ℕ) :
    dualLoopFilter Lmat m * dualStarHarmonicFilter Smat Lmat n = 0 := by
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  have hDL : dualLoopFilter Lmat m * starFilter Smat n = 0 :=
    starFilter_mul_dualLoopFilter_of_ortho hortho' m n
  rw [dualStarHarmonicFilter_def, Matrix.mul_add, hDL, zero_add, dualLoopFilter_def,
    Matrix.mul_assoc, loop_transpose_mul_harmonicProjector_of_ortho hortho, Matrix.mul_zero]

/-- Difference cancellation `P_m^{ΛH} - P_n^{ΛH} = ℙ_m^Λ - ℙ_n^Λ`. -/
theorem primalLoopHarmonicFilter_sub_eq (m n : ℕ) :
    primalLoopHarmonicFilter Smat Lmat m - primalLoopHarmonicFilter Smat Lmat n =
      dualLoopFilter Lmat m - dualLoopFilter Lmat n := by
  rw [primalLoopHarmonicFilter_def, primalLoopHarmonicFilter_def, dualLoopFilter_def,
    dualLoopFilter_def, add_sub_add_right_eq_sub]

/-- Difference cancellation `ℙ_m^{ΣH} - ℙ_n^{ΣH} = P_m^Σ - P_n^Σ`. -/
theorem dualStarHarmonicFilter_sub_eq (m n : ℕ) :
    dualStarHarmonicFilter Smat Lmat m - dualStarHarmonicFilter Smat Lmat n =
      starFilter Smat m - starFilter Smat n := by
  rw [dualStarHarmonicFilter_def, dualStarHarmonicFilter_def, add_sub_add_right_eq_sub]

/-- Disjoint-band orthogonality `(P_m^{ΛH} - P_n^{ΛH}) * (P_p^{ΛH} - P_q^{ΛH}) = 0` for
`m ≤ n ≤ p ≤ q`. -/
theorem primalLoopHarmonicFilter_sub_mul_sub_eq_zero {m n p q : ℕ}
    (hmn : m ≤ n) (hnp : n ≤ p) (hpq : p ≤ q) :
    (primalLoopHarmonicFilter Smat Lmat m - primalLoopHarmonicFilter Smat Lmat n) *
      (primalLoopHarmonicFilter Smat Lmat p - primalLoopHarmonicFilter Smat Lmat q) = 0 := by
  rw [primalLoopHarmonicFilter_sub_eq, primalLoopHarmonicFilter_sub_eq]
  exact dualLoopFilter_sub_mul_sub_eq_zero Lmat hmn hnp hpq

/-- Disjoint-band orthogonality `(ℙ_m^{ΣH} - ℙ_n^{ΣH}) * (ℙ_p^{ΣH} - ℙ_q^{ΣH}) = 0` for
`m ≤ n ≤ p ≤ q`. -/
theorem dualStarHarmonicFilter_sub_mul_sub_eq_zero {m n p q : ℕ}
    (hmn : m ≤ n) (hnp : n ≤ p) (hpq : p ≤ q) :
    (dualStarHarmonicFilter Smat Lmat m - dualStarHarmonicFilter Smat Lmat n) *
      (dualStarHarmonicFilter Smat Lmat p - dualStarHarmonicFilter Smat Lmat q) = 0 := by
  rw [dualStarHarmonicFilter_sub_eq, dualStarHarmonicFilter_sub_eq]
  exact starFilter_sub_mul_sub_eq_zero Smat hmn hnp hpq

end OrthogonalFilters

/-! ### 5. Normalized quasi-Helmholtz projectors, Appendix A complementarity, and mesh instances -/

/-- Primal normalized Star projector `P̃^Σ := Σ̃ * (Σ̃ᵀ * Σ̃)⁺ * Σ̃ᵀ`. -/
noncomputable def primalNormStarProjector (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  starProjector (primalNormStar G Smat G_p)

theorem primalNormStarProjector_def (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) :
    primalNormStarProjector G Smat G_p = starProjector (primalNormStar G Smat G_p) := by rfl

/-- Primal normalized Loop projector `P̃^Λ := Λ̃ * (Λ̃ᵀ * Λ̃)⁺ * Λ̃ᵀ`. -/
noncomputable def primalNormLoopProjector (G : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dualLoopProjector (primalNormLoop G Lmat G_lam)

theorem primalNormLoopProjector_def (G : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) :
    primalNormLoopProjector G Lmat G_lam = dualLoopProjector (primalNormLoop G Lmat G_lam) := by rfl

/-- Simply-connected complementarity theorem for primal Gram-normalized projectors: when
`G, G_p, G_λ`
are positive definite, `Σᵀ * Λ = 0`, and `Λ.rank + Σ.rank = N`, the normalized projectors satisfy
`P̃^Σ = 1 - P̃^Λ` (equivalently `P̃^Λ + P̃^Σ = 1`). -/
theorem primalNormComplementarity_of_rank_sum
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    {G_p : Matrix (Fin N_S) (Fin N_S) ℝ} (hGp : G_p.PosDef)
    {G_lam : Matrix (Fin N_L) (Fin N_L) ℝ} (hGlam : G_lam.PosDef)
    (hortho : Smatᵀ * Lmat = 0) (hrank : Lmat.rank + Smat.rank = N) :
    primalNormStarProjector G Smat G_p = 1 - primalNormLoopProjector G Lmat G_lam := by
  have hortho_norm : (primalNormStar G Smat G_p)ᵀ * primalNormLoop G Lmat G_lam = 0 := by
    rw [← Matrix.transpose_zero,
      ← primalNormLoop_transpose_mul_primalNormStar hG hortho G_p G_lam,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hrank_norm : (primalNormLoop G Lmat G_lam).rank + (primalNormStar G Smat G_p).rank = N := by
    rw [rank_primalNormLoop hG Lmat hGlam, rank_primalNormStar hG Smat hGp, hrank]
  have h := (harmonicProjector_eq_zero_of_rank_sum hortho_norm hrank_norm).2.2.symm
  rwa [dualStarHarmonicProjector_def, ← primalNormStarProjector_def,
    ← primalNormLoopProjector_def] at h

/-- Dual normalized Loop and Star complementarity on simply-connected geometries:
`dualLoopProjector Λ̃_d = 1 - starProjector Σ̃_d`. -/
theorem dualNormComplementarity_of_rank_sum
    {Gd : Matrix (Fin N) (Fin N) ℝ} (hGd : Gd.PosDef)
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    {Gd_lam : Matrix (Fin N_S) (Fin N_S) ℝ} (hGd_lam : Gd_lam.PosDef)
    {Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ} (hGd_p : Gd_p.PosDef)
    (hortho : Smatᵀ * Lmat = 0) (hrank : Lmat.rank + Smat.rank = N) :
    dualLoopProjector (dualNormLoop Gd Lmat Gd_p) =
      1 - starProjector (dualNormStar Gd Smat Gd_lam) := by
  have hortho' : Lmatᵀ * Smat = 0 := by
    rw [← Matrix.transpose_transpose Smat, ← Matrix.transpose_mul, hortho, Matrix.transpose_zero]
  have hrank' : Smat.rank + Lmat.rank = N := by omega
  have h := primalNormComplementarity_of_rank_sum hGd hGd_p hGd_lam hortho' hrank'
  rw [primalNormStarProjector_def, primalNormLoopProjector_def, ← dualNormLoop_def,
    ← dualNormStar_def] at h
  rw [dualLoopProjector_eq_mul_pinv, starProjector_eq_mul_pinv]
  simpa only [dualLoopProjector_eq_mul_pinv, starProjector_eq_mul_pinv] using h

/-- Primal Gram-normalized Star Laplacian filter `P̃_n^Σ`. -/
noncomputable def primalNormStarFilter (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  starFilter (primalNormStar G Smat G_p) n

theorem primalNormStarFilter_def (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ) (n : ℕ) :
    primalNormStarFilter G Smat G_p n = starFilter (primalNormStar G Smat G_p) n := by rfl

/-- Primal Gram-normalized Loop-plus-Harmonic Laplacian filter `P̃_n^{ΛH}`. -/
noncomputable def primalNormLoopHarmonicFilter (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  primalLoopHarmonicFilter (primalNormStar G Smat G_p) (primalNormLoop G Lmat G_lam) n

theorem primalNormLoopHarmonicFilter_def (G : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (G_p : Matrix (Fin N_S) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (G_lam : Matrix (Fin N_L) (Fin N_L) ℝ) (n : ℕ) :
    primalNormLoopHarmonicFilter G Smat G_p Lmat G_lam n =
      primalLoopHarmonicFilter (primalNormStar G Smat G_p) (primalNormLoop G Lmat G_lam) n := by
  rfl

/-- Dual Gram-normalized Loop Laplacian filter `ℙ̃_n^Λ`. -/
noncomputable def dualNormLoopFilter (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dualLoopFilter (dualNormLoop Gd Lmat Gd_p) n

theorem dualNormLoopFilter_def (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) (n : ℕ) :
    dualNormLoopFilter Gd Lmat Gd_p n = dualLoopFilter (dualNormLoop Gd Lmat Gd_p) n := by rfl

/-- Dual Gram-normalized Star-plus-Harmonic Laplacian filter `ℙ̃_n^{ΣH}`. -/
noncomputable def dualNormStarHarmonicFilter (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Gd_lam : Matrix (Fin N_S) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) (n : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dualStarHarmonicFilter (dualNormStar Gd Smat Gd_lam) (dualNormLoop Gd Lmat Gd_p) n

theorem dualNormStarHarmonicFilter_def (Gd : Matrix (Fin N) (Fin N) ℝ)
    (Smat : Matrix (Fin N) (Fin N_S) ℝ) (Gd_lam : Matrix (Fin N_S) (Fin N_S) ℝ)
    (Lmat : Matrix (Fin N) (Fin N_L) ℝ) (Gd_p : Matrix (Fin N_L) (Fin N_L) ℝ) (n : ℕ) :
    dualNormStarHarmonicFilter Gd Smat Gd_lam Lmat Gd_p n =
      dualStarHarmonicFilter (dualNormStar Gd Smat Gd_lam) (dualNormLoop Gd Lmat Gd_p) n := by rfl

/-- Simply-connected filter collapse (`LapFiltersTAP.tex`, lines 841–844): when `Σᵀ * Λ = 0` and
`Λ.rank + Σ.rank = N`, `P_n^{ΛH} = ℙ_n^Λ` and `ℙ_n^{ΣH} = P_n^Σ` for every filtering index `n`. -/
theorem filters_eq_of_rank_sum {Smat : Matrix (Fin N) (Fin N_S) ℝ}
    {Lmat : Matrix (Fin N) (Fin N_L) ℝ} (hortho : Smatᵀ * Lmat = 0)
    (hrank : Lmat.rank + Smat.rank = N) (n : ℕ) :
    primalLoopHarmonicFilter Smat Lmat n = dualLoopFilter Lmat n ∧
      dualStarHarmonicFilter Smat Lmat n = starFilter Smat n := by
  have h0 := (harmonicProjector_eq_zero_of_rank_sum hortho hrank).1
  rw [primalLoopHarmonicFilter_def, dualLoopFilter_def, dualStarHarmonicFilter_def, h0,
    add_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- Appendix A normalized Loop–Star RWG coefficient decomposition
(`\label{eq:ls_decomp_scaled}`, lines
1399–1428): when `G, G_p, G_λ` are positive definite, `Σᵀ * Λ = 0`, and `Λ.rank + Σ.rank = N`,
every normalized current vector `j_tilde : Fin N → ℝ` decomposes into unique normalized Loop and
Star components `Λ̃ *ᵥ l_tilde = P̃^Λ *ᵥ j_tilde` and `Σ̃ *ᵥ s_tilde = P̃^Σ *ᵥ j_tilde` via
`l_tilde = (Λ̃ᵀ * Λ̃)⁺ *ᵥ (Λ̃ᵀ *ᵥ j_tilde)` and `s_tilde = (Σ̃ᵀ * Σ̃)⁺ *ᵥ (Σ̃ᵀ *ᵥ j_tilde)`. -/
theorem primalNorm_decomposition_of_rank_sum
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    {Smat : Matrix (Fin N) (Fin N_S) ℝ} {Lmat : Matrix (Fin N) (Fin N_L) ℝ}
    {G_p : Matrix (Fin N_S) (Fin N_S) ℝ} (hGp : G_p.PosDef)
    {G_lam : Matrix (Fin N_L) (Fin N_L) ℝ} (hGlam : G_lam.PosDef)
    (hortho : Smatᵀ * Lmat = 0) (hrank : Lmat.rank + Smat.rank = N) (j_tilde : Fin N → ℝ) :
    let L_tilde := primalNormLoop G Lmat G_lam
    let S_tilde := primalNormStar G Smat G_p
    let l_tilde := (L_tildeᵀ * L_tilde).pinv *ᵥ (L_tildeᵀ *ᵥ j_tilde)
    let s_tilde := (S_tildeᵀ * S_tilde).pinv *ᵥ (S_tildeᵀ *ᵥ j_tilde)
    L_tilde *ᵥ l_tilde = primalNormLoopProjector G Lmat G_lam *ᵥ j_tilde ∧
      S_tilde *ᵥ s_tilde = primalNormStarProjector G Smat G_p *ᵥ j_tilde ∧
      j_tilde = L_tilde *ᵥ l_tilde + S_tilde *ᵥ s_tilde ∧
      ∀ (l' : Fin N_L → ℝ) (s' : Fin N_S → ℝ),
        j_tilde = L_tilde *ᵥ l' + S_tilde *ᵥ s' →
          L_tilde *ᵥ l' = L_tilde *ᵥ l_tilde ∧ S_tilde *ᵥ s' = S_tilde *ᵥ s_tilde := by
  intro L_tilde S_tilde l_tilde s_tilde
  have hortho_norm : S_tildeᵀ * L_tilde = 0 := by
    rw [← Matrix.transpose_zero,
      ← primalNormLoop_transpose_mul_primalNormStar hG hortho G_p G_lam,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcomp := primalNormComplementarity_of_rank_sum hG hGp hGlam hortho hrank
  have hL : L_tilde *ᵥ l_tilde = primalNormLoopProjector G Lmat G_lam *ᵥ j_tilde := by
    dsimp [l_tilde]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dualLoopProjector_def,
      ← primalNormLoopProjector_def]
  have hS : S_tilde *ᵥ s_tilde = primalNormStarProjector G Smat G_p *ᵥ j_tilde := by
    dsimp [s_tilde]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← starProjector_def,
      ← primalNormStarProjector_def]
  refine ⟨hL, hS, ?_, fun l' s' hj ↦ ?_⟩
  · rw [hL, hS, hcomp, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  · refine ⟨?_, ?_⟩
    · rw [hL, hj, primalNormLoopProjector_def]
      dsimp only [L_tilde, S_tilde] at hortho_norm ⊢
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, dualLoopProjector_mul_loop,
        Matrix.mulVec_mulVec, dualLoopProjector_mul_star_of_ortho hortho_norm,
        Matrix.zero_mulVec, add_zero]
    · rw [hS, hj, primalNormStarProjector_def]
      dsimp only [L_tilde, S_tilde] at hortho_norm ⊢
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, starProjector_mul_loop_of_ortho hortho_norm,
        Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec, starProjector_mul_star]

/-- Exact rank formula `(starFilter Smat n).rank = Smat.rank - (N_S - n)` for all `n : ℕ`. -/
theorem rank_starFilter (Smat : Matrix (Fin N) (Fin N_S) ℝ) (n : ℕ) :
    (starFilter Smat n).rank = Smat.rank - (N_S - n) := by
  rw [starFilter_def, ← filteredLoopStar_projector_eq, rank_starProjector, rank_filteredLoopStar]

/-- Min-index product law for `primalLoopHarmonicFilter`:
`P_m^{ΛH} * P_n^{ΛH} = P_{min m n}^{ΛH}` under `Σᵀ * Λ = 0`. -/
theorem primalLoopHarmonicFilter_mul_of_ortho {Smat : Matrix (Fin N) (Fin N_S) ℝ}
    {Lmat : Matrix (Fin N) (Fin N_L) ℝ} (hortho : Smatᵀ * Lmat = 0) (m n : ℕ) :
    primalLoopHarmonicFilter Smat Lmat m * primalLoopHarmonicFilter Smat Lmat n =
      primalLoopHarmonicFilter Smat Lmat (min m n) := by
  have hLP : ∀ k, (Lmat * (filteredGram Lmat k).pinv * Lmatᵀ) * harmonicProjector Smat Lmat = 0 :=
    fun k ↦ by
      rw [Matrix.mul_assoc, loop_transpose_mul_harmonicProjector_of_ortho hortho, Matrix.mul_zero]
  have hPL : ∀ k, harmonicProjector Smat Lmat * (Lmat * (filteredGram Lmat k).pinv * Lmatᵀ) = 0 :=
    fun k ↦ by
      have htr := congrArg Matrix.transpose (hLP k)
      rw [Matrix.transpose_mul, harmonicProjector_transpose, ← starFilter_def,
        starFilter_transpose, starFilter_def, Matrix.transpose_zero] at htr
      exact htr
  have hLL := starFilter_mul_starFilter Lmat m n
  rw [starFilter_def, starFilter_def, starFilter_def] at hLL
  rw [primalLoopHarmonicFilter_def, primalLoopHarmonicFilter_def, primalLoopHarmonicFilter_def]
  noncomm_ring [hLL, harmonicProjector_mul_self_of_ortho hortho, hLP m, hPL n]

/-- Min-index product law for `dualStarHarmonicFilter`:
`ℙ_m^{ΣH} * ℙ_n^{ΣH} = ℙ_{min m n}^{ΣH}` under `Σᵀ * Λ = 0`. -/
theorem dualStarHarmonicFilter_mul_of_ortho {Smat : Matrix (Fin N) (Fin N_S) ℝ}
    {Lmat : Matrix (Fin N) (Fin N_L) ℝ} (hortho : Smatᵀ * Lmat = 0) (m n : ℕ) :
    dualStarHarmonicFilter Smat Lmat m * dualStarHarmonicFilter Smat Lmat n =
      dualStarHarmonicFilter Smat Lmat (min m n) := by
  have hSP : ∀ k, starFilter Smat k * harmonicProjector Smat Lmat = 0 := fun k ↦ by
    rw [starFilter_def, Matrix.mul_assoc, star_transpose_mul_harmonicProjector_of_ortho hortho,
      Matrix.mul_zero]
  have hPS : ∀ k, harmonicProjector Smat Lmat * starFilter Smat k = 0 := fun k ↦ by
    have htr := congrArg Matrix.transpose (hSP k)
    rwa [Matrix.transpose_mul, harmonicProjector_transpose, starFilter_transpose,
      Matrix.transpose_zero] at htr
  rw [dualStarHarmonicFilter_def, dualStarHarmonicFilter_def, dualStarHarmonicFilter_def]
  noncomm_ring [starFilter_mul_starFilter Smat m n, harmonicProjector_mul_self_of_ortho hortho,
    hSP m, hPS n]

/-- End-to-end instantiation on any `OrientedSurfaceMesh`: using the assembled positive-definite
RWG, patch, and pyramid $L^2(\Gamma)$ Gram matrices (`rwgGramMatrix M`, `patchGramMatrix M`,
`pyramidGramMatrix M`), the primal Gram-normalized filters are idempotent projectors, mutually
orthogonal across all filter indices `(m, n)`, and on any sphere triangulation satisfy the exact
simply-connected complementarity `P̃^Σ = 1 - P̃^Λ` (exemplified by `tetrahedronMesh` and
`octahedronMesh`). -/
theorem OrientedSurfaceMesh.primalNormFilters_properties (M : OrientedSurfaceMesh N_L N N_S)
    (m n : ℕ) :
    let G := rwgGramMatrix M
    let Gp := patchGramMatrix M
    let Glam := pyramidGramMatrix M
    primalNormStarFilter G M.starMatrix Gp n * primalNormStarFilter G M.starMatrix Gp n =
      primalNormStarFilter G M.starMatrix Gp n ∧
    primalNormLoopHarmonicFilter G M.starMatrix Gp M.loopMatrix Glam n *
      primalNormLoopHarmonicFilter G M.starMatrix Gp M.loopMatrix Glam n =
      primalNormLoopHarmonicFilter G M.starMatrix Gp M.loopMatrix Glam n ∧
    primalNormStarFilter G M.starMatrix Gp m *
      primalNormLoopHarmonicFilter G M.starMatrix Gp M.loopMatrix Glam n = 0 ∧
    (M.complex.IsSphereTriangulation →
      primalNormStarProjector G M.starMatrix Gp =
        1 - primalNormLoopProjector G M.loopMatrix Glam) := by
  have hG := rwgGramMatrix_posDef M
  have hGp := patchGramMatrix_posDef M
  have hGlam := pyramidGramMatrix_posDef M
  have hortho_norm : (primalNormStar (rwgGramMatrix M) M.starMatrix (patchGramMatrix M))ᵀ *
      primalNormLoop (rwgGramMatrix M) M.loopMatrix (pyramidGramMatrix M) = 0 := by
    rw [← Matrix.transpose_zero,
      ← primalNormLoop_transpose_mul_primalNormStar hG M.starMatrix_transpose_mul_loopMatrix
          (patchGramMatrix M) (pyramidGramMatrix M),
      Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨starFilter_mul_self _ n,
    primalLoopHarmonicFilter_mul_self_of_ortho hortho_norm n,
    starFilter_mul_primalLoopHarmonicFilter_of_ortho hortho_norm m n,
    fun hsphere ↦ primalNormComplementarity_of_rank_sum hG hGp hGlam
      M.starMatrix_transpose_mul_loopMatrix (M.rank_loopMatrix_add_rank_starMatrix_eq hsphere)⟩

/-- Exact ordered Gram eigenvalues `![4, 4, 4, 0]` of `tetrahedronMesh.starMatrix`. -/
theorem gramEigenvalues_tetrahedronMesh_starMatrix :
    gramEigenvalues tetrahedronMesh.starMatrix = ![4, 4, 4, 0] := by
  have hant : Antitone tetrahedronDualEigenvalues := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [tetrahedronDualEigenvalues_def] at hij ⊢
  rw [← tetrahedronDualEigenvalues_def]
  exact gramEigenvalues_eq_of_orthogonal_diag tetrahedronMesh.starMatrix
    tetrahedronDualEigenbasis_orthogonal.1 hant tetrahedronMesh_starLaplacian_spectral

/-- Exact ordered Gram eigenvalues `![6, 4, 4, 4, 2, 2, 2, 0]` of `octahedronMesh.starMatrix`. -/
theorem gramEigenvalues_octahedronMesh_starMatrix :
    gramEigenvalues octahedronMesh.starMatrix = ![6, 4, 4, 4, 2, 2, 2, 0] := by
  have hant : Antitone octahedronDualEigenvalues := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [octahedronDualEigenvalues_def] at hij ⊢ <;> norm_num
  rw [← octahedronDualEigenvalues_def]
  exact gramEigenvalues_eq_of_orthogonal_diag octahedronMesh.starMatrix
    octahedronDualEigenbasis_orthogonal.1 hant octahedronMesh_starLaplacian_spectral

/-- Non-degenerate multi-level hierarchy of `starFilter` ranks on `octahedronMesh`
(`N_S = 8`, `rank Σ = 7`): `rank P_1^Σ = 0`, `rank P_4^Σ = 3`, `rank P_7^Σ = 6`, and
`rank P_8^Σ = 7`. -/
theorem octahedronMesh_starFilter_ranks :
    (starFilter octahedronMesh.starMatrix 1).rank = 0 ∧
      (starFilter octahedronMesh.starMatrix 4).rank = 3 ∧
      (starFilter octahedronMesh.starMatrix 7).rank = 6 ∧
      (starFilter octahedronMesh.starMatrix 8).rank = 7 := by
  have hr : octahedronMesh.starMatrix.rank = 7 := octahedronMesh.rank_starMatrix
  simp [rank_starFilter, hr]

end QuasiHelmholtzFilters

end Papers.arxiv_2211_07704
