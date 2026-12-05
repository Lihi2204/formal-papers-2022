module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Octavian Puiu, "Brand New
   K-FACs: Speeding up K-FAC with Online Decomposition Updates", arXiv:2210.08494 (v1),
   https://arxiv.org/abs/2210.08494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MirskyOptimality
public import PaperLib.NumericalAnalysis.LinearAlgebra.BrandSVDUpdate
public import Papers.arxiv_2210_08494.Preliminaries
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order

/-!
# Symmetric Brand Updates, Idealized K-FAC Processes, and Error Comparisons

Formalizes Sections 2.3.1, 3.1, 3.2, 3.3, and 3.3.1 of Constantin Octavian Puiu's *Brand New
K-FACs: Speeding up K-FAC with Online Decomposition Updates*:

1. Symmetric Brand's SVD update (`Algorithm 3`).
2. The idealized R-process (`eqn_the_R_process`).
3. The idealized B-process (`eqn_the_B_process`) and B-KFAC update step (`Algorithm 4`).
4. The overwritten B-process (`R@i`) and B-R-KFAC update step (`Algorithm 5`).
5. Proposition 3.1: Mirsky optimality of R-KFAC over B-KFAC in every unitarily invariant
   seminorm.
6. Proposition 3.2: error expansions (`B_overwritten_err`, `B_pure_err`), positive
   semidefiniteness of all six error terms across all indices, and the `q = 1` comparison.
7. Section 3.3.1: singular-value and unitarily invariant norm dominance of `bTruncProcess` error
   over `bTildeProcess` error.
8. Section 3.4 (`line 488`): singular-value underestimation of R-KFAC and B-KFAC approximations
   relative to the true EA K-factor (`bTruncProcess_singularValues_le`,
   `bTildeProcess_singularValues_le`, `rProcess_singularValues_le`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_08494

open Matrix

/-! ### 1. Algorithm 3: Symmetric Brand's SVD Update -/

/- Note on source notation: in Algorithm 3 (line 287 of `B_KFAC_arxiv_V2.tex`), `U^T Z` and
`Z_\perp := A - U U^T A` are minor typographical slips for `U^T A` and `A_\perp`, as confirmed
by lines 289 and 293. -/

/-- Symmetric Brand middle matrix `brandMiddleMatrix U U s A A R_A R_A` (`Algorithm 3`). -/
def symmBrandMiddleMatrix {d r n : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (r + n)) (Fin (r + n)) ℝ :=
  Matrix.brandMiddleMatrix U U s A A R_A R_A

/-- Unfolding lemma for `symmBrandMiddleMatrix`. -/
theorem symmBrandMiddleMatrix_def {d r n : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) :
    symmBrandMiddleMatrix U s A R_A = Matrix.brandMiddleMatrix U U s A A R_A R_A := by
  rfl

/-- Symmetry of `symmBrandMiddleMatrix`. -/
theorem symmBrandMiddleMatrix_isSymm {d r n : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ)
    (A : Matrix (Fin d) (Fin n) ℝ) (R_A : Matrix (Fin n) (Fin n) ℝ) :
    (symmBrandMiddleMatrix U s A R_A).IsSymm := by
  rw [symmBrandMiddleMatrix_def]
  exact Matrix.symmetric_brandMiddleMatrix_isSymm U s A R_A

/-- Positive semidefiniteness of `symmBrandMiddleMatrix` when `∀ i, 0 ≤ s i`. -/
theorem symmBrandMiddleMatrix_posSemidef {d r n : ℕ} (U : Matrix (Fin d) (Fin r) ℝ)
    {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i) (A : Matrix (Fin d) (Fin n) ℝ)
    (R_A : Matrix (Fin n) (Fin n) ℝ) :
    (symmBrandMiddleMatrix U s A R_A).PosSemidef := by
  rw [symmBrandMiddleMatrix_def]
  exact Matrix.symmetric_brandMiddleMatrix_posSemidef U s A R_A hs

/-- Symmetric Brand's SVD update (`Algorithm 3`): given orthonormal columns `U`, nonnegative
diagonal values `s`, update factor `A`, and `r + n ≤ d`, there exist orthonormal columns `U_hat`
and nonincreasing nonnegative values `s_hat` with
`U * diagonal s * Uᵀ + A * Aᵀ = U_hat * diagonal s_hat * U_hatᵀ`. -/
theorem exists_symm_brand_svd_update {d r n : ℕ}
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    {s : Fin r → ℝ} (hs : ∀ i, 0 ≤ s i)
    (A : Matrix (Fin d) (Fin n) ℝ) (hrn : r + n ≤ d) :
    ∃ (U_hat : Matrix (Fin d) (Fin (r + n)) ℝ) (s_hat : Fin (r + n) → ℝ),
      U_hat.IsOrthonormalCols ∧ (∀ i, 0 ≤ s_hat i) ∧ Antitone s_hat ∧
        U * Matrix.diagonal s * Uᵀ + A * Aᵀ = U_hat * Matrix.diagonal s_hat * U_hatᵀ := by
  let D_X : Matrix.CompactSVD d d r := ⟨U, s, U⟩
  let X : Matrix (Fin d) (Fin d) ℝ := D_X.eval
  have hX : D_X.IsCompactSVD X := ⟨hU, hU, hs, rfl⟩
  obtain ⟨D_hat, hD_hat, hanti⟩ := Matrix.exists_brand_svd_update hX A A hrn hrn
  have hX_psd : X.PosSemidef := by
    simpa only [X, D_X, Matrix.CompactSVD.eval_def,
      Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hs).mul_mul_conjTranspose_same U
  have hA_psd : (A * Aᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hsymm := Matrix.PosSemidef.mul_diagonal_mul_transpose_eq (hX_psd.add hA_psd) hD_hat
  refine ⟨D_hat.U, D_hat.s, hD_hat.1, hD_hat.2.2.1, hanti, ?_⟩
  simpa only [X, D_X, Matrix.CompactSVD.eval_def] using hsymm.symm

/-- Deterministic noncomputable operator for Symmetric Brand's SVD update (`Algorithm 3`). -/
noncomputable def symmBrandSVDUpdate {d r n : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ) (A : Matrix (Fin d) (Fin n) ℝ)
    (hU : U.IsOrthonormalCols) (hs : ∀ i, 0 ≤ s i) (hrn : r + n ≤ d) :
    Matrix (Fin d) (Fin (r + n)) ℝ × (Fin (r + n) → ℝ) :=
  let h := exists_symm_brand_svd_update hU hs A hrn
  (h.choose, h.choose_spec.choose)

/-- Correctness specification for `symmBrandSVDUpdate`. -/
theorem symmBrandSVDUpdate_spec {d r n : ℕ}
    (U : Matrix (Fin d) (Fin r) ℝ) (s : Fin r → ℝ) (A : Matrix (Fin d) (Fin n) ℝ)
    (hU : U.IsOrthonormalCols) (hs : ∀ i, 0 ≤ s i) (hrn : r + n ≤ d) :
    let res := symmBrandSVDUpdate U s A hU hs hrn
    res.1.IsOrthonormalCols ∧ (∀ i, 0 ≤ res.2 i) ∧ Antitone res.2 ∧
      U * Matrix.diagonal s * Uᵀ + A * Aᵀ = res.1 * Matrix.diagonal res.2 * res.1ᵀ :=
  (exists_symm_brand_svd_update hU hs A hrn).choose_spec.choose_spec

/-! ### 2. Idealized R-Process (`eqn_the_R_process`) -/

/-- Idealized R-KFAC process `M~_{R; k, r}` obtained by rank-`r` symmetric PSD SVD truncation of
the EA K-factor `eaKFactorRec Mseq ρ k` (`eqn_the_R_process`). -/
noncomputable def rProcess {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.symmPosSemidefTruncSVD (eaKFactorRec Mseq ρ k) r

/-- Unfolding lemma for `rProcess`. -/
theorem rProcess_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    rProcess Mseq ρ r k = Matrix.symmPosSemidefTruncSVD (eaKFactorRec Mseq ρ k) r := by
  rfl

/-- `rProcess` is symmetric positive semidefinite when `0 ≤ ρ ≤ 1`. -/
theorem rProcess_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r k : ℕ) :
    (rProcess Mseq ρ r k).PosSemidef := by
  rw [rProcess_def]
  exact Matrix.posSemidef_symmPosSemidefTruncSVD (eaKFactorRec_posSemidef Mseq hρ0 hρ1 k) r

/-- Rank bound `(rProcess Mseq ρ r k).rank ≤ r`. -/
theorem rank_rProcess_le {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    (rProcess Mseq ρ r k).rank ≤ r := by
  rw [rProcess_def]
  exact Matrix.rank_symmPosSemidefTruncSVD_le (eaKFactorRec Mseq ρ k) r

/-- When `0 ≤ ρ ≤ 1`, the R-process residual `eaKFactorRec Mseq ρ k - rProcess Mseq ρ r k` is
symmetric positive semidefinite. -/
theorem rProcess_sub_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r k : ℕ) :
    (eaKFactorRec Mseq ρ k - rProcess Mseq ρ r k).PosSemidef := by
  rw [rProcess_def]
  exact Matrix.posSemidef_sub_symmPosSemidefTruncSVD (eaKFactorRec_posSemidef Mseq hρ0 hρ1 k) r

/-! ### 3. Idealized B-Process (`eqn_the_B_process`) and Algorithm 4 (`bkfacStep`) -/

/-- Recursive pair `(M~_{B,k}, B_k)` defining the idealized B-process (`eqn_the_B_process`). -/
noncomputable def bProcessPair {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  | 0 =>
    let M0 := Mseq 0 * (Mseq 0)ᵀ
    (M0, Matrix.symmPosSemidefTruncSVD M0 r)
  | k + 1 =>
    let B := (bProcessPair Mseq ρ r k).2
    let Mtilde := ρ • B + (1 - ρ) • (Mseq (k + 1) * (Mseq (k + 1))ᵀ)
    (Mtilde, Matrix.symmPosSemidefTruncSVD Mtilde r)

/-- Base case `k = 0` of `bProcessPair`. -/
@[simp, grind =]
theorem bProcessPair_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) :
    bProcessPair Mseq ρ r 0 =
      (Mseq 0 * (Mseq 0)ᵀ, Matrix.symmPosSemidefTruncSVD (Mseq 0 * (Mseq 0)ᵀ) r) := by
  rfl

/-- Recursive step `k + 1` of `bProcessPair`. -/
@[simp, grind =]
theorem bProcessPair_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    bProcessPair Mseq ρ r (k + 1) =
      let B := (bProcessPair Mseq ρ r k).2
      let Mtilde := ρ • B + (1 - ρ) • (Mseq (k + 1) * (Mseq (k + 1))ᵀ)
      (Mtilde, Matrix.symmPosSemidefTruncSVD Mtilde r) := by
  rfl

/-- Untruncated B-KFAC iterate `M~_{B, k}` from `eqn_the_B_process`. -/
noncomputable def bTildeProcess {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (bProcessPair Mseq ρ r k).1

/-- Rank-`r` truncated B-KFAC iterate `B_k` from `eqn_the_B_process`. -/
noncomputable def bTruncProcess {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (bProcessPair Mseq ρ r k).2

/-- Unfolding lemma for `bTildeProcess`. -/
theorem bTildeProcess_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    bTildeProcess Mseq ρ r k = (bProcessPair Mseq ρ r k).1 := by
  rfl

/-- Unfolding lemma for `bTruncProcess`. -/
theorem bTruncProcess_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    bTruncProcess Mseq ρ r k = (bProcessPair Mseq ρ r k).2 := by
  rfl

/-- Base case `k = 0` of `bTildeProcess`. -/
@[simp, grind =]
theorem bTildeProcess_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) :
    bTildeProcess Mseq ρ r 0 = Mseq 0 * (Mseq 0)ᵀ := by
  rfl

/-- Recursive step `k + 1` of `bTildeProcess`. -/
@[simp, grind =]
theorem bTildeProcess_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    bTildeProcess Mseq ρ r (k + 1) =
      ρ • bTruncProcess Mseq ρ r k + (1 - ρ) • (Mseq (k + 1) * (Mseq (k + 1))ᵀ) := by
  rfl

/-- Base case `k = 0` of `bTruncProcess`. -/
@[simp, grind =]
theorem bTruncProcess_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) :
    bTruncProcess Mseq ρ r 0 = Matrix.symmPosSemidefTruncSVD (Mseq 0 * (Mseq 0)ᵀ) r := by
  rfl

/-- Recursive step `k + 1` of `bTruncProcess`. -/
@[simp, grind =]
theorem bTruncProcess_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    bTruncProcess Mseq ρ r (k + 1) =
      Matrix.symmPosSemidefTruncSVD (bTildeProcess Mseq ρ r (k + 1)) r := by
  rfl

/-- At every step `k`, `bTruncProcess` equals the rank-`r` symmetric PSD truncation of
`bTildeProcess`. -/
theorem bTruncProcess_eq_symmPosSemidefTruncSVD {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r k : ℕ) :
    bTruncProcess Mseq ρ r k = Matrix.symmPosSemidefTruncSVD (bTildeProcess Mseq ρ r k) r := by
  cases k with
  | zero => rfl
  | succ k => rfl

private lemma bProcessPair_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r k : ℕ) :
    (bTildeProcess Mseq ρ r k).PosSemidef ∧ (bTruncProcess Mseq ρ r k).PosSemidef := by
  induction k with
  | zero =>
    have h0 : (Mseq 0 * (Mseq 0)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (Mseq 0)
    refine ⟨?_, ?_⟩
    · simpa only [bTildeProcess_zero] using h0
    · simpa only [bTruncProcess_zero] using Matrix.posSemidef_symmPosSemidefTruncSVD h0 r
  | succ k ih =>
    have hnext : (Mseq (k + 1) * (Mseq (k + 1))ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (Mseq (k + 1))
    have htilde : (bTildeProcess Mseq ρ r (k + 1)).PosSemidef := by
      rw [bTildeProcess_succ]
      exact Matrix.PosSemidef.add (ih.2.smul hρ0) (hnext.smul (sub_nonneg.mpr hρ1))
    refine ⟨htilde, ?_⟩
    rw [bTruncProcess_succ]
    exact Matrix.posSemidef_symmPosSemidefTruncSVD htilde r

/-- `bTildeProcess Mseq ρ r k` is symmetric positive semidefinite when `0 ≤ ρ ≤ 1`. -/
theorem bTildeProcess_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r k : ℕ) :
    (bTildeProcess Mseq ρ r k).PosSemidef :=
  (bProcessPair_posSemidef Mseq hρ0 hρ1 r k).1

/-- `bTruncProcess Mseq ρ r k` is symmetric positive semidefinite when `0 ≤ ρ ≤ 1`. -/
theorem bTruncProcess_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r k : ℕ) :
    (bTruncProcess Mseq ρ r k).PosSemidef :=
  (bProcessPair_posSemidef Mseq hρ0 hρ1 r k).2

/-- Rank bound `(bTruncProcess Mseq ρ r k).rank ≤ r`. -/
theorem rank_bTruncProcess_le {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    (bTruncProcess Mseq ρ r k).rank ≤ r := by
  rw [bTruncProcess_eq_symmPosSemidefTruncSVD]
  exact Matrix.rank_symmPosSemidefTruncSVD_le _ r

private lemma matrix_rank_smul_le {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

private lemma matrix_rank_mul_transpose_le {d nBS : ℕ} (A : Matrix (Fin d) (Fin nBS) ℝ) :
    (A * Aᵀ).rank ≤ nBS :=
  (Matrix.rank_mul_le_left A Aᵀ).trans
    (by simpa only [Fintype.card_fin] using A.rank_le_card_width)

private lemma matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  have h1 : LinearMap.rank (A + B).mulVecLin ≤
      LinearMap.rank A.mulVecLin + LinearMap.rank B.mulVecLin := by
    rw [Matrix.mulVecLin_add]
    exact LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  have hcast : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      (M.rank : Cardinal) = LinearMap.rank M.mulVecLin := fun M ↦
    Module.finrank_eq_rank ℝ (LinearMap.range M.mulVecLin)
  rw [← hcast (A + B), ← hcast A, ← hcast B, ← Nat.cast_add] at h1
  exact Nat.cast_le.mp h1

/-- Rank bound `(bTildeProcess Mseq ρ r k).rank ≤ r + nBS`. -/
theorem rank_bTildeProcess_le {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r k : ℕ) :
    (bTildeProcess Mseq ρ r k).rank ≤ r + nBS := by
  cases k with
  | zero =>
    rw [bTildeProcess_zero]
    exact (matrix_rank_mul_transpose_le (Mseq 0)).trans (Nat.le_add_left nBS r)
  | succ k =>
    rw [bTildeProcess_succ]
    refine (matrix_rank_add_le _ _).trans ?_
    exact add_le_add ((matrix_rank_smul_le ρ _).trans (rank_bTruncProcess_le Mseq ρ r k))
      ((matrix_rank_smul_le (1 - ρ) _).trans (matrix_rank_mul_transpose_le (Mseq (k + 1))))

private lemma symmPosSemidefTruncSVD_eq_submatrix_diagonal {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) (r : ℕ) :
    let D := Matrix.canonicalThinSVD M
    let hle : min r d ≤ min d d := by omega
    let U_r : Matrix (Fin d) (Fin (min r d)) ℝ := D.U.submatrix id (Fin.castLE hle)
    let s_r : Fin (min r d) → ℝ := fun i ↦ D.s (Fin.castLE hle i)
    U_r.IsOrthonormalCols ∧ (∀ i, 0 ≤ s_r i) ∧
      Matrix.symmPosSemidefTruncSVD M r = U_r * Matrix.diagonal s_r * U_rᵀ := by
  intro D hle U_r s_r
  have hD : D.IsOrderedThinSVD M := Matrix.isOrderedThinSVD_canonicalThinSVD M
  have hUgram : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1.1
  have hUr_orth : U_r.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hent := congrFun (congrFun hUgram (Fin.castLE hle a)) (Fin.castLE hle b)
    simpa only [U_r, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hle).eq_iff] using hent
  have hsr_nonneg : ∀ i, 0 ≤ s_r i := fun i ↦ hD.1.2.2.1 (Fin.castLE hle i)
  let U_opt := D.U.submatrix id (Fin.castLE (min_le_right r (min d d)))
  let e : Fin (min r d) ≃ Fin (min r (min d d)) := finCongr (by rw [min_self])
  have hUU : U_opt * U_optᵀ = U_r * U_rᵀ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    have hidx : Fin.castLE (min_le_right r (min d d)) (e x) = Fin.castLE hle x :=
      Fin.ext rfl
    simp only [U_opt, U_r, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, hidx]
  have hUrL : ∀ (a : Fin (min r d)) (x : Fin (min d d)),
      (U_rᵀ * D.U) a x = if Fin.castLE hle a = x then 1 else 0 := fun a x ↦ by
    have hent := congrFun (congrFun hUgram (Fin.castLE hle a)) x
    simpa only [U_r, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using hent
  have hUrR : ∀ (x : Fin (min d d)) (b : Fin (min r d)),
      (D.Uᵀ * U_r) x b = if x = Fin.castLE hle b then 1 else 0 := fun x b ↦ by
    have hent := congrFun (congrFun hUgram x) (Fin.castLE hle b)
    simpa only [U_r, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using hent
  have hmid : U_rᵀ * M * U_r = Matrix.diagonal s_r := by
    rw [← hM.mul_diagonal_mul_transpose_eq hD.1,
      show U_rᵀ * (D.U * Matrix.diagonal D.s * D.Uᵀ) * U_r =
        (U_rᵀ * D.U) * Matrix.diagonal D.s * (D.Uᵀ * U_r) from by
        simp only [Matrix.mul_assoc]]
    ext a₁ a₂
    rw [Matrix.mul_apply]
    have hleft : ∀ x : Fin (min d d), ((U_rᵀ * D.U) * Matrix.diagonal D.s) a₁ x =
        (if Fin.castLE hle a₁ = x then 1 else 0) * D.s x := fun x ↦ by
      rw [Matrix.mul_diagonal, hUrL]
    simp_rw [hleft, hUrR]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases ha : a₁ = a₂
    · subst ha; simp [s_r]
    · have hne : Fin.castLE hle a₁ ≠ Fin.castLE hle a₂ :=
        fun h ↦ ha (Fin.castLE_injective hle h)
      simp [ha, hne]
  refine ⟨hUr_orth, hsr_nonneg, ?_⟩
  rw [Matrix.symmPosSemidefTruncSVD_def, Matrix.projCompress_def]
  change U_opt * U_optᵀ * M * U_opt * U_optᵀ = U_r * Matrix.diagonal s_r * U_rᵀ
  rw [Matrix.mul_assoc (U_opt * U_optᵀ * M), hUU,
    show (U_r * U_rᵀ) * M * (U_r * U_rᵀ) = U_r * (U_rᵀ * M * U_r) * U_rᵀ from by
      simp only [Matrix.mul_assoc], hmid]

private noncomputable def truncBrandUpdate {d nBS : ℕ}
    (M_prev : Matrix (Fin d) (Fin d) ℝ) (M_next : Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r : ℕ) (hM : M_prev.PosSemidef) (hρ0 : 0 ≤ ρ)
    (hrd : min r d + nBS ≤ d) :
    Matrix (Fin d) (Fin (min r d + nBS)) ℝ × (Fin (min r d + nBS) → ℝ) :=
  let D := Matrix.canonicalThinSVD M_prev
  let hle : min r d ≤ min d d := by omega
  let U_r : Matrix (Fin d) (Fin (min r d)) ℝ := D.U.submatrix id (Fin.castLE hle)
  let s_r : Fin (min r d) → ℝ := fun i ↦ D.s (Fin.castLE hle i)
  have htrunc := symmPosSemidefTruncSVD_eq_submatrix_diagonal hM r
  symmBrandSVDUpdate U_r (ρ • s_r) (Real.sqrt (1 - ρ) • M_next)
    htrunc.1 (fun i ↦ mul_nonneg hρ0 (htrunc.2.1 i)) hrd

private lemma truncBrandUpdate_spec {d nBS : ℕ}
    (M_prev : Matrix (Fin d) (Fin d) ℝ) (M_next : Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (r : ℕ) (hM : M_prev.PosSemidef) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hrd : min r d + nBS ≤ d) :
    let res := truncBrandUpdate M_prev M_next ρ r hM hρ0 hrd
    res.1.IsOrthonormalCols ∧ (∀ i, 0 ≤ res.2 i) ∧ Antitone res.2 ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ =
        ρ • Matrix.symmPosSemidefTruncSVD M_prev r + (1 - ρ) • (M_next * M_nextᵀ) := by
  let D := Matrix.canonicalThinSVD M_prev
  let hle : min r d ≤ min d d := by omega
  let U_r : Matrix (Fin d) (Fin (min r d)) ℝ := D.U.submatrix id (Fin.castLE hle)
  let s_r : Fin (min r d) → ℝ := fun i ↦ D.s (Fin.castLE hle i)
  have htrunc := symmPosSemidefTruncSVD_eq_submatrix_diagonal hM r
  have hspec := symmBrandSVDUpdate_spec U_r (ρ • s_r) (Real.sqrt (1 - ρ) • M_next)
    htrunc.1 (fun i ↦ mul_nonneg hρ0 (htrunc.2.1 i)) hrd
  have hleft : U_r * Matrix.diagonal (ρ • s_r) * U_rᵀ =
      ρ • Matrix.symmPosSemidefTruncSVD M_prev r := by
    rw [htrunc.2.2, show Matrix.diagonal (ρ • s_r) = ρ • Matrix.diagonal s_r from by
      ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.mul_smul, Matrix.smul_mul]
  have hright : (Real.sqrt (1 - ρ) • M_next) * (Real.sqrt (1 - ρ) • M_next)ᵀ =
      (1 - ρ) • (M_next * M_nextᵀ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (sub_nonneg.mpr hρ1)]
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
  dsimp only [truncBrandUpdate]
  rw [← hspec.2.2.2, hleft, hright]

/-- One step of Brand K-FAC (`Algorithm 4`): truncate `canonicalThinSVD (bTildeProcess Mseq ρ r k)`
to `min r d` columns/values and apply `symmBrandSVDUpdate` with `(U_r, ρ • s_r, √(1 - ρ) M_{k+1})`.
-/
noncomputable def bkfacStep {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r k : ℕ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hrd : min r d + nBS ≤ d) :
    Matrix (Fin d) (Fin (min r d + nBS)) ℝ × (Fin (min r d + nBS) → ℝ) :=
  truncBrandUpdate (bTildeProcess Mseq ρ r k) (Mseq (k + 1)) ρ r
    (bTildeProcess_posSemidef Mseq hρ0 hρ1 r k) hρ0 hrd

/-- Exactness of `Algorithm 4`: `bkfacStep` returns orthonormal columns `U_hat` and nonincreasing
nonnegative singular values `s_hat` whose symmetric spectral reconstruction equals
`bTildeProcess Mseq ρ r (k + 1)`. -/
theorem bkfacStep_eq_bTildeProcess {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r k : ℕ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hrd : min r d + nBS ≤ d) :
    let res := bkfacStep Mseq ρ r k hρ0 hρ1 hrd
    res.1.IsOrthonormalCols ∧ (∀ i, 0 ≤ res.2 i) ∧ Antitone res.2 ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ = bTildeProcess Mseq ρ r (k + 1) := by
  have hspec := truncBrandUpdate_spec (bTildeProcess Mseq ρ r k) (Mseq (k + 1)) r
    (bTildeProcess_posSemidef Mseq hρ0 hρ1 r k) hρ0 hρ1 hrd
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
  simpa only [bkfacStep, bTildeProcess_succ, bTruncProcess_eq_symmPosSemidefTruncSVD] using
    hspec.2.2.2

/-! ### 4. Overwritten B-Process (`R@i`) and Algorithm 5 (`brkfacStep`) -/

/-- Recursive pair `(M~^{R@i}_{B, i+q}, B^{R@i}_{i+q})` produced by `eqn_the_B_process` after
overwriting `B_i` with `rProcess Mseq ρ r i` at step `i`. -/
noncomputable def bOverwrittenPair {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  | 0 => (rProcess Mseq ρ r i, rProcess Mseq ρ r i)
  | q + 1 =>
    let B := (bOverwrittenPair Mseq ρ r i q).2
    let Mtilde := ρ • B + (1 - ρ) • (Mseq (i + q + 1) * (Mseq (i + q + 1))ᵀ)
    (Mtilde, Matrix.symmPosSemidefTruncSVD Mtilde r)

/-- Base case `q = 0` of `bOverwrittenPair`. -/
@[simp, grind =]
theorem bOverwrittenPair_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i : ℕ) :
    bOverwrittenPair Mseq ρ r i 0 = (rProcess Mseq ρ r i, rProcess Mseq ρ r i) := by
  rfl

/-- Recursive step `q + 1` of `bOverwrittenPair`. -/
@[simp, grind =]
theorem bOverwrittenPair_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) :
    bOverwrittenPair Mseq ρ r i (q + 1) =
      let B := (bOverwrittenPair Mseq ρ r i q).2
      let Mtilde := ρ • B + (1 - ρ) • (Mseq (i + q + 1) * (Mseq (i + q + 1))ᵀ)
      (Mtilde, Matrix.symmPosSemidefTruncSVD Mtilde r) := by
  rfl

/-- Untruncated overwritten B-process iterate `M~^{R@i}_{B, i+q}`. -/
noncomputable def bTildeOverwritten {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (bOverwrittenPair Mseq ρ r i q).1

/-- Truncated overwritten B-process iterate `B^{R@i}_{i+q}`. -/
noncomputable def bTruncOverwritten {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (bOverwrittenPair Mseq ρ r i q).2

/-- Unfolding lemma for `bTildeOverwritten`. -/
theorem bTildeOverwritten_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) :
    bTildeOverwritten Mseq ρ r i q = (bOverwrittenPair Mseq ρ r i q).1 := by
  rfl

/-- Unfolding lemma for `bTruncOverwritten`. -/
theorem bTruncOverwritten_def {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) :
    bTruncOverwritten Mseq ρ r i q = (bOverwrittenPair Mseq ρ r i q).2 := by
  rfl

/-- Base case `q = 0` of `bTildeOverwritten`. -/
@[simp, grind =]
theorem bTildeOverwritten_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i : ℕ) :
    bTildeOverwritten Mseq ρ r i 0 = rProcess Mseq ρ r i := by
  rfl

/-- Recursive step `q + 1` of `bTildeOverwritten`. -/
@[simp, grind =]
theorem bTildeOverwritten_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) :
    bTildeOverwritten Mseq ρ r i (q + 1) =
      ρ • bTruncOverwritten Mseq ρ r i q +
        (1 - ρ) • (Mseq (i + q + 1) * (Mseq (i + q + 1))ᵀ) := by
  rfl

/-- Base case `q = 0` of `bTruncOverwritten`. -/
@[simp, grind =]
theorem bTruncOverwritten_zero {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i : ℕ) :
    bTruncOverwritten Mseq ρ r i 0 = rProcess Mseq ρ r i := by
  rfl

/-- Recursive step `q + 1` of `bTruncOverwritten`. -/
@[simp, grind =]
theorem bTruncOverwritten_succ {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    (ρ : ℝ) (r i q : ℕ) :
    bTruncOverwritten Mseq ρ r i (q + 1) =
      Matrix.symmPosSemidefTruncSVD (bTildeOverwritten Mseq ρ r i (q + 1)) r := by
  rfl

private lemma bOverwrittenPair_posSemidef {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i q : ℕ) :
    (bTildeOverwritten Mseq ρ r i q).PosSemidef ∧
      (bTruncOverwritten Mseq ρ r i q).PosSemidef := by
  induction q with
  | zero =>
    have hr := rProcess_posSemidef Mseq hρ0 hρ1 r i
    exact ⟨hr, hr⟩
  | succ q ih =>
    have hnext : (Mseq (i + q + 1) * (Mseq (i + q + 1))ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (Mseq (i + q + 1))
    have htilde : (bTildeOverwritten Mseq ρ r i (q + 1)).PosSemidef := by
      rw [bTildeOverwritten_succ]
      exact Matrix.PosSemidef.add (ih.2.smul hρ0) (hnext.smul (sub_nonneg.mpr hρ1))
    refine ⟨htilde, ?_⟩
    rw [bTruncOverwritten_succ]
    exact Matrix.posSemidef_symmPosSemidefTruncSVD htilde r

/-- `bTildeOverwritten Mseq ρ r i q` is symmetric positive semidefinite when `0 ≤ ρ ≤ 1`. -/
theorem bTildeOverwritten_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r i q : ℕ) :
    (bTildeOverwritten Mseq ρ r i q).PosSemidef :=
  (bOverwrittenPair_posSemidef Mseq hρ0 hρ1 r i q).1

/-- `bTruncOverwritten Mseq ρ r i q` is symmetric positive semidefinite when `0 ≤ ρ ≤ 1`. -/
theorem bTruncOverwritten_posSemidef {d nBS : ℕ} (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r i q : ℕ) :
    (bTruncOverwritten Mseq ρ r i q).PosSemidef :=
  (bOverwrittenPair_posSemidef Mseq hρ0 hρ1 r i q).2

/-- One step of Brand RSVD K-FAC (`Algorithm 5`): on reset iterations `(k + 1) % T_RSVD = 0`,
overwrite the prior rank-`r` factor using the exact rank-`r` SVD of `eaKFactorRec Mseq ρ k`
before performing the Symmetric Brand update; otherwise truncate `M_prev` to rank `r` and perform
the Symmetric Brand update. -/
noncomputable def brkfacStep {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r T_RSVD : ℕ)
    (M_prev : Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (hM : M_prev.PosSemidef) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hrd : min r d + nBS ≤ d) :
    Matrix (Fin d) (Fin (min r d + nBS)) ℝ × (Fin (min r d + nBS) → ℝ) :=
  if (k + 1) % T_RSVD = 0 then
    truncBrandUpdate (eaKFactorRec Mseq ρ k) (Mseq (k + 1)) ρ r
      (eaKFactorRec_posSemidef Mseq hρ0 hρ1 k) hρ0 hrd
  else
    truncBrandUpdate M_prev (Mseq (k + 1)) ρ r hM hρ0 hrd

/-- Correctness of `Algorithm 5`: `brkfacStep` produces orthonormal columns `U_hat` and
nonincreasing nonnegative singular values `s_hat` matching either `bTildeOverwritten Mseq ρ r k 1`
on a reset step or the rank-`r` truncated Brand update of `M_prev` on a non-reset step. -/
theorem brkfacStep_eq {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r T_RSVD : ℕ)
    (M_prev : Matrix (Fin d) (Fin d) ℝ) (k : ℕ)
    (hM : M_prev.PosSemidef) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hrd : min r d + nBS ≤ d) :
    let res := brkfacStep Mseq ρ r T_RSVD M_prev k hM hρ0 hρ1 hrd
    res.1.IsOrthonormalCols ∧ (∀ j, 0 ≤ res.2 j) ∧ Antitone res.2 ∧
      res.1 * Matrix.diagonal res.2 * res.1ᵀ =
        if (k + 1) % T_RSVD = 0 then
          bTildeOverwritten Mseq ρ r k 1
        else
          ρ • Matrix.symmPosSemidefTruncSVD M_prev r +
            (1 - ρ) • (Mseq (k + 1) * (Mseq (k + 1))ᵀ) := by
  dsimp only [brkfacStep]
  split_ifs with hres
  · have hspec := truncBrandUpdate_spec (eaKFactorRec Mseq ρ k) (Mseq (k + 1)) r
      (eaKFactorRec_posSemidef Mseq hρ0 hρ1 k) hρ0 hρ1 hrd
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_⟩
    simpa only [bTildeOverwritten_succ, bTruncOverwritten_zero, rProcess_def, add_zero] using
      hspec.2.2.2
  · exact truncBrandUpdate_spec M_prev (Mseq (k + 1)) r hM hρ0 hρ1 hrd

/-! ### 5. Proposition 3.1: R-KFAC vs. B-KFAC Optimality -/

/-- **Proposition 3.1 (Part 1)**: in any unitarily invariant seminorm `N`, the rank-`r`
R-process approximation error does not exceed the rank-`r` truncated B-process error
(`0 ≤ ρ ≤ 1`). -/
theorem prop_3_1_B_trunc {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k : ℕ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin (eaKFactorRec Mseq ρ k - rProcess Mseq ρ r k)) ≤
      N (toEuclideanLin (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k)) := by
  rw [rProcess_def]
  exact Matrix.mirsky_symmPosSemidefTruncSVD (eaKFactorRec_posSemidef Mseq hρ0 hρ1 k)
    (rank_bTruncProcess_le Mseq ρ r k) N

/-- **Proposition 3.1 (Part 2)**: in any unitarily invariant seminorm `N`, the rank-`(r + nBS)`
R-process approximation error does not exceed the untruncated B-process error (`0 ≤ ρ ≤ 1`). -/
theorem prop_3_1_B_tilde {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k : ℕ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin (eaKFactorRec Mseq ρ k - rProcess Mseq ρ (r + nBS) k)) ≤
      N (toEuclideanLin (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k)) := by
  rw [rProcess_def]
  exact Matrix.mirsky_symmPosSemidefTruncSVD (eaKFactorRec_posSemidef Mseq hρ0 hρ1 k)
    (rank_bTildeProcess_le Mseq ρ r k) N

/-! ### 6. Proposition 3.2: Error Expansions, PSDness, and One-Step Comparison -/

/-- **Proposition 3.2 (Overwritten B-process error, `B_overwritten_err`)**: for `1 ≤ q`,
`M_{i+q} - M~^{R@i}_{B, i+q}` expands in terms of the initial overwrite residual `M_i - R_i` and
intermediate truncation residuals `M~^{R@i}_{B, i+j} - B^{R@i}_{i+j}`. -/
theorem prop_3_2_overwritten_err {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r i q : ℕ) (hq : 1 ≤ q) :
    eaKFactorRec Mseq ρ (i + q) - bTildeOverwritten Mseq ρ r i q =
      ρ ^ q • (eaKFactorRec Mseq ρ i - rProcess Mseq ρ r i) +
        ∑ j ∈ Finset.Ico 1 q,
          ρ ^ (q - j) • (bTildeOverwritten Mseq ρ r i j - bTruncOverwritten Mseq ρ r i j) := by
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_one,
      eaKFactorRec_succ, bTildeOverwritten_succ, bTruncOverwritten_zero, smul_sub]
    abel
  | succ q hq ih =>
    have hstep :
        eaKFactorRec Mseq ρ (i + (q + 1)) - bTildeOverwritten Mseq ρ r i (q + 1) =
          ρ • (eaKFactorRec Mseq ρ (i + q) - bTildeOverwritten Mseq ρ r i q) +
            ρ • (bTildeOverwritten Mseq ρ r i q - bTruncOverwritten Mseq ρ r i q) := by
      rw [show i + (q + 1) = i + q + 1 from by omega, eaKFactorRec_succ,
        bTildeOverwritten_succ]
      simp only [smul_sub]
      abel
    have hsum :
        ρ • (∑ j ∈ Finset.Ico 1 q,
          ρ ^ (q - j) • (bTildeOverwritten Mseq ρ r i j - bTruncOverwritten Mseq ρ r i j)) +
          ρ • (bTildeOverwritten Mseq ρ r i q - bTruncOverwritten Mseq ρ r i q) =
          ∑ j ∈ Finset.Ico 1 (q + 1),
            ρ ^ (q + 1 - j) •
              (bTildeOverwritten Mseq ρ r i j - bTruncOverwritten Mseq ρ r i j) := by
      rw [Finset.sum_Ico_succ_top hq, Nat.add_sub_cancel_left, pow_one, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j < q := (Finset.mem_Ico.mp hj).2
      rw [show q + 1 - j = q - j + 1 from by omega, pow_succ', smul_smul]
    rw [hstep, ih, smul_add, smul_smul, ← pow_succ', add_assoc, hsum]

/-- **Proposition 3.2 (Pure B-process error, `B_pure_err`)**: for `1 ≤ q`,
`M_{i+q} - M~_{B, i+q}` expands in terms of the initial residual `M_i - B_i` and intermediate
truncation residuals `M~_{B, i+j} - B_{i+j}`. -/
theorem prop_3_2_pure_err {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r i q : ℕ) (hq : 1 ≤ q) :
    eaKFactorRec Mseq ρ (i + q) - bTildeProcess Mseq ρ r (i + q) =
      ρ ^ q • (eaKFactorRec Mseq ρ i - bTruncProcess Mseq ρ r i) +
        ∑ j ∈ Finset.Ico 1 q,
          ρ ^ (q - j) • (bTildeProcess Mseq ρ r (i + j) - bTruncProcess Mseq ρ r (i + j)) := by
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_one,
      eaKFactorRec_succ, bTildeProcess_succ, smul_sub]
    abel
  | succ q hq ih =>
    have hstep :
        eaKFactorRec Mseq ρ (i + (q + 1)) - bTildeProcess Mseq ρ r (i + (q + 1)) =
          ρ • (eaKFactorRec Mseq ρ (i + q) - bTildeProcess Mseq ρ r (i + q)) +
            ρ • (bTildeProcess Mseq ρ r (i + q) - bTruncProcess Mseq ρ r (i + q)) := by
      rw [show i + (q + 1) = i + q + 1 from by omega, eaKFactorRec_succ,
        bTildeProcess_succ]
      simp only [smul_sub]
      abel
    have hsum :
        ρ • (∑ j ∈ Finset.Ico 1 q,
          ρ ^ (q - j) • (bTildeProcess Mseq ρ r (i + j) - bTruncProcess Mseq ρ r (i + j))) +
          ρ • (bTildeProcess Mseq ρ r (i + q) - bTruncProcess Mseq ρ r (i + q)) =
          ∑ j ∈ Finset.Ico 1 (q + 1),
            ρ ^ (q + 1 - j) •
              (bTildeProcess Mseq ρ r (i + j) - bTruncProcess Mseq ρ r (i + j)) := by
      rw [Finset.sum_Ico_succ_top hq, Nat.add_sub_cancel_left, pow_one, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjq : j < q := (Finset.mem_Ico.mp hj).2
      rw [show q + 1 - j = q - j + 1 from by omega, pow_succ', smul_smul]
    rw [hstep, ih, smul_add, smul_smul, ← pow_succ', add_assoc, hsum]

private lemma bTildeProcess_sub_bTruncProcess_posSemidef {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k : ℕ) :
    (bTildeProcess Mseq ρ r k - bTruncProcess Mseq ρ r k).PosSemidef := by
  rw [bTruncProcess_eq_symmPosSemidefTruncSVD]
  exact Matrix.posSemidef_sub_symmPosSemidefTruncSVD
    (bTildeProcess_posSemidef Mseq hρ0 hρ1 r k) r

private lemma bProcess_err_posSemidef {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k : ℕ) :
    (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k).PosSemidef ∧
      (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k).PosSemidef := by
  induction k with
  | zero =>
    have htilde : (eaKFactorRec Mseq ρ 0 - bTildeProcess Mseq ρ r 0).PosSemidef := by
      simp only [eaKFactorRec_zero, bTildeProcess_zero, sub_self]
      exact Matrix.PosSemidef.zero
    have htrunc : (eaKFactorRec Mseq ρ 0 - bTruncProcess Mseq ρ r 0).PosSemidef := by
      rw [eaKFactorRec_zero, bTruncProcess_zero]
      have h0 : (Mseq 0 * (Mseq 0)ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose (Mseq 0)
      exact Matrix.posSemidef_sub_symmPosSemidefTruncSVD h0 r
    exact ⟨htilde, htrunc⟩
  | succ k ih =>
    have htilde : (eaKFactorRec Mseq ρ (k + 1) - bTildeProcess Mseq ρ r (k + 1)).PosSemidef := by
      have hdiff :
          eaKFactorRec Mseq ρ (k + 1) - bTildeProcess Mseq ρ r (k + 1) =
            ρ • (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k) := by
        rw [eaKFactorRec_succ, bTildeProcess_succ, smul_sub]; abel
      rw [hdiff]
      exact ih.2.smul hρ0
    have htrunc : (eaKFactorRec Mseq ρ (k + 1) - bTruncProcess Mseq ρ r (k + 1)).PosSemidef := by
      have hsplit :
          eaKFactorRec Mseq ρ (k + 1) - bTruncProcess Mseq ρ r (k + 1) =
            (eaKFactorRec Mseq ρ (k + 1) - bTildeProcess Mseq ρ r (k + 1)) +
              (bTildeProcess Mseq ρ r (k + 1) - bTruncProcess Mseq ρ r (k + 1)) := by
        abel
      rw [hsplit]
      exact htilde.add (bTildeProcess_sub_bTruncProcess_posSemidef Mseq hρ0 hρ1 r (k + 1))
    exact ⟨htilde, htrunc⟩

private lemma bTildeOverwritten_sub_bTruncOverwritten_posSemidef {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i q : ℕ) :
    (bTildeOverwritten Mseq ρ r i q - bTruncOverwritten Mseq ρ r i q).PosSemidef := by
  cases q with
  | zero =>
    simp only [bTildeOverwritten_zero, bTruncOverwritten_zero, sub_self]
    exact Matrix.PosSemidef.zero
  | succ q =>
    rw [bTruncOverwritten_succ]
    exact Matrix.posSemidef_sub_symmPosSemidefTruncSVD
      (bTildeOverwritten_posSemidef Mseq hρ0 hρ1 r i (q + 1)) r

private lemma bOverwritten_err_posSemidef {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i q : ℕ) :
    (eaKFactorRec Mseq ρ (i + q) - bTildeOverwritten Mseq ρ r i q).PosSemidef ∧
      (eaKFactorRec Mseq ρ (i + q) - bTruncOverwritten Mseq ρ r i q).PosSemidef := by
  induction q with
  | zero =>
    have hr := rProcess_sub_posSemidef Mseq hρ0 hρ1 r i
    simpa only [add_zero, bTildeOverwritten_zero, bTruncOverwritten_zero] using And.intro hr hr
  | succ q ih =>
    have htilde :
        (eaKFactorRec Mseq ρ (i + (q + 1)) - bTildeOverwritten Mseq ρ r i (q + 1)).PosSemidef := by
      have hdiff :
          eaKFactorRec Mseq ρ (i + (q + 1)) - bTildeOverwritten Mseq ρ r i (q + 1) =
            ρ • (eaKFactorRec Mseq ρ (i + q) - bTruncOverwritten Mseq ρ r i q) := by
        rw [show i + (q + 1) = i + q + 1 from by omega, eaKFactorRec_succ,
          bTildeOverwritten_succ, smul_sub]
        abel
      rw [hdiff]
      exact ih.2.smul hρ0
    have htrunc :
        (eaKFactorRec Mseq ρ (i + (q + 1)) - bTruncOverwritten Mseq ρ r i (q + 1)).PosSemidef := by
      have hsplit :
          eaKFactorRec Mseq ρ (i + (q + 1)) - bTruncOverwritten Mseq ρ r i (q + 1) =
            (eaKFactorRec Mseq ρ (i + (q + 1)) - bTildeOverwritten Mseq ρ r i (q + 1)) +
              (bTildeOverwritten Mseq ρ r i (q + 1) - bTruncOverwritten Mseq ρ r i (q + 1)) := by
        abel
      rw [hsplit]
      exact htilde.add
        (bTildeOverwritten_sub_bTruncOverwritten_posSemidef Mseq hρ0 hρ1 r i (q + 1))
    exact ⟨htilde, htrunc⟩

/-- **Proposition 3.2 (PSDness of all error terms)**: when `0 ≤ ρ ≤ 1`, all six residual matrices
appearing in `B_overwritten_err` and `B_pure_err` are symmetric positive semidefinite for all
nonnegative indices. -/
theorem prop_3_2_all_posSemidef {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i k q : ℕ) :
    (eaKFactorRec Mseq ρ k - rProcess Mseq ρ r k).PosSemidef ∧
    (bTildeOverwritten Mseq ρ r i q - bTruncOverwritten Mseq ρ r i q).PosSemidef ∧
    (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k).PosSemidef ∧
    (bTildeProcess Mseq ρ r k - bTruncProcess Mseq ρ r k).PosSemidef ∧
    (eaKFactorRec Mseq ρ (i + q) - bTildeOverwritten Mseq ρ r i q).PosSemidef ∧
    (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k).PosSemidef :=
  ⟨rProcess_sub_posSemidef Mseq hρ0 hρ1 r k,
    bTildeOverwritten_sub_bTruncOverwritten_posSemidef Mseq hρ0 hρ1 r i q,
    (bProcess_err_posSemidef Mseq hρ0 hρ1 r k).2,
    bTildeProcess_sub_bTruncProcess_posSemidef Mseq hρ0 hρ1 r k,
    (bOverwritten_err_posSemidef Mseq hρ0 hρ1 r i q).1,
    (bProcess_err_posSemidef Mseq hρ0 hρ1 r k).1⟩

/-- **Proposition 3.2 (`q = 1` corollary)**: one step after overwriting `B_i = R_i`, the error of
the overwritten process is at most that of the pure B-process in every unitarily invariant seminorm
`N` (`0 ≤ ρ ≤ 1`). -/
theorem prop_3_2_one_step_norm_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i : ℕ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin (eaKFactorRec Mseq ρ (i + 1) - bTildeOverwritten Mseq ρ r i 1)) ≤
      N (toEuclideanLin (eaKFactorRec Mseq ρ (i + 1) - bTildeProcess Mseq ρ r (i + 1))) := by
  have h1 := prop_3_2_overwritten_err Mseq ρ r i 1 le_rfl
  have h2 := prop_3_2_pure_err Mseq ρ r i 1 le_rfl
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_one] at h1 h2
  rw [h1, h2, map_smul toEuclideanLin, map_smul toEuclideanLin,
    map_smul_eq_mul, map_smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (prop_3_1_B_trunc Mseq hρ0 hρ1 r i N) (norm_nonneg ρ)

/-! ### 7. Section 3.3.1: Comparing `M~_{B, k}` and `B_k` -/

/-- **Section 3.3.1 decomposition**: `M_k - B_k = (M_k - M~_{B, k}) + (M~_{B, k} - B_k)`. -/
theorem sec_3_3_1_decomp {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) (ρ : ℝ) (r k : ℕ) :
    eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k =
      (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k) +
        (bTildeProcess Mseq ρ r k - bTruncProcess Mseq ρ r k) := by
  abel

/-- **Section 3.3.1 singular-value bound**: adding the PSD residual `M~_{B, k} - B_k` cannot
decrease any singular value of `M_k - M~_{B, k}` (`0 ≤ ρ ≤ 1`). -/
theorem sec_3_3_1_singularValues_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k j : ℕ) :
    (toEuclideanLin (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k)).singularValues j ≤
      (toEuclideanLin (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k)).singularValues j := by
  have hpsd := prop_3_2_all_posSemidef Mseq hρ0 hρ1 r 0 k 0
  have hdiff :
      (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k) -
        (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k) =
        bTildeProcess Mseq ρ r k - bTruncProcess Mseq ρ r k := by
    abel
  exact hpsd.2.2.2.2.2.singularValues_le_of_sub (hdiff ▸ hpsd.2.2.2.1) j

/-- **Section 3.3.1 norm comparison**: for `0 ≤ ρ ≤ 1`, in every unitarily invariant seminorm `N`,
`N (M_k - M~_{B, k}) ≤ N (M_k - B_k)`. -/
theorem sec_3_3_1_norm_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k : ℕ)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k)) ≤
      N (toEuclideanLin (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k)) := by
  have hpsd := prop_3_2_all_posSemidef Mseq hρ0 hρ1 r 0 k 0
  have hdiff :
      (eaKFactorRec Mseq ρ k - bTruncProcess Mseq ρ r k) -
        (eaKFactorRec Mseq ρ k - bTildeProcess Mseq ρ r k) =
        bTildeProcess Mseq ρ r k - bTruncProcess Mseq ρ r k := by
    abel
  exact hpsd.2.2.2.2.2.unitarilyInvariantSeminorm_le_of_sub (hdiff ▸ hpsd.2.2.2.1) N

/-! ### 8. Singular-Value Underestimation (Section 3.4, Line 488) -/

/-- **Section 3.4 (`line 488`) singular-value underestimation for `rProcess`**: when `0 ≤ ρ ≤ 1`,
every singular value of `M~_{R; k, r}` is at most the corresponding singular value of `M_k`. -/
theorem rProcess_singularValues_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k j : ℕ) :
    (toEuclideanLin (rProcess Mseq ρ r k)).singularValues j ≤
      (toEuclideanLin (eaKFactorRec Mseq ρ k)).singularValues j :=
  (rProcess_posSemidef Mseq hρ0 hρ1 r k).singularValues_le_of_sub
    (rProcess_sub_posSemidef Mseq hρ0 hρ1 r k) j

/-- **Section 3.4 (`line 488`) singular-value underestimation for `bTruncProcess`**: when
`0 ≤ ρ ≤ 1`, every singular value of `B_k` is at most the corresponding singular value of `M_k`. -/
theorem bTruncProcess_singularValues_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k j : ℕ) :
    (toEuclideanLin (bTruncProcess Mseq ρ r k)).singularValues j ≤
      (toEuclideanLin (eaKFactorRec Mseq ρ k)).singularValues j :=
  (bTruncProcess_posSemidef Mseq hρ0 hρ1 r k).singularValues_le_of_sub
    (prop_3_2_all_posSemidef Mseq hρ0 hρ1 r 0 k 0).2.2.1 j

/-- **Section 3.4 (`line 488`) singular-value underestimation for `bTildeProcess`**: when
`0 ≤ ρ ≤ 1`, every singular value of `M~_{B, k}` is at most the corresponding singular value of
`M_k`. -/
theorem bTildeProcess_singularValues_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r k j : ℕ) :
    (toEuclideanLin (bTildeProcess Mseq ρ r k)).singularValues j ≤
      (toEuclideanLin (eaKFactorRec Mseq ρ k)).singularValues j :=
  (bTildeProcess_posSemidef Mseq hρ0 hρ1 r k).singularValues_le_of_sub
    (prop_3_2_all_posSemidef Mseq hρ0 hρ1 r 0 k 0).2.2.2.2.2 j

/-- **Section 3.4 (`line 488`) singular-value underestimation for `bTildeOverwritten`**: when
`0 ≤ ρ ≤ 1`, every singular value of `M~^{R@i}_{B, i+q}` is at most that of `M_{i+q}`. -/
theorem bTildeOverwritten_singularValues_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i q j : ℕ) :
    (toEuclideanLin (bTildeOverwritten Mseq ρ r i q)).singularValues j ≤
      (toEuclideanLin (eaKFactorRec Mseq ρ (i + q))).singularValues j :=
  (bTildeOverwritten_posSemidef Mseq hρ0 hρ1 r i q).singularValues_le_of_sub
    (prop_3_2_all_posSemidef Mseq hρ0 hρ1 r i 0 q).2.2.2.2.1 j

/-- **Section 3.4 (`line 488`) singular-value underestimation for `bTruncOverwritten`**: when
`0 ≤ ρ ≤ 1`, every singular value of `B^{R@i}_{i+q}` is at most that of `M_{i+q}`. -/
theorem bTruncOverwritten_singularValues_le {d nBS : ℕ}
    (Mseq : ℕ → Matrix (Fin d) (Fin nBS) ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (r i q j : ℕ) :
    (toEuclideanLin (bTruncOverwritten Mseq ρ r i q)).singularValues j ≤
      (toEuclideanLin (eaKFactorRec Mseq ρ (i + q))).singularValues j := by
  have hpsd := prop_3_2_all_posSemidef Mseq hρ0 hρ1 r i 0 q
  have hsub :
      (eaKFactorRec Mseq ρ (i + q) - bTruncOverwritten Mseq ρ r i q).PosSemidef := by
    have hsplit :
        eaKFactorRec Mseq ρ (i + q) - bTruncOverwritten Mseq ρ r i q =
          (eaKFactorRec Mseq ρ (i + q) - bTildeOverwritten Mseq ρ r i q) +
            (bTildeOverwritten Mseq ρ r i q - bTruncOverwritten Mseq ρ r i q) := by
      abel
    rw [hsplit]
    exact hpsd.2.2.2.2.1.add hpsd.2.1
  exact (bTruncOverwritten_posSemidef Mseq hρ0 hρ1 r i q).singularValues_le_of_sub hsub j

end Papers.arxiv_2210_08494

end
