module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perfect Y. Gidisu, Michiel E. Hochstenbach,
   "A Restricted SVD Type CUR Decomposition for Matrix Triplets", arXiv:2204.02113 (v5),
   https://arxiv.org/abs/2204.02113, DOI: https://doi.org/10.1137/22m1500666. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02113.DeimConnections

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Truncated RSVD Bounds, Projector Invariance, and Projection Error Bounds

Formalization of the first part of Section 3.2 (Theorem 3.3 setup and projection bounds,
`RSVD_CUR.tex` L345–471) of *A Restricted SVD Type CUR Decomposition for Matrix Triplets*
(`arXiv:2204.02113v5`):

1. Rank-`k` truncated RSVD (Eq. (3.3)), remainder identities (Eq. (3.4)),
   and spectral-norm error bounds for `(A_k, B_k, G_k)`.
2. Full QR factorizations and block identities (Eq. (3.5), Eq. (3.9),
   Eq. (3.10)) for `Z` and `W`.
3. DEIM selection injectivity from invertibility, QR basis-change invariance of oblique
   projectors, and Szyld's spectral-norm bounds for `1 - ℙ` and `1 - 𝕊`.
4. Orthogonal and oblique projection error bounds for `A`, `B`, and `G`.
   (Sorensen–Embree Lemma 4.2, Theorem 3.3, and the joint non-vacuity witness are in
   `Theorem1.lean`.)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2204_02113

/-! ### 1. Truncated RSVD, Remainders, and Bounds (Eq. (3.3), Eq. (3.4)) -/

section TruncatedRSVD

/-- Rank-`k` truncated RSVD approximation of `A`:
`A_k = Z_k * D_{A_k} * W_kᵀ` (Eq. (3.3)). -/
@[nolint defsWithUnderscore]
def rsvdTruncA {m n l d k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (R : RestrictedSVD m n l d) :
    Matrix (Fin m) (Fin n) ℝ :=
  leftCols hm R.Z * subBlock11 hm hn R.DA * (leftCols hn R.W)ᵀ

/-- Definitional equation for `rsvdTruncA`. -/
theorem rsvdTruncA_def {m n l d k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (R : RestrictedSVD m n l d) :
    rsvdTruncA hm hn R = leftCols hm R.Z * subBlock11 hm hn R.DA * (leftCols hn R.W)ᵀ := by rfl

/-- Rank-`k` truncated RSVD approximation of `B`:
`B_k = Z_k * D_{B_k} * U_kᵀ` (Eq. (3.3)). -/
@[nolint defsWithUnderscore]
def rsvdTruncB {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l) (R : RestrictedSVD m n l d) :
    Matrix (Fin m) (Fin l) ℝ :=
  leftCols hm R.Z * subBlock11 hm hl R.DB * (leftCols hl R.U)ᵀ

/-- Definitional equation for `rsvdTruncB`. -/
theorem rsvdTruncB_def {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l) (R : RestrictedSVD m n l d) :
    rsvdTruncB hm hl R = leftCols hm R.Z * subBlock11 hm hl R.DB * (leftCols hl R.U)ᵀ := by rfl

/-- Rank-`k` truncated RSVD approximation of `G`:
`G_k = V_k * D_{G_k} * W_kᵀ` (Eq. (3.3)). -/
@[nolint defsWithUnderscore]
def rsvdTruncG {m n l d k : ℕ} (hd : k ≤ d) (hn : k ≤ n) (R : RestrictedSVD m n l d) :
    Matrix (Fin d) (Fin n) ℝ :=
  leftCols hd R.V * subBlock11 hd hn R.DG * (leftCols hn R.W)ᵀ

/-- Definitional equation for `rsvdTruncG`. -/
theorem rsvdTruncG_def {m n l d k : ℕ} (hd : k ≤ d) (hn : k ≤ n) (R : RestrictedSVD m n l d) :
    rsvdTruncG hd hn R = leftCols hd R.V * subBlock11 hd hn R.DG * (leftCols hn R.W)ᵀ := by rfl

/-- Exact rank-`k` RSVD remainder identity for `A` (Eq. (3.4)):
`A - A_k = Ẑ D̂_A Ŵᵀ`. -/
theorem rsvd_sub_truncA_eq {m n l d k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA) :
    A - rsvdTruncA hm hn R =
      rightCols hm R.Z * subBlock22 hm hn R.DA * (rightCols hn R.W)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, hA, _⟩
  rw [hA, mul_blockDiag_mul_transpose hm hn R.Z R.DA R.W
    (isMainDiagonal_subBlock12 hm hn hDA) (isMainDiagonal_subBlock21 hm hn hDA),
    rsvdTruncA_def, add_sub_cancel_left]

/-- Exact rank-`k` RSVD remainder identity for `B` (Eq. (3.4)):
`B - B_k = Ẑ D̂_B Ûᵀ`. -/
theorem rsvd_sub_truncB_eq {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB) :
    B - rsvdTruncB hm hl R =
      rightCols hm R.Z * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, _, hB, _⟩
  rw [hB, mul_blockDiag_mul_transpose hm hl R.Z R.DB R.U
    (isMainDiagonal_subBlock12 hm hl hDB) (isMainDiagonal_subBlock21 hm hl hDB),
    rsvdTruncB_def, add_sub_cancel_left]

/-- Exact rank-`k` RSVD remainder identity for `G` (Eq. (3.4)):
`G - G_k = V̂ D̂_G Ŵᵀ`. -/
theorem rsvd_sub_truncG_eq {m n l d k : ℕ} (hd : k ≤ d) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG) :
    G - rsvdTruncG hd hn R =
      rightCols hd R.V * subBlock22 hd hn R.DG * (rightCols hn R.W)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, _, _, hG⟩
  rw [hG, mul_blockDiag_mul_transpose hd hn R.V R.DG R.W
    (isMainDiagonal_subBlock12 hd hn hDG) (isMainDiagonal_subBlock21 hd hn hDG),
    rsvdTruncG_def, add_sub_cancel_left]

/-- Exact rank-`k` RSVD remainder identities (Eq. (3.4)):
`A - A_k = Ẑ D̂_A Ŵᵀ`, `B - B_k = Ẑ D̂_B Ûᵀ`, `G - G_k = V̂ D̂_G Ŵᵀ`. -/
theorem rsvd_sub_trunc_eq {m n l d k : ℕ} (hm : k ≤ m) (hn : k ≤ n) (hl : k ≤ l) (hd : k ≤ d)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G)
    (hDA : IsMainDiagonal R.DA) (hDB : IsMainDiagonal R.DB) (hDG : IsMainDiagonal R.DG) :
    A - rsvdTruncA hm hn R =
        rightCols hm R.Z * subBlock22 hm hn R.DA * (rightCols hn R.W)ᵀ ∧
      B - rsvdTruncB hm hl R =
        rightCols hm R.Z * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ ∧
      G - rsvdTruncG hd hn R =
        rightCols hd R.V * subBlock22 hd hn R.DG * (rightCols hn R.W)ᵀ :=
  ⟨rsvd_sub_truncA_eq hm hn hR hDA, rsvd_sub_truncB_eq hm hl hR hDB,
    rsvd_sub_truncG_eq hd hn hR hDG⟩

private lemma spectralNorm_subBlock22_le_of_isMainDiagonal {m n k : ℕ} (hkm : k < m) (hkn : k < n)
    {D : Matrix (Fin m) (Fin n) ℝ} (hD : IsMainDiagonal D)
    (hD_nn : ∀ t : Fin (min m n),
      0 ≤ D (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hD_anti : Antitone fun t : Fin (min m n) ↦
      D (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t)) :
    Matrix.spectralNorm (subBlock22 hkm.le hkn.le D) ≤ D ⟨k, hkm⟩ ⟨k, hkn⟩ := by
  let kidx : Fin (min m n) := ⟨k, lt_min hkm hkn⟩
  have hk_nn : 0 ≤ D ⟨k, hkm⟩ ⟨k, hkn⟩ := hD_nn kidx
  refine spectralNorm_le_of_isMainDiagonal (isMainDiagonal_subBlock22 hkm.le hkn.le hD)
    hk_nn fun i j hij ↦ ?_
  have hi_val : k + i.1 < m := by
    have := (finSplitEquiv hkm.le (Sum.inr i)).2
    rwa [finSplitEquiv_inr] at this
  have hj_val : k + j.1 < n := by
    have := (finSplitEquiv hkn.le (Sum.inr j)).2
    rwa [finSplitEquiv_inr] at this
  have hij' : k + i.1 = k + j.1 := by omega
  let tidx : Fin (min m n) := ⟨k + i.1, lt_min hi_val (hij' ▸ hj_val)⟩
  have hle : kidx ≤ tidx := Nat.le_add_right k i.1
  have hnn := hD_nn tidx
  have hanti := hD_anti hle
  have hsub_eq : subBlock22 hkm.le hkn.le D i j =
      D (Fin.castLE (min_le_left m n) tidx) (Fin.castLE (min_le_right m n) tidx) := by
    rw [subBlock22_apply]
    congr 1 <;> ext <;> simp [tidx, hij']
  rw [hsub_eq, abs_of_nonneg hnn]
  exact hanti

private lemma spectralNorm_subBlock22_DB_le_one {m l k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {DB : Matrix (Fin m) (Fin l) ℝ} (hDB : IsMainDiagonal DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l), (i : ℕ) = (j : ℕ) → 0 ≤ DB i j ∧ DB i j ≤ 1) :
    Matrix.spectralNorm (subBlock22 hm hl DB) ≤ 1 := by
  refine spectralNorm_le_of_isMainDiagonal (isMainDiagonal_subBlock22 hm hl hDB)
    zero_le_one fun i j hij ↦ ?_
  rw [subBlock22_apply]
  have hdiag := hDB_bounds (finSplitEquiv hm (Sum.inr i)) (finSplitEquiv hl (Sum.inr j))
    (by simp only [finSplitEquiv_inr]; omega)
  rw [abs_of_nonneg hdiag.1]
  exact hdiag.2

/-- Truncated RSVD spectral-norm bound for `A` (`RSVD_CUR.tex` L377):
`‖A - A_k‖ ≤ α_{k+1} * ‖Ẑ‖ * ‖Ŵ‖`. -/
theorem rsvd_truncA_spectralNorm_le {m n l d k : ℕ} (hkm : k < m) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t)) :
    Matrix.spectralNorm (A - rsvdTruncA hkm.le hkn.le R) ≤
      R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkm.le R.Z) *
        Matrix.spectralNorm (rightCols hkn.le R.W) := by
  have hsub := rsvd_sub_truncA_eq hkm.le hkn.le hR hDA
  have hD22_norm := spectralNorm_subBlock22_le_of_isMainDiagonal hkm hkn hDA hDA_nn hDA_anti
  calc Matrix.spectralNorm (A - rsvdTruncA hkm.le hkn.le R)
      = Matrix.spectralNorm
          (rightCols hkm.le R.Z * subBlock22 hkm.le hkn.le R.DA * (rightCols hkn.le R.W)ᵀ) := by
          rw [hsub]
    _ ≤ Matrix.spectralNorm (rightCols hkm.le R.Z * subBlock22 hkm.le hkn.le R.DA) *
          Matrix.spectralNorm (rightCols hkn.le R.W)ᵀ := Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm (rightCols hkm.le R.Z) *
          Matrix.spectralNorm (subBlock22 hkm.le hkn.le R.DA)) *
          Matrix.spectralNorm (rightCols hkn.le R.W) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
            (Matrix.spectralNorm_nonneg _)
    _ ≤ (Matrix.spectralNorm (rightCols hkm.le R.Z) * R.DA ⟨k, hkm⟩ ⟨k, hkn⟩) *
          Matrix.spectralNorm (rightCols hkn.le R.W) := by
          refine mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg _)
          exact mul_le_mul_of_nonneg_left hD22_norm (Matrix.spectralNorm_nonneg _)
    _ = R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkm.le R.Z) *
          Matrix.spectralNorm (rightCols hkn.le R.W) := by ring

/-- Truncated RSVD spectral-norm bound for `B` (`RSVD_CUR.tex` L379):
`‖B - B_k‖ ≤ ‖Ẑ‖`. -/
theorem rsvd_truncB_spectralNorm_le {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1) :
    Matrix.spectralNorm (B - rsvdTruncB hm hl R) ≤ Matrix.spectralNorm (rightCols hm R.Z) := by
  have hsub := rsvd_sub_truncB_eq hm hl hR hDB
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, _⟩
  have hUhat : (rightCols hl R.U).IsOrthonormalCols := rightCols_isOrthonormalCols hl hU
  have hD22_norm := spectralNorm_subBlock22_DB_le_one hm hl hDB hDB_bounds
  calc Matrix.spectralNorm (B - rsvdTruncB hm hl R)
      = Matrix.spectralNorm
          (rightCols hm R.Z * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ) := by rw [hsub]
    _ = Matrix.spectralNorm (rightCols hm R.Z * subBlock22 hm hl R.DB) :=
          hUhat.spectralNorm_mul_transpose_right _
    _ ≤ Matrix.spectralNorm (rightCols hm R.Z) * Matrix.spectralNorm (subBlock22 hm hl R.DB) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (rightCols hm R.Z) * 1 :=
          mul_le_mul_of_nonneg_left hD22_norm (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (rightCols hm R.Z) := mul_one _

/-- Truncated RSVD spectral-norm bound for `G` (`RSVD_CUR.tex` L379):
`‖G - G_k‖ ≤ γ_{k+1} * ‖Ŵ‖`. -/
theorem rsvd_truncG_spectralNorm_le {m n l d k : ℕ} (hkd : k < d) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t)) :
    Matrix.spectralNorm (G - rsvdTruncG hkd.le hkn.le R) ≤
      R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkn.le R.W) := by
  have hsub := rsvd_sub_truncG_eq hkd.le hkn.le hR hDG
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, hV, _⟩
  have hVhat : (rightCols hkd.le R.V).IsOrthonormalCols := rightCols_isOrthonormalCols hkd.le hV
  have hD22_norm := spectralNorm_subBlock22_le_of_isMainDiagonal hkd hkn hDG hDG_nn hDG_anti
  calc Matrix.spectralNorm (G - rsvdTruncG hkd.le hkn.le R)
      = Matrix.spectralNorm
          (rightCols hkd.le R.V *
            (subBlock22 hkd.le hkn.le R.DG * (rightCols hkn.le R.W)ᵀ)) := by
          rw [hsub, Matrix.mul_assoc]
    _ = Matrix.spectralNorm (subBlock22 hkd.le hkn.le R.DG * (rightCols hkn.le R.W)ᵀ) :=
          hVhat.spectralNorm_mul_left _
    _ ≤ Matrix.spectralNorm (subBlock22 hkd.le hkn.le R.DG) *
          Matrix.spectralNorm (rightCols hkn.le R.W)ᵀ := Matrix.spectralNorm_mul_le _ _
    _ ≤ R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkn.le R.W) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right hD22_norm (Matrix.spectralNorm_nonneg _)

end TruncatedRSVD

/-! ### 2. QR Factorizations and Block Identities (Eq. (3.5), Eq. (3.10)) -/

section QRBlockIdentities

/-- Left-column block product with an upper-triangular square factor (Eq. (3.5)):
`leftCols hm (Q * T) = leftCols hm Q * subBlock11 hm hm T`. -/
theorem leftCols_mul_eq_mul_subBlock11 {m k : ℕ} (hm : k ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℝ) {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsUpperTriangular) :
    leftCols hm (Q * T) = leftCols hm Q * subBlock11 hm hm T := by
  ext i j
  rw [leftCols_apply, mul_split hm Q T, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hzero : (∑ b : Fin (m - k), rightCols hm Q i b *
      botRows hm T b (Fin.castLE hm j)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      have hsub : botRows hm T b (Fin.castLE hm j) = subBlock21 hm hm T b j := by simp
      rw [hsub, isUpperTriangular_subBlock21 hm hT, Matrix.zero_apply, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ by simp

/-- Right-column block product (Eq. (3.5)):
`rightCols hm (Q * T) = Q * rightCols hm T`. -/
theorem rightCols_mul_eq {m k : ℕ} (hm : k ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (T : Matrix (Fin m) (Fin m) ℝ) :
    rightCols hm (Q * T) = Q * rightCols hm T := by
  ext i j
  simp [rightCols_apply, Matrix.mul_apply]

/-- Spectral norm of `subBlock22 hm hn T` is bounded by `spectralNorm (rightCols hn T)`
(`RSVD_CUR.tex` L486). -/
theorem spectralNorm_subBlock22_le_rightCols {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (T : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.spectralNorm (subBlock22 hm hn T) ≤ Matrix.spectralNorm (rightCols hn T) := by
  have hsub : subBlock22 hm hn T = (rightCols hn T).submatrix (finSplitEquiv hm ∘ Sum.inr) id := by
    ext i j; simp [subBlock22_apply, rightCols_apply]
  rw [hsub]
  exact spectralNorm_submatrix_le (rightCols hn T)
    ((finSplitEquiv hm).injective.comp Sum.inr_injective) Function.injective_id

/-- Existence of full invertible QR factorizations `R.Z = QZ * TZ` and `R.W = QW * TW`
for any Restricted SVD `R` (`RSVD_CUR.tex` L384–392). -/
theorem exists_qr_of_isRestrictedSVD {m n l d : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) :
    (∃ QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ, ∃ TZ : Matrix (Fin m) (Fin m) ℝ,
      TZ.IsUpperTriangular ∧ IsUnit TZ ∧ R.Z = QZ * TZ) ∧
    (∃ QW ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ TW : Matrix (Fin n) (Fin n) ℝ,
      TW.IsUpperTriangular ∧ IsUnit TW ∧ R.W = QW * TW) := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, hZ, hW, _⟩
  have aux : ∀ {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}, IsUnit M →
      ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ, ∃ T : Matrix (Fin p) (Fin p) ℝ,
        T.IsUpperTriangular ∧ IsUnit T ∧ M = Q * T := by
    intro p M hM
    obtain ⟨Q, hQ_u, T, hT_trap, _, hMT⟩ := Matrix.exists_qr_factorization M
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr <| by
        simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using Matrix.mem_unitaryGroup_iff.mp hQ_u
    have hT_tri : T.IsUpperTriangular :=
      Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp hT_trap
    have hT_unit : IsUnit T := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : IsUnit (Q.det * T.det) := by
        rw [← Matrix.det_mul, ← hMT]
        exact (Matrix.isUnit_iff_isUnit_det M).mp hM
      exact isUnit_of_mul_isUnit_right hdet
    exact ⟨Q, hQ, T, hT_tri, hT_unit, hMT⟩
  exact ⟨aux hZ, aux hW⟩

end QRBlockIdentities

/-! ### 3. Projector Invariance and Szyld Norm Bounds (L408, L433–434, L454–455) -/

section ProjectorSzyld

/-- Invertibility of `E_pᵀ * U` implies injectivity of the selector `p`. -/
theorem injective_of_isUnit_transpose_deimSelectionMatrix_mul {m k : ℕ} {p : Fin k → Fin m}
    {U : Matrix (Fin m) (Fin k) ℝ} (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U)) :
    Function.Injective p := by
  intro a b hab
  by_contra hne
  have hrow : ((Matrix.deimSelectionMatrix p)ᵀ * U) a =
      ((Matrix.deimSelectionMatrix p)ᵀ * U) b := by
    ext j
    simp [Matrix.transpose_deimSelectionMatrix_mul, hab]
  have hdet0 : ((Matrix.deimSelectionMatrix p)ᵀ * U).det = 0 :=
    Matrix.det_zero_of_row_eq hne hrow
  have hdet_unit := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  rw [hdet0] at hdet_unit
  exact not_isUnit_zero hdet_unit

/-- Invertibility of `Uᵀ * E_p` implies injectivity of the selector `p`. -/
theorem injective_of_isUnit_mul_deimSelectionMatrix {m k : ℕ} {p : Fin k → Fin m}
    {U : Matrix (Fin m) (Fin k) ℝ} (hInv : IsUnit (Uᵀ * Matrix.deimSelectionMatrix p)) :
    Function.Injective p := by
  have hInvT : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * U) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have htr : ((Matrix.deimSelectionMatrix p)ᵀ * U) = (Uᵀ * Matrix.deimSelectionMatrix p)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
  exact injective_of_isUnit_transpose_deimSelectionMatrix_mul hInvT

/-- Right-factor QR invariance of the left DEIM projector (`RSVD_CUR.tex` L408):
if `Z_k = Q_{Z_k} * T_{Z_k}` with `T_{Z_k}` and `Sᵀ Q_{Z_k}` invertible, then
`Z_k (Sᵀ Z_k)⁻¹ Sᵀ = Q_{Z_k} (Sᵀ Q_{Z_k})⁻¹ Sᵀ`. -/
theorem deimProj_qr_invariant {m k : ℕ} {Z_k Q_Zk S : Matrix (Fin m) (Fin k) ℝ}
    {T_Zk : Matrix (Fin k) (Fin k) ℝ} (hZ : Z_k = Q_Zk * T_Zk)
    (hT : IsUnit T_Zk) (hSQ : IsUnit (Sᵀ * Q_Zk)) :
    Z_k * (Sᵀ * Z_k)⁻¹ * Sᵀ = Q_Zk * (Sᵀ * Q_Zk)⁻¹ * Sᵀ := by
  have hT_det : IsUnit T_Zk.det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hSQ_det : IsUnit (Sᵀ * Q_Zk).det := (Matrix.isUnit_iff_isUnit_det _).mp hSQ
  have hprod : (Sᵀ * Z_k) * (T_Zk⁻¹ * (Sᵀ * Q_Zk)⁻¹) = 1 := by
    calc (Sᵀ * Z_k) * (T_Zk⁻¹ * (Sᵀ * Q_Zk)⁻¹)
        = (Sᵀ * Q_Zk) * (T_Zk * T_Zk⁻¹) * (Sᵀ * Q_Zk)⁻¹ := by
            rw [hZ]; simp only [Matrix.mul_assoc]
      _ = (Sᵀ * Q_Zk) * (Sᵀ * Q_Zk)⁻¹ := by
            rw [Matrix.mul_nonsing_inv T_Zk hT_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv (Sᵀ * Q_Zk) hSQ_det
  have hinv : (Sᵀ * Z_k)⁻¹ = T_Zk⁻¹ * (Sᵀ * Q_Zk)⁻¹ := Matrix.inv_eq_right_inv hprod
  rw [hinv, hZ]
  calc Q_Zk * T_Zk * (T_Zk⁻¹ * (Sᵀ * Q_Zk)⁻¹) * Sᵀ
      = Q_Zk * (T_Zk * T_Zk⁻¹) * (Sᵀ * Q_Zk)⁻¹ * Sᵀ := by simp only [Matrix.mul_assoc]
    _ = Q_Zk * (Sᵀ * Q_Zk)⁻¹ * Sᵀ := by
        rw [Matrix.mul_nonsing_inv T_Zk hT_det, Matrix.mul_one]

/-- Right-factor QR invariance of the right DEIM projector (`RSVD_CUR.tex` L408):
if `W_k = Q_{W_k} * T_{W_k}` with `T_{W_k}` and `Q_{W_k}ᵀ P` invertible, then
`P (W_kᵀ P)⁻¹ W_kᵀ = P (Q_{W_k}ᵀ P)⁻¹ Q_{W_k}ᵀ`. -/
theorem rightDeimProj_qr_invariant {n k : ℕ} {W_k Q_Wk P : Matrix (Fin n) (Fin k) ℝ}
    {T_Wk : Matrix (Fin k) (Fin k) ℝ} (hW : W_k = Q_Wk * T_Wk)
    (hT : IsUnit T_Wk) (hQP : IsUnit (Q_Wkᵀ * P)) :
    P * (W_kᵀ * P)⁻¹ * W_kᵀ = P * (Q_Wkᵀ * P)⁻¹ * Q_Wkᵀ := by
  have hTt : IsUnit T_Wkᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hT_det : IsUnit T_Wkᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp hTt
  have hQP_det : IsUnit (Q_Wkᵀ * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hQP
  have hWt : W_kᵀ = T_Wkᵀ * Q_Wkᵀ := by rw [hW, Matrix.transpose_mul]
  have hprod : (W_kᵀ * P) * ((Q_Wkᵀ * P)⁻¹ * (T_Wkᵀ)⁻¹) = 1 := by
    calc (W_kᵀ * P) * ((Q_Wkᵀ * P)⁻¹ * (T_Wkᵀ)⁻¹)
        = T_Wkᵀ * ((Q_Wkᵀ * P) * (Q_Wkᵀ * P)⁻¹) * (T_Wkᵀ)⁻¹ := by
            rw [hWt]; simp only [Matrix.mul_assoc]
      _ = T_Wkᵀ * (T_Wkᵀ)⁻¹ := by
            rw [Matrix.mul_nonsing_inv (Q_Wkᵀ * P) hQP_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv T_Wkᵀ hT_det
  have hinv : (W_kᵀ * P)⁻¹ = (Q_Wkᵀ * P)⁻¹ * (T_Wkᵀ)⁻¹ := Matrix.inv_eq_right_inv hprod
  rw [hinv, hWt]
  calc P * ((Q_Wkᵀ * P)⁻¹ * (T_Wkᵀ)⁻¹) * (T_Wkᵀ * Q_Wkᵀ)
      = P * (Q_Wkᵀ * P)⁻¹ * ((T_Wkᵀ)⁻¹ * T_Wkᵀ) * Q_Wkᵀ := by simp only [Matrix.mul_assoc]
    _ = P * (Q_Wkᵀ * P)⁻¹ * Q_Wkᵀ := by
        rw [Matrix.nonsing_inv_mul T_Wkᵀ hT_det, Matrix.mul_one]

/-- Szyld's spectral-norm inequality for a left DEIM projector (`0 < k`):
`‖1 - deimProj U E_s‖ ≤ ‖(E_sᵀ * U)⁻¹‖`. -/
theorem spectralNorm_one_sub_deimProj_le {m k : ℕ} (hk0 : 0 < k)
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    {s : Fin k → Fin m} (hInv : IsUnit ((Matrix.deimSelectionMatrix s)ᵀ * U)) :
    Matrix.spectralNorm (1 - Matrix.deimProj U (Matrix.deimSelectionMatrix s)) ≤
      Matrix.spectralNorm ((Matrix.deimSelectionMatrix s)ᵀ * U)⁻¹ := by
  let _ : NeZero k := ⟨hk0.ne'⟩
  have hU_q : Matrix.IsQOrthonormal (1 : Matrix (Fin m) (Fin m) ℝ) U :=
    isQOrthonormal_one_of_isOrthonormalCols hU
  have hs_inj : Function.Injective s :=
    injective_of_isUnit_transpose_deimSelectionMatrix_mul hInv
  rw [← qOpNorm_one_eq_spectralNorm, ← qOpNorm_one_eq_spectralNorm]
  exact (Matrix.qOpNorm_one_sub_deimProj_le_qOpNorm_deimProj (Matrix.PosDef.one (R := ℝ)) hInv)
    |>.trans_eq (Matrix.qOpNorm_deimProj_eq_qOpNorm_inv hU_q hs_inj)

/-- For `k < m`, a rank-`k` DEIM projector is strictly distinct from `1_m`
(`RSVD_CUR.tex` L454). -/
theorem deimProj_ne_one_of_lt {m k : ℕ} (hkm : k < m)
    {U E : Matrix (Fin m) (Fin k) ℝ} (hInv : IsUnit (Eᵀ * U)) :
    Matrix.deimProj U E ≠ 1 := by
  intro h1
  have htr : Matrix.trace (Matrix.deimProj U E) = (k : ℝ) := by
    have hdet : IsUnit (Eᵀ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
    rw [Matrix.deimProj_def, Matrix.trace_mul_comm (U * (Eᵀ * U)⁻¹) Eᵀ,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (Eᵀ * U) hdet,
      Matrix.trace_one, Fintype.card_fin]
  have htr1 : Matrix.trace (1 : Matrix (Fin m) (Fin m) ℝ) = (m : ℝ) := by
    rw [Matrix.trace_one, Fintype.card_fin]
  have hkm_real : (k : ℝ) ≠ (m : ℝ) := (Nat.cast_injective (R := ℝ)).ne hkm.ne
  exact hkm_real (by rw [← htr, h1, htr1])

/-- Szyld's spectral-norm equality for a nontrivial left DEIM projector (`0 < k < m`):
`‖1 - deimProj U E_s‖ = ‖deimProj U E_s‖ = ‖(E_sᵀ * U)⁻¹‖` (`RSVD_CUR.tex` L455). -/
theorem spectralNorm_one_sub_deimProj_eq {m k : ℕ} (hk0 : 0 < k) (hkm : k < m)
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    {s : Fin k → Fin m} (hInv : IsUnit ((Matrix.deimSelectionMatrix s)ᵀ * U)) :
    Matrix.spectralNorm (1 - Matrix.deimProj U (Matrix.deimSelectionMatrix s)) =
        Matrix.spectralNorm ((Matrix.deimSelectionMatrix s)ᵀ * U)⁻¹ ∧
      Matrix.spectralNorm (1 - Matrix.deimProj U (Matrix.deimSelectionMatrix s)) =
        Matrix.spectralNorm (Matrix.deimProj U (Matrix.deimSelectionMatrix s)) := by
  let _ : NeZero k := ⟨hk0.ne'⟩
  have hU_q : Matrix.IsQOrthonormal (1 : Matrix (Fin m) (Fin m) ℝ) U :=
    isQOrthonormal_one_of_isOrthonormalCols hU
  have hs_inj : Function.Injective s :=
    injective_of_isUnit_transpose_deimSelectionMatrix_mul hInv
  have hne1 : Matrix.deimProj U (Matrix.deimSelectionMatrix s) ≠ 1 :=
    deimProj_ne_one_of_lt hkm hInv
  rw [← qOpNorm_one_eq_spectralNorm, ← qOpNorm_one_eq_spectralNorm,
    ← qOpNorm_one_eq_spectralNorm]
  have hsz := Matrix.qOpNorm_one_sub_deimProj_eq_qOpNorm_deimProj (Matrix.PosDef.one (R := ℝ))
    hInv hne1
  exact ⟨hsz.trans (Matrix.qOpNorm_deimProj_eq_qOpNorm_inv hU_q hs_inj), hsz⟩

private lemma rightDeimProj_transpose_eq {n k : ℕ} (U P : Matrix (Fin n) (Fin k) ℝ) :
    (P * (Uᵀ * P)⁻¹ * Uᵀ)ᵀ = Matrix.deimProj U P := by
  rw [Matrix.deimProj_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- Szyld's spectral-norm inequality for a right DEIM projector (`0 < k`):
`‖1 - P (Uᵀ P)⁻¹ Uᵀ‖ ≤ ‖(Uᵀ P)⁻¹‖`. -/
theorem spectralNorm_one_sub_rightDeimProj_le {n k : ℕ} (hk0 : 0 < k)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    {p : Fin k → Fin n} (hInv : IsUnit (Uᵀ * Matrix.deimSelectionMatrix p)) :
    Matrix.spectralNorm
        (1 - Matrix.deimSelectionMatrix p * (Uᵀ * Matrix.deimSelectionMatrix p)⁻¹ * Uᵀ) ≤
      Matrix.spectralNorm (Uᵀ * Matrix.deimSelectionMatrix p)⁻¹ := by
  let P := Matrix.deimSelectionMatrix p
  have hInvT : IsUnit (Pᵀ * U) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have htr : Pᵀ * U = (Uᵀ * P)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hnorm_lhs : Matrix.spectralNorm (1 - P * (Uᵀ * P)⁻¹ * Uᵀ) =
      Matrix.spectralNorm (1 - Matrix.deimProj U P) := by
    rw [← Matrix.spectralNorm_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      rightDeimProj_transpose_eq]
  have hnorm_rhs : Matrix.spectralNorm (Pᵀ * U)⁻¹ = Matrix.spectralNorm (Uᵀ * P)⁻¹ := by
    rw [← Matrix.spectralNorm_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hnorm_lhs, ← hnorm_rhs]
  exact spectralNorm_one_sub_deimProj_le hk0 hU hInvT

/-- Szyld's spectral-norm equality for a nontrivial right DEIM projector (`0 < k < n`):
`‖1 - P (Uᵀ P)⁻¹ Uᵀ‖ = ‖P (Uᵀ P)⁻¹ Uᵀ‖ = ‖(Uᵀ P)⁻¹‖` (`RSVD_CUR.tex` L434). -/
theorem spectralNorm_one_sub_rightDeimProj_eq {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    {U : Matrix (Fin n) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    {p : Fin k → Fin n} (hInv : IsUnit (Uᵀ * Matrix.deimSelectionMatrix p)) :
    Matrix.spectralNorm
          (1 - Matrix.deimSelectionMatrix p * (Uᵀ * Matrix.deimSelectionMatrix p)⁻¹ * Uᵀ) =
        Matrix.spectralNorm (Uᵀ * Matrix.deimSelectionMatrix p)⁻¹ ∧
      Matrix.spectralNorm
          (1 - Matrix.deimSelectionMatrix p * (Uᵀ * Matrix.deimSelectionMatrix p)⁻¹ * Uᵀ) =
        Matrix.spectralNorm
          (Matrix.deimSelectionMatrix p * (Uᵀ * Matrix.deimSelectionMatrix p)⁻¹ * Uᵀ) := by
  let P := Matrix.deimSelectionMatrix p
  have hInvT : IsUnit (Pᵀ * U) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have htr : Pᵀ * U = (Uᵀ * P)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hsz := spectralNorm_one_sub_deimProj_eq hk0 hkn hU hInvT
  have hnorm_lhs : Matrix.spectralNorm (1 - P * (Uᵀ * P)⁻¹ * Uᵀ) =
      Matrix.spectralNorm (1 - Matrix.deimProj U P) := by
    rw [← Matrix.spectralNorm_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      rightDeimProj_transpose_eq]
  have hnorm_proj : Matrix.spectralNorm (P * (Uᵀ * P)⁻¹ * Uᵀ) =
      Matrix.spectralNorm (Matrix.deimProj U P) := by
    rw [← Matrix.spectralNorm_transpose, rightDeimProj_transpose_eq]
  have hnorm_rhs : Matrix.spectralNorm (Pᵀ * U)⁻¹ = Matrix.spectralNorm (Uᵀ * P)⁻¹ := by
    rw [← Matrix.spectralNorm_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hnorm_lhs, hnorm_proj, ← hnorm_rhs]
  exact hsz

end ProjectorSzyld

/-! ### 4. Orthogonal and Oblique Projection Error Bounds (`RSVD_CUR.tex` L430–471) -/

section ProjectionErrorBounds

private lemma leftCols_mul_transpose_mul_rightCols {n k : ℕ} (hn : k ≤ n)
    {Q T : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hT : T.IsUpperTriangular) :
    (leftCols hn (Q * T))ᵀ * rightCols hn Q = 0 := by
  rw [leftCols_mul_eq_mul_subBlock11 hn Q hT, Matrix.transpose_mul, Matrix.mul_assoc,
    leftCols_transpose_mul_rightCols hn hQ, Matrix.mul_zero]

private lemma rightCols_transpose_mul_leftCols_mul {m k : ℕ} (hm : k ≤ m)
    {Q T : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hT : T.IsUpperTriangular) :
    (rightCols hm Q)ᵀ * leftCols hm (Q * T) = 0 := by
  rw [leftCols_mul_eq_mul_subBlock11 hm Q hT, ← Matrix.mul_assoc,
    rightCols_transpose_mul_leftCols hm hQ, Matrix.zero_mul]

private lemma rightCols_mul_transpose_mul_rightCols {n k : ℕ} (hn : k ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (T : Matrix (Fin n) (Fin n) ℝ) :
    (rightCols hn (Q * T))ᵀ * rightCols hn Q = (subBlock22 hn hn T)ᵀ := by
  have hQQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  ext a b
  rw [rightCols_mul_eq, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_apply]
  have hQcol : ∀ i : Fin n, (Qᵀ * rightCols hn Q) i b =
      (1 : Matrix (Fin n) (Fin n) ℝ) i (finSplitEquiv hn (Sum.inr b)) := fun i ↦ by
    simpa [Matrix.mul_apply, rightCols_apply] using
      congrFun (congrFun hQQ i) (finSplitEquiv hn (Sum.inr b))
  rw [Finset.sum_eq_single (finSplitEquiv hn (Sum.inr b))]
  · rw [hQcol, Matrix.one_apply_eq, mul_one, Matrix.transpose_apply, Matrix.transpose_apply,
      rightCols_apply, subBlock22_apply]
  · intro i _ hi
    rw [hQcol, Matrix.one_apply_ne hi, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma rightCols_transpose_mul_rightCols_mul {m k : ℕ} (hm : k ≤ m)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (T : Matrix (Fin m) (Fin m) ℝ) :
    (rightCols hm Q)ᵀ * rightCols hm (Q * T) = subBlock22 hm hm T := by
  have h := congrArg Matrix.transpose (rightCols_mul_transpose_mul_rightCols hm hQ T)
  simpa [Matrix.transpose_mul] using h

private lemma one_sub_orthProj_mul_one_sub_rightDeimProj {n k : ℕ}
    (Uk P : Matrix (Fin n) (Fin k) ℝ) (hUP : IsUnit (Ukᵀ * P)) :
    (1 - Uk * Ukᵀ) * (1 - P * (Ukᵀ * P)⁻¹ * Ukᵀ) = 1 - P * (Ukᵀ * P)⁻¹ * Ukᵀ := by
  have hdet : IsUnit (Ukᵀ * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hUP
  have hnull : Ukᵀ * (1 - P * (Ukᵀ * P)⁻¹ * Ukᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (Ukᵀ * P) hdet, Matrix.one_mul, sub_self]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc Uk Ukᵀ _, hnull, Matrix.mul_zero, sub_zero]

private lemma one_sub_deimProj_mul_one_sub_orthProj {m k : ℕ}
    (Zk S : Matrix (Fin m) (Fin k) ℝ) (hSZ : IsUnit (Sᵀ * Zk)) :
    (1 - Matrix.deimProj Zk S) * (1 - Zk * Zkᵀ) = 1 - Matrix.deimProj Zk S := by
  have hnull : (1 - Matrix.deimProj Zk S) * Zk = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.deimProj_mul_left hSZ, sub_self]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hnull, Matrix.zero_mul, sub_zero]

/-- Exact QR-block identity for `A * (1 - Q_{W_k} Q_{W_k}ᵀ)` (`RSVD_CUR.tex` L444):
`A * (1 - Q_{W_k} Q_{W_k}ᵀ) = Q_Z * T̂_Z * D̂_A * T_{W_{22}}ᵀ * Q̂_Wᵀ`. -/
theorem A_mul_one_sub_orthProj_eq {m n l d k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hZ_qr : R.Z = QZ * TZ)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular) :
    A * (1 - leftCols hn QW * (leftCols hn QW)ᵀ) =
      QZ * rightCols hm TZ * subBlock22 hm hn R.DA * (subBlock22 hn hn TW)ᵀ *
        (rightCols hn QW)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, hA, _⟩
  rw [one_sub_leftCols_mul_transpose hn hQW, hA, mul_blockDiag_mul_transpose hm hn R.Z R.DA R.W
    (isMainDiagonal_subBlock12 hm hn hDA) (isMainDiagonal_subBlock21 hm hn hDA),
    Matrix.add_mul]
  have h1 : leftCols hm R.Z * subBlock11 hm hn R.DA * (leftCols hn R.W)ᵀ *
      (rightCols hn QW * (rightCols hn QW)ᵀ) = 0 := by
    rw [hW_qr, Matrix.mul_assoc _ (leftCols hn (QW * TW))ᵀ,
      ← Matrix.mul_assoc (leftCols hn (QW * TW))ᵀ (rightCols hn QW),
      leftCols_mul_transpose_mul_rightCols hn hQW hTW_tri, Matrix.zero_mul, Matrix.mul_zero]
  have h2 : rightCols hm R.Z * subBlock22 hm hn R.DA * (rightCols hn R.W)ᵀ *
      (rightCols hn QW * (rightCols hn QW)ᵀ) =
      QZ * rightCols hm TZ * subBlock22 hm hn R.DA * (subBlock22 hn hn TW)ᵀ *
        (rightCols hn QW)ᵀ := by
    rw [hZ_qr, hW_qr, rightCols_mul_eq hm QZ TZ,
      Matrix.mul_assoc (QZ * rightCols hm TZ * subBlock22 hm hn R.DA) _ _,
      ← Matrix.mul_assoc (rightCols hn (QW * TW))ᵀ (rightCols hn QW),
      rightCols_mul_transpose_mul_rightCols hn hQW TW]
    simp only [Matrix.mul_assoc]
  rw [h1, zero_add, h2]

/-- Orthogonal projection bound on the right of `A` (`RSVD_CUR.tex` L447):
`‖A * (1 - Q_{W_k} Q_{W_k}ᵀ)‖ ≤ α_{k+1} * ‖T̂_Z‖ * ‖T_{W_{22}}‖`. -/
theorem spectralNorm_A_mul_one_sub_orthProj_le {m n l d k : ℕ} (hkm : k < m) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular) :
    Matrix.spectralNorm (A * (1 - leftCols hkn.le QW * (leftCols hkn.le QW)ᵀ)) ≤
      R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkm.le TZ) *
        Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
  have heq := A_mul_one_sub_orthProj_eq hkm.le hkn.le hR hDA hZ_qr hQW hW_qr hTW_tri
  have hD22 := spectralNorm_subBlock22_le_of_isMainDiagonal hkm hkn hDA hDA_nn hDA_anti
  have hQZ_o : QZ.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hQZ
  have hQWh_o : (rightCols hkn.le QW).IsOrthonormalCols := rightCols_isOrthonormalCols hkn.le hQW
  rw [heq, hQWh_o.spectralNorm_mul_transpose_right]
  have hassoc : QZ * rightCols hkm.le TZ * subBlock22 hkm.le hkn.le R.DA *
      (subBlock22 hkn.le hkn.le TW)ᵀ =
      QZ * (rightCols hkm.le TZ * subBlock22 hkm.le hkn.le R.DA *
        (subBlock22 hkn.le hkn.le TW)ᵀ) := by simp only [Matrix.mul_assoc]
  rw [hassoc, hQZ_o.spectralNorm_mul_left]
  calc Matrix.spectralNorm
        (rightCols hkm.le TZ * subBlock22 hkm.le hkn.le R.DA * (subBlock22 hkn.le hkn.le TW)ᵀ)
      ≤ Matrix.spectralNorm (rightCols hkm.le TZ * subBlock22 hkm.le hkn.le R.DA) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW)ᵀ := Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm (rightCols hkm.le TZ) *
          Matrix.spectralNorm (subBlock22 hkm.le hkn.le R.DA)) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
            (Matrix.spectralNorm_nonneg _)
    _ ≤ (Matrix.spectralNorm (rightCols hkm.le TZ) * R.DA ⟨k, hkm⟩ ⟨k, hkn⟩) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
          refine mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg _)
          exact mul_le_mul_of_nonneg_left hD22 (Matrix.spectralNorm_nonneg _)
    _ = R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkm.le TZ) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by ring

/-- Oblique DEIM projection bound on the right of `A` (`RSVD_CUR.tex` L449):
`‖A * (1 - ℙ)‖ ≤ α_{k+1} * ‖(Q_{W_k}ᵀ P)⁻¹‖ * ‖T̂_Z‖ * ‖T_{W_{22}}‖`. -/
theorem spectralNorm_A_mul_one_sub_obliqueProj_le {m n l d k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular)
    {p : Fin k → Fin n} (hQWP : IsUnit ((leftCols hkn.le QW)ᵀ * Matrix.deimSelectionMatrix p)) :
    let QWk := leftCols hkn.le QW
    let P := Matrix.deimSelectionMatrix p
    let projP := P * (QWkᵀ * P)⁻¹ * QWkᵀ
    Matrix.spectralNorm (A * (1 - projP)) ≤
      R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (QWkᵀ * P)⁻¹ *
        Matrix.spectralNorm (rightCols hkm.le TZ) *
        Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
  intro QWk P projP
  have hQWk_o : QWk.IsOrthonormalCols := leftCols_isOrthonormalCols hkn.le hQW
  have hfact : A * (1 - projP) = (A * (1 - QWk * QWkᵀ)) * (1 - projP) := by
    rw [Matrix.mul_assoc, one_sub_orthProj_mul_one_sub_rightDeimProj QWk P hQWP]
  have h1 := spectralNorm_A_mul_one_sub_orthProj_le hkm hkn hR hDA hDA_nn hDA_anti hQZ hZ_qr
    hQW hW_qr hTW_tri
  have h2 := spectralNorm_one_sub_rightDeimProj_le hk0 hQWk_o hQWP
  calc Matrix.spectralNorm (A * (1 - projP))
      = Matrix.spectralNorm ((A * (1 - QWk * QWkᵀ)) * (1 - projP)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (A * (1 - QWk * QWkᵀ)) * Matrix.spectralNorm (1 - projP) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ (R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkm.le TZ) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW)) *
          Matrix.spectralNorm (QWkᵀ * P)⁻¹ :=
          mul_le_mul h1 h2 (Matrix.spectralNorm_nonneg _) (by
            have h0 := hDA_nn ⟨k, lt_min hkm hkn⟩
            exact mul_nonneg (mul_nonneg h0 (Matrix.spectralNorm_nonneg _))
              (Matrix.spectralNorm_nonneg _))
    _ = R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (QWkᵀ * P)⁻¹ *
          Matrix.spectralNorm (rightCols hkm.le TZ) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by ring

/-- Exact QR-block identity for `(1 - Q_{Z_k} Q_{Z_k}ᵀ) * A` (`RSVD_CUR.tex` L465):
`(1 - Q_{Z_k} Q_{Z_k}ᵀ) * A = Q̂_Z * T_{Z_{22}} * D̂_A * T̂_Wᵀ * Q_Wᵀ`. -/
theorem one_sub_orthProj_mul_A_eq {m n l d k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hW_qr : R.W = QW * TW) :
    (1 - leftCols hm QZ * (leftCols hm QZ)ᵀ) * A =
      rightCols hm QZ * subBlock22 hm hm TZ * subBlock22 hm hn R.DA *
        (rightCols hn TW)ᵀ * QWᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, hA, _⟩
  rw [one_sub_leftCols_mul_transpose hm hQZ, hA, mul_blockDiag_mul_transpose hm hn R.Z R.DA R.W
    (isMainDiagonal_subBlock12 hm hn hDA) (isMainDiagonal_subBlock21 hm hn hDA),
    Matrix.mul_add]
  have h1 : rightCols hm QZ * (rightCols hm QZ)ᵀ *
      (leftCols hm R.Z * subBlock11 hm hn R.DA * (leftCols hn R.W)ᵀ) = 0 := by
    rw [hZ_qr, Matrix.mul_assoc (rightCols hm QZ) (rightCols hm QZ)ᵀ _,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ _ (leftCols hn R.W)ᵀ,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ (leftCols hm (QZ * TZ)) _,
      rightCols_transpose_mul_leftCols_mul hm hQZ hTZ_tri, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero]
  have h2 : rightCols hm QZ * (rightCols hm QZ)ᵀ *
      (rightCols hm R.Z * subBlock22 hm hn R.DA * (rightCols hn R.W)ᵀ) =
      rightCols hm QZ * subBlock22 hm hm TZ * subBlock22 hm hn R.DA *
        (rightCols hn TW)ᵀ * QWᵀ := by
    rw [hZ_qr, hW_qr, rightCols_mul_eq hn QW TW, Matrix.transpose_mul,
      Matrix.mul_assoc (rightCols hm QZ) (rightCols hm QZ)ᵀ _,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ _ ((rightCols hn TW)ᵀ * QWᵀ),
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ (rightCols hm (QZ * TZ)) _,
      rightCols_transpose_mul_rightCols_mul hm hQZ TZ]
    simp only [Matrix.mul_assoc]
  rw [h1, zero_add, h2]

/-- Orthogonal projection bound on the left of `A` (`RSVD_CUR.tex` L469):
`‖(1 - Q_{Z_k} Q_{Z_k}ᵀ) * A‖ ≤ α_{k+1} * ‖T_{Z_{22}}‖ * ‖T̂_W‖`. -/
theorem spectralNorm_one_sub_orthProj_mul_A_le {m n l d k : ℕ} (hkm : k < m) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) :
    Matrix.spectralNorm ((1 - leftCols hkm.le QZ * (leftCols hkm.le QZ)ᵀ) * A) ≤
      R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
        Matrix.spectralNorm (rightCols hkn.le TW) := by
  have heq := one_sub_orthProj_mul_A_eq hkm.le hkn.le hR hDA hQZ hZ_qr hTZ_tri hW_qr
  have hD22 := spectralNorm_subBlock22_le_of_isMainDiagonal hkm hkn hDA hDA_nn hDA_anti
  have hQZh_o : (rightCols hkm.le QZ).IsOrthonormalCols := rightCols_isOrthonormalCols hkm.le hQZ
  have hQW_o : QW.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hQW
  rw [heq, hQW_o.spectralNorm_mul_transpose_right]
  have hassoc : rightCols hkm.le QZ * subBlock22 hkm.le hkm.le TZ *
      subBlock22 hkm.le hkn.le R.DA * (rightCols hkn.le TW)ᵀ =
      rightCols hkm.le QZ * (subBlock22 hkm.le hkm.le TZ *
        subBlock22 hkm.le hkn.le R.DA * (rightCols hkn.le TW)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hQZh_o.spectralNorm_mul_left]
  calc Matrix.spectralNorm
        (subBlock22 hkm.le hkm.le TZ * subBlock22 hkm.le hkn.le R.DA * (rightCols hkn.le TW)ᵀ)
      ≤ Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ * subBlock22 hkm.le hkn.le R.DA) *
          Matrix.spectralNorm (rightCols hkn.le TW)ᵀ := Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
          Matrix.spectralNorm (subBlock22 hkm.le hkn.le R.DA)) *
          Matrix.spectralNorm (rightCols hkn.le TW) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
            (Matrix.spectralNorm_nonneg _)
    _ ≤ (Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) * R.DA ⟨k, hkm⟩ ⟨k, hkn⟩) *
          Matrix.spectralNorm (rightCols hkn.le TW) := by
          refine mul_le_mul_of_nonneg_right ?_ (Matrix.spectralNorm_nonneg _)
          exact mul_le_mul_of_nonneg_left hD22 (Matrix.spectralNorm_nonneg _)
    _ = R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
          Matrix.spectralNorm (rightCols hkn.le TW) := by ring

/-- Oblique DEIM projection bound on the left of `A` (`RSVD_CUR.tex` L471):
`‖(1 - 𝕊) * A‖ ≤ α_{k+1} * ‖(Sᵀ Q_{Z_k})⁻¹‖ * ‖T_{Z_{22}}‖ * ‖T̂_W‖`. -/
theorem spectralNorm_one_sub_obliqueProj_mul_A_le {m n l d k : ℕ}
    (hk0 : 0 < k) (hkm : k < m) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDA : IsMainDiagonal R.DA)
    (hDA_nn : ∀ t : Fin (min m n),
      0 ≤ R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    (hDA_anti : Antitone fun t : Fin (min m n) ↦
      R.DA (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t))
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW)
    {s : Fin k → Fin m} (hSQZ : IsUnit ((Matrix.deimSelectionMatrix s)ᵀ * leftCols hkm.le QZ)) :
    let QZk := leftCols hkm.le QZ
    let S := Matrix.deimSelectionMatrix s
    let projS := Matrix.deimProj QZk S
    Matrix.spectralNorm ((1 - projS) * A) ≤
      R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (Sᵀ * QZk)⁻¹ *
        Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
        Matrix.spectralNorm (rightCols hkn.le TW) := by
  intro QZk S projS
  have hQZk_o : QZk.IsOrthonormalCols := leftCols_isOrthonormalCols hkm.le hQZ
  have hfact : (1 - projS) * A = (1 - projS) * ((1 - QZk * QZkᵀ) * A) := by
    rw [← Matrix.mul_assoc, one_sub_deimProj_mul_one_sub_orthProj QZk S hSQZ]
  have h1 := spectralNorm_one_sub_deimProj_le hk0 hQZk_o hSQZ
  have h2 := spectralNorm_one_sub_orthProj_mul_A_le hkm hkn hR hDA hDA_nn hDA_anti hQZ hZ_qr
    hTZ_tri hQW hW_qr
  calc Matrix.spectralNorm ((1 - projS) * A)
      = Matrix.spectralNorm ((1 - projS) * ((1 - QZk * QZkᵀ) * A)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (1 - projS) * Matrix.spectralNorm ((1 - QZk * QZkᵀ) * A) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (Sᵀ * QZk)⁻¹ *
          (R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
            Matrix.spectralNorm (rightCols hkn.le TW)) :=
          mul_le_mul h1 h2 (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
    _ = R.DA ⟨k, hkm⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (Sᵀ * QZk)⁻¹ *
          Matrix.spectralNorm (subBlock22 hkm.le hkm.le TZ) *
          Matrix.spectralNorm (rightCols hkn.le TW) := by ring

/-- Exact QR-block identity for `B * (1 - U_k U_kᵀ)`:
`B * (1 - U_k U_kᵀ) = Q_Z * T̂_Z * D̂_B * Ûᵀ`. -/
theorem B_mul_one_sub_orthProj_eq {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hZ_qr : R.Z = QZ * TZ) :
    B * (1 - leftCols hl R.U * (leftCols hl R.U)ᵀ) =
      QZ * rightCols hm TZ * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, _, _, _, _, _, _, _, hB, _⟩
  have hUhat_gram : (rightCols hl R.U)ᵀ * rightCols hl R.U = 1 :=
    (Matrix.isOrthonormalCols_iff).mp (rightCols_isOrthonormalCols hl hU)
  rw [one_sub_leftCols_mul_transpose hl hU, hB, mul_blockDiag_mul_transpose hm hl R.Z R.DB R.U
    (isMainDiagonal_subBlock12 hm hl hDB) (isMainDiagonal_subBlock21 hm hl hDB),
    Matrix.add_mul]
  have h1 : leftCols hm R.Z * subBlock11 hm hl R.DB * (leftCols hl R.U)ᵀ *
      (rightCols hl R.U * (rightCols hl R.U)ᵀ) = 0 := by
    rw [Matrix.mul_assoc _ (leftCols hl R.U)ᵀ,
      ← Matrix.mul_assoc (leftCols hl R.U)ᵀ (rightCols hl R.U),
      leftCols_transpose_mul_rightCols hl hU, Matrix.zero_mul, Matrix.mul_zero]
  have h2 : rightCols hm R.Z * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ *
      (rightCols hl R.U * (rightCols hl R.U)ᵀ) =
      QZ * rightCols hm TZ * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ := by
    rw [hZ_qr, rightCols_mul_eq hm QZ TZ,
      Matrix.mul_assoc (QZ * rightCols hm TZ * subBlock22 hm hl R.DB) _ _,
      ← Matrix.mul_assoc (rightCols hl R.U)ᵀ (rightCols hl R.U), hUhat_gram, Matrix.one_mul]
  rw [h1, zero_add, h2]

/-- Orthogonal projection bound on the right of `B`:
`‖B * (1 - U_k U_kᵀ)‖ ≤ ‖T̂_Z‖`. -/
theorem spectralNorm_B_mul_one_sub_orthProj_le {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) :
    Matrix.spectralNorm (B * (1 - leftCols hl R.U * (leftCols hl R.U)ᵀ)) ≤
      Matrix.spectralNorm (rightCols hm TZ) := by
  have heq := B_mul_one_sub_orthProj_eq hm hl hR hDB hZ_qr
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, _⟩
  have hD22 := spectralNorm_subBlock22_DB_le_one hm hl hDB hDB_bounds
  have hQZ_o : QZ.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hQZ
  have hUhat_o : (rightCols hl R.U).IsOrthonormalCols := rightCols_isOrthonormalCols hl hU
  rw [heq, hUhat_o.spectralNorm_mul_transpose_right, Matrix.mul_assoc, hQZ_o.spectralNorm_mul_left]
  calc Matrix.spectralNorm (rightCols hm TZ * subBlock22 hm hl R.DB)
      ≤ Matrix.spectralNorm (rightCols hm TZ) * Matrix.spectralNorm (subBlock22 hm hl R.DB) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (rightCols hm TZ) * 1 :=
          mul_le_mul_of_nonneg_left hD22 (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (rightCols hm TZ) := mul_one _

/-- Oblique DEIM projection bound on the right of `B`:
`‖B * (1 - ℙ_B)‖ ≤ ‖(U_kᵀ P_B)⁻¹‖ * ‖T̂_Z‖`. -/
theorem spectralNorm_B_mul_one_sub_obliqueProj_le {m n l d k : ℕ}
    (hk0 : 0 < k) (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ)
    {pB : Fin k → Fin l} (hUPB : IsUnit ((leftCols hl R.U)ᵀ * Matrix.deimSelectionMatrix pB)) :
    let Uk := leftCols hl R.U
    let PB := Matrix.deimSelectionMatrix pB
    let projPB := PB * (Ukᵀ * PB)⁻¹ * Ukᵀ
    Matrix.spectralNorm (B * (1 - projPB)) ≤
      Matrix.spectralNorm (Ukᵀ * PB)⁻¹ * Matrix.spectralNorm (rightCols hm TZ) := by
  intro Uk PB projPB
  have hUk_o : Uk.IsOrthonormalCols := by
    rw [RestrictedSVD.isRestrictedSVD_def] at hR
    exact leftCols_isOrthonormalCols hl hR.1
  have hfact : B * (1 - projPB) = (B * (1 - Uk * Ukᵀ)) * (1 - projPB) := by
    rw [Matrix.mul_assoc, one_sub_orthProj_mul_one_sub_rightDeimProj Uk PB hUPB]
  have h1 := spectralNorm_B_mul_one_sub_orthProj_le hm hl hR hDB hDB_bounds hQZ hZ_qr
  have h2 := spectralNorm_one_sub_rightDeimProj_le hk0 hUk_o hUPB
  calc Matrix.spectralNorm (B * (1 - projPB))
      = Matrix.spectralNorm ((B * (1 - Uk * Ukᵀ)) * (1 - projPB)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (B * (1 - Uk * Ukᵀ)) * Matrix.spectralNorm (1 - projPB) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (rightCols hm TZ) * Matrix.spectralNorm (Ukᵀ * PB)⁻¹ :=
          mul_le_mul h1 h2 (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (Ukᵀ * PB)⁻¹ * Matrix.spectralNorm (rightCols hm TZ) := mul_comm _ _

/-- Exact QR-block identity for `(1 - Q_{Z_k} Q_{Z_k}ᵀ) * B`:
`(1 - Q_{Z_k} Q_{Z_k}ᵀ) * B = Q̂_Z * T_{Z_{22}} * D̂_B * Ûᵀ`. -/
theorem one_sub_orthProj_mul_B_eq {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular) :
    (1 - leftCols hm QZ * (leftCols hm QZ)ᵀ) * B =
      rightCols hm QZ * subBlock22 hm hm TZ * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, _, hB, _⟩
  rw [one_sub_leftCols_mul_transpose hm hQZ, hB, mul_blockDiag_mul_transpose hm hl R.Z R.DB R.U
    (isMainDiagonal_subBlock12 hm hl hDB) (isMainDiagonal_subBlock21 hm hl hDB),
    Matrix.mul_add]
  have h1 : rightCols hm QZ * (rightCols hm QZ)ᵀ *
      (leftCols hm R.Z * subBlock11 hm hl R.DB * (leftCols hl R.U)ᵀ) = 0 := by
    rw [hZ_qr, Matrix.mul_assoc (rightCols hm QZ) (rightCols hm QZ)ᵀ _,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ _ (leftCols hl R.U)ᵀ,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ (leftCols hm (QZ * TZ)) _,
      rightCols_transpose_mul_leftCols_mul hm hQZ hTZ_tri, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero]
  have h2 : rightCols hm QZ * (rightCols hm QZ)ᵀ *
      (rightCols hm R.Z * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ) =
      rightCols hm QZ * subBlock22 hm hm TZ * subBlock22 hm hl R.DB * (rightCols hl R.U)ᵀ := by
    rw [hZ_qr, Matrix.mul_assoc (rightCols hm QZ) (rightCols hm QZ)ᵀ _,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ _ (rightCols hl R.U)ᵀ,
      ← Matrix.mul_assoc (rightCols hm QZ)ᵀ (rightCols hm (QZ * TZ)) _,
      rightCols_transpose_mul_rightCols_mul hm hQZ TZ]
    simp only [Matrix.mul_assoc]
  rw [h1, zero_add, h2]

/-- Orthogonal projection bound on the left of `B`:
`‖(1 - Q_{Z_k} Q_{Z_k}ᵀ) * B‖ ≤ ‖T_{Z_{22}}‖`. -/
theorem spectralNorm_one_sub_orthProj_mul_B_le {m n l d k : ℕ} (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular) :
    Matrix.spectralNorm ((1 - leftCols hm QZ * (leftCols hm QZ)ᵀ) * B) ≤
      Matrix.spectralNorm (subBlock22 hm hm TZ) := by
  have heq := one_sub_orthProj_mul_B_eq hm hl hR hDB hQZ hZ_qr hTZ_tri
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨hU, _⟩
  have hD22 := spectralNorm_subBlock22_DB_le_one hm hl hDB hDB_bounds
  have hQZh_o : (rightCols hm QZ).IsOrthonormalCols := rightCols_isOrthonormalCols hm hQZ
  have hUhat_o : (rightCols hl R.U).IsOrthonormalCols := rightCols_isOrthonormalCols hl hU
  rw [heq, hUhat_o.spectralNorm_mul_transpose_right, Matrix.mul_assoc, hQZh_o.spectralNorm_mul_left]
  calc Matrix.spectralNorm (subBlock22 hm hm TZ * subBlock22 hm hl R.DB)
      ≤ Matrix.spectralNorm (subBlock22 hm hm TZ) * Matrix.spectralNorm (subBlock22 hm hl R.DB) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (subBlock22 hm hm TZ) * 1 :=
          mul_le_mul_of_nonneg_left hD22 (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (subBlock22 hm hm TZ) := mul_one _

/-- Oblique DEIM projection bound on the left of `B`:
`‖(1 - 𝕊) * B‖ ≤ ‖(Sᵀ Q_{Z_k})⁻¹‖ * ‖T_{Z_{22}}‖`. -/
theorem spectralNorm_one_sub_obliqueProj_mul_B_le {m n l d k : ℕ}
    (hk0 : 0 < k) (hm : k ≤ m) (hl : k ≤ l)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDB : IsMainDiagonal R.DB)
    (hDB_bounds : ∀ (i : Fin m) (j : Fin l),
      (i : ℕ) = (j : ℕ) → 0 ≤ R.DB i j ∧ R.DB i j ≤ 1)
    {QZ TZ : Matrix (Fin m) (Fin m) ℝ} (hQZ : QZ ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hZ_qr : R.Z = QZ * TZ) (hTZ_tri : TZ.IsUpperTriangular)
    {s : Fin k → Fin m} (hSQZ : IsUnit ((Matrix.deimSelectionMatrix s)ᵀ * leftCols hm QZ)) :
    let QZk := leftCols hm QZ
    let S := Matrix.deimSelectionMatrix s
    let projS := Matrix.deimProj QZk S
    Matrix.spectralNorm ((1 - projS) * B) ≤
      Matrix.spectralNorm (Sᵀ * QZk)⁻¹ * Matrix.spectralNorm (subBlock22 hm hm TZ) := by
  intro QZk S projS
  have hQZk_o : QZk.IsOrthonormalCols := leftCols_isOrthonormalCols hm hQZ
  have hfact : (1 - projS) * B = (1 - projS) * ((1 - QZk * QZkᵀ) * B) := by
    rw [← Matrix.mul_assoc, one_sub_deimProj_mul_one_sub_orthProj QZk S hSQZ]
  have h1 := spectralNorm_one_sub_deimProj_le hk0 hQZk_o hSQZ
  have h2 := spectralNorm_one_sub_orthProj_mul_B_le hm hl hR hDB hDB_bounds hQZ hZ_qr hTZ_tri
  calc Matrix.spectralNorm ((1 - projS) * B)
      = Matrix.spectralNorm ((1 - projS) * ((1 - QZk * QZkᵀ) * B)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (1 - projS) * Matrix.spectralNorm ((1 - QZk * QZkᵀ) * B) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (Sᵀ * QZk)⁻¹ * Matrix.spectralNorm (subBlock22 hm hm TZ) :=
          mul_le_mul h1 h2 (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)

/-- Exact QR-block identity for `G * (1 - Q_{W_k} Q_{W_k}ᵀ)`:
`G * (1 - Q_{W_k} Q_{W_k}ᵀ) = V̂ * D̂_G * T_{W_{22}}ᵀ * Q̂_Wᵀ`. -/
theorem G_mul_one_sub_orthProj_eq {m n l d k : ℕ} (hd : k ≤ d) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular) :
    G * (1 - leftCols hn QW * (leftCols hn QW)ᵀ) =
      rightCols hd R.V * subBlock22 hd hn R.DG * (subBlock22 hn hn TW)ᵀ *
        (rightCols hn QW)ᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, _, _, _, _, _, _, _, _, hG⟩
  rw [one_sub_leftCols_mul_transpose hn hQW, hG, mul_blockDiag_mul_transpose hd hn R.V R.DG R.W
    (isMainDiagonal_subBlock12 hd hn hDG) (isMainDiagonal_subBlock21 hd hn hDG),
    Matrix.add_mul]
  have h1 : leftCols hd R.V * subBlock11 hd hn R.DG * (leftCols hn R.W)ᵀ *
      (rightCols hn QW * (rightCols hn QW)ᵀ) = 0 := by
    rw [hW_qr, Matrix.mul_assoc _ (leftCols hn (QW * TW))ᵀ,
      ← Matrix.mul_assoc (leftCols hn (QW * TW))ᵀ (rightCols hn QW),
      leftCols_mul_transpose_mul_rightCols hn hQW hTW_tri, Matrix.zero_mul, Matrix.mul_zero]
  have h2 : rightCols hd R.V * subBlock22 hd hn R.DG * (rightCols hn R.W)ᵀ *
      (rightCols hn QW * (rightCols hn QW)ᵀ) =
      rightCols hd R.V * subBlock22 hd hn R.DG * (subBlock22 hn hn TW)ᵀ *
        (rightCols hn QW)ᵀ := by
    rw [hW_qr, Matrix.mul_assoc (rightCols hd R.V * subBlock22 hd hn R.DG) _ _,
      ← Matrix.mul_assoc (rightCols hn (QW * TW))ᵀ (rightCols hn QW),
      rightCols_mul_transpose_mul_rightCols hn hQW TW]
    simp only [Matrix.mul_assoc]
  rw [h1, zero_add, h2]

/-- Orthogonal projection bound on the right of `G`:
`‖G * (1 - Q_{W_k} Q_{W_k}ᵀ)‖ ≤ γ_{k+1} * ‖T_{W_{22}}‖`. -/
theorem spectralNorm_G_mul_one_sub_orthProj_le {m n l d k : ℕ} (hkd : k < d) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular) :
    Matrix.spectralNorm (G * (1 - leftCols hkn.le QW * (leftCols hkn.le QW)ᵀ)) ≤
      R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
  have heq := G_mul_one_sub_orthProj_eq hkd.le hkn.le hR hDG hQW hW_qr hTW_tri
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, hV, _⟩
  have hD22 := spectralNorm_subBlock22_le_of_isMainDiagonal hkd hkn hDG hDG_nn hDG_anti
  have hVhat_o : (rightCols hkd.le R.V).IsOrthonormalCols := rightCols_isOrthonormalCols hkd.le hV
  have hQWh_o : (rightCols hkn.le QW).IsOrthonormalCols := rightCols_isOrthonormalCols hkn.le hQW
  rw [heq, hQWh_o.spectralNorm_mul_transpose_right, Matrix.mul_assoc, hVhat_o.spectralNorm_mul_left]
  calc Matrix.spectralNorm (subBlock22 hkd.le hkn.le R.DG * (subBlock22 hkn.le hkn.le TW)ᵀ)
      ≤ Matrix.spectralNorm (subBlock22 hkd.le hkn.le R.DG) *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW)ᵀ := Matrix.spectralNorm_mul_le _ _
    _ ≤ R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right hD22 (Matrix.spectralNorm_nonneg _)

/-- Oblique DEIM projection bound on the right of `G`:
`‖G * (1 - ℙ)‖ ≤ γ_{k+1} * ‖(Q_{W_k}ᵀ P)⁻¹‖ * ‖T_{W_{22}}‖`. -/
theorem spectralNorm_G_mul_one_sub_obliqueProj_le {m n l d k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) (hTW_tri : TW.IsUpperTriangular)
    {p : Fin k → Fin n} (hQWP : IsUnit ((leftCols hkn.le QW)ᵀ * Matrix.deimSelectionMatrix p)) :
    let QWk := leftCols hkn.le QW
    let P := Matrix.deimSelectionMatrix p
    let projP := P * (QWkᵀ * P)⁻¹ * QWkᵀ
    Matrix.spectralNorm (G * (1 - projP)) ≤
      R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (QWkᵀ * P)⁻¹ *
        Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by
  intro QWk P projP
  have hQWk_o : QWk.IsOrthonormalCols := leftCols_isOrthonormalCols hkn.le hQW
  have hfact : G * (1 - projP) = (G * (1 - QWk * QWkᵀ)) * (1 - projP) := by
    rw [Matrix.mul_assoc, one_sub_orthProj_mul_one_sub_rightDeimProj QWk P hQWP]
  have h1 := spectralNorm_G_mul_one_sub_orthProj_le hkd hkn hR hDG hDG_nn hDG_anti hQW hW_qr hTW_tri
  have h2 := spectralNorm_one_sub_rightDeimProj_le hk0 hQWk_o hQWP
  calc Matrix.spectralNorm (G * (1 - projP))
      = Matrix.spectralNorm ((G * (1 - QWk * QWkᵀ)) * (1 - projP)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (G * (1 - QWk * QWkᵀ)) * Matrix.spectralNorm (1 - projP) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ (R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW)) *
          Matrix.spectralNorm (QWkᵀ * P)⁻¹ :=
          mul_le_mul h1 h2 (Matrix.spectralNorm_nonneg _)
            (mul_nonneg (hDG_nn ⟨k, lt_min hkd hkn⟩) (Matrix.spectralNorm_nonneg _))
    _ = R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (QWkᵀ * P)⁻¹ *
          Matrix.spectralNorm (subBlock22 hkn.le hkn.le TW) := by ring

/-- Exact QR-block identity for `(1 - V_k V_kᵀ) * G`:
`(1 - V_k V_kᵀ) * G = V̂ * D̂_G * T̂_Wᵀ * Q_Wᵀ`. -/
theorem one_sub_orthProj_mul_G_eq {m n l d k : ℕ} (hd : k ≤ d) (hn : k ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hW_qr : R.W = QW * TW) :
    (1 - leftCols hd R.V * (leftCols hd R.V)ᵀ) * G =
      rightCols hd R.V * subBlock22 hd hn R.DG * (rightCols hn TW)ᵀ * QWᵀ := by
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, hV, _, _, _, _, _, _, _, hG⟩
  have hVhat_gram : (rightCols hd R.V)ᵀ * rightCols hd R.V = 1 :=
    (Matrix.isOrthonormalCols_iff).mp (rightCols_isOrthonormalCols hd hV)
  rw [one_sub_leftCols_mul_transpose hd hV, hG, mul_blockDiag_mul_transpose hd hn R.V R.DG R.W
    (isMainDiagonal_subBlock12 hd hn hDG) (isMainDiagonal_subBlock21 hd hn hDG),
    Matrix.mul_add]
  have h1 : rightCols hd R.V * (rightCols hd R.V)ᵀ *
      (leftCols hd R.V * subBlock11 hd hn R.DG * (leftCols hn R.W)ᵀ) = 0 := by
    rw [Matrix.mul_assoc (rightCols hd R.V) (rightCols hd R.V)ᵀ _,
      ← Matrix.mul_assoc (rightCols hd R.V)ᵀ _ (leftCols hn R.W)ᵀ,
      ← Matrix.mul_assoc (rightCols hd R.V)ᵀ (leftCols hd R.V) _,
      rightCols_transpose_mul_leftCols hd hV, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
  have h2 : rightCols hd R.V * (rightCols hd R.V)ᵀ *
      (rightCols hd R.V * subBlock22 hd hn R.DG * (rightCols hn R.W)ᵀ) =
      rightCols hd R.V * subBlock22 hd hn R.DG * (rightCols hn TW)ᵀ * QWᵀ := by
    rw [hW_qr, rightCols_mul_eq hn QW TW, Matrix.transpose_mul,
      Matrix.mul_assoc (rightCols hd R.V) (rightCols hd R.V)ᵀ _,
      ← Matrix.mul_assoc (rightCols hd R.V)ᵀ _ ((rightCols hn TW)ᵀ * QWᵀ),
      ← Matrix.mul_assoc (rightCols hd R.V)ᵀ (rightCols hd R.V) _,
      hVhat_gram, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [h1, zero_add, h2]

/-- Orthogonal projection bound on the left of `G`:
`‖(1 - V_k V_kᵀ) * G‖ ≤ γ_{k+1} * ‖T̂_W‖`. -/
theorem spectralNorm_one_sub_orthProj_mul_G_le {m n l d k : ℕ} (hkd : k < d) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW) :
    Matrix.spectralNorm ((1 - leftCols hkd.le R.V * (leftCols hkd.le R.V)ᵀ) * G) ≤
      R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkn.le TW) := by
  have heq := one_sub_orthProj_mul_G_eq hkd.le hkn.le hR hDG hW_qr
  rw [RestrictedSVD.isRestrictedSVD_def] at hR
  rcases hR with ⟨_, hV, _⟩
  have hD22 := spectralNorm_subBlock22_le_of_isMainDiagonal hkd hkn hDG hDG_nn hDG_anti
  have hVhat_o : (rightCols hkd.le R.V).IsOrthonormalCols := rightCols_isOrthonormalCols hkd.le hV
  have hQW_o : QW.IsOrthonormalCols := isOrthonormalCols_of_mem_orthogonalGroup hQW
  rw [heq, hQW_o.spectralNorm_mul_transpose_right, Matrix.mul_assoc, hVhat_o.spectralNorm_mul_left]
  calc Matrix.spectralNorm (subBlock22 hkd.le hkn.le R.DG * (rightCols hkn.le TW)ᵀ)
      ≤ Matrix.spectralNorm (subBlock22 hkd.le hkn.le R.DG) *
          Matrix.spectralNorm (rightCols hkn.le TW)ᵀ := Matrix.spectralNorm_mul_le _ _
    _ ≤ R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkn.le TW) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_right hD22 (Matrix.spectralNorm_nonneg _)

/-- Oblique DEIM projection bound on the left of `G`:
`‖(1 - 𝕊_G) * G‖ ≤ γ_{k+1} * ‖(S_Gᵀ V_k)⁻¹‖ * ‖T̂_W‖`. -/
theorem spectralNorm_one_sub_obliqueProj_mul_G_le {m n l d k : ℕ}
    (hk0 : 0 < k) (hkd : k < d) (hkn : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin m) (Fin l) ℝ}
    {G : Matrix (Fin d) (Fin n) ℝ} {R : RestrictedSVD m n l d}
    (hR : R.IsRestrictedSVD A B G) (hDG : IsMainDiagonal R.DG)
    (hDG_nn : ∀ t : Fin (min d n),
      0 ≤ R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    (hDG_anti : Antitone fun t : Fin (min d n) ↦
      R.DG (Fin.castLE (min_le_left d n) t) (Fin.castLE (min_le_right d n) t))
    {QW TW : Matrix (Fin n) (Fin n) ℝ} (hQW : QW ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hW_qr : R.W = QW * TW)
    {sG : Fin k → Fin d} (hSGV : IsUnit ((Matrix.deimSelectionMatrix sG)ᵀ * leftCols hkd.le R.V)) :
    let Vk := leftCols hkd.le R.V
    let SG := Matrix.deimSelectionMatrix sG
    let projSG := Matrix.deimProj Vk SG
    Matrix.spectralNorm ((1 - projSG) * G) ≤
      R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (SGᵀ * Vk)⁻¹ *
        Matrix.spectralNorm (rightCols hkn.le TW) := by
  intro Vk SG projSG
  have hVk_o : Vk.IsOrthonormalCols := by
    rw [RestrictedSVD.isRestrictedSVD_def] at hR
    exact leftCols_isOrthonormalCols hkd.le hR.2.1
  have hfact : (1 - projSG) * G = (1 - projSG) * ((1 - Vk * Vkᵀ) * G) := by
    rw [← Matrix.mul_assoc, one_sub_deimProj_mul_one_sub_orthProj Vk SG hSGV]
  have h1 := spectralNorm_one_sub_deimProj_le hk0 hVk_o hSGV
  have h2 := spectralNorm_one_sub_orthProj_mul_G_le hkd hkn hR hDG hDG_nn hDG_anti hQW hW_qr
  calc Matrix.spectralNorm ((1 - projSG) * G)
      = Matrix.spectralNorm ((1 - projSG) * ((1 - Vk * Vkᵀ) * G)) := by rw [hfact]
    _ ≤ Matrix.spectralNorm (1 - projSG) * Matrix.spectralNorm ((1 - Vk * Vkᵀ) * G) :=
          Matrix.spectralNorm_mul_le _ _
    _ ≤ Matrix.spectralNorm (SGᵀ * Vk)⁻¹ *
          (R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (rightCols hkn.le TW)) :=
          mul_le_mul h1 h2 (Matrix.spectralNorm_nonneg _) (Matrix.spectralNorm_nonneg _)
    _ = R.DG ⟨k, hkd⟩ ⟨k, hkn⟩ * Matrix.spectralNorm (SGᵀ * Vk)⁻¹ *
          Matrix.spectralNorm (rightCols hkn.le TW) := by ring

end ProjectionErrorBounds

end Papers.arxiv_2204_02113
