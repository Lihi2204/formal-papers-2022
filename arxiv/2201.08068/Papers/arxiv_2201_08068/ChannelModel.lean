module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Bobrov, Boris Chinyaev, Viktor
   Kuznetsov, Dmitrii Minenkov, Daniil Yudakov, "Power Allocation Algorithms for Massive MIMO
   Systems with Multi-Antenna Users", arXiv:2201.08068 (v4), https://arxiv.org/abs/2201.08068.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multi-User MIMO Channel Model and Singular Value Decomposition

This module formalizes Section 2 (Equation (1)) and Section 2.1 (per-user SVD, Lemma 1
"Main Decomposition", and the truncated layer-selection SVD of Equation (2)) of Evgeny Bobrov,
Boris Chinyaev, Viktor Kuznetsov, Dmitrii Minenkov, and Daniil Yudakov, *"Power Allocation
Algorithms for Massive MIMO Systems with Multi-Antenna Users"* (`arXiv:2201.08068v4`).

## Main declarations

- `Papers.arxiv_2201_08068.mimoStackRows`, `Papers.arxiv_2201_08068.mimoStackCols`,
  `Papers.arxiv_2201_08068.mimoUserCols`: vertical concatenation, horizontal concatenation, and
  per-user column extraction indexed over `Σ k : Fin K, Fin (n k)` (paired with Mathlib's
  `Matrix.blockDiagonal'`).
- `Papers.arxiv_2201_08068.mimoReceivedVector`, `Papers.arxiv_2201_08068.mimoReceivedVector_eq`:
  the linear multi-user MIMO broadcast model $\bm r = \bm G(\bm H \bm W \bm x + \bm n)$.
- `Papers.arxiv_2201_08068.exists_rect_svd`,
  `Papers.arxiv_2201_08068.MimoUserSVD.exists_of_isUnit_det`: existence of the per-user singular
  value decomposition $\bm H_k = \bm U_k^{\mathrm{H}} \bm S_k \bm V_k$ for arbitrary rectangular
  complex channel matrices with $R_k \le T$.
- `Papers.arxiv_2201_08068.MimoUserSVD`, `Papers.arxiv_2201_08068.MimoChannelDecomposition`:
  per-user and collected multi-user channel SVD structures, proving Lemma 1
  (`channel_eq_mainDecomposition`, `u_mul_conjTranspose`, `conjTranspose_mul_u`, `s_eq_diagonal`,
  `interferenceCorrelation_ne_zero_iff`, and `exists_of_channels`) and Equation (2)
  (`tildeS`, `tildeU`, `tildeV`, `tildeU_mul_H`).

## Source correspondence

- Equation (1) (`\label{Basic received vector}`, `interacttfssample.tex:154-157`):
  `mimoReceivedVector`, `mimoReceivedVector_eq`
- Per-user SVD (`\label{User k SVD}`, `interacttfssample.tex:172-175`):
  `exists_rect_svd`, `MimoUserSVD`, `MimoUserSVD.exists_of_isUnit_det`
- Lemma 1 (`\label{Main Decomposition}`, `interacttfssample.tex:179-188`):
  `MimoChannelDecomposition.channel_eq_mainDecomposition`,
  `MimoChannelDecomposition.u_mul_conjTranspose`,
  `MimoChannelDecomposition.conjTranspose_mul_u`,
  `MimoChannelDecomposition.s_eq_diagonal`,
  `MimoChannelDecomposition.interferenceCorrelation_diagBlock`,
  `MimoChannelDecomposition.interferenceCorrelation_offDiagBlock`,
  `MimoChannelDecomposition.interferenceCorrelation_ne_zero_iff`,
  `MimoChannelDecomposition.exists_of_channels`
- Equation (2) (Truncated layer SVD, `interacttfssample.tex:200-209`):
  `MimoUserSVD.tildeS`, `MimoUserSVD.tildeU`, `MimoUserSVD.tildeV`, `MimoUserSVD.tildeU_mul_H`,
  `MimoChannelDecomposition.tildeS`, `MimoChannelDecomposition.tildeU`,
  `MimoChannelDecomposition.tildeV`, `MimoChannelDecomposition.tildeU_mul_H`
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2201_08068

/-! ### 1. Block Matrix Operations for Multi-User MIMO -/

/-- Vertical concatenation $\bm H = [\bm H_1; \dots; \bm H_K] \in
\mathbb{C}^{(\sum_k R_k) \times T}$ of per-user matrices
$\bm H_k \in \mathbb{C}^{R_k \times T}$. -/
def mimoStackRows {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ) :
    Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ :=
  Matrix.of (fun ⟨k, r⟩ t ↦ H k r t)

theorem mimoStackRows_def {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ) :
    mimoStackRows H = Matrix.of (fun ⟨k, r⟩ t ↦ H k r t) := by
  rfl

@[simp, grind =]
theorem mimoStackRows_apply {K T : ℕ} {R : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (k : Fin K) (r : Fin (R k)) (t : Fin T) :
    mimoStackRows H ⟨k, r⟩ t = H k r t := by
  rfl

/-- Horizontal concatenation $\bm W = (\bm W_1, \dots, \bm W_K) \in
\mathbb{C}^{T \times (\sum_k L_k)}$ of per-user precoding blocks
$\bm W_k \in \mathbb{C}^{T \times L_k}$. -/
def mimoStackCols {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) :
    Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ :=
  Matrix.of (fun t ⟨k, l⟩ ↦ W k t l)

theorem mimoStackCols_def {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) :
    mimoStackCols W = Matrix.of (fun t ⟨k, l⟩ ↦ W k t l) := by
  rfl

@[simp, grind =]
theorem mimoStackCols_apply {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ)
    (t : Fin T) (k : Fin K) (l : Fin (L k)) :
    mimoStackCols W t ⟨k, l⟩ = W k t l := by
  rfl

/-- Extraction of the $k$-th user's column submatrix $\bm W_k \in \mathbb{C}^{T \times L_k}$
from a multi-user precoding matrix $\bm W \in \mathbb{C}^{T \times (\sum_k L_k)}$. -/
def mimoUserCols {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) (k : Fin K) :
    Matrix (Fin T) (Fin (L k)) ℂ :=
  Matrix.of (fun t l ↦ W t ⟨k, l⟩)

theorem mimoUserCols_def {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) (k : Fin K) :
    mimoUserCols W k = Matrix.of (fun t l ↦ W t ⟨k, l⟩) := by
  rfl

@[simp, grind =]
theorem mimoUserCols_apply {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ)
    (k : Fin K) (t : Fin T) (l : Fin (L k)) :
    mimoUserCols W k t l = W t ⟨k, l⟩ := by
  rfl

@[simp]
theorem mimoStackCols_mimoUserCols {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) :
    mimoStackCols (mimoUserCols W) = W := by
  ext t ⟨k, l⟩
  rfl

@[simp]
theorem mimoUserCols_mimoStackCols {K T : ℕ} {L : Fin K → ℕ}
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ) (k : Fin K) :
    mimoUserCols (mimoStackCols W) k = W k := by
  ext t l
  rfl

@[simp]
theorem blockDiagonal'_mul_mimoStackRows {K T : ℕ} {m n : Fin K → ℕ}
    (G : ∀ k : Fin K, Matrix (Fin (m k)) (Fin (n k)) ℂ)
    (H : ∀ k : Fin K, Matrix (Fin (n k)) (Fin T) ℂ) :
    Matrix.blockDiagonal' G * mimoStackRows H = mimoStackRows (fun k ↦ G k * H k) := by
  ext ⟨k, i⟩ t
  rw [Matrix.mul_apply, Fintype.sum_sigma, mimoStackRows_apply, Finset.sum_eq_single k]
  · simp [Matrix.mul_apply]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne G i r (Ne.symm hk'), zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

@[simp]
theorem mimoUserCols_mul_blockDiagonal' {K T : ℕ} {L m : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ)
    (P : ∀ k : Fin K, Matrix (Fin (L k)) (Fin (m k)) ℂ) (k : Fin K) :
    mimoUserCols (W * Matrix.blockDiagonal' P) k = mimoUserCols W k * P k := by
  ext t j
  rw [mimoUserCols_apply, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp [Matrix.mul_apply]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne P l j hk', mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

@[simp]
theorem mimoUserCols_conjTranspose_mimoStackRows {K T : ℕ} {L : Fin K → ℕ}
    (V : ∀ k : Fin K, Matrix (Fin (L k)) (Fin T) ℂ) (k : Fin K) :
    mimoUserCols (mimoStackRows V)ᴴ k = (V k)ᴴ := by
  ext t l
  rfl

theorem mimoStackRows_mul_UserCols {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ)
    (k₁ k₂ : Fin K) (r : Fin (R k₁)) (l : Fin (L k₂)) :
    (mimoStackRows H * W) ⟨k₁, r⟩ ⟨k₂, l⟩ = (H k₁ * mimoUserCols W k₂) r l := by
  simp [Matrix.mul_apply]

@[simp]
theorem mimoStackRows_mul_mimoStackCols_block {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (W : ∀ k : Fin K, Matrix (Fin T) (Fin (L k)) ℂ)
    (k₁ k₂ : Fin K) (r : Fin (R k₁)) (l : Fin (L k₂)) :
    (mimoStackRows H * mimoStackCols W) ⟨k₁, r⟩ ⟨k₂, l⟩ = (H k₁ * W k₂) r l := by
  simp [Matrix.mul_apply]

@[simp]
theorem mimoStackRows_mul_conjTranspose_block {K T : ℕ} {R L : Fin K → ℕ}
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (V : ∀ k : Fin K, Matrix (Fin (L k)) (Fin T) ℂ)
    (k₁ k₂ : Fin K) (r : Fin (R k₁)) (l : Fin (L k₂)) :
    (mimoStackRows H * (mimoStackRows V)ᴴ) ⟨k₁, r⟩ ⟨k₂, l⟩ = (H k₁ * (V k₂)ᴴ) r l := by
  simp [Matrix.mul_apply]

/-- Decomposition of the outer product $\bm W \bm W^{\mathrm{H}} =
\sum_{k=1}^K \bm W_k \bm W_k^{\mathrm{H}}$ into a sum over per-user precoding submatrices. -/
theorem mimoStackCols_mul_conjTranspose {K T : ℕ} {L : Fin K → ℕ}
    (W : Matrix (Fin T) (Σ k : Fin K, Fin (L k)) ℂ) :
    W * Wᴴ = ∑ k : Fin K, mimoUserCols W k * (mimoUserCols W k)ᴴ := by
  ext t₁ t₂
  rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.mul_apply]

/-! ### 2. Linear System Model (Section 2, Equation (1)) -/

/-- Received symbol vector $\bm r = \bm G (\bm H \bm W \bm x + \bm n) \in \mathbb{C}^L$ in the
linear multi-user MIMO broadcast system model (Equation (1)). -/
def mimoReceivedVector {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (x : ιL → ℂ) (n : ιR → ℂ) : ιL → ℂ :=
  G.mulVec (H.mulVec (W.mulVec x) + n)

theorem mimoReceivedVector_def {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (x : ιL → ℂ) (n : ιR → ℂ) :
    mimoReceivedVector G H W x n = G.mulVec (H.mulVec (W.mulVec x) + n) := by
  rfl

/-- Expansion of the received vector $\bm r = \bm G(\bm H \bm W \bm x + \bm n)$ into signal
component $(\bm G \bm H \bm W)\bm x$ and post-detection noise $\bm G \bm n$. -/
theorem mimoReceivedVector_eq {ιR ιL : Type*} [Fintype ιR] [Fintype ιL] {T : ℕ}
    (G : Matrix ιL ιR ℂ) (H : Matrix ιR (Fin T) ℂ) (W : Matrix (Fin T) ιL ℂ)
    (x : ιL → ℂ) (n : ιR → ℂ) :
    mimoReceivedVector G H W x n = (G * H * W).mulVec x + G.mulVec n := by
  rw [mimoReceivedVector, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-! ### 3. Rectangular Complex Matrix SVD Existence and Lemma 1 -/

private lemma toLin_stdBasis_eq_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℂ).toBasis M = M.toEuclideanLin := by
  refine (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext fun j ↦ ?_
  rw [Matrix.toLin_self]
  ext i
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · intro b _ hb
    simp [hb]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Existence of a rectangular singular value decomposition $\bm H_k = \bm U_k^{\mathrm{H}}
\mathrm{diag}(s_{k,1}, \dots, s_{k,R_k}) \bm V_k$ for any complex matrix $\bm H_k \in
\mathbb{C}^{R_k \times T}$ with $R_k \le T$: $\bm U_k \in \mathbb{C}^{R_k \times R_k}$ is unitary,
$\bm V_k \in \mathbb{C}^{R_k \times T}$ has orthonormal rows ($\bm V_k \bm V_k^{\mathrm{H}} =
\bm I_{R_k}$), and $s_{k,1} \ge \dots \ge s_{k,R_k} \ge 0$. -/
theorem exists_rect_svd {R_k T : ℕ} (hRT : R_k ≤ T) (H_k : Matrix (Fin R_k) (Fin T) ℂ) :
    ∃ (U_k : Matrix (Fin R_k) (Fin R_k) ℂ) (s_k : Fin R_k → ℝ)
      (V_k : Matrix (Fin R_k) (Fin T) ℂ),
      U_k * U_kᴴ = 1 ∧ U_kᴴ * U_k = 1 ∧ V_k * V_kᴴ = 1 ∧
      (∀ r, 0 ≤ s_k r) ∧ Antitone s_k ∧
      H_k = U_kᴴ * Matrix.diagonal (fun r ↦ (s_k r : ℂ)) * V_k := by
  let eT := EuclideanSpace.basisFun (Fin T) ℂ
  let eR := EuclideanSpace.basisFun (Fin R_k) ℂ
  let A := H_k.toEuclideanLin
  obtain ⟨U_iso, V_iso, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp eT eR
  obtain ⟨U_u, hUu⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U_iso.symm
  obtain ⟨V_u, hVu⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective V_iso
  let U_mat : Matrix (Fin R_k) (Fin R_k) ℂ := U_u
  let V_full : Matrix (Fin T) (Fin T) ℂ := V_u
  let D_rect : Matrix (Fin R_k) (Fin T) ℂ :=
    Matrix.of fun j i ↦ if (j : ℕ) = i then (A.singularValues i : ℂ) else 0
  let s_k : Fin R_k → ℝ := fun r ↦ A.singularValues r
  let V_k : Matrix (Fin R_k) (Fin T) ℂ := Matrix.of fun r t ↦ V_full (Fin.castLE hRT r) t
  have hU_unit : U_mat * U_matᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U_u.2
  have hU_unit' : U_matᴴ * U_mat = 1 := Matrix.mem_unitaryGroup_iff'.mp U_u.2
  have hV_unit : V_full * V_fullᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V_u.2
  have hVk_orth : V_k * V_kᴴ = 1 := by
    ext r₁ r₂
    have hEntry : (V_full * V_fullᴴ) (Fin.castLE hRT r₁) (Fin.castLE hRT r₂) =
        (1 : Matrix (Fin T) (Fin T) ℂ) (Fin.castLE hRT r₁) (Fin.castLE hRT r₂) :=
      congrFun (congrFun hV_unit (Fin.castLE hRT r₁)) (Fin.castLE hRT r₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V_k] at hEntry ⊢
    rw [hEntry]
    by_cases h : r₁ = r₂
    · subst h; simp
    · have hCast : Fin.castLE hRT r₁ ≠ Fin.castLE hRT r₂ := fun hEq ↦
        h (Fin.ext (by simpa using congrArg Fin.val hEq))
      simp [h, hCast]
  have hDV : D_rect * V_full = Matrix.diagonal (fun r ↦ (s_k r : ℂ)) * V_k := by
    ext r t
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    rw [Finset.sum_eq_single (Fin.castLE hRT r)]
    · simp [D_rect, s_k, V_k]
    · intro i _ hi
      have hne : (r : ℕ) ≠ (i : ℕ) := fun hEq ↦ hi (Fin.ext hEq.symm)
      simp [D_rect, hne]
    · intro hMem
      exact absurd (Finset.mem_univ (Fin.castLE hRT r)) hMem
  have hU_symm : ∀ x : EuclideanSpace ℂ (Fin R_k),
      U_iso x = U_matᴴ.toEuclideanLin x := by
    intro x
    have h1 : (Matrix.UnitaryGroup.toLinearIsometryEquiv U_u⁻¹) x = U_iso x := by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, hUu]
      simp
    rw [← h1, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  have hV_lin : ∀ x : EuclideanSpace ℂ (Fin T), V_iso x = V_full.toEuclideanLin x := by
    intro x
    rw [← hVu, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl
  have hEqMat : H_k = U_matᴴ * D_rect * V_full := by
    apply Matrix.toEuclideanLin.injective
    ext x r
    have hAx : A x = U_iso (D_rect.toEuclideanLin (V_iso x)) := by
      have hEval := LinearMap.congr_fun hA x
      simpa [LinearMap.comp_apply, D_rect, eT, eR, toLin_stdBasis_eq_toEuclideanLin] using hEval
    change (A x) r = ((U_matᴴ * D_rect * V_full).toEuclideanLin x) r
    rw [hAx, hV_lin, hU_symm, Matrix.mul_assoc]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  refine ⟨U_mat, s_k, V_k, hU_unit, hU_unit', hVk_orth,
    fun r ↦ A.singularValues_nonneg r,
    fun r₁ r₂ hle ↦ A.singularValues_antitone hle, ?_⟩
  rw [hEqMat, Matrix.mul_assoc, hDV, ← Matrix.mul_assoc]

/-- Per-user channel singular value decomposition data for a user with $R_k$ receive antennas
and $T$ base-station transmit antennas, representing
$\bm H_k = \bm U_k^{\mathrm{H}} \bm S_k \bm V_k$ where $\bm U_k \in \mathbb{C}^{R_k \times R_k}$
is unitary, $\bm V_k \in \mathbb{C}^{R_k \times T}$ has orthonormal rows
($\bm V_k \bm V_k^{\mathrm{H}} = \bm I_{R_k}$), and the singular values
$s_{k,1} \ge \dots \ge s_{k,R_k} > 0$ are positive and arranged in non-increasing order. -/
@[ext]
structure MimoUserSVD (R_k T : ℕ) where
  /-- Left singular vector matrix $\bm U_k \in \mathbb{C}^{R_k \times R_k}$. -/
  U : Matrix (Fin R_k) (Fin R_k) ℂ
  /-- Singular values $s_{k,r} > 0$ for $r \in \{1, \dots, R_k\}$. -/
  s : Fin R_k → ℝ
  /-- Right singular vector matrix $\bm V_k \in \mathbb{C}^{R_k \times T}$. -/
  V : Matrix (Fin R_k) (Fin T) ℂ
  /-- Row-orthonormality of $\bm U_k$: $\bm U_k \bm U_k^{\mathrm{H}} = \bm I_{R_k}$. -/
  u_mul_conjTranspose : U * Uᴴ = 1
  /-- Column-orthonormality of $\bm U_k$: $\bm U_k^{\mathrm{H}} \bm U_k = \bm I_{R_k}$. -/
  conjTranspose_mul_u : Uᴴ * U = 1
  /-- Row-orthonormality of $\bm V_k$: $\bm V_k \bm V_k^{\mathrm{H}} = \bm I_{R_k}$. -/
  v_mul_conjTranspose : V * Vᴴ = 1
  /-- Strict positivity of singular values (full row rank of $\bm H_k$). -/
  s_pos : ∀ r : Fin R_k, 0 < s r
  /-- Non-increasing ordering of singular values $s_{k,1} \ge \dots \ge s_{k,R_k}$. -/
  s_antitone : Antitone s

namespace MimoUserSVD

variable {R_k T : ℕ} (u : MimoUserSVD R_k T)

theorem s_ne_zero (r : Fin R_k) : u.s r ≠ 0 :=
  ne_of_gt (u.s_pos r)

theorem s_complex_ne_zero (r : Fin R_k) : (u.s r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (u.s_ne_zero r)

/-- Diagonal singular value matrix $\bm S_k = \mathrm{diag}(s_{k,1}, \dots, s_{k,R_k}) \in
\mathbb{C}^{R_k \times R_k}$. -/
def S : Matrix (Fin R_k) (Fin R_k) ℂ :=
  Matrix.diagonal (fun r ↦ (u.s r : ℂ))

theorem S_def : u.S = Matrix.diagonal (fun r ↦ (u.s r : ℂ)) := by
  rfl

/-- Inverse diagonal singular value matrix $\bm S_k^{-1} =
\mathrm{diag}(s_{k,1}^{-1}, \dots, s_{k,R_k}^{-1}) \in \mathbb{C}^{R_k \times R_k}$. -/
noncomputable def SInv : Matrix (Fin R_k) (Fin R_k) ℂ :=
  Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹)

theorem SInv_def : u.SInv = Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹) := by
  rfl

@[simp]
theorem S_mul_SInv : u.S * u.SInv = 1 := by
  rw [S, SInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext r
  exact mul_inv_cancel₀ (u.s_complex_ne_zero r)

@[simp]
theorem SInv_mul_S : u.SInv * u.S = 1 := by
  rw [S, SInv, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext r
  exact inv_mul_cancel₀ (u.s_complex_ne_zero r)

/-- Per-user channel matrix $\bm H_k = \bm U_k^{\mathrm{H}} \bm S_k \bm V_k \in
\mathbb{C}^{R_k \times T}$ via its singular value decomposition. -/
def H : Matrix (Fin R_k) (Fin T) ℂ :=
  u.Uᴴ * u.S * u.V

theorem H_def : u.H = u.Uᴴ * u.S * u.V := by
  rfl

/-- Canonical right inverse $\bm H_k^{\dagger} = \bm V_k^{\mathrm{H}} \bm S_k^{-1} \bm U_k \in
\mathbb{C}^{T \times R_k}$ witnessing that $\bm H_k$ has full row rank $R_k$. -/
noncomputable def HRightInv : Matrix (Fin T) (Fin R_k) ℂ :=
  u.Vᴴ * Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹) * u.U

theorem HRightInv_def :
    u.HRightInv = u.Vᴴ * Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹) * u.U := by
  rfl

/-- Right-invertibility of the user channel matrix $\bm H_k$:
$\bm H_k (\bm V_k^{\mathrm{H}} \bm S_k^{-1} \bm U_k) = \bm I_{R_k}$. -/
@[simp]
theorem H_mul_rightInv :
    u.H * (u.Vᴴ * Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹) * u.U) = 1 := by
  change (u.Uᴴ * u.S * u.V) * (u.Vᴴ * u.SInv * u.U) = 1
  calc
    (u.Uᴴ * u.S * u.V) * (u.Vᴴ * u.SInv * u.U)
        = u.Uᴴ * u.S * (u.V * u.Vᴴ) * u.SInv * u.U := by
          simp only [Matrix.mul_assoc]
    _ = u.Uᴴ * (u.S * u.SInv) * u.U := by
          rw [u.v_mul_conjTranspose, Matrix.mul_one, Matrix.mul_assoc u.Uᴴ u.S u.SInv]
    _ = u.Uᴴ * u.U := by
          rw [u.S_mul_SInv, Matrix.mul_one]
    _ = 1 := u.conjTranspose_mul_u

/-- Full row rank right-cancellation for $\bm H_k$: for any matrices $\bm A, \bm B$ with $R_k$
columns, $\bm A \bm H_k = \bm B \bm H_k$ if and only if $\bm A = \bm B$. -/
theorem mul_H_inj {m : Type*} (A B : Matrix m (Fin R_k) ℂ) :
    A * u.H = B * u.H ↔ A = B := by
  constructor
  · intro h
    have hmul :
        A * u.H * (u.Vᴴ * Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹) * u.U) =
          B * u.H * (u.Vᴴ * Matrix.diagonal (fun r ↦ ((u.s r : ℂ))⁻¹) * u.U) := by
      rw [h]
    rw [Matrix.mul_assoc A, Matrix.mul_assoc B, u.H_mul_rightInv, Matrix.mul_one,
      Matrix.mul_one] at hmul
    exact hmul
  · rintro rfl
    rfl

/-- Every full-row-rank complex channel matrix $\bm H_k \in \mathbb{C}^{R_k \times T}$ with
$R_k \le T$ and $\det(\bm H_k \bm H_k^{\mathrm{H}}) \ne 0$ admits a `MimoUserSVD` decomposition
$\bm H_k = \bm U_k^{\mathrm{H}} \bm S_k \bm V_k$. -/
theorem exists_of_isUnit_det {R_k T : ℕ} (hRT : R_k ≤ T)
    (H_k : Matrix (Fin R_k) (Fin T) ℂ) (hDet : (H_k * H_kᴴ).det ≠ 0) :
    ∃ u : MimoUserSVD R_k T, u.H = H_k := by
  obtain ⟨U_k, s_k, V_k, hUU, hU'U, hVV, hs_nonneg, hs_anti, hH⟩ := exists_rect_svd hRT H_k
  have hs_pos : ∀ r : Fin R_k, 0 < s_k r := by
    intro r
    refine lt_of_le_of_ne (hs_nonneg r) ?_
    intro hZero
    apply hDet
    let D_s : Matrix (Fin R_k) (Fin R_k) ℂ := Matrix.diagonal (fun i ↦ (s_k i : ℂ))
    have hDs : D_s * D_sᴴ = Matrix.diagonal (fun i ↦ ((s_k i : ℂ) * star (s_k i : ℂ))) := by
      simp only [D_s, Matrix.diagonal_conjTranspose, Pi.star_def, Matrix.diagonal_mul_diagonal]
    have hGram : H_k * H_kᴴ = U_kᴴ * (D_s * D_sᴴ) * U_k := by
      have hH' : H_k = U_kᴴ * D_s * V_k := hH
      rw [hH']
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        U_kᴴ * D_s * V_k * (V_kᴴ * (D_sᴴ * U_k))
            = U_kᴴ * D_s * (V_k * V_kᴴ) * D_sᴴ * U_k := by
              simp only [Matrix.mul_assoc]
        _ = U_kᴴ * (D_s * D_sᴴ) * U_k := by
              rw [hVV, Matrix.mul_one, Matrix.mul_assoc U_kᴴ D_s D_sᴴ]
    rw [hGram, hDs, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hProd : (∏ i : Fin R_k, (s_k i : ℂ) * star (s_k i : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [← hZero])
    rw [hProd, mul_zero, zero_mul]
  exact ⟨⟨U_k, s_k, V_k, hUU, hU'U, hVV, hs_pos, hs_anti⟩, hH.symm⟩

end MimoUserSVD

/-- Multi-user channel decomposition collecting the per-user singular value decompositions
$\bm H_k = \bm U_k^{\mathrm{H}} \bm S_k \bm V_k$ across all $K$ users. -/
@[ext]
structure MimoChannelDecomposition (K T : ℕ) (R : Fin K → ℕ) where
  /-- Per-user channel SVD for each user $k \in \{1, \dots, K\}$. -/
  user : ∀ k : Fin K, MimoUserSVD (R k) T

namespace MimoChannelDecomposition

variable {K T : ℕ} {R : Fin K → ℕ} (d : MimoChannelDecomposition K T R)

/-- Collected multi-user channel matrix $\bm H = [\bm H_1; \dots; \bm H_K] \in
\mathbb{C}^{R \times T}$. -/
def H : Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ :=
  mimoStackRows (fun k ↦ (d.user k).H)

theorem H_def : d.H = mimoStackRows (fun k ↦ (d.user k).H) := by
  rfl

/-- Block-diagonal unitary left singular vector matrix
$\bm U = \mathrm{bdiag}(\bm U_1, \dots, \bm U_K) \in \mathbb{C}^{R \times R}$. -/
def U : Matrix (Σ k : Fin K, Fin (R k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' (fun k ↦ (d.user k).U)

theorem U_def : d.U = Matrix.blockDiagonal' (fun k ↦ (d.user k).U) := by
  rfl

/-- Diagonal path-loss / singular value matrix
$\bm S = \mathrm{diag}(\bm S_1, \dots, \bm S_K) \in \mathbb{C}^{R \times R}$. -/
def S : Matrix (Σ k : Fin K, Fin (R k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' (fun k ↦ (d.user k).S)

theorem S_def : d.S = Matrix.blockDiagonal' (fun k ↦ (d.user k).S) := by
  rfl

/-- Concatenated right singular vector matrix $\bm V = [\bm V_1; \dots; \bm V_K] \in
\mathbb{C}^{R \times T}$. -/
def V : Matrix (Σ k : Fin K, Fin (R k)) (Fin T) ℂ :=
  mimoStackRows (fun k ↦ (d.user k).V)

theorem V_def : d.V = mimoStackRows (fun k ↦ (d.user k).V) := by
  rfl

/-- Interference-correlation matrix $\bm C = \bm V \bm V^{\mathrm{H}} - \bm I \in
\mathbb{C}^{R \times R}$. -/
def C : Matrix (Σ k : Fin K, Fin (R k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  d.V * d.Vᴴ - 1

theorem C_def : d.C = d.V * d.Vᴴ - 1 := by
  rfl

/-- Main Decomposition (Lemma 1): the concatenated multi-user channel matrix decomposes as
$\bm H = \bm U^{\mathrm{H}} \bm S \bm V$, where $\bm U = \mathrm{bdiag}(\bm U_1, \dots, \bm U_K)$,
$\bm S = \mathrm{diag}(\bm S_1, \dots, \bm S_K)$, and $\bm V = [\bm V_1; \dots; \bm V_K]$. -/
theorem channel_eq_mainDecomposition :
    d.H = d.Uᴴ * d.S * d.V := by
  rw [H_def, U_def, S_def, V_def, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul, blockDiagonal'_mul_mimoStackRows]
  rfl

/-- Unitarity of the block-diagonal left matrix $\bm U = \mathrm{bdiag}(\bm U_1, \dots, \bm U_K)$
in Lemma 1: $\bm U \bm U^{\mathrm{H}} = \bm I_R$. -/
@[simp]
theorem u_mul_conjTranspose :
    d.U * d.Uᴴ = 1 := by
  rw [U_def, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  simp_rw [(d.user _).u_mul_conjTranspose]
  exact Matrix.blockDiagonal'_one

/-- Column-unitarity of the block-diagonal left matrix
$\bm U = \mathrm{bdiag}(\bm U_1, \dots, \bm U_K)$ in Lemma 1:
$\bm U^{\mathrm{H}} \bm U = \bm I_R$. -/
@[simp]
theorem conjTranspose_mul_u :
    d.Uᴴ * d.U = 1 := by
  rw [U_def, Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
  simp_rw [(d.user _).conjTranspose_mul_u]
  exact Matrix.blockDiagonal'_one

/-- Diagonal structure of $\bm S = \mathrm{diag}(\bm S_1, \dots, \bm S_K)$ in Lemma 1. -/
theorem s_eq_diagonal :
    d.S = Matrix.diagonal (fun ⟨k, r⟩ ↦ ((d.user k).s r : ℂ)) := by
  rw [S_def]
  simp_rw [MimoUserSVD.S_def]
  exact Matrix.blockDiagonal'_diagonal _

/-- Vanishing of the on-diagonal user blocks of the interference-correlation matrix
$\bm C = \bm V \bm V^{\mathrm{H}} - \bm I$, since each user block satisfies
$\bm V_k \bm V_k^{\mathrm{H}} = \bm I_{R_k}$. -/
@[simp]
theorem interferenceCorrelation_diagBlock (k : Fin K) (r₁ r₂ : Fin (R k)) :
    d.C ⟨k, r₁⟩ ⟨k, r₂⟩ = 0 := by
  rw [C_def, Matrix.sub_apply, V_def, mimoStackRows_mul_conjTranspose_block,
    (d.user k).v_mul_conjTranspose, sub_eq_zero]
  simp [Matrix.one_apply]

/-- Off-diagonal user blocks ($k_1 \ne k_2$) of the interference-correlation matrix
$\bm C = \bm V \bm V^{\mathrm{H}} - \bm I$ equal the cross-user singular-vector correlation
$\bm V_{k_1} \bm V_{k_2}^{\mathrm{H}}$. -/
theorem interferenceCorrelation_offDiagBlock {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂)
    (r₁ : Fin (R k₁)) (r₂ : Fin (R k₂)) :
    d.C ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ = ((d.user k₁).V * (d.user k₂).Vᴴ) r₁ r₂ := by
  have hSigma : (⟨k₁, r₁⟩ : Σ k, Fin (R k)) ≠ ⟨k₂, r₂⟩ :=
    fun hEq ↦ hne (congrArg Sigma.fst hEq)
  rw [C_def, Matrix.sub_apply, V_def, mimoStackRows_mul_conjTranspose_block,
    Matrix.one_apply_ne hSigma, sub_zero]

/-- Exact characterization of non-zero interference correlation $\bm C = \bm V \bm V^{\mathrm{H}}
- \bm I \ne \bm O$ in Lemma 1: $\bm C \ne \bm O$ if and only if there exist two distinct users
$k_1 \ne k_2$ whose right singular subspaces are non-orthogonal
($\bm V_{k_1} \bm V_{k_2}^{\mathrm{H}} \ne \bm O$). -/
theorem interferenceCorrelation_ne_zero_iff :
    d.C ≠ 0 ↔ ∃ k₁ k₂ : Fin K, k₁ ≠ k₂ ∧ (d.user k₁).V * (d.user k₂).Vᴴ ≠ 0 := by
  constructor
  · intro hC
    by_contra hAll
    push Not at hAll
    apply hC
    ext ⟨k₁, r₁⟩ ⟨k₂, r₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      simp [interferenceCorrelation_diagBlock]
    · rw [d.interferenceCorrelation_offDiagBlock hk, hAll k₁ k₂ hk]
      rfl
  · rintro ⟨k₁, k₂, hne, hV⟩ hC
    apply hV
    ext r₁ r₂
    have hEntry : d.C ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ = 0 := by rw [hC]; rfl
    rwa [d.interferenceCorrelation_offDiagBlock hne] at hEntry

/-- Existence of the Main Decomposition (Lemma 1) for any family of full-row-rank complex user
channel matrices $\bm H_k \in \mathbb{C}^{R_k \times T}$ ($R_k \le T$): there exists
`d : MimoChannelDecomposition K T R` with `(d.user k).H = H k` for all $k$, hence
`mimoStackRows H = d.Uᴴ * d.S * d.V`. -/
theorem exists_of_channels {K T : ℕ} {R : Fin K → ℕ}
    (hRT : ∀ k : Fin K, R k ≤ T)
    (H : ∀ k : Fin K, Matrix (Fin (R k)) (Fin T) ℂ)
    (hDet : ∀ k : Fin K, (H k * (H k)ᴴ).det ≠ 0) :
    ∃ d : MimoChannelDecomposition K T R,
      (∀ k, (d.user k).H = H k) ∧ mimoStackRows H = d.Uᴴ * d.S * d.V := by
  choose u hu using fun k ↦ MimoUserSVD.exists_of_isUnit_det (hRT k) (H k) (hDet k)
  refine ⟨⟨u⟩, hu, ?_⟩
  have hStack : mimoStackRows H = (MimoChannelDecomposition.mk u).H := by
    ext ⟨k, r⟩ t
    simp [MimoChannelDecomposition.H_def, hu k]
  rw [hStack]
  exact (MimoChannelDecomposition.mk u).channel_eq_mainDecomposition

end MimoChannelDecomposition

/-! ### 4. Layer Selection and Truncated SVD (Section 2.1, Equation (2)) -/

namespace MimoUserSVD

variable {R_k L_k T : ℕ} (u : MimoUserSVD R_k T) (hL : L_k ≤ R_k)

/-- Truncated diagonal singular value matrix $\widetilde{\bm S}_k =
\mathrm{diag}(s_{k,1}, \dots, s_{k,L_k}) \in \mathbb{C}^{L_k \times L_k}$ retaining the $L_k$
largest singular values of user $k$. -/
def tildeS : Matrix (Fin L_k) (Fin L_k) ℂ :=
  Matrix.diagonal (fun l : Fin L_k ↦ (u.s (Fin.castLE hL l) : ℂ))

theorem tildeS_def :
    u.tildeS hL = Matrix.diagonal (fun l : Fin L_k ↦ (u.s (Fin.castLE hL l) : ℂ)) := by
  rfl

/-- Inverse of the truncated diagonal singular value matrix $\widetilde{\bm S}_k^{-1} =
\mathrm{diag}(s_{k,1}^{-1}, \dots, s_{k,L_k}^{-1}) \in \mathbb{C}^{L_k \times L_k}$. -/
noncomputable def tildeSInv : Matrix (Fin L_k) (Fin L_k) ℂ :=
  Matrix.diagonal (fun l : Fin L_k ↦ ((u.s (Fin.castLE hL l) : ℂ))⁻¹)

theorem tildeSInv_def :
    u.tildeSInv hL = Matrix.diagonal (fun l : Fin L_k ↦ ((u.s (Fin.castLE hL l) : ℂ))⁻¹) := by
  rfl

/-- Truncated left singular vector matrix $\widetilde{\bm U}_k \in \mathbb{C}^{L_k \times R_k}$
consisting of the first $L_k$ rows of $\bm U_k$. -/
def tildeU : Matrix (Fin L_k) (Fin R_k) ℂ :=
  Matrix.of (fun l r ↦ u.U (Fin.castLE hL l) r)

theorem tildeU_def :
    u.tildeU hL = Matrix.of (fun l r ↦ u.U (Fin.castLE hL l) r) := by
  rfl

@[simp, grind =]
theorem tildeU_apply (l : Fin L_k) (r : Fin R_k) :
    u.tildeU hL l r = u.U (Fin.castLE hL l) r := by
  rfl

/-- Truncated right singular vector matrix $\widetilde{\bm V}_k \in \mathbb{C}^{L_k \times T}$
consisting of the first $L_k$ rows of $\bm V_k$. -/
def tildeV : Matrix (Fin L_k) (Fin T) ℂ :=
  Matrix.of (fun l t ↦ u.V (Fin.castLE hL l) t)

theorem tildeV_def :
    u.tildeV hL = Matrix.of (fun l t ↦ u.V (Fin.castLE hL l) t) := by
  rfl

@[simp, grind =]
theorem tildeV_apply (l : Fin L_k) (t : Fin T) :
    u.tildeV hL l t = u.V (Fin.castLE hL l) t := by
  rfl

@[simp]
theorem tildeSInv_mul_tildeS :
    u.tildeSInv hL * u.tildeS hL = 1 := by
  rw [tildeSInv_def, tildeS_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext l
  exact inv_mul_cancel₀ (u.s_complex_ne_zero (Fin.castLE hL l))

@[simp]
theorem tildeS_mul_tildeSInv :
    u.tildeS hL * u.tildeSInv hL = 1 := by
  rw [tildeSInv_def, tildeS_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext l
  exact mul_inv_cancel₀ (u.s_complex_ne_zero (Fin.castLE hL l))

@[simp]
theorem tildeS_inv_eq :
    (u.tildeS hL)⁻¹ = u.tildeSInv hL :=
  Matrix.inv_eq_right_inv (u.tildeS_mul_tildeSInv hL)

/-- Row-orthonormality of the truncated left singular vectors:
$\widetilde{\bm U}_k \widetilde{\bm U}_k^{\mathrm{H}} = \bm I_{L_k}$. -/
@[simp]
theorem tildeU_mul_conjTranspose :
    u.tildeU hL * (u.tildeU hL)ᴴ = 1 := by
  ext l₁ l₂
  have hEntry : (u.U * u.Uᴴ) (Fin.castLE hL l₁) (Fin.castLE hL l₂) =
      (1 : Matrix (Fin R_k) (Fin R_k) ℂ) (Fin.castLE hL l₁) (Fin.castLE hL l₂) := by
    rw [u.u_mul_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tildeU_apply] at hEntry ⊢
  rw [hEntry]
  by_cases h : l₁ = l₂
  · subst h; simp
  · have hCast : Fin.castLE hL l₁ ≠ Fin.castLE hL l₂ := fun hEq ↦
      h (Fin.ext (by simpa using congrArg Fin.val hEq))
    simp [h, hCast]

/-- Row-orthonormality of the truncated right singular vectors:
$\widetilde{\bm V}_k \widetilde{\bm V}_k^{\mathrm{H}} = \bm I_{L_k}$. -/
@[simp]
theorem tildeV_mul_conjTranspose :
    u.tildeV hL * (u.tildeV hL)ᴴ = 1 := by
  ext l₁ l₂
  have hEntry : (u.V * u.Vᴴ) (Fin.castLE hL l₁) (Fin.castLE hL l₂) =
      (1 : Matrix (Fin R_k) (Fin R_k) ℂ) (Fin.castLE hL l₁) (Fin.castLE hL l₂) := by
    rw [u.v_mul_conjTranspose]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tildeV_apply] at hEntry ⊢
  rw [hEntry]
  by_cases h : l₁ = l₂
  · subst h; simp
  · have hCast : Fin.castLE hL l₁ ≠ Fin.castLE hL l₂ := fun hEq ↦
      h (Fin.ext (by simpa using congrArg Fin.val hEq))
    simp [h, hCast]

/-- Projection identity $\widetilde{\bm U}_k \bm U_k^{\mathrm{H}} = [\bm I_{L_k} \mid \bm O]$. -/
theorem tildeU_mul_u_conjTranspose (l : Fin L_k) (r : Fin R_k) :
    (u.tildeU hL * u.Uᴴ) l r = if Fin.castLE hL l = r then 1 else 0 := by
  have hEntry : (u.U * u.Uᴴ) (Fin.castLE hL l) r =
      (1 : Matrix (Fin R_k) (Fin R_k) ℂ) (Fin.castLE hL l) r := by
    rw [u.u_mul_conjTranspose]
  simpa [Matrix.mul_apply, Matrix.one_apply] using hEntry

/-- Truncated SVD projection identity for user $k$:
$\widetilde{\bm U}_k \bm H_k = \widetilde{\bm S}_k \widetilde{\bm V}_k$. -/
@[simp]
theorem tildeU_mul_H :
    u.tildeU hL * u.H = u.tildeS hL * u.tildeV hL := by
  rw [H_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hUS : u.tildeU hL * u.Uᴴ * u.S =
      Matrix.of (fun (l : Fin L_k) (r : Fin R_k) ↦
        if Fin.castLE hL l = r then (u.s (Fin.castLE hL l) : ℂ) else 0) := by
    ext l r
    rw [Matrix.mul_apply, S_def]
    simp only [u.tildeU_mul_u_conjTranspose hL, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · by_cases hlr : Fin.castLE hL l = r
      · subst hlr; simp
      · simp [hlr]
    · intro b _ hb; simp [hb]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hUS]
  ext l t
  rw [Matrix.mul_apply, tildeS_def, Matrix.diagonal_mul, tildeV_apply,
    Finset.sum_eq_single (Fin.castLE hL l)]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hMem; exact absurd (Finset.mem_univ (Fin.castLE hL l)) hMem

@[simp]
theorem tildeS_self : u.tildeS (le_refl R_k) = u.S := by
  ext r₁ r₂
  simp [tildeS_def, S_def, Matrix.diagonal_apply]

@[simp]
theorem tildeU_self : u.tildeU (le_refl R_k) = u.U := by
  ext r₁ r₂
  simp

@[simp]
theorem tildeV_self : u.tildeV (le_refl R_k) = u.V := by
  ext r t
  simp

end MimoUserSVD

namespace MimoChannelDecomposition

variable {K T : ℕ} {R L : Fin K → ℕ} (d : MimoChannelDecomposition K T R)
  (hL : ∀ k : Fin K, L k ≤ R k)

/-- Collected truncated singular value matrix $\widetilde{\bm S} =
\mathrm{bdiag}(\widetilde{\bm S}_1, \dots, \widetilde{\bm S}_K) \in \mathbb{C}^{L \times L}$. -/
def tildeS : Matrix (Σ k : Fin K, Fin (L k)) (Σ k : Fin K, Fin (L k)) ℂ :=
  Matrix.blockDiagonal' (fun k ↦ (d.user k).tildeS (hL k))

theorem tildeS_def :
    d.tildeS hL = Matrix.blockDiagonal' (fun k ↦ (d.user k).tildeS (hL k)) := by
  rfl

/-- Collected inverse truncated singular value matrix $\widetilde{\bm S}^{-1} =
\mathrm{bdiag}(\widetilde{\bm S}_1^{-1}, \dots, \widetilde{\bm S}_K^{-1}) \in
\mathbb{C}^{L \times L}$. -/
noncomputable def tildeSInv : Matrix (Σ k : Fin K, Fin (L k)) (Σ k : Fin K, Fin (L k)) ℂ :=
  Matrix.blockDiagonal' (fun k ↦ (d.user k).tildeSInv (hL k))

theorem tildeSInv_def :
    d.tildeSInv hL = Matrix.blockDiagonal' (fun k ↦ (d.user k).tildeSInv (hL k)) := by
  rfl

/-- Collected truncated left singular vector matrix $\widetilde{\bm U} =
\mathrm{bdiag}(\widetilde{\bm U}_1, \dots, \widetilde{\bm U}_K) \in \mathbb{C}^{L \times R}$. -/
def tildeU : Matrix (Σ k : Fin K, Fin (L k)) (Σ k : Fin K, Fin (R k)) ℂ :=
  Matrix.blockDiagonal' (fun k ↦ (d.user k).tildeU (hL k))

theorem tildeU_def :
    d.tildeU hL = Matrix.blockDiagonal' (fun k ↦ (d.user k).tildeU (hL k)) := by
  rfl

/-- Collected truncated right singular vector matrix $\widetilde{\bm V} =
[\widetilde{\bm V}_1; \dots; \widetilde{\bm V}_K] \in \mathbb{C}^{L \times T}$. -/
def tildeV : Matrix (Σ k : Fin K, Fin (L k)) (Fin T) ℂ :=
  mimoStackRows (fun k ↦ (d.user k).tildeV (hL k))

theorem tildeV_def :
    d.tildeV hL = mimoStackRows (fun k ↦ (d.user k).tildeV (hL k)) := by
  rfl

/-- Layer-level interference-correlation matrix $\widetilde{\bm C} =
\widetilde{\bm V} \widetilde{\bm V}^{\mathrm{H}} - \bm I_L \in \mathbb{C}^{L \times L}$. -/
def tildeC : Matrix (Σ k : Fin K, Fin (L k)) (Σ k : Fin K, Fin (L k)) ℂ :=
  d.tildeV hL * (d.tildeV hL)ᴴ - 1

theorem tildeC_def :
    d.tildeC hL = d.tildeV hL * (d.tildeV hL)ᴴ - 1 := by
  rfl

@[simp]
theorem tildeSInv_mul_tildeS :
    d.tildeSInv hL * d.tildeS hL = 1 := by
  rw [tildeSInv_def, tildeS_def, ← Matrix.blockDiagonal'_mul]
  simp_rw [(d.user _).tildeSInv_mul_tildeS]
  exact Matrix.blockDiagonal'_one

@[simp]
theorem tildeS_mul_tildeSInv :
    d.tildeS hL * d.tildeSInv hL = 1 := by
  rw [tildeSInv_def, tildeS_def, ← Matrix.blockDiagonal'_mul]
  simp_rw [(d.user _).tildeS_mul_tildeSInv]
  exact Matrix.blockDiagonal'_one

/-- Multi-user truncated SVD projection identity:
$\widetilde{\bm U} \bm H = \widetilde{\bm S} \widetilde{\bm V}$. -/
@[simp]
theorem tildeU_mul_H :
    d.tildeU hL * d.H = d.tildeS hL * d.tildeV hL := by
  rw [tildeU_def, H_def, tildeS_def, tildeV_def, blockDiagonal'_mul_mimoStackRows,
    blockDiagonal'_mul_mimoStackRows]
  simp_rw [(d.user _).tildeU_mul_H]

end MimoChannelDecomposition

end Papers.arxiv_2201_08068
