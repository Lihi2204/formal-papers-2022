module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.BalancedRealization

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Single-Block Schur Reduction and `2g` Balanced Truncation Step

This module proves the single-singular-value-block `H_∞` error bound
`‖P - P_r‖_{H_∞} ≤ 2 * g` when the truncated block of a balanced Hurwitz-stable realization
has constant Hankel singular value `Σ₂ = g • 1`, along with Hurwitz resolvent invertibility on
the closed right-half plane and state-space reindexing invariance of the transfer matrix.

## Main declarations

- `isUnit_smul_one_sub_of_hurwitz`: `s • 1 - A.map (algebraMap ℝ ℂ)` is invertible for `0 ≤ s.re`
  whenever `A` is Hurwitz stable.
- `balanced_single_block_hInfNorm_le`: if `Σ₂ = g • 1` (`0 ≤ g`) and both full and retained blocks
  are Hurwitz stable, then `hInfNorm (P - P_r) ≤ 2 * g`.
- `transferMatrix_reindex_eq`: reindexing the state space by an equivalence preserves
  `transferMatrix`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2211_16291

/-! ### 1. Block Schur-Complement Identity and Lyapunov Algebra on `jℝ` -/

section SingleSingularValueBlock

private lemma map_real_complex_conjTranspose' {α β : Type*} (M : Matrix α β ℝ) :
    Mᵀ.map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ))ᴴ := by
  ext i j; simp

private lemma fromBlocks_transpose_add' {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      Matrix.fromBlocks (A₁₁ * Matrix.diagonal σ₁ + Matrix.diagonal σ₁ * A₁₁ᵀ)
        (A₁₂ * Matrix.diagonal σ₂ + Matrix.diagonal σ₁ * A₂₁ᵀ)
        (A₂₁ * Matrix.diagonal σ₁ + Matrix.diagonal σ₂ * A₁₂ᵀ)
        (A₂₂ * Matrix.diagonal σ₂ + Matrix.diagonal σ₂ * A₂₂ᵀ) := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma fromBlocks_left_lyap' {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      Matrix.fromBlocks (Matrix.diagonal σ₁ * A₁₁ + A₁₁ᵀ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₁ * A₁₂ + A₂₁ᵀ * Matrix.diagonal σ₂)
        (Matrix.diagonal σ₂ * A₂₁ + A₁₂ᵀ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₂ * A₂₂ + A₂₂ᵀ * Matrix.diagonal σ₂) := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma neg_fromRows_mul_transpose' {n₁ n₂ m : Type*} [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (B₂ : Matrix n₂ m ℝ) :
    -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ) =
      Matrix.fromBlocks (-(B₁ * B₁ᵀ)) (-(B₁ * B₂ᵀ)) (-(B₂ * B₁ᵀ)) (-(B₂ * B₂ᵀ)) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma neg_transpose_fromCols_mul' {n₁ n₂ p : Type*} [Fintype p]
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ) :
    -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂) =
      Matrix.fromBlocks (-(C₁ᵀ * C₁)) (-(C₁ᵀ * C₂)) (-(C₂ᵀ * C₁)) (-(C₂ᵀ * C₂)) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma map_real_complex_lyap {α β₁ β₂ β₃ γ : Type*}
    [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {X₁ : Matrix α β₁ ℝ} {Y₁ : Matrix β₁ γ ℝ}
    {X₂ : Matrix α β₂ ℝ} {Y₂ : Matrix β₂ γ ℝ}
    {P₁ : Matrix α β₃ ℝ} {Q₁ : Matrix β₃ γ ℝ}
    (h : X₁ * Y₁ + X₂ * Y₂ = -(P₁ * Q₁)) :
    X₁.map (algebraMap ℝ ℂ) * Y₁.map (algebraMap ℝ ℂ) +
        X₂.map (algebraMap ℝ ℂ) * Y₂.map (algebraMap ℝ ℂ) =
      -(P₁.map (algebraMap ℝ ℂ) * Q₁.map (algebraMap ℝ ℂ)) := by
  ext i j
  have hm := congrArg (fun M ↦ (algebraMap ℝ ℂ) (M i j)) h
  simpa only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.map_apply,
    map_add, map_neg, map_sum, map_mul] using hm

/-- The complex resolvent matrix `s • 1 - A.map (algebraMap ℝ ℂ)` is invertible on `{0 ≤ s.re}`
whenever `A` is Hurwitz stable. -/
theorem isUnit_smul_one_sub_of_hurwitz {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) := by
  let M : Matrix n n ℂ := s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)
  have hdet : M.det = (A.charpoly.map Complex.ofRealHom).eval s := by
    let ψ : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom Complex.ofRealHom s
    have hMc : M = (Matrix.charmatrix A).map ψ := by
      ext i j
      by_cases hij : i = j <;> simp [M, ψ, hij, Matrix.charmatrix, Matrix.scalar_apply]
    have hψ_det : (A.charpoly.map Complex.ofRealHom).eval s = ψ A.charpoly := by
      simp [ψ, Polynomial.eval_map]
    rw [hψ_det, hMc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
  intro h0
  have haev : Polynomial.aeval s A.charpoly = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact h0
  linarith [Matrix.isHurwitzStable_iff.mp hA s haev]

private lemma inv_fromBlocks_schur {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {M₁₁ : Matrix n₁ n₁ ℂ} (A₁₂ : Matrix n₁ n₂ ℂ) (A₂₁ : Matrix n₂ n₁ ℂ) (M₂₂ : Matrix n₂ n₂ ℂ)
    (hM₁₁ : IsUnit M₁₁)
    (hM : IsUnit (Matrix.fromBlocks M₁₁ (-A₁₂) (-A₂₁) M₂₂)) :
    let Φ := M₁₁⁻¹
    let Λ₂ := M₂₂ - A₂₁ * Φ * A₁₂
    IsUnit Λ₂ ∧
      (Matrix.fromBlocks M₁₁ (-A₁₂) (-A₂₁) M₂₂)⁻¹ =
        Matrix.fromBlocks 1 (Φ * A₁₂) 0 1 *
          Matrix.fromBlocks Φ 0 0 Λ₂⁻¹ *
          Matrix.fromBlocks 1 0 (A₂₁ * Φ) 1 := by
  intro Φ Λ₂
  let M := Matrix.fromBlocks M₁₁ (-A₁₂) (-A₂₁) M₂₂
  have hΦ_l : Φ * M₁₁ = 1 :=
    Matrix.nonsing_inv_mul M₁₁ ((Matrix.isUnit_iff_isUnit_det M₁₁).mp hM₁₁)
  have hΦ_r : M₁₁ * Φ = 1 :=
    Matrix.mul_nonsing_inv M₁₁ ((Matrix.isUnit_iff_isUnit_det M₁₁).mp hM₁₁)
  have hdet_eq : M.det = M₁₁.det * Λ₂.det := by
    have habs : (-A₂₁) * Φ * M₁₁ = -A₂₁ := by
      rw [Matrix.mul_assoc, hΦ_l, Matrix.mul_one]
    have hd := Matrix.det_fromBlocks_of_mul_eq_left (-A₁₂) M₂₂ habs
    simpa [M, Λ₂, Matrix.mul_neg, Matrix.neg_mul, neg_neg] using hd
  have hΛ₂_u : IsUnit Λ₂ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    rw [hdet_eq] at hM_det
    exact isUnit_of_mul_isUnit_right hM_det
  have hΛ₂_r : Λ₂ * Λ₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Λ₂ ((Matrix.isUnit_iff_isUnit_det Λ₂).mp hΛ₂_u)
  let U : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks 1 (Φ * A₁₂) 0 1
  let D : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks Φ 0 0 Λ₂⁻¹
  let L : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks 1 0 (A₂₁ * Φ) 1
  have hMU : M * U = Matrix.fromBlocks M₁₁ 0 (-A₂₁) Λ₂ := by
    dsimp only [M, U]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · rw [← Matrix.mul_assoc, hΦ_r, Matrix.one_mul, Matrix.mul_one, add_neg_cancel]
    · simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    · simp only [Matrix.neg_mul, Matrix.mul_one]
      dsimp only [Λ₂]
      rw [sub_eq_add_neg, add_comm, Matrix.mul_assoc]
  have hMUD : M * U * D = Matrix.fromBlocks 1 0 (-A₂₁ * Φ) 1 := by
    rw [hMU]; dsimp only [D]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp only [Matrix.zero_mul, add_zero, hΦ_r]
    · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · simp only [Matrix.mul_zero, add_zero]
    · simp only [Matrix.mul_zero, zero_add, hΛ₂_r]
  have hMUDL : M * (U * D * L) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMUD]
    dsimp only [L]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · simp only [Matrix.mul_one, Matrix.zero_mul, add_zero]
    · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, neg_add_cancel]
    · simp only [Matrix.mul_zero, Matrix.one_mul, zero_add]
  have hM_l : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  refine ⟨hΛ₂_u, ?_⟩
  calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = M⁻¹ * (M * (U * D * L)) := by rw [hMUDL]
    _ = (M⁻¹ * M) * (U * D * L) := (Matrix.mul_assoc _ _ _).symm
    _ = U * D * L := by rw [hM_l, Matrix.one_mul]

private lemma map_fromRows_complex {a b c : Type*} (B₁ : Matrix a c ℝ) (B₂ : Matrix b c ℝ) :
    (Matrix.fromRows B₁ B₂).map (algebraMap ℝ ℂ) =
      Matrix.fromRows (B₁.map (algebraMap ℝ ℂ)) (B₂.map (algebraMap ℝ ℂ)) := by
  ext (i | i) j <;> simp

private lemma map_fromCols_complex {a b c : Type*} (C₁ : Matrix a b ℝ) (C₂ : Matrix a c ℝ) :
    (Matrix.fromCols C₁ C₂).map (algebraMap ℝ ℂ) =
      Matrix.fromCols (C₁.map (algebraMap ℝ ℂ)) (C₂.map (algebraMap ℝ ℂ)) := by
  ext i (j | j) <;> simp

private lemma block_schur_transfer_alg {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (C₁ : Matrix p n₁ ℂ) (C₂ : Matrix p n₂ ℂ)
    (A₁₂ : Matrix n₁ n₂ ℂ) (A₂₁ : Matrix n₂ n₁ ℂ)
    (B₁ : Matrix n₁ m ℂ) (B₂ : Matrix n₂ m ℂ)
    (Φ : Matrix n₁ n₁ ℂ) (Λ₂ : Matrix n₂ n₂ ℂ) :
    Matrix.fromCols C₁ C₂ *
        (Matrix.fromBlocks 1 (Φ * A₁₂) 0 1 *
          Matrix.fromBlocks Φ 0 0 Λ₂⁻¹ *
          Matrix.fromBlocks 1 0 (A₂₁ * Φ) 1) *
        Matrix.fromRows B₁ B₂ - C₁ * Φ * B₁ =
      (C₂ + C₁ * Φ * A₁₂) * Λ₂⁻¹ * (B₂ + A₂₁ * Φ * B₁) := by
  have hCU : Matrix.fromCols C₁ C₂ * Matrix.fromBlocks 1 (Φ * A₁₂) 0 1 =
      Matrix.fromCols C₁ (C₂ + C₁ * Φ * A₁₂) := by
    rw [Matrix.fromCols_mul_fromBlocks]
    congr 1 <;> simp [Matrix.mul_assoc, add_comm]
  have hLB : Matrix.fromBlocks 1 0 (A₂₁ * Φ) 1 * Matrix.fromRows B₁ B₂ =
      Matrix.fromRows B₁ (B₂ + A₂₁ * Φ * B₁) := by
    rw [Matrix.fromBlocks_mul_fromRows]
    congr 1 <;> simp [Matrix.mul_assoc, add_comm]
  let C : Matrix p (n₁ ⊕ n₂) ℂ := Matrix.fromCols C₁ C₂
  let B : Matrix (n₁ ⊕ n₂) m ℂ := Matrix.fromRows B₁ B₂
  let U : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks 1 (Φ * A₁₂) 0 1
  let D : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks Φ 0 0 Λ₂⁻¹
  let L : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ := Matrix.fromBlocks 1 0 (A₂₁ * Φ) 1
  have hprod : C * (U * D * L) * B = (C * U) * D * (L * B) := by
    rw [Matrix.mul_assoc C (U * D * L) B, Matrix.mul_assoc (U * D) L B,
      Matrix.mul_assoc U D (L * B), ← Matrix.mul_assoc C U (D * (L * B)),
      ← Matrix.mul_assoc (C * U) D (L * B)]
  change C * (U * D * L) * B - C₁ * Φ * B₁ = _
  rw [hprod]
  dsimp only [C, B, U, D, L]
  rw [hCU, hLB, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]
  abel

private lemma evalTransfer_sub_block_schur {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    (hA : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable)
    (hA₁₁ : A₁₁.IsHurwitzStable) (ω : ℝ) :
    let s : ℂ := Complex.I * ω
    let Φ := (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁.map (algebraMap ℝ ℂ))⁻¹
    let Λ₂ := s • (1 : Matrix n₂ n₂ ℂ) - A₂₂.map (algebraMap ℝ ℂ) -
      A₂₁.map (algebraMap ℝ ℂ) * Φ * A₁₂.map (algebraMap ℝ ℂ)
    let B₂t := B₂.map (algebraMap ℝ ℂ) +
      A₂₁.map (algebraMap ℝ ℂ) * Φ * B₁.map (algebraMap ℝ ℂ)
    let C₂t := C₂.map (algebraMap ℝ ℂ) +
      C₁.map (algebraMap ℝ ℂ) * Φ * A₁₂.map (algebraMap ℝ ℂ)
    IsUnit Φ ∧ IsUnit Λ₂ ∧
      evalTransfer (transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
          (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂)) s -
        evalTransfer (transferMatrix A₁₁ B₁ C₁) s = C₂t * Λ₂⁻¹ * B₂t := by
  intro s Φ Λ₂ B₂t C₂t
  have hs0 : 0 ≤ s.re := by simp [s]
  have hM₁₁_u := isUnit_smul_one_sub_of_hurwitz hA₁₁ hs0
  have hM_u := isUnit_smul_one_sub_of_hurwitz hA hs0
  have hM_blk : s • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℂ) -
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁.map (algebraMap ℝ ℂ))
        (-(A₁₂.map (algebraMap ℝ ℂ))) (-(A₂₁.map (algebraMap ℝ ℂ)))
        (s • (1 : Matrix n₂ n₂ ℂ) - A₂₂.map (algebraMap ℝ ℂ)) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hM_blk] at hM_u
  obtain ⟨hΛ₂_u, hM_inv⟩ := inv_fromBlocks_schur (A₁₂.map (algebraMap ℝ ℂ))
    (A₂₁.map (algebraMap ℝ ℂ)) (s • 1 - A₂₂.map (algebraMap ℝ ℂ)) hM₁₁_u hM_u
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hM₁₁_u, hΛ₂_u, ?_⟩
  have hof : (Complex.ofReal : ℝ → ℂ) = ⇑(algebraMap ℝ ℂ) := Complex.coe_algebraMap.symm
  rw [evalTransfer_transferMatrix_with_hurwitz _ _ _ hA hs0,
    evalTransfer_transferMatrix_with_hurwitz _ _ _ hA₁₁ hs0,
    Matrix.pencilTransfer_def, Matrix.pencilTransfer_def, hof,
    map_fromCols_complex, map_fromRows_complex, hM_blk, hM_inv]
  exact block_schur_transfer_alg (C₁.map (algebraMap ℝ ℂ)) (C₂.map (algebraMap ℝ ℂ))
    (A₁₂.map (algebraMap ℝ ℂ)) (A₂₁.map (algebraMap ℝ ℂ))
    (B₁.map (algebraMap ℝ ℂ)) (B₂.map (algebraMap ℝ ℂ)) Φ Λ₂

private lemma resolvent_lyap_c_identity {n₁ m : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype m]
    {A₁₁ℂ : Matrix n₁ n₁ ℂ} {B₁ℂ : Matrix n₁ m ℂ} {S₁ : Matrix n₁ n₁ ℂ}
    {s : ℂ} (hs : s.re = 0)
    (hM₁₁ : IsUnit (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ))
    (hc₁₁ : A₁₁ℂ * S₁ + S₁ * A₁₁ℂᴴ = -(B₁ℂ * B₁ℂᴴ)) :
    let Φ := (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ)⁻¹
    Φ * B₁ℂ * B₁ℂᴴ * Φᴴ = S₁ * Φᴴ + Φ * S₁ := by
  intro Φ
  set M₁₁ : Matrix n₁ n₁ ℂ := s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ
  have hstar_s : star s = -s := by apply Complex.ext <;> simp [hs]
  have hM₁₁H : M₁₁ᴴ = (-s) • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂᴴ := by
    simp only [M₁₁, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hstar_s]
  have hMS : M₁₁ * S₁ + S₁ * M₁₁ᴴ = B₁ℂ * B₁ℂᴴ := by
    calc M₁₁ * S₁ + S₁ * M₁₁ᴴ
        = (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ) * S₁ + S₁ * ((-s) • 1 - A₁₁ℂᴴ) := by rw [hM₁₁H]
      _ = s • S₁ - A₁₁ℂ * S₁ + ((-s) • S₁ - S₁ * A₁₁ℂᴴ) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
      _ = -(A₁₁ℂ * S₁ + S₁ * A₁₁ℂᴴ) := by simp only [neg_smul]; abel
      _ = B₁ℂ * B₁ℂᴴ := by rw [hc₁₁, neg_neg]
  have hΦ_l : Φ * M₁₁ = 1 :=
    Matrix.nonsing_inv_mul M₁₁ ((Matrix.isUnit_iff_isUnit_det M₁₁).mp hM₁₁)
  have hΦH_r : M₁₁ᴴ * Φᴴ = 1 := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hΦ_l
  calc Φ * B₁ℂ * B₁ℂᴴ * Φᴴ
      = Φ * (B₁ℂ * B₁ℂᴴ) * Φᴴ := by simp only [Matrix.mul_assoc]
    _ = Φ * (M₁₁ * S₁ + S₁ * M₁₁ᴴ) * Φᴴ := by rw [← hMS]
    _ = (Φ * M₁₁) * S₁ * Φᴴ + Φ * S₁ * (M₁₁ᴴ * Φᴴ) := by
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = S₁ * Φᴴ + Φ * S₁ := by rw [hΦ_l, Matrix.one_mul, hΦH_r, Matrix.mul_one]

private lemma resolvent_lyap_o_identity {n₁ p : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype p]
    {A₁₁ℂ : Matrix n₁ n₁ ℂ} {C₁ℂ : Matrix p n₁ ℂ} {S₁ : Matrix n₁ n₁ ℂ}
    {s : ℂ} (hs : s.re = 0)
    (hM₁₁ : IsUnit (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ))
    (ho₁₁ : S₁ * A₁₁ℂ + A₁₁ℂᴴ * S₁ = -(C₁ℂᴴ * C₁ℂ)) :
    let Φ := (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ)⁻¹
    Φᴴ * C₁ℂᴴ * C₁ℂ * Φ = Φᴴ * S₁ + S₁ * Φ := by
  intro Φ
  set M₁₁ : Matrix n₁ n₁ ℂ := s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ
  have hstar_s : star s = -s := by apply Complex.ext <;> simp [hs]
  have hM₁₁H : M₁₁ᴴ = (-s) • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂᴴ := by
    simp only [M₁₁, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hstar_s]
  have hSM : S₁ * M₁₁ + M₁₁ᴴ * S₁ = C₁ℂᴴ * C₁ℂ := by
    calc S₁ * M₁₁ + M₁₁ᴴ * S₁
        = S₁ * (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁ℂ) + ((-s) • 1 - A₁₁ℂᴴ) * S₁ := by rw [hM₁₁H]
      _ = s • S₁ - S₁ * A₁₁ℂ + ((-s) • S₁ - A₁₁ℂᴴ * S₁) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
      _ = -(S₁ * A₁₁ℂ + A₁₁ℂᴴ * S₁) := by simp only [neg_smul]; abel
      _ = C₁ℂᴴ * C₁ℂ := by rw [ho₁₁, neg_neg]
  have hΦ_r : M₁₁ * Φ = 1 :=
    Matrix.mul_nonsing_inv M₁₁ ((Matrix.isUnit_iff_isUnit_det M₁₁).mp hM₁₁)
  have hΦH_l : Φᴴ * M₁₁ᴴ = 1 := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose hΦ_r
  calc Φᴴ * C₁ℂᴴ * C₁ℂ * Φ
      = Φᴴ * (C₁ℂᴴ * C₁ℂ) * Φ := by simp only [Matrix.mul_assoc]
    _ = Φᴴ * (S₁ * M₁₁ + M₁₁ᴴ * S₁) * Φ := by rw [← hSM]
    _ = Φᴴ * S₁ * (M₁₁ * Φ) + (Φᴴ * M₁₁ᴴ) * S₁ * Φ := by
        rw [Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
    _ = Φᴴ * S₁ + S₁ * Φ := by rw [hΦ_r, Matrix.mul_one, hΦH_l, Matrix.one_mul]

private lemma single_block_BBH_CCH_identities {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype p]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    {σ₁ : n₁ → ℝ} {g : ℝ}
    (hLyapC : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂))
    {ω : ℝ}
    (hM₁₁ : IsUnit ((Complex.I * ω) • (1 : Matrix n₁ n₁ ℂ) - A₁₁.map (algebraMap ℝ ℂ))) :
    let s : ℂ := Complex.I * ω
    let Φ := (s • (1 : Matrix n₁ n₁ ℂ) - A₁₁.map (algebraMap ℝ ℂ))⁻¹
    let Λ₂ := s • (1 : Matrix n₂ n₂ ℂ) - A₂₂.map (algebraMap ℝ ℂ) -
      A₂₁.map (algebraMap ℝ ℂ) * Φ * A₁₂.map (algebraMap ℝ ℂ)
    let B₂t := B₂.map (algebraMap ℝ ℂ) +
      A₂₁.map (algebraMap ℝ ℂ) * Φ * B₁.map (algebraMap ℝ ℂ)
    let C₂t := C₂.map (algebraMap ℝ ℂ) +
      C₁.map (algebraMap ℝ ℂ) * Φ * A₁₂.map (algebraMap ℝ ℂ)
    B₂t * B₂tᴴ = (g : ℂ) • (Λ₂ + Λ₂ᴴ) ∧ C₂tᴴ * C₂t = (g : ℂ) • (Λ₂ + Λ₂ᴴ) := by
  intro s Φ Λ₂ B₂t C₂t
  let A₁₁ℂ := A₁₁.map (algebraMap ℝ ℂ)
  let A₁₂ℂ := A₁₂.map (algebraMap ℝ ℂ)
  let A₂₁ℂ := A₂₁.map (algebraMap ℝ ℂ)
  let A₂₂ℂ := A₂₂.map (algebraMap ℝ ℂ)
  let B₁ℂ := B₁.map (algebraMap ℝ ℂ)
  let B₂ℂ := B₂.map (algebraMap ℝ ℂ)
  let C₁ℂ := C₁.map (algebraMap ℝ ℂ)
  let C₂ℂ := C₂.map (algebraMap ℝ ℂ)
  let S₁ : Matrix n₁ n₁ ℂ := Matrix.diagonal fun i ↦ (σ₁ i : ℂ)
  let S₂ : Matrix n₂ n₂ ℂ := Matrix.diagonal fun _ ↦ (g : ℂ)
  have hS₁_map : (Matrix.diagonal σ₁).map (algebraMap ℝ ℂ) = S₁ := by
    ext i j; by_cases hij : i = j <;> simp [S₁, hij]
  have hS₂_map : (Matrix.diagonal fun _ : n₂ ↦ g).map (algebraMap ℝ ℂ) = S₂ := by
    ext i j; by_cases hij : i = j <;> simp [S₂, hij]
  have hS₂_eq : S₂ = (g : ℂ) • (1 : Matrix n₂ n₂ ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [S₂, hij]
  rw [fromBlocks_transpose_add', neg_fromRows_mul_transpose', Matrix.fromBlocks_inj] at hLyapC
  rw [fromBlocks_left_lyap', neg_transpose_fromCols_mul', Matrix.fromBlocks_inj] at hLyapO
  have hc₁₁ : A₁₁ℂ * S₁ + S₁ * A₁₁ℂᴴ = -(B₁ℂ * B₁ℂᴴ) := by
    have h := map_real_complex_lyap hLyapC.1
    simp only [hS₁_map, map_real_complex_conjTranspose'] at h
    exact h
  have hc₂₁ : A₂₁ℂ * S₁ + S₂ * A₁₂ℂᴴ = -(B₂ℂ * B₁ℂᴴ) := by
    have h := map_real_complex_lyap hLyapC.2.2.1
    simp only [hS₁_map, hS₂_map, map_real_complex_conjTranspose'] at h
    exact h
  have hc₁₂ : A₁₂ℂ * S₂ + S₁ * A₂₁ℂᴴ = -(B₁ℂ * B₂ℂᴴ) := by
    have h := map_real_complex_lyap hLyapC.2.1
    simp only [hS₁_map, hS₂_map, map_real_complex_conjTranspose'] at h
    exact h
  have hc₂₂ : A₂₂ℂ * S₂ + S₂ * A₂₂ℂᴴ = -(B₂ℂ * B₂ℂᴴ) := by
    have h := map_real_complex_lyap hLyapC.2.2.2
    simp only [hS₂_map, map_real_complex_conjTranspose'] at h
    exact h
  have ho₁₁ : S₁ * A₁₁ℂ + A₁₁ℂᴴ * S₁ = -(C₁ℂᴴ * C₁ℂ) := by
    have h := map_real_complex_lyap hLyapO.1
    simp only [hS₁_map, map_real_complex_conjTranspose'] at h
    exact h
  have ho₁₂ : S₁ * A₁₂ℂ + A₂₁ℂᴴ * S₂ = -(C₁ℂᴴ * C₂ℂ) := by
    have h := map_real_complex_lyap hLyapO.2.1
    simp only [hS₁_map, hS₂_map, map_real_complex_conjTranspose'] at h
    exact h
  have ho₂₁ : S₂ * A₂₁ℂ + A₁₂ℂᴴ * S₁ = -(C₂ℂᴴ * C₁ℂ) := by
    have h := map_real_complex_lyap hLyapO.2.2.1
    simp only [hS₁_map, hS₂_map, map_real_complex_conjTranspose'] at h
    exact h
  have ho₂₂ : S₂ * A₂₂ℂ + A₂₂ℂᴴ * S₂ = -(C₂ℂᴴ * C₂ℂ) := by
    have h := map_real_complex_lyap hLyapO.2.2.2
    simp only [hS₂_map, map_real_complex_conjTranspose'] at h
    exact h
  have hs0 : s.re = 0 := by simp [s]
  have hstar_s : star s = -s := by apply Complex.ext <;> simp [hs0]
  have hΛ_sum : Λ₂ + Λ₂ᴴ =
      -A₂₂ℂ - A₂₂ℂᴴ - A₂₁ℂ * Φ * A₁₂ℂ - A₁₂ℂᴴ * Φᴴ * A₂₁ℂᴴ := by
    have hΛH : Λ₂ᴴ = (-s) • (1 : Matrix n₂ n₂ ℂ) - A₂₂ℂᴴ - A₁₂ℂᴴ * Φᴴ * A₂₁ℂᴴ := by
      simp only [Λ₂, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hstar_s, Matrix.mul_assoc]
      rfl
    rw [hΛH]
    dsimp only [Λ₂, A₂₁ℂ, A₁₂ℂ, A₂₂ℂ]
    simp only [neg_smul]
    abel
  have hBB_res : Φ * B₁ℂ * B₁ℂᴴ * Φᴴ = S₁ * Φᴴ + Φ * S₁ :=
    resolvent_lyap_c_identity hs0 hM₁₁ hc₁₁
  have hCC_res : Φᴴ * C₁ℂᴴ * C₁ℂ * Φ = Φᴴ * S₁ + S₁ * Φ :=
    resolvent_lyap_o_identity hs0 hM₁₁ ho₁₁
  have hBBH : B₂t * B₂tᴴ = (g : ℂ) • (Λ₂ + Λ₂ᴴ) := by
    have h21' : B₂ℂ * B₁ℂᴴ = -(A₂₁ℂ * S₁ + (g : ℂ) • A₁₂ℂᴴ) := by
      simpa [hS₂_eq, Matrix.smul_mul, Matrix.one_mul] using neg_eq_iff_eq_neg.mp hc₂₁.symm
    have h12' : B₁ℂ * B₂ℂᴴ = -((g : ℂ) • A₁₂ℂ + S₁ * A₂₁ℂᴴ) := by
      simpa [hS₂_eq, Matrix.mul_smul, Matrix.mul_one] using neg_eq_iff_eq_neg.mp hc₁₂.symm
    have h22' : B₂ℂ * B₂ℂᴴ = -((g : ℂ) • (A₂₂ℂ + A₂₂ℂᴴ)) := by
      simpa [hS₂_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_add] using neg_eq_iff_eq_neg.mp hc₂₂.symm
    have hB₂tH : B₂tᴴ = B₂ℂᴴ + B₁ℂᴴ * Φᴴ * A₂₁ℂᴴ := by
      simp only [B₂t, B₁ℂ, B₂ℂ, A₂₁ℂ, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    calc B₂t * B₂tᴴ
        = (B₂ℂ + A₂₁ℂ * Φ * B₁ℂ) * (B₂ℂᴴ + B₁ℂᴴ * Φᴴ * A₂₁ℂᴴ) := by rw [hB₂tH]
      _ = B₂ℂ * B₂ℂᴴ + (B₂ℂ * B₁ℂᴴ) * Φᴴ * A₂₁ℂᴴ +
            A₂₁ℂ * Φ * (B₁ℂ * B₂ℂᴴ) + A₂₁ℂ * (Φ * B₁ℂ * B₁ℂᴴ * Φᴴ) * A₂₁ℂᴴ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = -((g : ℂ) • (A₂₂ℂ + A₂₂ℂᴴ)) + (-(A₂₁ℂ * S₁ + (g : ℂ) • A₁₂ℂᴴ)) * Φᴴ * A₂₁ℂᴴ +
            A₂₁ℂ * Φ * (-((g : ℂ) • A₁₂ℂ + S₁ * A₂₁ℂᴴ)) +
            A₂₁ℂ * (S₁ * Φᴴ + Φ * S₁) * A₂₁ℂᴴ := by
          rw [h22', h21', h12', hBB_res]
      _ = (g : ℂ) • (Λ₂ + Λ₂ᴴ) := by
          rw [hΛ_sum]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_neg, Matrix.mul_assoc]
          abel
  have hCCH : C₂tᴴ * C₂t = (g : ℂ) • (Λ₂ + Λ₂ᴴ) := by
    have h21' : C₂ℂᴴ * C₁ℂ = -((g : ℂ) • A₂₁ℂ + A₁₂ℂᴴ * S₁) := by
      simpa [hS₂_eq, Matrix.smul_mul, Matrix.one_mul] using neg_eq_iff_eq_neg.mp ho₂₁.symm
    have h12' : C₁ℂᴴ * C₂ℂ = -(S₁ * A₁₂ℂ + (g : ℂ) • A₂₁ℂᴴ) := by
      simpa [hS₂_eq, Matrix.mul_smul, Matrix.mul_one] using neg_eq_iff_eq_neg.mp ho₁₂.symm
    have h22' : C₂ℂᴴ * C₂ℂ = -((g : ℂ) • (A₂₂ℂ + A₂₂ℂᴴ)) := by
      simpa [hS₂_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        smul_add] using neg_eq_iff_eq_neg.mp ho₂₂.symm
    have hC₂tH : C₂tᴴ = C₂ℂᴴ + A₁₂ℂᴴ * Φᴴ * C₁ℂᴴ := by
      simp only [C₂t, C₁ℂ, C₂ℂ, A₁₂ℂ, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    calc C₂tᴴ * C₂t
        = (C₂ℂᴴ + A₁₂ℂᴴ * Φᴴ * C₁ℂᴴ) * (C₂ℂ + C₁ℂ * Φ * A₁₂ℂ) := by rw [hC₂tH]
      _ = C₂ℂᴴ * C₂ℂ + (C₂ℂᴴ * C₁ℂ) * Φ * A₁₂ℂ +
            A₁₂ℂᴴ * Φᴴ * (C₁ℂᴴ * C₂ℂ) + A₁₂ℂᴴ * (Φᴴ * C₁ℂᴴ * C₁ℂ * Φ) * A₁₂ℂ := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = -((g : ℂ) • (A₂₂ℂ + A₂₂ℂᴴ)) + (-((g : ℂ) • A₂₁ℂ + A₁₂ℂᴴ * S₁)) * Φ * A₁₂ℂ +
            A₁₂ℂᴴ * Φᴴ * (-(S₁ * A₁₂ℂ + (g : ℂ) • A₂₁ℂᴴ)) +
            A₁₂ℂᴴ * (Φᴴ * S₁ + S₁ * Φ) * A₁₂ℂ := by
          rw [h22', h21', h12', hCC_res]
      _ = (g : ℂ) • (Λ₂ + Λ₂ᴴ) := by
          rw [hΛ_sum]
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_neg, Matrix.mul_assoc]
          abel
  exact ⟨hBBH, hCCH⟩

private lemma opNorm_schur_block_le {n₂ m p : Type*} [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [DecidableEq m] [Fintype p]
    {Λ₂ : Matrix n₂ n₂ ℂ} {B₂t : Matrix n₂ m ℂ} {C₂t : Matrix p n₂ ℂ} {g : ℝ} (hg : 0 ≤ g)
    (hΛ₂ : IsUnit Λ₂)
    (hBB : B₂t * B₂tᴴ = (g : ℂ) • (Λ₂ + Λ₂ᴴ))
    (hCC : C₂tᴴ * C₂t = (g : ℂ) • (Λ₂ + Λ₂ᴴ)) :
    matrixOpNorm (C₂t * Λ₂⁻¹ * B₂t) ≤ 2 * g := by
  rw [matrixOpNorm_def]
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (by linarith) fun u ↦ ?_
  let x : EuclideanSpace ℂ n₂ := WithLp.toLp 2 (Λ₂⁻¹ *ᵥ (B₂t *ᵥ u.ofLp))
  have hΛ₂_r : Λ₂ * Λ₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Λ₂ ((Matrix.isUnit_iff_isUnit_det Λ₂).mp hΛ₂)
  have hΛ₂x : Λ₂.toEuclideanLin x = B₂t.toEuclideanLin u := by
    ext i
    change (Λ₂ *ᵥ (Λ₂⁻¹ *ᵥ (B₂t *ᵥ u.ofLp))) i = (B₂t *ᵥ u.ofLp) i
    rw [Matrix.mulVec_mulVec, hΛ₂_r, Matrix.one_mulVec]
  have hC₂tx : (C₂t * Λ₂⁻¹ * B₂t).toEuclideanLin u = C₂t.toEuclideanLin x := by
    ext i
    change ((C₂t * Λ₂⁻¹ * B₂t) *ᵥ u.ofLp) i = (C₂t *ᵥ (Λ₂⁻¹ *ᵥ (B₂t *ᵥ u.ofLp))) i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hC₂tx]
  have hnorm_C := (Matrix.inner_conjTranspose_mul_self_toEuclideanLin C₂t x).symm
  rw [hCC] at hnorm_C
  have hnorm_B := (Matrix.inner_conjTranspose_mul_self_toEuclideanLin B₂tᴴ x).symm
  rw [Matrix.conjTranspose_conjTranspose, hBB] at hnorm_B
  have hnorm_eq : ‖C₂t.toEuclideanLin x‖ = ‖B₂tᴴ.toEuclideanLin x‖ := by
    have hsq : ‖C₂t.toEuclideanLin x‖ ^ 2 = ‖B₂tᴴ.toEuclideanLin x‖ ^ 2 := by
      have hc := congrArg Complex.re (hnorm_C.trans hnorm_B.symm)
      simpa only [sq, Complex.mul_re, RCLike.re_to_complex, RCLike.im_to_complex,
        Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hc
    nlinarith [norm_nonneg (C₂t.toEuclideanLin x), norm_nonneg (B₂tᴴ.toEuclideanLin x)]
  have hre_inner : ‖C₂t.toEuclideanLin x‖ ^ 2 =
      2 * g * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ).re := by
    have hid : ⟪x, ((g : ℂ) • (Λ₂ + Λ₂ᴴ)).toEuclideanLin x⟫_ℂ =
        (g : ℂ) * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ +
          starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ) := by
      have hlin : ((g : ℂ) • (Λ₂ + Λ₂ᴴ)).toEuclideanLin x =
          (g : ℂ) • (Λ₂.toEuclideanLin x + Λ₂ᴴ.toEuclideanLin x) := by
        ext i; simp [Matrix.smul_mulVec]
      rw [hlin, inner_smul_right, inner_add_right]
      have h1 : ⟪x, Λ₂.toEuclideanLin x⟫_ℂ = ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ := by
        rw [hΛ₂x, Matrix.inner_toEuclideanLin_eq_inner_conjTranspose]
      have h2 : ⟪x, Λ₂ᴴ.toEuclideanLin x⟫_ℂ = starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ := by
        have hadj := Matrix.inner_toEuclideanLin_eq_inner_conjTranspose Λ₂ᴴ x x
        rw [Matrix.conjTranspose_conjTranspose] at hadj
        calc ⟪x, Λ₂ᴴ.toEuclideanLin x⟫_ℂ
            = ⟪Λ₂.toEuclideanLin x, x⟫_ℂ := hadj
          _ = starRingEnd ℂ ⟪x, Λ₂.toEuclideanLin x⟫_ℂ := (inner_conj_symm _ _).symm
          _ = starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ := by rw [h1]
      rw [h1, h2]
    have hre := congrArg Complex.re (hnorm_C.trans hid)
    have hadd_re : (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ +
        starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ).re =
        2 * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ).re := by
      rw [Complex.add_re, Complex.conj_re, two_mul]
    have hmre : ((g : ℂ) * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ +
        starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ)).re =
        g * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ +
          starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ).re := by
      simp [Complex.mul_re]
    have hre' : ‖C₂t.toEuclideanLin x‖ ^ 2 =
        g * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ +
          starRingEnd ℂ ⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ).re := by
      simpa only [sq, Complex.mul_re, RCLike.re_to_complex, RCLike.im_to_complex,
        Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        hmre] using hre
    rw [hadd_re] at hre'
    linarith
  have hcs : ‖C₂t.toEuclideanLin x‖ ^ 2 ≤
      (2 * g * ‖u‖) * ‖C₂t.toEuclideanLin x‖ := by
    calc ‖C₂t.toEuclideanLin x‖ ^ 2
        = 2 * g * (⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ).re := hre_inner
      _ ≤ 2 * g * ‖⟪B₂tᴴ.toEuclideanLin x, u⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by linarith)
      _ ≤ 2 * g * (‖B₂tᴴ.toEuclideanLin x‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by linarith)
      _ = (2 * g * ‖u‖) * ‖C₂t.toEuclideanLin x‖ := by rw [hnorm_eq]; ring
  by_cases hcz : ‖C₂t.toEuclideanLin x‖ = 0
  · rw [hcz]; exact mul_nonneg (by linarith) (norm_nonneg u)
  · have hpos : 0 < ‖C₂t.toEuclideanLin x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcz)
    rw [sq] at hcs
    exact le_of_mul_le_mul_right hcs hpos

/-- Single-singular-value-block `H_∞` bound: when the truncated block of a balanced Hurwitz
realization has uniform singular value `g ≥ 0` and both full and retained blocks are Hurwitz stable,
the truncation error satisfies `‖P - P_r‖_{H_∞} ≤ 2 * g`. -/
theorem balanced_single_block_hInfNorm_le {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [DecidableEq m] [Fintype p]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    {σ₁ : n₁ → ℝ} {g : ℝ}
    (hA : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable)
    (hA₁₁ : A₁₁.IsHurwitzStable) (hg : 0 ≤ g)
    (hLyapC : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal fun _ : n₂ ↦ g) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂)) :
    hInfNorm (transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) -
      transferMatrix A₁₁ B₁ C₁) ≤ 2 * g := by
  let P := transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
    (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂)
  let P_r := transferMatrix A₁₁ B₁ C₁
  have hP_rh2 : MemRH2 P := memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA
  have hPr_rh2 : MemRH2 P_r := memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA₁₁
  refine ciSup_le fun ω ↦ ?_
  rw [evalTransfer_sub (fun i j ↦ hP_rh2.2 i j (Complex.I * ω) (by simp))
    (fun i j ↦ hPr_rh2.2 i j (Complex.I * ω) (by simp))]
  obtain ⟨_, hΛ₂_u, hdiff⟩ :=
    evalTransfer_sub_block_schur (B₁ := B₁) (B₂ := B₂) (C₁ := C₁) (C₂ := C₂) hA hA₁₁ ω
  have hM₁₁_u := isUnit_smul_one_sub_of_hurwitz hA₁₁ (s := Complex.I * ω) (by simp)
  obtain ⟨hBB, hCC⟩ := single_block_BBH_CCH_identities hLyapC hLyapO hM₁₁_u
  rw [hdiff]
  exact opNorm_schur_block_le (n₂ := n₂) (m := m) (p := p) hg hΛ₂_u hBB hCC

end SingleSingularValueBlock

section TransferReindex

/-- Reindexing the state space of a realization `(A, B, C)` by an equivalence `e : n' ≃ n` leaves
its transfer matrix unchanged. -/
theorem transferMatrix_reindex_eq {n n' m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e : n' ≃ n) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    transferMatrix (A.reindex e.symm e.symm) (B.reindex e.symm (Equiv.refl m))
      (C.reindex (Equiv.refl p) e.symm) = transferMatrix A B C := by
  classical
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set P : Matrix n' n (RatFunc ℝ) := Matrix.of fun i j ↦ if e i = j then 1 else 0
  set Q : Matrix n n' (RatFunc ℝ) := Matrix.of fun j i ↦ if j = e i then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.of_apply, P, Q, Matrix.one_apply]
    rw [Finset.sum_eq_single (e i₁)]
    · by_cases h : i₁ = i₂
      · subst h; simp
      · simp [h, e.injective.ne h]
    · intro j _ hj; simp [Ne.symm hj]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hQP : Q * P = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.of_apply, P, Q, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm j₁)]
    · by_cases h : j₁ = j₂
      · simp [h]
      · simp [h]
    · intro i _ hi
      have hne : j₁ ≠ e i := fun heq ↦ hi (e.symm_apply_eq.mpr heq).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hconj (M : Matrix n n (RatFunc ℝ)) : P * M * Q = M.reindex e.symm e.symm := by
    ext i₁ i₂
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hMQ (k : n) : (M * Q) k i₂ = M k (e i₂) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e i₂)]
      · simp [Q]
      · intro l _ hl; simp [Q, hl]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hMQ]
    rw [Finset.sum_eq_single (e i₁)]
    · simp [P]
    · intro l _ hl; simp [P, Ne.symm hl]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hPB : P * B.map φ = (B.reindex e.symm (Equiv.refl m)).map φ := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e i)]
    · simp [P]
    · intro l _ hl; simp [P, Ne.symm hl]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hCQ : C.map φ * Q = (C.reindex (Equiv.refl p) e.symm).map φ := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
    · simp [Q]
    · intro l _ hl; simp [Q, hl]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  set s : RatFunc ℝ := RatFunc.X
  set M_A : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - A.map φ
  set M_B : Matrix n' n' (RatFunc ℝ) :=
    s • (1 : Matrix n' n' (RatFunc ℝ)) - (A.reindex e.symm e.symm).map φ
  have hMA_u : IsUnit M_A := (Matrix.isUnit_iff_isUnit_det M_A).mpr (isUnit_X_smul_one_sub_det A)
  have hMB_u : IsUnit M_B :=
    (Matrix.isUnit_iff_isUnit_det M_B).mpr (isUnit_X_smul_one_sub_det (A.reindex e.symm e.symm))
  have hMB_eq : M_B = P * M_A * Q := by
    have hA_map : (A.reindex e.symm e.symm).map φ = (A.map φ).reindex e.symm e.symm := rfl
    calc M_B = s • (P * Q) - P * A.map φ * Q := by
          dsimp only [M_B]; rw [hPQ, hA_map, ← hconj]
      _ = P * (s • (1 : Matrix n n (RatFunc ℝ))) * Q - P * A.map φ * Q := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = P * M_A * Q := by simp only [M_A, Matrix.mul_sub, Matrix.sub_mul]
  have hMB_inv : M_B⁻¹ = P * M_A⁻¹ * Q := by
    have hprod : M_B * (P * M_A⁻¹ * Q) = 1 := by
      calc M_B * (P * M_A⁻¹ * Q)
          = P * M_A * (Q * P) * M_A⁻¹ * Q := by rw [hMB_eq]; simp only [Matrix.mul_assoc]
        _ = P * (M_A * M_A⁻¹) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = P * (1 : Matrix n n (RatFunc ℝ)) * Q := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)]
        _ = 1 := by rw [Matrix.mul_one, hPQ]
    calc M_B⁻¹ = M_B⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M_B⁻¹ * (M_B * (P * M_A⁻¹ * Q)) := by rw [hprod]
      _ = (M_B⁻¹ * M_B) * (P * M_A⁻¹ * Q) := (Matrix.mul_assoc _ _ _).symm
      _ = P * M_A⁻¹ * Q := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMB_u), Matrix.one_mul]
  rw [transferMatrix_def, transferMatrix_def, ← hPB, ← hCQ, hMB_inv]
  calc C.map φ * Q * (P * M_A⁻¹ * Q) * (P * B.map φ)
      = C.map φ * (Q * P) * M_A⁻¹ * (Q * P) * B.map φ := by simp only [Matrix.mul_assoc]
    _ = C.map φ * M_A⁻¹ * B.map φ := by rw [hQP, Matrix.mul_one, Matrix.mul_one]

end TransferReindex

end Papers.arxiv_2211_16291
