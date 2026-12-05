module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley, Chen Greif,
   "Augmentation-Based Preconditioners for Saddle-Point Systems with Singular Leading Blocks",
   arXiv:2206.13624 (v1), https://arxiv.org/abs/2206.13624v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13624.PartialAugmentation

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectral Analysis of Partial Augmentation and General Augmentation Preconditioners

Formalization of the main spectral theorems in Section 3.2, Remark 1, and Section 1
(`\cite[Theorem 2.5]{ggv05}`) of Bradley–Greif (`arXiv:2206.13624v1`) under standard Lean axioms:

1. **Four-eigenvalue spectral theorem (Section 3.2)**:
   - Exact characteristic polynomial factorization
     `((partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B).charpoly` into
     `(X + 1)^k * (X - 1)^(n - m + k) * (X - φ₁)^(m - k) * (X - φ₂)^(m - k)`
     where `φ₁ = (1 + √5)/2` and `φ₂ = (1 - √5)/2`.
   - Pairwise distinctness of the four eigenvalues `-1, 1, φ₁, φ₂`, exact algebraic and
     geometric multiplicities `k, n - m + k, m - k, m - k`, and `Module.End.HasEigenvalue`
     when `0 < k < m`.
2. **Murphy–Golub–Wathen (`mgw00`, `k = 0`) boundary case (Section 1 & Remark 1)**:
   - When `A` is positive definite, `B` has full row rank, and `W_k = 0`, the characteristic
     polynomial of `(partialAugPrecond A B 0)⁻¹ * saddleMatrix A B` factors as
     `(X - 1)^(n - m) * (X - φ₁)^m * (X - φ₂)^m`.
3. **Golub–Greif–Varah (`\cite[Theorem 2.5]{ggv05}`) spectral inclusion bound (Section 1)**:
   - When `A` and `W` are positive semidefinite, `A + Bᵀ * W * B` is positive definite, `B` has
     full row rank, and `ker(A) ∩ ker(B) = {0}`, every real eigenvalue `lam` of
     `(partialAugPrecond A B W)⁻¹ * saddleMatrix A B` lies in
     `[-1, (1 - √5) / 2] ∪ [1, (1 + √5) / 2]`.
4. **Non-vacuity witness**: concrete `Fin 3` / `Fin 2` / `Fin 1` realization with
   `0 < k = 1 < m = 2 < n = 3` verifying `partialAugPrecond_inv_mul_saddleMatrix_eigs`.

## Main declarations

- Orthogonal idempotent determinant helper: `rank_add_of_idempotent_orth`,
  `det_three_idempotent_comb`, `three_idempotent_decomp`.
- Main four-eigenvalue spectral theorem: `charpoly_partialAugPrecond_inv_mul_saddleMatrix`,
  `partialAugPrecond_inv_mul_saddleMatrix_eigs`,
  `partialAugPrecond_inv_mul_saddleMatrix_hasEigenvalue`.
- Murphy–Golub–Wathen (`mgw00`) specialization: `charpoly_mgwPrecond_inv_mul_saddleMatrix`.
- Golub–Greif–Varah (`ggv05`) eigenvalue interval bound: `ggv05_eigenvalue_mem_intervals`.
- Non-maximal-nullity spectral witness: `exists_partialAug_nonmaximal_spectrum_witness`.

## Source correspondence

Corresponds to `bg22.tex` (`arXiv:2206.13624v1`):
- Section 3.2, Main Theorem (lines 382–455): `charpoly_partialAugPrecond_inv_mul_saddleMatrix`,
  `partialAugPrecond_inv_mul_saddleMatrix_eigs`,
  `partialAugPrecond_inv_mul_saddleMatrix_hasEigenvalue`.
- Section 1 & Remark 1 (`\cite{mgw00}`, lines 103–110, 318):
  `charpoly_mgwPrecond_inv_mul_saddleMatrix`.
- Section 1 (`\cite[Theorem 2.5]{ggv05}`, lines 113–122): `ggv05_eigenvalue_mem_intervals`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_13624

open Matrix
open scoped MatrixOrder

/-! ### Private Helpers -/

private lemma card_le_of_hasFullRowRank {n m : Type*} [Fintype n] [Fintype m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) : Fintype.card m ≤ Fintype.card n := by
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hrange : Module.finrank ℝ (LinearMap.range B.mulVecLin) = Fintype.card m := by
    rw [LinearMap.range_eq_top.mpr ((hasFullRowRank_def B).mp hB), finrank_top, Module.finrank_pi]
  rw [Module.finrank_fintype_fun_eq_card] at hrnB
  omega

/-! ### 1. Orthogonal Idempotent Rank & Determinant Lemmas -/

section IdempotentDet

/-- Rank of the sum of two mutually orthogonal idempotent matrices equals the sum of their
ranks. -/
theorem rank_add_of_idempotent_orth {n : Type*} [Fintype n]
    {P Q : Matrix n n ℝ} (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    (P + Q).rank = P.rank + Q.rank := by
  have hsup : LinearMap.range (P + Q).mulVecLin =
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      change (P + Q) *ᵥ x ∈ _
      rw [add_mulVec]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
        (Submodule.mem_sup_right ⟨x, rfl⟩)
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine ⟨P *ᵥ x, ?_⟩
        change (P + Q) *ᵥ (P *ᵥ x) = P *ᵥ x
        rw [add_mulVec, mulVec_mulVec, mulVec_mulVec, hPP, hQP, zero_mulVec, add_zero]
      · rintro _ ⟨x, rfl⟩
        refine ⟨Q *ᵥ x, ?_⟩
        change (P + Q) *ᵥ (Q *ᵥ x) = Q *ᵥ x
        rw [add_mulVec, mulVec_mulVec, mulVec_mulVec, hPQ, hQQ, zero_mulVec, zero_add]
  have hinf : LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    rw [Submodule.mem_bot]
    have hu' : P *ᵥ u = y := hu
    have hv' : Q *ᵥ v = y := hv
    have hyP : P *ᵥ y = y := by
      calc P *ᵥ y = P *ᵥ (P *ᵥ u) := by rw [← hu']
        _ = (P * P) *ᵥ u := by rw [mulVec_mulVec]
        _ = y := by rw [hPP, hu']
    calc y = P *ᵥ y := hyP.symm
      _ = P *ᵥ (Q *ᵥ v) := by rw [← hv']
      _ = (P * Q) *ᵥ v := by rw [mulVec_mulVec]
      _ = 0 := by rw [hPQ, zero_mulVec]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range P.mulVecLin) (LinearMap.range Q.mulVecLin)
  rw [← hsup, hinf, finrank_bot, add_zero] at hdim
  exact hdim

/-- Determinant of a linear combination of three mutually orthogonal idempotent matrices
summing to the identity. -/
theorem det_three_idempotent_comb {n : Type*} [Fintype n] [DecidableEq n]
    {E₀ E₁ E₂ : Matrix n n ℝ} (hsum : E₀ + E₁ + E₂ = 1)
    (h00 : E₀ * E₀ = E₀) (h11 : E₁ * E₁ = E₁) (h22 : E₂ * E₂ = E₂)
    (h01 : E₀ * E₁ = 0) (h10 : E₁ * E₀ = 0) (h02 : E₀ * E₂ = 0)
    (h20 : E₂ * E₀ = 0) (h12 : E₁ * E₂ = 0) (h21 : E₂ * E₁ = 0)
    (a₀ a₁ a₂ : ℝ) :
    (a₀ • E₀ + a₁ • E₁ + a₂ • E₂).det =
      a₀ ^ E₀.rank * a₁ ^ E₁.rank * a₂ ^ E₂.rank := by
  let V₀ := LinearMap.range E₀.mulVecLin
  let V₁ := LinearMap.range E₁.mulVecLin
  let V₂ := LinearMap.range E₂.mulVecLin
  set r₀ := E₀.rank
  set r₁ := E₁.rank
  set r₂ := E₂.rank
  let b₀ : Module.Basis (Fin r₀) ℝ V₀ := Module.finBasisOfFinrankEq ℝ V₀ rfl
  let b₁ : Module.Basis (Fin r₁) ℝ V₁ := Module.finBasisOfFinrankEq ℝ V₁ rfl
  let b₂ : Module.Basis (Fin r₂) ℝ V₂ := Module.finBasisOfFinrankEq ℝ V₂ rfl
  let ι := (Fin r₀ ⊕ Fin r₁) ⊕ Fin r₂
  have hE_mem : ∀ {P : Matrix n n ℝ} {v : n → ℝ},
      v ∈ LinearMap.range P.mulVecLin → P * P = P → P *ᵥ v = v := by
    rintro P _ ⟨u, rfl⟩ hPP
    change P *ᵥ (P *ᵥ u) = P *ᵥ u
    rw [mulVec_mulVec, hPP]
  have hE_orth : ∀ {P Q : Matrix n n ℝ} {v : n → ℝ},
      v ∈ LinearMap.range Q.mulVecLin → P * Q = 0 → P *ᵥ v = 0 := by
    rintro P Q _ ⟨u, rfl⟩ hPQ
    change P *ᵥ (Q *ᵥ u) = 0
    rw [mulVec_mulVec, hPQ, zero_mulVec]
  let toFun : (ι → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun c ↦
        (b₀.equivFun.symm (fun i ↦ c (Sum.inl (Sum.inl i))) : n → ℝ) +
        (b₁.equivFun.symm (fun j ↦ c (Sum.inl (Sum.inr j))) : n → ℝ) +
        (b₂.equivFun.symm (fun k ↦ c (Sum.inr k)) : n → ℝ)
      map_add' := fun c d ↦ by
        change (b₀.equivFun.symm ((fun i ↦ c (Sum.inl (Sum.inl i))) +
            (fun i ↦ d (Sum.inl (Sum.inl i)))) : n → ℝ) +
          (b₁.equivFun.symm ((fun j ↦ c (Sum.inl (Sum.inr j))) +
            (fun j ↦ d (Sum.inl (Sum.inr j)))) : n → ℝ) +
          (b₂.equivFun.symm ((fun k ↦ c (Sum.inr k)) +
            (fun k ↦ d (Sum.inr k))) : n → ℝ) = _
        rw [map_add b₀.equivFun.symm, map_add b₁.equivFun.symm, map_add b₂.equivFun.symm,
          Submodule.coe_add, Submodule.coe_add, Submodule.coe_add]
        abel
      map_smul' := fun r c ↦ by
        change (b₀.equivFun.symm (r • fun i ↦ c (Sum.inl (Sum.inl i))) : n → ℝ) +
          (b₁.equivFun.symm (r • fun j ↦ c (Sum.inl (Sum.inr j))) : n → ℝ) +
          (b₂.equivFun.symm (r • fun k ↦ c (Sum.inr k)) : n → ℝ) = _
        rw [map_smul b₀.equivFun.symm, map_smul b₁.equivFun.symm, map_smul b₂.equivFun.symm,
          Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower, smul_add, smul_add]
        rfl }
  have hadd₀ : ∀ x y : n → ℝ,
      (⟨E₀ *ᵥ (x + y), ⟨x + y, rfl⟩⟩ : V₀) =
        ⟨E₀ *ᵥ x, ⟨x, rfl⟩⟩ + ⟨E₀ *ᵥ y, ⟨y, rfl⟩⟩ :=
    fun x y ↦ Subtype.ext (mulVec_add E₀ x y)
  have hadd₁ : ∀ x y : n → ℝ,
      (⟨E₁ *ᵥ (x + y), ⟨x + y, rfl⟩⟩ : V₁) =
        ⟨E₁ *ᵥ x, ⟨x, rfl⟩⟩ + ⟨E₁ *ᵥ y, ⟨y, rfl⟩⟩ :=
    fun x y ↦ Subtype.ext (mulVec_add E₁ x y)
  have hadd₂ : ∀ x y : n → ℝ,
      (⟨E₂ *ᵥ (x + y), ⟨x + y, rfl⟩⟩ : V₂) =
        ⟨E₂ *ᵥ x, ⟨x, rfl⟩⟩ + ⟨E₂ *ᵥ y, ⟨y, rfl⟩⟩ :=
    fun x y ↦ Subtype.ext (mulVec_add E₂ x y)
  have hsmul₀ : ∀ (r : ℝ) (x : n → ℝ),
      (⟨E₀ *ᵥ (r • x), ⟨r • x, rfl⟩⟩ : V₀) = r • ⟨E₀ *ᵥ x, ⟨x, rfl⟩⟩ :=
    fun r x ↦ Subtype.ext (mulVec_smul E₀ r x)
  have hsmul₁ : ∀ (r : ℝ) (x : n → ℝ),
      (⟨E₁ *ᵥ (r • x), ⟨r • x, rfl⟩⟩ : V₁) = r • ⟨E₁ *ᵥ x, ⟨x, rfl⟩⟩ :=
    fun r x ↦ Subtype.ext (mulVec_smul E₁ r x)
  have hsmul₂ : ∀ (r : ℝ) (x : n → ℝ),
      (⟨E₂ *ᵥ (r • x), ⟨r • x, rfl⟩⟩ : V₂) = r • ⟨E₂ *ᵥ x, ⟨x, rfl⟩⟩ :=
    fun r x ↦ Subtype.ext (mulVec_smul E₂ r x)
  let invFun : (n → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x ↦
        Matrix.vec3 (b₀.equivFun ⟨E₀ *ᵥ x, ⟨x, rfl⟩⟩)
          (b₁.equivFun ⟨E₁ *ᵥ x, ⟨x, rfl⟩⟩)
          (b₂.equivFun ⟨E₂ *ᵥ x, ⟨x, rfl⟩⟩)
      map_add' := fun x y ↦ by
        ext ((i | j) | k) <;>
          simp only [Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr,
            hadd₀, hadd₁, hadd₂, map_add, Pi.add_apply]
      map_smul' := fun r x ↦ by
        ext ((i | j) | k) <;>
          simp only [Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr,
            hsmul₀, hsmul₁, hsmul₂, map_smul, Pi.smul_apply, RingHom.id_apply] }
  let e : (ι → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add'
      map_smul' := toFun.map_smul'
      left_inv := fun c ↦ by
        let w₀ := b₀.equivFun.symm (fun i ↦ c (Sum.inl (Sum.inl i)))
        let w₁ := b₁.equivFun.symm (fun j ↦ c (Sum.inl (Sum.inr j)))
        let w₂ := b₂.equivFun.symm (fun k ↦ c (Sum.inr k))
        have hE₀ : E₀ *ᵥ (w₀.1 + w₁.1 + w₂.1) = w₀.1 := by
          rw [mulVec_add, mulVec_add, hE_mem w₀.2 h00, hE_orth w₁.2 h01, hE_orth w₂.2 h02,
            add_zero, add_zero]
        have hE₁ : E₁ *ᵥ (w₀.1 + w₁.1 + w₂.1) = w₁.1 := by
          rw [mulVec_add, mulVec_add, hE_orth w₀.2 h10, hE_mem w₁.2 h11, hE_orth w₂.2 h12,
            zero_add, add_zero]
        have hE₂ : E₂ *ᵥ (w₀.1 + w₁.1 + w₂.1) = w₂.1 := by
          rw [mulVec_add, mulVec_add, hE_orth w₀.2 h20, hE_orth w₁.2 h21, hE_mem w₂.2 h22,
            zero_add, zero_add]
        have hs₀ : (⟨E₀ *ᵥ (w₀.1 + w₁.1 + w₂.1), ⟨_, rfl⟩⟩ : V₀) = w₀ := Subtype.ext hE₀
        have hs₁ : (⟨E₁ *ᵥ (w₀.1 + w₁.1 + w₂.1), ⟨_, rfl⟩⟩ : V₁) = w₁ := Subtype.ext hE₁
        have hs₂ : (⟨E₂ *ᵥ (w₀.1 + w₁.1 + w₂.1), ⟨_, rfl⟩⟩ : V₂) = w₂ := Subtype.ext hE₂
        simp only [toFun, invFun, LinearMap.coe_mk, AddHom.coe_mk]
        ext ((i | j) | k)
        · simp only [Matrix.vec3_inl_inl]
          rw [hs₀]; exact congrFun (b₀.equivFun.apply_symm_apply _) i
        · simp only [Matrix.vec3_inl_inr]
          rw [hs₁]; exact congrFun (b₁.equivFun.apply_symm_apply _) j
        · simp only [Matrix.vec3_inr]
          rw [hs₂]; exact congrFun (b₂.equivFun.apply_symm_apply _) k
      right_inv := fun x ↦ by
        simp only [toFun, invFun, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr,
          b₀.equivFun.symm_apply_apply, b₁.equivFun.symm_apply_apply, b₂.equivFun.symm_apply_apply]
        rw [← add_mulVec, ← add_mulVec, hsum, one_mulVec] }
  let D : Matrix ι ι ℝ :=
    Matrix.fromBlocks3 (a₀ • (1 : Matrix (Fin r₀) (Fin r₀) ℝ)) 0 0
      0 (a₁ • (1 : Matrix (Fin r₁) (Fin r₁) ℝ)) 0
      0 0 (a₂ • (1 : Matrix (Fin r₂) (Fin r₂) ℝ))
  have hconj : e.symm.conj (a₀ • E₀ + a₁ • E₁ + a₂ • E₂).toLin' = D.toLin' := by
    refine LinearMap.ext fun c ↦ funext fun idx ↦ ?_
    rw [LinearEquiv.conj_apply]
    change e.symm ((a₀ • E₀ + a₁ • E₁ + a₂ • E₂).toLin' (e c)) idx = D.toLin' c idx
    let w₀ := b₀.equivFun.symm (fun i ↦ c (Sum.inl (Sum.inl i)))
    let w₁ := b₁.equivFun.symm (fun j ↦ c (Sum.inl (Sum.inr j)))
    let w₂ := b₂.equivFun.symm (fun k ↦ c (Sum.inr k))
    have hact : (a₀ • E₀ + a₁ • E₁ + a₂ • E₂).toLin' (e c) =
        a₀ • w₀.1 + a₁ • w₁.1 + a₂ • w₂.1 := by
      simp only [e, toFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, toLin'_apply]
      rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec,
        mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_add,
        hE_mem w₀.2 h00, hE_orth w₁.2 h01, hE_orth w₂.2 h02,
        hE_orth w₀.2 h10, hE_mem w₁.2 h11, hE_orth w₂.2 h12,
        hE_orth w₀.2 h20, hE_orth w₁.2 h21, hE_mem w₂.2 h22]
      simp only [add_zero, zero_add]
    have hsmul_e : a₀ • w₀.1 + a₁ • w₁.1 + a₂ • w₂.1 =
        e (Matrix.vec3 (a₀ • fun i ↦ c (Sum.inl (Sum.inl i)))
          (a₁ • fun j ↦ c (Sum.inl (Sum.inr j)))
          (a₂ • fun k ↦ c (Sum.inr k))) := by
      simp only [e, toFun, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr]
      dsimp only [w₀, w₁, w₂]
      rw [map_smul, map_smul, map_smul]
      rfl
    rw [hact, hsmul_e, e.symm_apply_apply]
    have hDc : D.toLin' c =
        Matrix.vec3 (a₀ • fun i ↦ c (Sum.inl (Sum.inl i)))
          (a₁ • fun j ↦ c (Sum.inl (Sum.inr j)))
          (a₂ • fun k ↦ c (Sum.inr k)) := by
      have hc_vec : c = Matrix.vec3 (fun i ↦ c (Sum.inl (Sum.inl i)))
          (fun j ↦ c (Sum.inl (Sum.inr j))) (fun k ↦ c (Sum.inr k)) :=
        (Matrix.vec3_surjective c).symm
      nth_rw 1 [hc_vec]
      change D *ᵥ Matrix.vec3 _ _ _ = _
      dsimp only [D]
      rw [Matrix.fromBlocks3_mulVec_vec3]
      simp only [zero_mulVec, add_zero, zero_add, smul_mulVec, one_mulVec]
    exact congrFun hDc.symm idx
  calc (a₀ • E₀ + a₁ • E₁ + a₂ • E₂).det
        = LinearMap.det (Matrix.toLin' (a₀ • E₀ + a₁ • E₁ + a₂ • E₂)) :=
          (LinearMap.det_toLin' _).symm
      _ = LinearMap.det (e.symm.conj (Matrix.toLin' (a₀ • E₀ + a₁ • E₁ + a₂ • E₂))) := by
          rw [← LinearMap.det_conj (Matrix.toLin' (a₀ • E₀ + a₁ • E₁ + a₂ • E₂)) e.symm]
          rfl
      _ = D.det := by rw [hconj, LinearMap.det_toLin']
      _ = a₀ ^ r₀ * a₁ ^ r₁ * a₂ ^ r₂ := by
          change (Matrix.fromBlocks3 (a₀ • (1 : Matrix (Fin r₀) (Fin r₀) ℝ)) 0 0
            0 (a₁ • (1 : Matrix (Fin r₁) (Fin r₁) ℝ)) 0
            0 0 (a₂ • (1 : Matrix (Fin r₂) (Fin r₂) ℝ))).det = _
          simp only [Matrix.det_fromBlocks3_diagonal, Matrix.det_smul, Matrix.det_one,
            mul_one, Fintype.card_fin]

/-- Three mutually orthogonal idempotents `1 - A_k⁻¹ * A`, `V * A`, and `A_k⁻¹ * A - V * A`
decomposing `ℝ^n` into subspaces of dimensions `k`, `n - m`, and `m - k`. -/
theorem three_idempotent_decomp {n m l : Type*}
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {Z : Matrix n l ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k)
    (hAk_unit : IsUnit (augmentedLeadingBlock A B W_k))
    (hBZ : B * Z = 0) (hZ_rank : Z.rank = Fintype.card l)
    (hl : Fintype.card l = Fintype.card n - Fintype.card m) :
    let A_k := augmentedLeadingBlock A B W_k
    let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
    let E₀ : Matrix n n ℝ := 1 - A_k⁻¹ * A
    let E₁ : Matrix n n ℝ := V * A
    let E₂ : Matrix n n ℝ := A_k⁻¹ * A - V * A
    (E₀ + E₁ + E₂ = 1) ∧
      (E₀ * E₀ = E₀ ∧ E₁ * E₁ = E₁ ∧ E₂ * E₂ = E₂) ∧
      (E₀ * E₁ = 0 ∧ E₁ * E₀ = 0 ∧ E₀ * E₂ = 0 ∧ E₂ * E₀ = 0 ∧ E₁ * E₂ = 0 ∧ E₂ * E₁ = 0) ∧
      (E₀.rank = k ∧ E₁.rank = Fintype.card n - Fintype.card m ∧
        E₂.rank = Fintype.card m - k) := by
  intro A_k V E₀ E₁ E₂
  have hm_le_n : Fintype.card m ≤ Fintype.card n := card_le_of_hasFullRowRank hB
  have hk_le_m : k ≤ Fintype.card m := by
    rw [← hnull]; exact finrank_ker_le_of_isUnit_saddleMatrix hK
  have hVA := isIdempotentElem_nullSpaceProj hB hK hBZ hZ_rank hl
  have hAkA := isIdempotentElem_augProj hB hnull hW_rank hAk_unit
  have hcomm := commute_nullSpaceProj_augProj hB hnull hW_rank hAk_unit hBZ
  let P := A_k⁻¹ * A
  let Q := V * A
  have hPP : P * P = P := hAkA.1
  have hQQ : Q * Q = Q := hVA.1
  have hPQ : P * Q = Q := hcomm.1
  have hQP : Q * P = Q := hcomm.2.1
  have hsum : E₀ + E₁ + E₂ = 1 := by change (1 - P) + Q + (P - Q) = 1; abel
  have h00 : E₀ * E₀ = E₀ := by
    change (1 - P) * (1 - P) = 1 - P
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hPP]
    abel
  have h11 : E₁ * E₁ = E₁ := hQQ
  have h22 : E₂ * E₂ = E₂ := by
    change (P - Q) * (P - Q) = P - Q
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hPQ, hQP, hQQ]
    abel
  have h01 : E₀ * E₁ = 0 := by
    change (1 - P) * Q = 0; rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_self]
  have h10 : E₁ * E₀ = 0 := by
    change Q * (1 - P) = 0; rw [Matrix.mul_sub, Matrix.mul_one, hQP, sub_self]
  have h02 : E₀ * E₂ = 0 := by
    change (1 - P) * (P - Q) = 0
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.one_mul,
      hPP, hPQ, sub_self, sub_self, sub_zero]
  have h20 : E₂ * E₀ = 0 := by
    change (P - Q) * (1 - P) = 0
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one,
      hPP, hQP, sub_self, sub_self, sub_zero]
  have h12 : E₁ * E₂ = 0 := by
    change Q * (P - Q) = 0; rw [Matrix.mul_sub, hQP, hQQ, sub_self]
  have h21 : E₂ * E₁ = 0 := by
    change (P - Q) * Q = 0; rw [Matrix.sub_mul, hPQ, hQQ, sub_self]
  have hE₀_rank : E₀.rank = k := by
    have hE₀_eq : E₀ = A_k⁻¹ * (Bᵀ * W_k * B) := by
      have hAk_inv_mul : A_k⁻¹ * A_k = 1 :=
        Matrix.nonsing_inv_mul _ (A_k.isUnit_iff_isUnit_det.mp hAk_unit)
      dsimp only [E₀]
      rw [← hAk_inv_mul, ← Matrix.mul_sub]
      congr 1
      dsimp only [A_k]; rw [augmentedLeadingBlock_def, add_sub_cancel_left]
    have hAk_inv_unit : IsUnit A_k⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hAk_unit
    rw [hE₀_eq,
      rank_mul_eq_right_of_isUnit_det A_k⁻¹ _ (A_k⁻¹.isUnit_iff_isUnit_det.mp hAk_inv_unit),
      rank_transpose_mul_mul_of_hasFullRowRank hB, hW_rank]
  have hE₁_rank : E₁.rank = Fintype.card n - Fintype.card m := hVA.2
  have hE₂_rank : E₂.rank = Fintype.card m - k := by
    have h01_rank := rank_add_of_idempotent_orth h00 h11 h01 h10
    have h01_idem : (E₀ + E₁) * (E₀ + E₁) = E₀ + E₁ := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h00, h01, h10, h11, add_zero, zero_add]
    have h01_2 : (E₀ + E₁) * E₂ = 0 := by rw [Matrix.add_mul, h02, h12, add_zero]
    have h2_01 : E₂ * (E₀ + E₁) = 0 := by rw [Matrix.mul_add, h20, h21, add_zero]
    have htot := rank_add_of_idempotent_orth h01_idem h22 h01_2 h2_01
    rw [hsum, Matrix.rank_one, h01_rank, hE₀_rank, hE₁_rank] at htot
    omega
  exact ⟨hsum, ⟨h00, h11, h22⟩, ⟨h01, h10, h02, h20, h12, h21⟩, ⟨hE₀_rank, hE₁_rank, hE₂_rank⟩⟩

end IdempotentDet

/-! ### 2. Main Four-Eigenvalue Spectral Theorem & MGW00 Specialization (Section 3.2) -/

section FourEigenvalues

/-- **Main Theorem (characteristic polynomial factorization, Section 3.2)**:
when `B` has full row rank, `K = saddleMatrix A B` is invertible, `nullity(A) = k`,
`rank(W_k) = k`, and `A_k = A + Bᵀ * W_k * B` is positive definite, the characteristic polynomial
of `M_k⁻¹ * K` factors completely over `ℝ` as
`(X + 1)^k * (X - 1)^(n - m + k) * (X - (1 + √5)/2)^(m - k) * (X - (1 - √5)/2)^(m - k)`. -/
theorem charpoly_partialAugPrecond_inv_mul_saddleMatrix {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k)
    (hAk : (augmentedLeadingBlock A B W_k).PosDef) :
    ((partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B).charpoly =
      (Polynomial.X + 1) ^ k *
        (Polynomial.X - 1) ^ (Fintype.card n - Fintype.card m + k) *
        (Polynomial.X - Polynomial.C ((1 + Real.sqrt 5) / 2)) ^ (Fintype.card m - k) *
        (Polynomial.X - Polynomial.C ((1 - Real.sqrt 5) / 2)) ^ (Fintype.card m - k) := by
  have hk_le_m : k ≤ Fintype.card m := by
    rw [← hnull]; exact finrank_ker_le_of_isUnit_saddleMatrix hK
  obtain ⟨Z, hBZ, hZ_rank⟩ := exists_nullSpaceBasisMatrix hB
  have hl :
      Fintype.card (Fin (Fintype.card n - Fintype.card m)) = Fintype.card n - Fintype.card m :=
    Fintype.card_fin _
  let A_k := augmentedLeadingBlock A B W_k
  let S_k := Matrix.schurComplement1 A_k B
  let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
  have hAk_unit : IsUnit A_k := hAk.isUnit
  have hSk_unit : IsUnit S_k := (hAk.posDef_schurComplement1 hB).isUnit
  have hBridge := augInv_mul_transpose_mul_schurInv_mul hB hK hnull hW_rank hAk_unit hSk_unit
    hBZ hZ_rank hl
  obtain ⟨hsum, ⟨h00, h11, h22⟩, ⟨h01, h10, h02, h20, h12, h21⟩, ⟨hE₀_rank, hE₁_rank, hE₂_rank⟩⟩ :=
    three_idempotent_decomp hB hK hnull hW_rank hAk_unit hBZ hZ_rank hl
  let P := A_k⁻¹ * A
  let Q := V * A
  let E₀ : Matrix n n ℝ := 1 - P
  let E₁ : Matrix n n ℝ := Q
  let E₂ : Matrix n n ℝ := P - Q
  have hMK : (partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B =
      Matrix.fromBlocks P (A_k⁻¹ * Bᵀ) (S_k⁻¹ * B) 0 := by
    rw [partialAugPrecond_inv_eq hAk_unit hSk_unit, saddleMatrix_eq_fromBlocks, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rfl
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  refine (Set.finite_singleton (0 : ℝ)).infinite_compl.mono ?_
  intro t (ht : t ≠ 0)
  rw [Set.mem_ofPred_eq, Matrix.eval_charpoly, Matrix.scalar_apply, hMK]
  have hblock : Matrix.diagonal (fun _ : n ⊕ m ↦ t) -
      Matrix.fromBlocks P (A_k⁻¹ * Bᵀ) (S_k⁻¹ * B) 0 =
      Matrix.fromBlocks (t • (1 : Matrix n n ℝ) - P) (-(A_k⁻¹ * Bᵀ))
        (-(S_k⁻¹ * B)) (t • (1 : Matrix m m ℝ)) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  rw [hblock]
  let : Invertible (t • (1 : Matrix m m ℝ)) :=
    { invOf := t⁻¹ • (1 : Matrix m m ℝ)
      invOf_mul_self := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ ht,
          one_smul, Matrix.mul_one]
      mul_invOf_self := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ ht,
          one_smul, Matrix.mul_one] }
  rw [Matrix.det_fromBlocks₂₂]
  have hinvOf : (⅟(t • (1 : Matrix m m ℝ))) = t⁻¹ • (1 : Matrix m m ℝ) := rfl
  have hschur_eq : (t • (1 : Matrix n n ℝ) - P) -
      (-(A_k⁻¹ * Bᵀ)) * (⅟(t • (1 : Matrix m m ℝ))) * (-(S_k⁻¹ * B)) =
      (t - t⁻¹) • E₀ + (t - 1) • E₁ + (t - 1 - t⁻¹) • E₂ := by
    rw [hinvOf]
    have hquad : (-(A_k⁻¹ * Bᵀ)) * (t⁻¹ • (1 : Matrix m m ℝ)) * (-(S_k⁻¹ * B)) =
        t⁻¹ • (E₀ + E₂) := by
      have h1Q : 1 - Q = E₀ + E₂ := by dsimp only [E₀, E₂, Q]; abel
      calc (-(A_k⁻¹ * Bᵀ)) * (t⁻¹ • (1 : Matrix m m ℝ)) * (-(S_k⁻¹ * B))
            = t⁻¹ • (A_k⁻¹ * Bᵀ * S_k⁻¹ * B) := by
              rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
                Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Matrix.mul_assoc]
          _ = t⁻¹ • (E₀ + E₂) := by
              have hbr : A_k⁻¹ * Bᵀ * S_k⁻¹ * B = 1 - Q := hBridge
              rw [hbr, h1Q]
    have hP_eq : P = E₁ + E₂ := by dsimp only [E₁, E₂, Q]; abel
    rw [hquad, hP_eq]
    nth_rw 1 [← hsum]
    change t • (E₀ + E₁ + E₂) - (E₁ + E₂) - t⁻¹ • (E₀ + E₂) =
      (t - t⁻¹) • E₀ + (t - 1) • E₁ + (t - 1 - t⁻¹) • E₂
    simp only [smul_add, sub_smul, one_smul]
    abel
  rw [hschur_eq, det_three_idempotent_comb hsum h00 h11 h22 h01 h10 h02 h20 h12 h21,
    hE₀_rank, hE₁_rank, hE₂_rank, Matrix.det_smul, Matrix.det_one, mul_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
  have hm_split : t ^ Fintype.card m = t ^ k * t ^ (Fintype.card m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le_m]
  have hsqrt : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hphi : (t - (1 + Real.sqrt 5) / 2) * (t - (1 - Real.sqrt 5) / 2) = t ^ 2 - t - 1 := by
    calc (t - (1 + Real.sqrt 5) / 2) * (t - (1 - Real.sqrt 5) / 2)
          = t ^ 2 - t + (1 - Real.sqrt 5 * Real.sqrt 5) / 4 := by ring
        _ = t ^ 2 - t - 1 := by rw [hsqrt]; ring
  have hfac1 : t ^ k * (t - t⁻¹) ^ k = (t + 1) ^ k * (t - 1) ^ k := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp; ring
  have hfac2 : t ^ (Fintype.card m - k) * (t - 1 - t⁻¹) ^ (Fintype.card m - k) =
      (t - (1 + Real.sqrt 5) / 2) ^ (Fintype.card m - k) *
        (t - (1 - Real.sqrt 5) / 2) ^ (Fintype.card m - k) := by
    rw [← mul_pow, ← mul_pow, hphi]; congr 1; field_simp
  have hexp : Fintype.card n - Fintype.card m + k = k + (Fintype.card n - Fintype.card m) := by
    omega
  calc t ^ Fintype.card m *
        ((t - t⁻¹) ^ k * (t - 1) ^ (Fintype.card n - Fintype.card m) *
          (t - 1 - t⁻¹) ^ (Fintype.card m - k))
      = (t ^ k * (t - t⁻¹) ^ k) * (t - 1) ^ (Fintype.card n - Fintype.card m) *
          (t ^ (Fintype.card m - k) * (t - 1 - t⁻¹) ^ (Fintype.card m - k)) := by
        rw [hm_split]; ring
    _ = ((t + 1) ^ k * (t - 1) ^ k) * (t - 1) ^ (Fintype.card n - Fintype.card m) *
          ((t - (1 + Real.sqrt 5) / 2) ^ (Fintype.card m - k) *
            (t - (1 - Real.sqrt 5) / 2) ^ (Fintype.card m - k)) := by
        rw [hfac1, hfac2]
    _ = (t + 1) ^ k * (t - 1) ^ (Fintype.card n - Fintype.card m + k) *
          (t - (1 + Real.sqrt 5) / 2) ^ (Fintype.card m - k) *
          (t - (1 - Real.sqrt 5) / 2) ^ (Fintype.card m - k) := by
        rw [hexp, pow_add]; ring

/-- **Main Theorem (distinct eigenvalues and multiplicities, Section 3.2)**:
for `T = (partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B`, the four eigenvalues
`λ₁ = -1`, `λ₂ = 1`, `λ₃ = (1 + √5) / 2`, and `λ₄ = (1 - √5) / 2` are pairwise distinct, have
algebraic and geometric multiplicities `k`, `n - m + k`, `m - k`, and `m - k` respectively, and
all four are actual eigenvalues with strictly positive multiplicities whenever `0 < k < m`. -/
theorem partialAugPrecond_inv_mul_saddleMatrix_eigs {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k)
    (hAk : (augmentedLeadingBlock A B W_k).PosDef) :
    let T := (partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B
    let φ₁ := (1 + Real.sqrt 5) / 2
    let φ₂ := (1 - Real.sqrt 5) / 2
    ((-1 : ℝ) ≠ 1 ∧ (-1 : ℝ) ≠ φ₁ ∧ (-1 : ℝ) ≠ φ₂ ∧
      (1 : ℝ) ≠ φ₁ ∧ (1 : ℝ) ≠ φ₂ ∧ φ₁ ≠ φ₂) ∧
    (T.charpoly.rootMultiplicity (-1) = k ∧
      T.charpoly.rootMultiplicity 1 = Fintype.card n - Fintype.card m + k ∧
      T.charpoly.rootMultiplicity φ₁ = Fintype.card m - k ∧
      T.charpoly.rootMultiplicity φ₂ = Fintype.card m - k) ∧
    (Module.finrank ℝ (Module.End.eigenspace T.mulVecLin (-1)) = k ∧
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin 1) = Fintype.card n - Fintype.card m + k ∧
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin φ₁) = Fintype.card m - k ∧
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin φ₂) = Fintype.card m - k) ∧
    (0 < k → k < Fintype.card m →
      Module.End.HasEigenvalue T.mulVecLin (-1) ∧
        Module.End.HasEigenvalue T.mulVecLin 1 ∧
        Module.End.HasEigenvalue T.mulVecLin φ₁ ∧
        Module.End.HasEigenvalue T.mulVecLin φ₂) := by
  intro T φ₁ φ₂
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdist : (-1 : ℝ) ≠ 1 ∧ (-1 : ℝ) ≠ φ₁ ∧ (-1 : ℝ) ≠ φ₂ ∧
      (1 : ℝ) ≠ φ₁ ∧ (1 : ℝ) ≠ φ₂ ∧ φ₁ ≠ φ₂ := by
    dsimp only [φ₁, φ₂]
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hchar := charpoly_partialAugPrecond_inv_mul_saddleMatrix hB hK hnull hW_rank hAk
  have hp_ne : ∀ (a : ℝ) (r : ℕ), (Polynomial.X - Polynomial.C a) ^ r ≠ 0 :=
    fun a r ↦ pow_ne_zero r (Polynomial.X_sub_C_ne_zero a)
  have hX_add_one : (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hX_sub_one : (Polynomial.X - 1 : Polynomial ℝ) = Polynomial.X - Polynomial.C 1 := by
    rw [map_one]
  have hrm_self : ∀ (a : ℝ) (r : ℕ),
      ((Polynomial.X - Polynomial.C a) ^ r).rootMultiplicity a = r :=
    fun a r ↦ Polynomial.rootMultiplicity_X_sub_C_pow a r
  have hrm_other : ∀ (a b : ℝ) (r : ℕ), a ≠ b →
      ((Polynomial.X - Polynomial.C a) ^ r).rootMultiplicity b = 0 := by
    intro a b r hab
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact pow_ne_zero r (sub_ne_zero.mpr hab.symm)
  have hprod_ne : ((Polynomial.X - Polynomial.C (-1)) ^ k *
      (Polynomial.X - Polynomial.C 1) ^ (Fintype.card n - Fintype.card m + k) *
      (Polynomial.X - Polynomial.C φ₁) ^ (Fintype.card m - k) *
      (Polynomial.X - Polynomial.C φ₂) ^ (Fintype.card m - k)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hp_ne _ _) (hp_ne _ _)) (hp_ne _ _)) (hp_ne _ _)
  have halg : T.charpoly.rootMultiplicity (-1) = k ∧
      T.charpoly.rootMultiplicity 1 = Fintype.card n - Fintype.card m + k ∧
      T.charpoly.rootMultiplicity φ₁ = Fintype.card m - k ∧
      T.charpoly.rootMultiplicity φ₂ = Fintype.card m - k := by
    have hchar' : T.charpoly = (Polynomial.X - Polynomial.C (-1)) ^ k *
        (Polynomial.X - Polynomial.C 1) ^ (Fintype.card n - Fintype.card m + k) *
        (Polynomial.X - Polynomial.C φ₁) ^ (Fintype.card m - k) *
        (Polynomial.X - Polynomial.C φ₂) ^ (Fintype.card m - k) := by
      dsimp only [T, φ₁, φ₂]; rw [hchar, hX_add_one, hX_sub_one]
    have h12_ne : ((Polynomial.X - Polynomial.C (-1)) ^ k *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (Fintype.card n - Fintype.card m + k)) ≠ 0 :=
      mul_ne_zero (hp_ne _ _) (hp_ne _ _)
    have h123_ne : ((Polynomial.X - Polynomial.C (-1)) ^ k *
        (Polynomial.X - Polynomial.C (1 : ℝ)) ^ (Fintype.card n - Fintype.card m + k) *
        (Polynomial.X - Polynomial.C φ₁) ^ (Fintype.card m - k)) ≠ 0 :=
      mul_ne_zero h12_ne (hp_ne _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hchar', Polynomial.rootMultiplicity_mul hprod_ne,
        Polynomial.rootMultiplicity_mul h123_ne, Polynomial.rootMultiplicity_mul h12_ne,
        hrm_self, hrm_other 1 (-1) _ hdist.1.symm,
        hrm_other φ₁ (-1) _ hdist.2.1.symm, hrm_other φ₂ (-1) _ hdist.2.2.1.symm]
      omega
    · rw [hchar', Polynomial.rootMultiplicity_mul hprod_ne,
        Polynomial.rootMultiplicity_mul h123_ne, Polynomial.rootMultiplicity_mul h12_ne,
        hrm_other (-1) 1 _ hdist.1, hrm_self,
        hrm_other φ₁ 1 _ hdist.2.2.2.1.symm, hrm_other φ₂ 1 _ hdist.2.2.2.2.1.symm]
      omega
    · rw [hchar', Polynomial.rootMultiplicity_mul hprod_ne,
        Polynomial.rootMultiplicity_mul h123_ne, Polynomial.rootMultiplicity_mul h12_ne,
        hrm_other (-1) φ₁ _ hdist.2.1, hrm_other 1 φ₁ _ hdist.2.2.2.1,
        hrm_self, hrm_other φ₂ φ₁ _ hdist.2.2.2.2.2.symm]
      omega
    · rw [hchar', Polynomial.rootMultiplicity_mul hprod_ne,
        Polynomial.rootMultiplicity_mul h123_ne, Polynomial.rootMultiplicity_mul h12_ne,
        hrm_other (-1) φ₂ _ hdist.2.2.1, hrm_other 1 φ₂ _ hdist.2.2.2.2.1,
        hrm_other φ₁ φ₂ _ hdist.2.2.2.2.2, hrm_self]
      omega
  obtain ⟨Z, hBZ, hZ_rank⟩ := exists_nullSpaceBasisMatrix hB
  have hl : Fintype.card (Fin (Fintype.card n - Fintype.card m)) =
      Fintype.card n - Fintype.card m := Fintype.card_fin _
  let A_k := augmentedLeadingBlock A B W_k
  let S_k := Matrix.schurComplement1 A_k B
  let V := Z * (Zᵀ * A * Z)⁻¹ * Zᵀ
  have hAk_unit : IsUnit A_k := hAk.isUnit
  have hSk_unit : IsUnit S_k := (hAk.posDef_schurComplement1 hB).isUnit
  have hVA := isIdempotentElem_nullSpaceProj hB hK hBZ hZ_rank hl
  have hAkA := isIdempotentElem_augProj hB hnull hW_rank hAk_unit
  have hcomm := commute_nullSpaceProj_augProj hB hnull hW_rank hAk_unit hBZ
  have hBridge := augInv_mul_transpose_mul_schurInv_mul hB hK hnull hW_rank hAk_unit hSk_unit
    hBZ hZ_rank hl
  have hT_mulVec : ∀ (x : n → ℝ) (y : m → ℝ),
      T *ᵥ Sum.elim x y = Sum.elim ((A_k⁻¹ * A) *ᵥ x + (A_k⁻¹ * Bᵀ) *ᵥ y) ((S_k⁻¹ * B) *ᵥ x) := by
    intro x y
    have hT_eq : T = Matrix.fromBlocks (A_k⁻¹ * A) (A_k⁻¹ * Bᵀ) (S_k⁻¹ * B) 0 := by
      dsimp only [T, A_k, S_k]
      rw [partialAugPrecond_inv_eq hAk_unit hSk_unit, saddleMatrix_eq_fromBlocks,
        fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hT_eq, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
  have hgeom_le : ∀ μ : ℝ,
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) ≤ T.charpoly.rootMultiplicity μ := by
    intro μ
    have hchar_lin : T.mulVecLin.charpoly = T.charpoly := Matrix.charpoly_toLin' T
    rw [← hchar_lin]
    exact LinearMap.finrank_eigenspace_le T.mulVecLin μ
  have hE₂_rank : (A_k⁻¹ * A - V * A).rank = Fintype.card m - k :=
    (three_idempotent_decomp hB hK hnull hW_rank hAk_unit hBZ hZ_rank hl).2.2.2.2.2
  have hgeom_neg1 : Module.finrank ℝ (Module.End.eigenspace T.mulVecLin (-1)) = k := by
    refine le_antisymm (halg.1 ▸ hgeom_le (-1)) ?_
    let f : LinearMap.ker A.mulVecLin →ₗ[ℝ] Module.End.eigenspace T.mulVecLin (-1) :=
      { toFun := fun x ↦ ⟨Sum.elim x.1 (-((S_k⁻¹ * B) *ᵥ x.1)), by
          rw [Module.End.mem_eigenspace_iff]
          change T *ᵥ Sum.elim x.1 (-((S_k⁻¹ * B) *ᵥ x.1)) =
            (-1 : ℝ) • Sum.elim x.1 (-((S_k⁻¹ * B) *ᵥ x.1))
          have hAx : A *ᵥ x.1 = 0 := x.2
          rw [hT_mulVec, ← mulVec_mulVec x.1 A_k⁻¹ A, hAx, mulVec_zero, zero_add, mulVec_neg,
            mulVec_mulVec, ← Matrix.mul_assoc, hBridge, sub_mulVec, one_mulVec,
            ← mulVec_mulVec x.1 V A, hAx, mulVec_zero, sub_zero]
          ext (i | j) <;> simp⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          ext (i | j) <;> simp [mulVec_add]; abel
        map_smul' := fun r x ↦ Subtype.ext <| by
          ext (i | j) <;> simp [mulVec_smul] }
    have hfinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      ext i
      have hi := congrFun (congrArg Subtype.val hxy) (Sum.inl i)
      simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] using hi
    rw [← hnull]
    exact LinearMap.finrank_le_finrank_of_injective hfinj
  have hgeom_one : Module.finrank ℝ (Module.End.eigenspace T.mulVecLin 1) =
      Fintype.card n - Fintype.card m + k := by
    refine le_antisymm (halg.2.1 ▸ hgeom_le 1) ?_
    let g₁ : LinearMap.ker A.mulVecLin →ₗ[ℝ] Module.End.eigenspace T.mulVecLin 1 :=
      { toFun := fun x ↦ ⟨Sum.elim x.1 ((S_k⁻¹ * B) *ᵥ x.1), by
          rw [Module.End.mem_eigenspace_iff]
          change T *ᵥ Sum.elim x.1 ((S_k⁻¹ * B) *ᵥ x.1) =
            (1 : ℝ) • Sum.elim x.1 ((S_k⁻¹ * B) *ᵥ x.1)
          have hAx : A *ᵥ x.1 = 0 := x.2
          rw [hT_mulVec, ← mulVec_mulVec x.1 A_k⁻¹ A, hAx, mulVec_zero, zero_add,
            mulVec_mulVec, ← Matrix.mul_assoc, hBridge, sub_mulVec, one_mulVec,
            ← mulVec_mulVec x.1 V A, hAx, mulVec_zero, sub_zero, one_smul]⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          ext (i | j) <;> simp [mulVec_add]
        map_smul' := fun r x ↦ Subtype.ext <| by
          ext (i | j) <;> simp [mulVec_smul] }
    let g₂ : LinearMap.range (V * A).mulVecLin →ₗ[ℝ] Module.End.eigenspace T.mulVecLin 1 :=
      { toFun := fun x ↦ ⟨Sum.elim x.1 0, by
          rw [Module.End.mem_eigenspace_iff]
          change T *ᵥ Sum.elim x.1 0 = (1 : ℝ) • Sum.elim x.1 0
          obtain ⟨u, hu⟩ := x.2
          have hx_eq : (V * A) *ᵥ u = x.1 := hu
          have hBx : B *ᵥ x.1 = 0 := by
            rw [← hx_eq, mulVec_mulVec]
            dsimp only [V]
            simp only [← Matrix.mul_assoc, hBZ, Matrix.zero_mul, zero_mulVec]
          have hAkAx : (A_k⁻¹ * A) *ᵥ x.1 = x.1 := by
            calc (A_k⁻¹ * A) *ᵥ x.1 = ((A_k⁻¹ * A) * (V * A)) *ᵥ u := by
                  rw [← hx_eq, mulVec_mulVec]
              _ = x.1 := by rw [hcomm.1, hx_eq]
          rw [hT_mulVec, hAkAx, mulVec_zero, add_zero, ← mulVec_mulVec x.1 S_k⁻¹ B, hBx,
            mulVec_zero, one_smul]⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          ext (i | j) <;> simp
        map_smul' := fun r x ↦ Subtype.ext <| by
          ext (i | j) <;> simp }
    let g : LinearMap.ker A.mulVecLin × LinearMap.range (V * A).mulVecLin →ₗ[ℝ]
        Module.End.eigenspace T.mulVecLin 1 :=
      g₁.coprod g₂
    have hginj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨x, y⟩ hxy
      rw [LinearMap.mem_ker] at hxy
      rw [Submodule.mem_bot]
      have hval : Sum.elim (x.1 + y.1) ((S_k⁻¹ * B) *ᵥ x.1) = 0 := by
        have hv := congrArg Subtype.val hxy
        ext (i | j)
        · simpa only [g, LinearMap.coprod_apply, g₁, g₂, LinearMap.coe_mk, AddHom.coe_mk,
            Submodule.coe_add, Pi.add_apply, Sum.elim_inl, ZeroMemClass.coe_zero,
            Pi.zero_apply] using congrFun hv (Sum.inl i)
        · simpa only [g, LinearMap.coprod_apply, g₁, g₂, LinearMap.coe_mk, AddHom.coe_mk,
            Submodule.coe_add, Pi.add_apply, Sum.elim_inr, add_zero, ZeroMemClass.coe_zero,
            Pi.zero_apply] using congrFun hv (Sum.inr j)
      have hxy_sum : x.1 + y.1 = 0 := funext fun i ↦ congrFun hval (Sum.inl i)
      have hy_kerB : y.1 ∈ LinearMap.ker B.mulVecLin := by
        obtain ⟨u, hu⟩ := y.2
        have hy_eq : (V * A) *ᵥ u = y.1 := hu
        change B *ᵥ y.1 = 0
        rw [← hy_eq, mulVec_mulVec]
        dsimp only [V]
        simp only [← Matrix.mul_assoc, hBZ, Matrix.zero_mul, zero_mulVec]
      have hx_eq_neg_y : x.1 = -y.1 := eq_neg_of_add_eq_zero_left hxy_sum
      have hx_kerB : x.1 ∈ LinearMap.ker B.mulVecLin := by
        rw [hx_eq_neg_y]; exact Submodule.neg_mem _ hy_kerB
      have hx0 : x = 0 := Subtype.ext <|
        (Submodule.disjoint_def.mp (disjoint_ker_of_isUnit_saddleMatrix hK)) x.1 x.2 hx_kerB
      have hy0 : y = 0 := Subtype.ext <| by
        rw [← neg_neg y.1, ← hx_eq_neg_y, hx0, ZeroMemClass.coe_zero, neg_zero]
        rfl
      exact Prod.ext hx0 hy0
    have hdim := LinearMap.finrank_le_finrank_of_injective hginj
    rw [Module.finrank_prod, hnull] at hdim
    have hVA_dim : Module.finrank ℝ (LinearMap.range (V * A).mulVecLin) =
        Fintype.card n - Fintype.card m := hVA.2
    omega
  have hgeom_phi : ∀ φ : ℝ, φ ≠ 0 → φ ^ 2 - φ - 1 = 0 →
      T.charpoly.rootMultiplicity φ = Fintype.card m - k →
      Module.finrank ℝ (Module.End.eigenspace T.mulVecLin φ) = Fintype.card m - k := by
    intro φ hφ0 hφ_eq hrm_φ
    refine le_antisymm (hrm_φ ▸ hgeom_le φ) ?_
    let E₂ := A_k⁻¹ * A - V * A
    have hφ_inv : 1 + φ⁻¹ = φ := by
      have hmul : φ * (1 + φ⁻¹) = φ * φ := by
        calc φ * (1 + φ⁻¹) = φ + φ * φ⁻¹ := by ring
          _ = φ + 1 := by rw [mul_inv_cancel₀ hφ0]
          _ = φ * φ := by linear_combination -hφ_eq
      exact mul_left_cancel₀ hφ0 hmul
    let hφ : LinearMap.range E₂.mulVecLin →ₗ[ℝ] Module.End.eigenspace T.mulVecLin φ :=
      { toFun := fun x ↦ ⟨Sum.elim x.1 (φ⁻¹ • ((S_k⁻¹ * B) *ᵥ x.1)), by
          rw [Module.End.mem_eigenspace_iff]
          change T *ᵥ Sum.elim x.1 (φ⁻¹ • ((S_k⁻¹ * B) *ᵥ x.1)) =
            φ • Sum.elim x.1 (φ⁻¹ • ((S_k⁻¹ * B) *ᵥ x.1))
          obtain ⟨u, hu⟩ := x.2
          have hx_eq : E₂ *ᵥ u = x.1 := hu
          have hAkAx : (A_k⁻¹ * A) *ᵥ x.1 = x.1 := by
            calc (A_k⁻¹ * A) *ᵥ x.1 = ((A_k⁻¹ * A) * E₂) *ᵥ u := by
                  rw [← hx_eq, mulVec_mulVec]
              _ = x.1 := by
                  have hid : (A_k⁻¹ * A) * E₂ = E₂ := by
                    dsimp only [E₂]
                    rw [Matrix.mul_sub, hAkA.1, hcomm.1]
                  rw [hid, hx_eq]
          have hVAx : (1 - V * A) *ᵥ x.1 = x.1 := by
            calc (1 - V * A) *ᵥ x.1 = ((1 - V * A) * E₂) *ᵥ u := by
                  rw [← hx_eq, mulVec_mulVec]
              _ = x.1 := by
                  have hid : (1 - V * A) * E₂ = E₂ := by
                    dsimp only [E₂]
                    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hcomm.2.1, hVA.1, sub_self,
                      sub_zero]
                  rw [hid, hx_eq]
          rw [hT_mulVec, hAkAx, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc,
            hBridge, hVAx]
          nth_rw 1 [← one_smul ℝ x.1]
          rw [← add_smul, hφ_inv]
          ext (i | j)
          · simp
          · simp only [Sum.elim_inr, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hφ0, one_smul]⟩
        map_add' := fun x y ↦ Subtype.ext <| by
          ext (i | j) <;> simp [mulVec_add]
        map_smul' := fun r x ↦ Subtype.ext <| by
          ext (i | j) <;> simp [mulVec_smul, mul_left_comm] }
    have hφ_inj : Function.Injective hφ := by
      intro x y hxy
      apply Subtype.ext
      ext i
      have hi := congrFun (congrArg Subtype.val hxy) (Sum.inl i)
      simpa only [hφ, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] using hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hφ_inj
    have hE₂_dim : Module.finrank ℝ (LinearMap.range E₂.mulVecLin) = Fintype.card m - k := hE₂_rank
    omega
  have hsqrt : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hφ₁_ne : φ₁ ≠ 0 := by dsimp only [φ₁]; linarith
  have hφ₂_ne : φ₂ ≠ 0 := by dsimp only [φ₂]; linarith
  have hφ₁_eq : φ₁ ^ 2 - φ₁ - 1 = 0 := by
    dsimp only [φ₁]
    calc ((1 + Real.sqrt 5) / 2) ^ 2 - (1 + Real.sqrt 5) / 2 - 1
          = (Real.sqrt 5 * Real.sqrt 5 - 5) / 4 := by ring
        _ = 0 := by rw [hsqrt]; norm_num
  have hφ₂_eq : φ₂ ^ 2 - φ₂ - 1 = 0 := by
    dsimp only [φ₂]
    calc ((1 - Real.sqrt 5) / 2) ^ 2 - (1 - Real.sqrt 5) / 2 - 1
          = (Real.sqrt 5 * Real.sqrt 5 - 5) / 4 := by ring
        _ = 0 := by rw [hsqrt]; norm_num
  have hgeom_φ₁ := hgeom_phi φ₁ hφ₁_ne hφ₁_eq halg.2.2.1
  have hgeom_φ₂ := hgeom_phi φ₂ hφ₂_ne hφ₂_eq halg.2.2.2
  have hm_le_n : Fintype.card m ≤ Fintype.card n := card_le_of_hasFullRowRank hB
  refine ⟨hdist, halg, ⟨hgeom_neg1, hgeom_one, hgeom_φ₁, hgeom_φ₂⟩, fun hk0 hkm ↦ ?_⟩
  have hpos_neg1 : 0 < Module.finrank ℝ (Module.End.eigenspace T.mulVecLin (-1)) := by omega
  have hpos_one : 0 < Module.finrank ℝ (Module.End.eigenspace T.mulVecLin 1) := by omega
  have hpos_φ₁ : 0 < Module.finrank ℝ (Module.End.eigenspace T.mulVecLin φ₁) := by omega
  have hpos_φ₂ : 0 < Module.finrank ℝ (Module.End.eigenspace T.mulVecLin φ₂) := by omega
  have hasEig : ∀ μ : ℝ, 0 < Module.finrank ℝ (Module.End.eigenspace T.mulVecLin μ) →
      Module.End.HasEigenvalue T.mulVecLin μ := by
    intro μ hpos
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  exact ⟨hasEig (-1) hpos_neg1, hasEig 1 hpos_one, hasEig φ₁ hpos_φ₁, hasEig φ₂ hpos_φ₂⟩

/-- **Murphy–Golub–Wathen (`\cite{mgw00}`, `k = 0`) boundary case (Section 1 & Remark 1)**:
when `A` is positive definite, `B` has full row rank, and `W_k = 0`, the characteristic polynomial
of `(partialAugPrecond A B 0)⁻¹ * saddleMatrix A B` factors as
`(X - 1) ^ (n - m) * (X - (1 + √5)/2) ^ m * (X - (1 - √5)/2) ^ m`. -/
theorem charpoly_mgwPrecond_inv_mul_saddleMatrix {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) :
    ((partialAugPrecond A B 0)⁻¹ * saddleMatrix A B).charpoly =
      (Polynomial.X - 1) ^ (Fintype.card n - Fintype.card m) *
        (Polynomial.X - Polynomial.C ((1 + Real.sqrt 5) / 2)) ^ Fintype.card m *
        (Polynomial.X - Polynomial.C ((1 - Real.sqrt 5) / 2)) ^ Fintype.card m := by
  have hinj : Function.Injective A.mulVec := mulVec_injective_iff_isUnit.mpr hA.isUnit
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro x hxA _
    have hxA' : A *ᵥ x = 0 := hxA
    exact hinj (by rw [mulVec_zero]; exact hxA')
  have hK : IsUnit (saddleMatrix A B) :=
    (isUnit_saddleMatrix_iff_disjoint_ker hA.posSemidef hB).mpr hker
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hx' : A *ᵥ x = 0 := hx
    exact hinj (by rw [mulVec_zero]; exact hx')
  have hAk : (augmentedLeadingBlock A B 0).PosDef := by
    rwa [augmentedLeadingBlock_zero_right]
  have hW_rank : (0 : Matrix m m ℝ).rank = 0 := Matrix.rank_zero
  have hchar := charpoly_partialAugPrecond_inv_mul_saddleMatrix hB hK hnull hW_rank hAk
  simpa only [pow_zero, one_mul, add_zero, Nat.sub_zero] using hchar

/-- **Eigenvalue existence corollary**: when `0 < k < Fintype.card m`, all four scalars
`-1`, `1`, `(1 + √5)/2`, and `(1 - √5)/2` are eigenvalues of
`((partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B).mulVecLin`. -/
theorem partialAugPrecond_inv_mul_saddleMatrix_hasEigenvalue {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W_k : Matrix m m ℝ} {k : ℕ}
    (hB : B.HasFullRowRank) (hK : IsUnit (saddleMatrix A B))
    (hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k)
    (hW_rank : W_k.rank = k)
    (hAk : (augmentedLeadingBlock A B W_k).PosDef)
    (hk0 : 0 < k) (hkm : k < Fintype.card m) :
    let T := (partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B
    Module.End.HasEigenvalue T.mulVecLin (-1) ∧
      Module.End.HasEigenvalue T.mulVecLin 1 ∧
      Module.End.HasEigenvalue T.mulVecLin ((1 + Real.sqrt 5) / 2) ∧
      Module.End.HasEigenvalue T.mulVecLin ((1 - Real.sqrt 5) / 2) :=
  (partialAugPrecond_inv_mul_saddleMatrix_eigs hB hK hnull hW_rank hAk).2.2.2 hk0 hkm

end FourEigenvalues

/-! ### 3. Golub–Greif–Varah Eigenvalue Inclusion Bound (`\cite[Theorem 2.5]{ggv05}`) -/

section GGV05SpectralBound

/-- **Golub–Greif–Varah eigenvalue interval bound (`\cite[Theorem 2.5]{ggv05}`, Section 1)**:
when `A` and `W` are positive semidefinite, `A_W = A + Bᵀ * W * B` is positive definite, `B` has
full row rank, and `ker(A) ∩ ker(B) = {0}`, every real eigenvalue `lam` of
`(partialAugPrecond A B W)⁻¹ * saddleMatrix A B` lies in
`[-1, (1 - √5) / 2] ∪ [1, (1 + √5) / 2]`. -/
theorem ggv05_eigenvalue_mem_intervals {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : A.PosSemidef) (hW : W.PosSemidef)
    (hAW : (augmentedLeadingBlock A B W).PosDef)
    (hB : B.HasFullRowRank)
    (hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin))
    {lam : ℝ}
    (heig : ∃ z : n ⊕ m → ℝ, z ≠ 0 ∧
      ((partialAugPrecond A B W)⁻¹ * saddleMatrix A B) *ᵥ z = lam • z) :
    lam ∈ Set.Icc (-1 : ℝ) ((1 - Real.sqrt 5) / 2) ∪
      Set.Icc (1 : ℝ) ((1 + Real.sqrt 5) / 2) := by
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 5 < (3 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  by_cases hlam1 : lam = 1
  · right
    rw [hlam1]
    exact ⟨le_rfl, by linarith⟩
  obtain ⟨z, hz, hMz⟩ := heig
  let A_W := augmentedLeadingBlock A B W
  let S_W := Matrix.schurComplement1 A_W B
  have hSW : S_W.PosDef := hAW.posDef_schurComplement1 hB
  have hK : IsUnit (saddleMatrix A B) :=
    (isUnit_saddleMatrix_iff_disjoint_ker hA hB).mpr hker
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hMz
    have hM_unit : IsUnit ((partialAugPrecond A B W)⁻¹ * saddleMatrix A B) :=
      (Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_partialAugPrecond hAW.isUnit hSW.isUnit)).mul hK
    have hinj := mulVec_injective_iff_isUnit.mpr hM_unit
    exact hz (hinj (by simpa only [mulVec_zero] using hMz))
  let x₀ : n → ℝ := fun i ↦ z (Sum.inl i)
  let y₀ : m → ℝ := fun j ↦ z (Sum.inr j)
  have hz_decomp : z = Sum.elim x₀ y₀ := by ext (i | j) <;> rfl
  have hMK : (partialAugPrecond A B W)⁻¹ * saddleMatrix A B =
      Matrix.fromBlocks (A_W⁻¹ * A) (A_W⁻¹ * Bᵀ) (S_W⁻¹ * B) 0 := by
    rw [partialAugPrecond_inv_eq hAW.isUnit hSW.isUnit, saddleMatrix_eq_fromBlocks,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rfl
  have hMz' : Matrix.fromBlocks (A_W⁻¹ * A) (A_W⁻¹ * Bᵀ) (S_W⁻¹ * B) 0 *ᵥ Sum.elim x₀ y₀ =
      lam • Sum.elim x₀ y₀ := by
    rw [← hMK, ← hz_decomp]; exact hMz
  rw [fromBlocks_mulVec] at hMz'
  have heq1_orig : (A_W⁻¹ * A) *ᵥ x₀ + (A_W⁻¹ * Bᵀ) *ᵥ y₀ = lam • x₀ := funext fun i ↦ by
    have hi := congrFun hMz' (Sum.inl i)
    simpa only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
      Pi.smul_apply] using hi
  have heq2_orig : (S_W⁻¹ * B) *ᵥ x₀ = lam • y₀ := funext fun j ↦ by
    have hj := congrFun hMz' (Sum.inr j)
    simpa only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
      Pi.smul_apply] using hj
  let A_tilde := hAW.invSqrt * A * hAW.invSqrt
  let B_tilde := hSW.invSqrt * B * hAW.invSqrt
  let x : n → ℝ := CFC.sqrt A_W *ᵥ x₀
  let y : m → ℝ := CFC.sqrt S_W *ᵥ y₀
  have hx₀ : hAW.invSqrt *ᵥ x = x₀ := by
    dsimp only [x]; rw [mulVec_mulVec, hAW.invSqrt_mul_sqrt, one_mulVec]
  have hy₀ : hSW.invSqrt *ᵥ y = y₀ := by
    dsimp only [y]; rw [mulVec_mulVec, hSW.invSqrt_mul_sqrt, one_mulVec]
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hx0, hy0⟩
    apply hz
    rw [hz_decomp, ← hx₀, ← hy₀, hx0, hy0, mulVec_zero, mulVec_zero]
    ext (i | j) <;> rfl
  have heq1 : A_tilde *ᵥ x + B_tildeᵀ *ᵥ y = lam • x := by
    have h1 := congrArg (fun v : n → ℝ ↦ (hAW.invSqrt * A_W) *ᵥ v) heq1_orig
    have hAW_mul : A_W * A_W⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (A_W.isUnit_iff_isUnit_det.mp hAW.isUnit)
    have hsqrt_AW : hAW.invSqrt * A_W = CFC.sqrt A_W := by
      calc hAW.invSqrt * A_W = hAW.invSqrt * (CFC.sqrt A_W * CFC.sqrt A_W) := by
            rw [CFC.sqrt_mul_sqrt_self A_W hAW.posSemidef.nonneg]
        _ = (hAW.invSqrt * CFC.sqrt A_W) * CFC.sqrt A_W := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt A_W := by rw [hAW.invSqrt_mul_sqrt, Matrix.one_mul]
    have hAt_x : A_tilde *ᵥ x = (hAW.invSqrt * A_W) *ᵥ ((A_W⁻¹ * A) *ᵥ x₀) := by
      dsimp only [A_tilde, x]
      calc (hAW.invSqrt * A * hAW.invSqrt) *ᵥ (CFC.sqrt A_W *ᵥ x₀)
            = (hAW.invSqrt * A * (hAW.invSqrt * CFC.sqrt A_W)) *ᵥ x₀ := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = (hAW.invSqrt * (A_W * A_W⁻¹) * A) *ᵥ x₀ := by
              rw [hAW.invSqrt_mul_sqrt, Matrix.mul_one, hAW_mul, Matrix.mul_one]
          _ = (hAW.invSqrt * A_W) *ᵥ ((A_W⁻¹ * A) *ᵥ x₀) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hBtT_y : B_tildeᵀ *ᵥ y = (hAW.invSqrt * A_W) *ᵥ ((A_W⁻¹ * Bᵀ) *ᵥ y₀) := by
      dsimp only [B_tilde, y]
      rw [transpose_mul, transpose_mul, hAW.isSymm_invSqrt.eq, hSW.isSymm_invSqrt.eq]
      calc (hAW.invSqrt * (Bᵀ * hSW.invSqrt)) *ᵥ (CFC.sqrt S_W *ᵥ y₀)
            = (hAW.invSqrt * Bᵀ * (hSW.invSqrt * CFC.sqrt S_W)) *ᵥ y₀ := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = (hAW.invSqrt * (A_W * A_W⁻¹) * Bᵀ) *ᵥ y₀ := by
              rw [hSW.invSqrt_mul_sqrt, Matrix.mul_one, hAW_mul, Matrix.mul_one]
          _ = (hAW.invSqrt * A_W) *ᵥ ((A_W⁻¹ * Bᵀ) *ᵥ y₀) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [mulVec_add, mulVec_smul] at h1
    rw [hAt_x, hBtT_y, show x = (hAW.invSqrt * A_W) *ᵥ x₀ by dsimp only [x]; rw [hsqrt_AW]]
    exact h1
  have heq2 : B_tilde *ᵥ x = lam • y := by
    have h2 := congrArg (fun v : m → ℝ ↦ (hSW.invSqrt * S_W) *ᵥ v) heq2_orig
    have hSW_mul : S_W * S_W⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (S_W.isUnit_iff_isUnit_det.mp hSW.isUnit)
    have hsqrt_SW : hSW.invSqrt * S_W = CFC.sqrt S_W := by
      calc hSW.invSqrt * S_W = hSW.invSqrt * (CFC.sqrt S_W * CFC.sqrt S_W) := by
            rw [CFC.sqrt_mul_sqrt_self S_W hSW.posSemidef.nonneg]
        _ = (hSW.invSqrt * CFC.sqrt S_W) * CFC.sqrt S_W := by simp only [Matrix.mul_assoc]
        _ = CFC.sqrt S_W := by rw [hSW.invSqrt_mul_sqrt, Matrix.one_mul]
    have hBt_x : B_tilde *ᵥ x = (hSW.invSqrt * S_W) *ᵥ ((S_W⁻¹ * B) *ᵥ x₀) := by
      dsimp only [B_tilde, x]
      calc (hSW.invSqrt * B * hAW.invSqrt) *ᵥ (CFC.sqrt A_W *ᵥ x₀)
            = (hSW.invSqrt * B * (hAW.invSqrt * CFC.sqrt A_W)) *ᵥ x₀ := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = (hSW.invSqrt * (S_W * S_W⁻¹) * B) *ᵥ x₀ := by
              rw [hAW.invSqrt_mul_sqrt, Matrix.mul_one, hSW_mul, Matrix.mul_one]
          _ = (hSW.invSqrt * S_W) *ᵥ ((S_W⁻¹ * B) *ᵥ x₀) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [mulVec_smul] at h2
    rw [hBt_x, show y = (hSW.invSqrt * S_W) *ᵥ y₀ by dsimp only [y]; rw [hsqrt_SW]]
    exact h2
  have hBBT : B_tilde * B_tildeᵀ = 1 := hAW.normalizedBlock_mul_transpose hB
  have hAt_on_kerBt : ∀ v : n → ℝ, B_tilde *ᵥ v = 0 → A_tilde *ᵥ v = v := by
    intro v hv
    have hBv0 : B *ᵥ (hAW.invSqrt *ᵥ v) = 0 := by
      dsimp only [B_tilde] at hv
      have h1 : (CFC.sqrt S_W * hSW.invSqrt) *ᵥ (B *ᵥ (hAW.invSqrt *ᵥ v)) = 0 := by
        calc (CFC.sqrt S_W * hSW.invSqrt) *ᵥ (B *ᵥ (hAW.invSqrt *ᵥ v))
              = CFC.sqrt S_W *ᵥ ((hSW.invSqrt * B * hAW.invSqrt) *ᵥ v) := by
                simp only [← mulVec_mulVec]
            _ = 0 := by rw [hv, mulVec_zero]
      rwa [hSW.sqrt_mul_invSqrt, one_mulVec] at h1
    have hsub : A *ᵥ (hAW.invSqrt *ᵥ v) = A_W *ᵥ (hAW.invSqrt *ᵥ v) := by
      dsimp only [A_W]
      rw [augmentedLeadingBlock_mulVec, hBv0, mulVec_zero, mulVec_zero, add_zero]
    dsimp only [A_tilde]
    calc (hAW.invSqrt * A * hAW.invSqrt) *ᵥ v
          = hAW.invSqrt *ᵥ (A *ᵥ (hAW.invSqrt *ᵥ v)) := by simp only [← mulVec_mulVec]
        _ = (hAW.invSqrt * A_W * hAW.invSqrt) *ᵥ v := by
            rw [hsub]; simp only [← mulVec_mulVec]
        _ = v := by rw [hAW.invSqrt_mul_self_mul_invSqrt, one_mulVec]
  by_cases hy0 : y = 0
  · exfalso
    have hx_ne : x ≠ 0 := Or.resolve_right hxy_ne (not_not.mpr hy0)
    have hAt_x : A_tilde *ᵥ x = x := hAt_on_kerBt x (by rw [heq2, hy0, smul_zero])
    have hlam_eq : lam = 1 := by
      have h1 : A_tilde *ᵥ x = lam • x := by simpa only [hy0, mulVec_zero, add_zero] using heq1
      have hdiff : (lam - 1) • x = 0 := by rw [sub_smul, one_smul, ← h1, hAt_x, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hx_ne)
    exact hlam1 hlam_eq
  · let x₂ : n → ℝ := x - (B_tildeᵀ * B_tilde) *ᵥ x
    have hBt_x₂ : B_tilde *ᵥ x₂ = 0 := by
      calc B_tilde *ᵥ x₂ = B_tilde *ᵥ x - B_tilde *ᵥ ((B_tildeᵀ * B_tilde) *ᵥ x) :=
            mulVec_sub B_tilde x _
        _ = B_tilde *ᵥ x - ((B_tilde * B_tildeᵀ) * B_tilde) *ᵥ x := by
            rw [mulVec_mulVec x B_tilde (B_tildeᵀ * B_tilde),
              ← Matrix.mul_assoc B_tilde B_tildeᵀ B_tilde]
        _ = 0 := by rw [hBBT, Matrix.one_mul, sub_self]
    have hAt_x₂ : A_tilde *ᵥ x₂ = x₂ := hAt_on_kerBt x₂ hBt_x₂
    have hAt_symm : A_tilde.IsSymm := hAW.isSymm_invSqrt_mul_mul_invSqrt hA.isHermitian.isSymm
    have hx₂_dot_At : x₂ ⬝ᵥ (A_tilde *ᵥ x) = x₂ ⬝ᵥ x := by
      calc x₂ ⬝ᵥ (A_tilde *ᵥ x) = (x₂ ᵥ* A_tilde) ⬝ᵥ x := by rw [dotProduct_mulVec]
        _ = (x₂ ᵥ* A_tildeᵀ) ⬝ᵥ x := by rw [hAt_symm.eq]
        _ = (A_tilde *ᵥ x₂) ⬝ᵥ x := by rw [vecMul_transpose]
        _ = x₂ ⬝ᵥ x := by rw [hAt_x₂]
    have hx₂_dot_BT : ∀ w : m → ℝ, x₂ ⬝ᵥ (B_tildeᵀ *ᵥ w) = 0 := fun w ↦ by
      calc x₂ ⬝ᵥ (B_tildeᵀ *ᵥ w) = (x₂ ᵥ* B_tildeᵀ) ⬝ᵥ w := by rw [dotProduct_mulVec]
        _ = (B_tilde *ᵥ x₂) ⬝ᵥ w := by rw [vecMul_transpose]
        _ = 0 := by rw [hBt_x₂, zero_dotProduct]
    have hx₂_dot_x : x₂ ⬝ᵥ x = x₂ ⬝ᵥ x₂ := by
      have hx_split : x = x₂ + B_tildeᵀ *ᵥ (B_tilde *ᵥ x) := by
        have hmul : B_tildeᵀ *ᵥ (B_tilde *ᵥ x) = (B_tildeᵀ * B_tilde) *ᵥ x :=
          mulVec_mulVec x B_tildeᵀ B_tilde
        rw [hmul]
        dsimp only [x₂]
        abel
      conv_lhs => rw [hx_split]
      rw [dotProduct_add, hx₂_dot_BT, add_zero]
    have hx₂_sq_zero : x₂ ⬝ᵥ x₂ = 0 := by
      have hdot := congrArg (fun v : n → ℝ ↦ x₂ ⬝ᵥ v) heq1
      rw [dotProduct_add, hx₂_dot_At, hx₂_dot_BT, add_zero] at hdot
      simp only [dotProduct_smul, smul_eq_mul, hx₂_dot_x] at hdot
      have hfac : (1 - lam) * (x₂ ⬝ᵥ x₂) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hlam1))
    have hx₂_zero : x₂ = 0 :=
      dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hx₂_sq_zero)
    have hx_eq_proj : x = B_tildeᵀ *ᵥ (B_tilde *ᵥ x) := by
      have hsub0 : x - (B_tildeᵀ * B_tilde) *ᵥ x = 0 := hx₂_zero
      rw [← mulVec_mulVec] at hsub0
      exact sub_eq_zero.mp hsub0
    have hx_sq : x ⬝ᵥ x = lam ^ 2 * (y ⬝ᵥ y) := by
      calc x ⬝ᵥ x = x ⬝ᵥ (B_tildeᵀ *ᵥ (B_tilde *ᵥ x)) := by nth_rw 2 [hx_eq_proj]
        _ = (x ᵥ* B_tildeᵀ) ⬝ᵥ (B_tilde *ᵥ x) := by rw [dotProduct_mulVec]
        _ = (B_tilde *ᵥ x) ⬝ᵥ (B_tilde *ᵥ x) := by rw [vecMul_transpose]
        _ = (lam • y) ⬝ᵥ (lam • y) := by rw [heq2]
        _ = lam ^ 2 * (y ⬝ᵥ y) := by
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    have hquad_x : x ⬝ᵥ (A_tilde *ᵥ x) = lam * (x ⬝ᵥ x - y ⬝ᵥ y) := by
      have h1 : x ⬝ᵥ (A_tilde *ᵥ x) + x ⬝ᵥ (B_tildeᵀ *ᵥ y) = lam * (x ⬝ᵥ x) := by
        calc x ⬝ᵥ (A_tilde *ᵥ x) + x ⬝ᵥ (B_tildeᵀ *ᵥ y)
              = x ⬝ᵥ (A_tilde *ᵥ x + B_tildeᵀ *ᵥ y) := (dotProduct_add x _ _).symm
            _ = x ⬝ᵥ (lam • x) := by rw [heq1]
            _ = lam * (x ⬝ᵥ x) := by simp only [dotProduct_smul, smul_eq_mul]
      have h2 : x ⬝ᵥ (B_tildeᵀ *ᵥ y) = lam * (y ⬝ᵥ y) := by
        calc x ⬝ᵥ (B_tildeᵀ *ᵥ y) = (x ᵥ* B_tildeᵀ) ⬝ᵥ y := by rw [dotProduct_mulVec]
            _ = (B_tilde *ᵥ x) ⬝ᵥ y := by rw [vecMul_transpose]
            _ = (lam • y) ⬝ᵥ y := by rw [heq2]
            _ = lam * (y ⬝ᵥ y) := by simp only [smul_dotProduct, smul_eq_mul]
      linarith
    have hAt_psd : A_tilde.PosSemidef := by
      dsimp only [A_tilde]
      simpa only [conjTranspose_eq_transpose_of_trivial, hAW.isSymm_invSqrt.eq] using
        hA.conjTranspose_mul_mul_same hAW.invSqrt
    have hBWB_psd : (Bᵀ * W * B).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hW.conjTranspose_mul_mul_same B
    have hGt_psd : (hAW.invSqrt * (Bᵀ * W * B) * hAW.invSqrt).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, hAW.isSymm_invSqrt.eq] using
        hBWB_psd.conjTranspose_mul_mul_same hAW.invSqrt
    have hsum_id : A_tilde + hAW.invSqrt * (Bᵀ * W * B) * hAW.invSqrt = 1 := by
      dsimp only [A_tilde]
      calc hAW.invSqrt * A * hAW.invSqrt + hAW.invSqrt * (Bᵀ * W * B) * hAW.invSqrt
            = hAW.invSqrt * (A + Bᵀ * W * B) * hAW.invSqrt := by
              rw [← Matrix.add_mul, ← Matrix.mul_add]
          _ = 1 := by
              rw [← augmentedLeadingBlock_def, hAW.invSqrt_mul_self_mul_invSqrt]
    have hquad_nonneg : 0 ≤ x ⬝ᵥ (A_tilde *ᵥ x) := by
      simpa only [star_trivial] using hAt_psd.dotProduct_mulVec_nonneg x
    have hquad_le : x ⬝ᵥ (A_tilde *ᵥ x) ≤ x ⬝ᵥ x := by
      have hgt : 0 ≤ x ⬝ᵥ ((hAW.invSqrt * (Bᵀ * W * B) * hAW.invSqrt) *ᵥ x) := by
        simpa only [star_trivial] using hGt_psd.dotProduct_mulVec_nonneg x
      have hadd : x ⬝ᵥ (A_tilde *ᵥ x) +
          x ⬝ᵥ ((hAW.invSqrt * (Bᵀ * W * B) * hAW.invSqrt) *ᵥ x) = x ⬝ᵥ x := by
        rw [← dotProduct_add, ← add_mulVec, hsum_id, one_mulVec]
      linarith
    have hy_pos : 0 < y ⬝ᵥ y := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)) ?_
      intro h0
      exact hy0 (dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h0.symm))
    have h1 : 0 ≤ lam * (lam ^ 2 - 1) := by
      have hprod : 0 ≤ (lam * (lam ^ 2 - 1)) * (y ⬝ᵥ y) := by
        have heq : (lam * (lam ^ 2 - 1)) * (y ⬝ᵥ y) = x ⬝ᵥ (A_tilde *ᵥ x) := by
          rw [hquad_x, hx_sq]; ring
        linarith
      exact nonneg_of_mul_nonneg_left hprod hy_pos
    have h2 : lam * (lam ^ 2 - lam - 1) ≤ 0 := by
      have hprod : (lam * (lam ^ 2 - lam - 1)) * (y ⬝ᵥ y) ≤ 0 := by
        have heq : (lam * (lam ^ 2 - lam - 1)) * (y ⬝ᵥ y) =
            x ⬝ᵥ (A_tilde *ᵥ x) - x ⬝ᵥ x := by
          rw [hquad_x, hx_sq]; ring
        linarith
      exact nonpos_of_mul_nonpos_left hprod hy_pos
    let φ₁ := (1 + Real.sqrt 5) / 2
    let φ₂ := (1 - Real.sqrt 5) / 2
    have hquad_fac : (lam - φ₁) * (lam - φ₂) = lam ^ 2 - lam - 1 := by
      dsimp only [φ₁, φ₂]
      calc (lam - (1 + Real.sqrt 5) / 2) * (lam - (1 - Real.sqrt 5) / 2)
            = lam ^ 2 - lam + (1 - Real.sqrt 5 * Real.sqrt 5) / 4 := by ring
          _ = lam ^ 2 - lam - 1 := by rw [hsqrt]; ring
    rcases lt_or_gt_of_ne hlam0 with hneg | hpos
    · left
      have hsq_le : lam ^ 2 ≤ 1 := by
        have : lam ^ 2 - 1 ≤ 0 := nonpos_of_mul_nonneg_right h1 hneg
        linarith
      have hge_neg1 : -1 ≤ lam := by nlinarith
      have hq_nonneg : 0 ≤ (lam - φ₁) * (lam - φ₂) := by
        rw [hquad_fac]
        exact nonneg_of_mul_nonpos_right h2 hneg
      have hlt_φ₁ : lam - φ₁ < 0 := by dsimp only [φ₁]; linarith
      have hle_φ₂ : lam ≤ φ₂ := by
        have : lam - φ₂ ≤ 0 := nonpos_of_mul_nonneg_right hq_nonneg hlt_φ₁
        linarith
      exact ⟨hge_neg1, hle_φ₂⟩
    · right
      have hsq_ge : 1 ≤ lam ^ 2 := by
        have : 0 ≤ lam ^ 2 - 1 := nonneg_of_mul_nonneg_right h1 hpos
        linarith
      have hge_one : 1 ≤ lam := by nlinarith
      have hq_nonpos : (lam - φ₁) * (lam - φ₂) ≤ 0 := by
        rw [hquad_fac]
        exact nonpos_of_mul_nonpos_right h2 hpos
      have hgt_φ₂ : 0 < lam - φ₂ := by dsimp only [φ₂]; linarith
      have hle_φ₁ : lam ≤ φ₁ := by
        have : lam - φ₁ ≤ 0 := nonpos_of_mul_nonpos_left hq_nonpos hgt_φ₂
        linarith
      exact ⟨hge_one, hle_φ₁⟩

end GGV05SpectralBound

/-! ### 4. Concrete Non-Maximal Nullity Spectral Witness (`0 < k < m < n`) -/

section Witnesses

/-- Concrete intended-domain witness with `0 < k = 1 < m = 2 < n = 3` verifying every hypothesis
and conclusion of `partialAugPrecond_inv_mul_saddleMatrix_eigs`. -/
theorem exists_partialAug_nonmaximal_spectrum_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ)
      (W_k : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧ IsUnit (saddleMatrix A B) ∧
        Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 ∧ W_k.rank = 1 ∧
        (augmentedLeadingBlock A B W_k).PosDef ∧
        (0 < 1 ∧ 1 < Fintype.card (Fin 2)) ∧
        let T := (partialAugPrecond A B W_k)⁻¹ * saddleMatrix A B
        let φ₁ := (1 + Real.sqrt 5) / 2
        let φ₂ := (1 - Real.sqrt 5) / 2
        (T.charpoly.rootMultiplicity (-1) = 1 ∧
          T.charpoly.rootMultiplicity 1 = 2 ∧
          T.charpoly.rootMultiplicity φ₁ = 1 ∧
          T.charpoly.rootMultiplicity φ₂ = 1) ∧
        (Module.End.HasEigenvalue T.mulVecLin (-1) ∧
          Module.End.HasEigenvalue T.mulVecLin 1 ∧
          Module.End.HasEigenvalue T.mulVecLin φ₁ ∧
          Module.End.HasEigenvalue T.mulVecLin φ₂) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 0]
  let B : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 1; 0, 1, 0]
  let W_k : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  have hA : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_def]
    intro y
    refine ⟨![0, y 1, y 0], ?_⟩
    ext i
    fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_three]
  have hker : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B.mulVecLin) := by
    rw [Submodule.disjoint_def]
    intro x hxA hxB
    have hAx0 : (A *ᵥ x) 0 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 0
    have hAx1 : (A *ᵥ x) 1 = 0 := congrFun (show A *ᵥ x = 0 from hxA) 1
    have hBx0 : (B *ᵥ x) 0 = 0 := congrFun (show B *ᵥ x = 0 from hxB) 0
    simp only [A, mulVec_diagonal, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one] at hAx0 hAx1
    simp [B, mulVec, dotProduct, Fin.sum_univ_three] at hBx0
    ext i
    fin_cases i <;> simp [hAx0, hAx1, hBx0]
  have hK : IsUnit (saddleMatrix A B) := (isUnit_saddleMatrix_iff_disjoint_ker hA hB).mpr hker
  have hnull : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
    let e : LinearMap.ker A.mulVecLin ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨![0, 0, c], by
          change A *ᵥ (![0, 0, c] : Fin 3 → ℝ) = 0
          ext i; fin_cases i <;> simp [A, mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          have hAx0 : (A *ᵥ x.1) 0 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 0
          have hAx1 : (A *ᵥ x.1) 1 = 0 := congrFun (show A *ᵥ x.1 = 0 from x.2) 1
          simp only [A, mulVec_diagonal, Matrix.cons_val_zero, one_mul,
            Matrix.cons_val_one] at hAx0 hAx1
          ext i; fin_cases i <;> simp [hAx0, hAx1]
        right_inv := fun _ ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self]
  have hWk_rank : W_k.rank = 1 := by
    dsimp only [W_k]
    rw [Matrix.rank_diagonal, Fintype.card_eq_one_iff]
    refine ⟨⟨0, by norm_num⟩, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · rfl
    · simp at hi
  have hAW_eq : augmentedLeadingBlock A B W_k = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, W_k, Matrix.mul_apply, Fin.sum_univ_two]
  have hAW : (augmentedLeadingBlock A B W_k).PosDef := by
    rw [hAW_eq]; exact PosDef.one
  obtain ⟨_, halg, _, hev⟩ :=
    partialAugPrecond_inv_mul_saddleMatrix_eigs hB hK hnull hWk_rank hAW
  have h01 : 0 < 1 := Nat.zero_lt_one
  have h12 : 1 < Fintype.card (Fin 2) := by simp
  obtain ⟨hev1, hev2, hev3, hev4⟩ := hev h01 h12
  refine ⟨A, B, W_k, hA, hB, hK, hnull, hWk_rank, hAW, ⟨h01, h12⟩, ?_, ⟨hev1, hev2, hev3, hev4⟩⟩
  simpa only [Fintype.card_fin] using halg

end Witnesses

end Papers.arxiv_2206_13624
