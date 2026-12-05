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

public import Papers.arxiv_2211_16291.LQGPerformance

import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Closed-Loop Detectability, Stabilizability, and Imaginary-Axis Regularity

This module establishes two state-space frequency-domain bridges used in Section 3 (`arxiv.tex`
Lemma 3, Theorem 1, Theorem 2, and Appendix C.2):

1. Internal stabilization (`IsInternallyStabilizing A B C A_K B_K C_K`) implies continuous
   stabilizability and detectability of both `(A, B, C)` and `(A_K, B_K, C_K)`, proved via the
   Kalman observable canonical decomposition (`Matrix.exists_kalman_observable_decomposition`).
2. Continuous stabilizability + detectability + `HasNoImagPole (transferMatrix A B C)` excludes
   imaginary-axis eigenvalues of `A` via the Woodbury resolvent formula.
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Stabilizability and Detectability from Internal Stabilization -/

section InternalStabilizability

private lemma isHurwitzStable_reindex_iff {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (e : n ≃ m) (A : Matrix n n ℝ) :
    (A.reindex e e).IsHurwitzStable ↔ A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff, Matrix.charpoly_reindex]

private lemma isContinuousDetectable_reindex_iff {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] (e : n ≃ m)
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (A.reindex e e).IsContinuousDetectable (C.reindex (Equiv.refl p) e) ↔
      A.IsContinuousDetectable C := by
  rw [Matrix.isContinuousDetectable_iff, Matrix.isContinuousDetectable_iff]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.reindex e.symm (Equiv.refl p), ?_⟩
    have heq : (A.reindex e e + L * C.reindex (Equiv.refl p) e).reindex e.symm e.symm =
        A + L.reindex e.symm (Equiv.refl p) * C := by
      ext i j
      simp [Matrix.mul_apply]
    rw [← isHurwitzStable_reindex_iff e.symm, heq] at hL
    exact hL
  · rintro ⟨L, hL⟩
    refine ⟨L.reindex e (Equiv.refl p), ?_⟩
    have heq : (A + L * C).reindex e e =
        A.reindex e e + L.reindex e (Equiv.refl p) * C.reindex (Equiv.refl p) e := by
      ext i j
      simp [Matrix.mul_apply]
    rw [← isHurwitzStable_reindex_iff e, heq] at hL
    exact hL

private lemma isContinuousDetectable_reindex_rows_iff {n p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] (ep : p ≃ q) (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    A.IsContinuousDetectable (C.reindex ep (Equiv.refl n)) ↔ A.IsContinuousDetectable C := by
  rw [Matrix.isContinuousDetectable_iff, Matrix.isContinuousDetectable_iff]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L.reindex (Equiv.refl n) ep.symm, ?_⟩
    have heq : L * C.reindex ep (Equiv.refl n) = L.reindex (Equiv.refl n) ep.symm * C := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply]
      exact (Equiv.sum_comp ep (fun k ↦ L i k * C (ep.symm k) j)).symm.trans
        (Finset.sum_congr rfl fun k _ ↦ by simp)
    rwa [heq] at hL
  · rintro ⟨L, hL⟩
    refine ⟨L.reindex (Equiv.refl n) ep, ?_⟩
    have heq : L.reindex (Equiv.refl n) ep * C.reindex ep (Equiv.refl n) = L * C := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply]
      exact Equiv.sum_comp ep.symm (fun k : p ↦ L i k * C k j)
    rwa [heq]

private lemma isHurwitzStable_of_fromBlocks_zero₂₁ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {M₁ : Matrix n₁ n₁ ℝ} (M₂ : Matrix n₁ n₂ ℝ) {M₃ : Matrix n₂ n₂ ℝ}
    (h : (Matrix.fromBlocks M₁ M₂ 0 M₃).IsHurwitzStable) :
    M₁.IsHurwitzStable ∧ M₃.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff] at h
  constructor <;> rw [Matrix.isHurwitzStable_iff]
  · intro s hs
    exact h s (by rw [Matrix.charpoly_fromBlocks_zero₂₁, map_mul, hs, zero_mul])
  · intro s hs
    exact h s (by rw [Matrix.charpoly_fromBlocks_zero₂₁, map_mul, hs, mul_zero])

private lemma fromBlocks_zero₂₁_isHurwitzStable {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {M₁ : Matrix n₁ n₁ ℝ} (M₂ : Matrix n₁ n₂ ℝ) {M₃ : Matrix n₂ n₂ ℝ}
    (h₁ : M₁.IsHurwitzStable) (h₃ : M₃.IsHurwitzStable) :
    (Matrix.fromBlocks M₁ M₂ 0 M₃).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff] at h₁ h₃ ⊢
  intro s hs
  rw [Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero] at hs
  rcases hs with hs₁ | hs₃
  · exact h₁ s hs₁
  · exact h₃ s hs₃

private lemma pow_fromBlocks_zero₂₁ {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (M₁ : Matrix n₁ n₁ ℝ) (M₂ : Matrix n₁ n₂ ℝ) (M₃ : Matrix n₂ n₂ ℝ) (k : ℕ) :
    ∃ A₁ : Matrix n₁ n₁ ℝ, ∃ A₂ : Matrix n₁ n₂ ℝ,
      (Matrix.fromBlocks M₁ M₂ 0 M₃) ^ k = Matrix.fromBlocks A₁ A₂ 0 (M₃ ^ k) := by
  induction k with
  | zero =>
    refine ⟨1, 0, ?_⟩
    rw [pow_zero, pow_zero, Matrix.fromBlocks_one]
  | succ k ih =>
    obtain ⟨A₁, A₂, hk⟩ := ih
    refine ⟨A₁ * M₁, A₁ * M₂ + A₂ * M₃, ?_⟩
    rw [pow_succ, hk, Matrix.fromBlocks_multiply, pow_succ]
    simp

private lemma isObservable_quotient_of_kalman {d r m : ℕ} (hr : r ≤ d)
    (P M : Matrix (Fin d) (Fin d) ℝ) (C : Matrix (Fin m) (Fin d) ℝ)
    (M₁ : Matrix (Fin (d - r)) (Fin (d - r)) ℝ) (M₂ : Matrix (Fin (d - r)) (Fin r) ℝ)
    (M₃ : Matrix (Fin r) (Fin r) ℝ) (G₁ : Matrix (Fin m) (Fin r) ℝ)
    (hP : IsUnit P.det)
    (hA : (P * M * P⁻¹).submatrix (Matrix.kalmanBlockEquiv hr) (Matrix.kalmanBlockEquiv hr) =
      Matrix.fromBlocks M₁ M₂ 0 M₃)
    (hC : (C * P⁻¹).submatrix id (Matrix.kalmanBlockEquiv hr) = Matrix.fromCols 0 G₁)
    (hdim : Module.finrank ℝ (Matrix.unobservableSubmodule M C) = d - r) :
    Matrix.IsObservable M₃ G₁ := by
  let e := Matrix.kalmanBlockEquiv hr
  let A_b := Matrix.fromBlocks M₁ M₂ 0 M₃
  let C_b := Matrix.fromCols (0 : Matrix (Fin m) (Fin (d - r)) ℝ) G₁
  have hP_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hP_mul' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hA_eq : A_b = (P * M * P⁻¹).reindex e.symm e.symm := hA.symm
  have hC_eq : C_b = (C * P⁻¹).reindex (Equiv.refl (Fin m)) e.symm := hC.symm
  have hpow_conj (k : ℕ) : (P * M * P⁻¹) ^ k = P * M ^ k * P⁻¹ := by
    induction k with
    | zero => simp [hP_mul']
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc (P * M ^ k * P⁻¹) * (P * M * P⁻¹)
          = P * (M ^ k * ((P⁻¹ * P) * (M * P⁻¹))) := by simp only [Matrix.mul_assoc]
        _ = P * (M ^ k * (M * P⁻¹)) := by rw [hP_mul, Matrix.one_mul]
        _ = P * (M ^ k * M) * P⁻¹ := by simp only [Matrix.mul_assoc]
  let φ_vec : (Fin d → ℝ) ≃ₗ[ℝ] (Fin (d - r) ⊕ Fin r → ℝ) :=
    { toFun := fun v i ↦ (P *ᵥ v) (e i)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul]
      invFun := fun w ↦ P⁻¹ *ᵥ (fun i ↦ w (e.symm i))
      left_inv := fun v ↦ by
        ext i
        have h : P⁻¹ *ᵥ (P *ᵥ v) = v := by
          rw [Matrix.mulVec_mulVec, hP_mul, Matrix.one_mulVec]
        simpa [Equiv.apply_symm_apply] using congrFun h i
      right_inv := fun w ↦ by
        ext i
        have h : P *ᵥ (P⁻¹ *ᵥ (fun j ↦ w (e.symm j))) = fun j ↦ w (e.symm j) := by
          rw [Matrix.mulVec_mulVec, hP_mul', Matrix.one_mulVec]
        simpa using congrFun h (e i) }
  have hmem_iff (v : Fin d → ℝ) :
      v ∈ Matrix.unobservableSubmodule M C ↔ φ_vec v ∈ Matrix.unobservableSubmodule A_b C_b := by
    rw [Matrix.mem_unobservableSubmodule_iff, Matrix.mem_unobservableSubmodule_iff]
    refine forall_congr' fun k ↦ ?_
    have hA_pow : A_b ^ k = ((P * M * P⁻¹) ^ k).reindex e.symm e.symm := by
      induction k with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, hA_eq]
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
        exact Equiv.sum_comp e
          (fun x ↦ ((P * M * P⁻¹) ^ k) (e i) x * (P * M * P⁻¹) x (e j))
    have hCA_pow : C_b * A_b ^ k =
        (C * P⁻¹ * (P * M * P⁻¹) ^ k).reindex (Equiv.refl (Fin m)) e.symm := by
      rw [hC_eq, hA_pow]
      ext l j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      exact Equiv.sum_comp e (fun x ↦ (C * P⁻¹) l x * ((P * M * P⁻¹) ^ k) x (e j))
    have heq : (C_b * A_b ^ k) *ᵥ φ_vec v = (C * M ^ k) *ᵥ v := by
      rw [hCA_pow]
      ext l
      change (∑ i : Fin (d - r) ⊕ Fin r,
          (C * P⁻¹ * (P * M * P⁻¹) ^ k) l (e i) * (P *ᵥ v) (e i)) = ((C * M ^ k) *ᵥ v) l
      rw [Equiv.sum_comp e (fun x ↦ (C * P⁻¹ * (P * M * P⁻¹) ^ k) l x * (P *ᵥ v) x)]
      change ((C * P⁻¹ * (P * M * P⁻¹) ^ k) *ᵥ (P *ᵥ v)) l = ((C * M ^ k) *ᵥ v) l
      rw [Matrix.mulVec_mulVec]
      have hmat : C * P⁻¹ * (P * M * P⁻¹) ^ k * P = C * M ^ k := by
        rw [hpow_conj]
        calc C * P⁻¹ * (P * M ^ k * P⁻¹) * P
            = C * ((P⁻¹ * P) * M ^ k * (P⁻¹ * P)) := by simp only [Matrix.mul_assoc]
          _ = C * M ^ k := by rw [hP_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hmat]
    rw [heq]
  have hdim_b : Module.finrank ℝ (Matrix.unobservableSubmodule A_b C_b) = d - r := by
    have hmap : Submodule.map φ_vec.toLinearMap (Matrix.unobservableSubmodule M C) =
        Matrix.unobservableSubmodule A_b C_b := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩; exact (hmem_iff v).mp hv
      · intro hw
        refine ⟨φ_vec.symm w, (hmem_iff (φ_vec.symm w)).mpr ?_, φ_vec.apply_symm_apply w⟩
        simpa using hw
    rw [← hmap, LinearEquiv.finrank_map_eq, hdim]
  let inlMap : (Fin (d - r) → ℝ) →ₗ[ℝ] (Fin (d - r) ⊕ Fin r → ℝ) :=
    { toFun := fun u ↦ Sum.elim u 0
      map_add' := fun u₁ u₂ ↦ by ext (i | j) <;> simp
      map_smul' := fun c u ↦ by ext (i | j) <;> simp }
  let inrMap : (Fin r → ℝ) →ₗ[ℝ] (Fin (d - r) ⊕ Fin r → ℝ) :=
    { toFun := fun y ↦ Sum.elim 0 y
      map_add' := fun y₁ y₂ ↦ by ext (i | j) <;> simp
      map_smul' := fun c y ↦ by ext (i | j) <;> simp }
  let S₁ := LinearMap.range inlMap
  let S₂ := Submodule.map inrMap (Matrix.unobservableSubmodule M₃ G₁)
  have hS₁_le : S₁ ≤ Matrix.unobservableSubmodule A_b C_b := by
    rintro _ ⟨u, rfl⟩
    rw [Matrix.mem_unobservableSubmodule_iff]
    intro k
    obtain ⟨A₁, A₂, hk⟩ := pow_fromBlocks_zero₂₁ M₁ M₂ M₃ k
    have hmul : C_b * A_b ^ k = Matrix.fromCols 0 (G₁ * M₃ ^ k) := by
      simp [A_b, C_b, hk, Matrix.fromCols_mul_fromBlocks]
    rw [hmul]
    ext l
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inlMap]
  have hS₂_le : S₂ ≤ Matrix.unobservableSubmodule A_b C_b := by
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ Matrix.unobservableSubmodule M₃ G₁ at hy
    rw [Matrix.mem_unobservableSubmodule_iff] at hy ⊢
    intro k
    obtain ⟨A₁, A₂, hk⟩ := pow_fromBlocks_zero₂₁ M₁ M₂ M₃ k
    have hmul : C_b * A_b ^ k = Matrix.fromCols 0 (G₁ * M₃ ^ k) := by
      simp [A_b, C_b, hk, Matrix.fromCols_mul_fromBlocks]
    rw [hmul]
    ext l
    have hyk := congrFun (hy k) l
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inrMap] using hyk
  have hdisj : Disjoint S₁ S₂ := by
    rw [Submodule.disjoint_def]
    rintro w ⟨u, rfl⟩ ⟨y, _, hy⟩
    ext (i | j)
    · simpa [inlMap, inrMap] using (congrFun hy (Sum.inl i)).symm
    · simp [inlMap]
  have hinl_inj : Function.Injective inlMap := fun u₁ u₂ h ↦ by
    ext i; simpa [inlMap] using congrFun h (Sum.inl i)
  have hinr_inj : Function.Injective inrMap := fun y₁ y₂ h ↦ by
    ext j; simpa [inrMap] using congrFun h (Sum.inr j)
  have hfin_S₁ : Module.finrank ℝ S₁ = d - r := by
    rw [LinearMap.finrank_range_of_inj hinl_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hfin_sup : Module.finrank ℝ ↥(S₁ ⊔ S₂) ≤ d - r :=
    calc Module.finrank ℝ ↥(S₁ ⊔ S₂)
        ≤ Module.finrank ℝ ↥(Matrix.unobservableSubmodule A_b C_b) :=
          Submodule.finrank_mono (sup_le hS₁_le hS₂_le)
      _ = d - r := hdim_b
  have hfin_add := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_S₁] at hfin_add
  have hfin_S₂ : Module.finrank ℝ S₂ = 0 := by omega
  have hfin_M₃ : Module.finrank ℝ (Matrix.unobservableSubmodule M₃ G₁) = 0 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective inrMap hinr_inj _)]
    exact hfin_S₂
  have hbot : Matrix.unobservableSubmodule M₃ G₁ = ⊥ := Submodule.finrank_eq_zero.mp hfin_M₃
  exact (Matrix.observabilityRank_eq_card_iff_isObservable M₃ G₁).mp
    ((Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot M₃ G₁).mpr hbot)

/-- If `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, then `(A_K, C_K)` is continuously
detectable. -/
theorem isContinuousDetectable_ctrl_of_isInternallyStabilizing {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K) :
    A_K.IsContinuousDetectable C_K := by
  let d := Fintype.card q
  let k := Fintype.card m
  let eq : q ≃ Fin d := Fintype.equivFin q
  let em : m ≃ Fin k := Fintype.equivFin m
  let A_K' := A_K.reindex eq eq
  let B_K' := B_K.reindex eq (Equiv.refl p)
  let C_K' := C_K.reindex em eq
  let B' := B.reindex (Equiv.refl n) em
  rw [← isContinuousDetectable_reindex_iff eq A_K C_K,
    ← isContinuousDetectable_reindex_rows_iff em (A_K.reindex eq eq)
      (C_K.reindex (Equiv.refl m) eq)]
  change A_K'.IsContinuousDetectable C_K'
  have hstab' : (closedLoopA A B' C A_K' B_K' C_K').IsHurwitzStable := by
    have hre : closedLoopA A B' C A_K' B_K' C_K' =
        (closedLoopA A B C A_K B_K C_K).reindex (Equiv.sumCongr (Equiv.refl n) eq)
          (Equiv.sumCongr (Equiv.refl n) eq) := by
      ext (i | i) (j | j)
      · rfl
      · simp only [closedLoopA_def, Matrix.fromBlocks_apply₁₂, Matrix.mul_apply,
          Matrix.reindex_apply, B', C_K']
        exact Equiv.sum_comp em.symm (fun l : m ↦ B i l * C_K l (eq.symm j))
      · simp [closedLoopA_def, B_K', Matrix.mul_apply]
      · simp [closedLoopA_def, A_K']
    rw [hre, isHurwitzStable_reindex_iff]
    exact hstab
  set r := Matrix.observabilityRank A_K' C_K'
  have hr : r ≤ d := by simpa [r, d] using Matrix.observabilityRank_le A_K' C_K'
  let e := Matrix.kalmanBlockEquiv hr
  obtain ⟨P, M₁, M₂, M₃, G₁, hP, hA, hC⟩ :=
    Matrix.exists_kalman_observable_decomposition A_K' C_K'
  have hobs : Matrix.IsObservable M₃ G₁ :=
    isObservable_quotient_of_kalman hr P A_K' C_K' M₁ M₂ M₃ G₁ hP hA hC
      (by simpa [r, d] using Matrix.finrank_unobservableSubmodule_eq_sub A_K' C_K')
  obtain ⟨L₃, hL₃⟩ := Matrix.isContinuousDetectable_iff.mp hobs.isContinuousDetectable
  have hP_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hP_mul' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  let S := P * A_K' * P⁻¹
  let B_S := P * B_K'
  let C_S := C_K' * P⁻¹
  let U : Matrix (n ⊕ Fin d) (n ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 0 P
  let Uinv : Matrix (n ⊕ Fin d) (n ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 0 P⁻¹
  have hUU' : Uinv * U = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [hP_mul, Matrix.fromBlocks_one]
  have hUcl : U * closedLoopA A B' C A_K' B_K' C_K' * Uinv = closedLoopA A B' C S B_S C_S := by
    rw [closedLoopA_def, closedLoopA_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [S, B_S, C_S, Matrix.mul_assoc]
  have hS_stab : (closedLoopA A B' C S B_S C_S).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff] at hstab' ⊢
    intro s hs
    have hchar : (closedLoopA A B' C S B_S C_S).charpoly =
        (closedLoopA A B' C A_K' B_K' C_K').charpoly := by
      rw [← hUcl, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU',
        Matrix.mul_one]
    rw [hchar] at hs
    exact hstab' s hs
  let φ : Fin (d - r) ⊕ (n ⊕ Fin r) ≃ n ⊕ Fin d :=
    (Equiv.sumComm (Fin (d - r)) (n ⊕ Fin r)).trans
      ((Equiv.sumAssoc n (Fin r) (Fin (d - r))).trans
        (Equiv.sumCongr (Equiv.refl n) ((Equiv.sumComm (Fin r) (Fin (d - r))).trans e)))
  have hperm_hurw :
      ((closedLoopA A B' C S B_S C_S).reindex φ.symm φ.symm).IsHurwitzStable :=
    (isHurwitzStable_reindex_iff φ.symm _).mpr hS_stab
  let M_perm := (closedLoopA A B' C S B_S C_S).reindex φ.symm φ.symm
  have hblock : M_perm =
      Matrix.fromBlocks M₁ M_perm.toBlocks₁₂ 0 M_perm.toBlocks₂₂ := by
    ext (i | (a | j)) (i' | (a' | j'))
    · have hi : φ (Sum.inl i) = Sum.inr (e (Sum.inl i)) := by simp [φ]
      have hi' : φ (Sum.inl i') = Sum.inr (e (Sum.inl i')) := by simp [φ]
      have hA_entry := congrFun (congrFun hA (Sum.inl i)) (Sum.inl i')
      dsimp only [M_perm]
      rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hi, hi',
        closedLoopA_def, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁]
      change S (e (Sum.inl i)) (e (Sum.inl i')) = M₁ i i'
      simpa [e, S, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁] using hA_entry
    · rfl
    · rfl
    · have hrow : φ (Sum.inr (Sum.inl a)) = Sum.inl a := by simp [φ]
      have hcol : φ (Sum.inl i') = Sum.inr (e (Sum.inl i')) := by simp [φ]
      dsimp only [M_perm]
      rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hrow, hcol,
        closedLoopA_def, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hC_entry : C_S l (e (Sum.inl i')) = 0 := by
        simpa [C_S, e] using congrFun (congrFun hC l) (Sum.inl i')
      exact mul_eq_zero.mpr (Or.inr hC_entry)
    · rfl
    · rfl
    · have hrow : φ (Sum.inr (Sum.inr j)) = Sum.inr (e (Sum.inr j)) := by simp [φ]
      have hcol : φ (Sum.inl i') = Sum.inr (e (Sum.inl i')) := by simp [φ]
      dsimp only [M_perm]
      rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, hrow, hcol,
        closedLoopA_def, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hA_entry := congrFun (congrFun hA (Sum.inr j)) (Sum.inl i')
      simpa [e, S, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁] using hA_entry
    · rfl
    · rfl
  have hM₁_hurw : M₁.IsHurwitzStable := by
    change M_perm.IsHurwitzStable at hperm_hurw
    rw [hblock] at hperm_hurw
    exact (isHurwitzStable_of_fromBlocks_zero₂₁ _ hperm_hurw).1
  let L_b : Matrix (Fin (d - r) ⊕ Fin r) (Fin k) ℝ := Matrix.fromRows 0 L₃
  let L' : Matrix (Fin d) (Fin k) ℝ := P⁻¹ * (L_b.reindex e (Equiv.refl (Fin k)))
  refine Matrix.isContinuousDetectable_iff.mpr ⟨L', ?_⟩
  have hconj : P * (A_K' + L' * C_K') * P⁻¹ = S + (L_b.reindex e (Equiv.refl (Fin k))) * C_S := by
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    dsimp only [L', C_S]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P⁻¹, hP_mul', Matrix.one_mul]
  have hchar_L : (A_K' + L' * C_K').charpoly =
      ((S + (L_b.reindex e (Equiv.refl (Fin k))) * C_S).reindex e.symm e.symm).charpoly := by
    rw [Matrix.charpoly_reindex, ← hconj, Matrix.mul_assoc P, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc _ P⁻¹ P, hP_mul, Matrix.mul_one]
  have hmat_b : (S + (L_b.reindex e (Equiv.refl (Fin k))) * C_S).reindex e.symm e.symm =
      Matrix.fromBlocks M₁ M₂ 0 (M₃ + L₃ * G₁) := by
    have h1 : S.reindex e.symm e.symm = Matrix.fromBlocks M₁ M₂ 0 M₃ := hA
    have h2 : C_S.reindex (Equiv.refl (Fin k)) e.symm = Matrix.fromCols 0 G₁ := hC
    have hadd : (S + (L_b.reindex e (Equiv.refl (Fin k))) * C_S).reindex e.symm e.symm =
        S.reindex e.symm e.symm +
          ((L_b.reindex e (Equiv.refl (Fin k))) * C_S).reindex e.symm e.symm := rfl
    rw [hadd, h1]
    have hmul : ((L_b.reindex e (Equiv.refl (Fin k))) * C_S).reindex e.symm e.symm =
        L_b * Matrix.fromCols 0 G₁ := by
      rw [← h2]
      ext i j
      simp [Matrix.mul_apply]
    rw [hmul]
    simp only [L_b, Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.fromBlocks_add]
    simp
  rw [Matrix.isHurwitzStable_iff, hchar_L, hmat_b]
  exact Matrix.isHurwitzStable_iff.mp (fromBlocks_zero₂₁_isHurwitzStable M₂ hM₁_hurw hL₃)

/-- If `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, then `(A_K, B_K)` is continuously
stabilizable. -/
theorem isContinuousStabilizable_ctrl_of_isInternallyStabilizing {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K) :
    A_K.IsContinuousStabilizable B_K := by
  rw [Matrix.isContinuousStabilizable_iff_isContinuousDetectable_transpose]
  have htr : IsInternallyStabilizing Aᵀ Cᵀ Bᵀ A_Kᵀ C_Kᵀ B_Kᵀ := by
    rw [isInternallyStabilizing_def, closedLoopA_def]
    simpa [closedLoopA_def, Matrix.fromBlocks_transpose, Matrix.transpose_mul] using hstab.transpose
  exact isContinuousDetectable_ctrl_of_isInternallyStabilizing htr

/-- If `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, then `(A, C)` is continuously
detectable. -/
theorem isContinuousDetectable_plant_of_isInternallyStabilizing {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K) :
    A.IsContinuousDetectable C := by
  have hswap : IsInternallyStabilizing A_K B_K C_K A B C := by
    rw [isInternallyStabilizing_def]
    have hre : closedLoopA A_K B_K C_K A B C =
        (closedLoopA A B C A_K B_K C_K).reindex (Equiv.sumComm n q) (Equiv.sumComm n q) := by
      ext (i | i) (j | j) <;> simp [closedLoopA_def]
    rw [hre, isHurwitzStable_reindex_iff]
    exact hstab
  exact isContinuousDetectable_ctrl_of_isInternallyStabilizing hswap

/-- If `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, then `(A, B)` is continuously
stabilizable. -/
theorem isContinuousStabilizable_plant_of_isInternallyStabilizing {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K) :
    A.IsContinuousStabilizable B := by
  have hswap : IsInternallyStabilizing A_K B_K C_K A B C := by
    rw [isInternallyStabilizing_def]
    have hre : closedLoopA A_K B_K C_K A B C =
        (closedLoopA A B C A_K B_K C_K).reindex (Equiv.sumComm n q) (Equiv.sumComm n q) := by
      ext (i | i) (j | j) <;> simp [closedLoopA_def]
    rw [hre, isHurwitzStable_reindex_iff]
    exact hstab
  exact isContinuousStabilizable_ctrl_of_isInternallyStabilizing hswap

end InternalStabilizability

/-! ### 2. Imaginary-Axis Characteristic Polynomial Regularity -/

section ImagRegularity

private lemma map_mul_rat_reg {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map (algebraMap ℝ (RatFunc ℝ)) =
      A.map (algebraMap ℝ (RatFunc ℝ)) * B.map (algebraMap ℝ (RatFunc ℝ)) := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma hasNoImagPole_map_real {a b : Type*} (X : Matrix a b ℝ) :
    HasNoImagPole (X.map (algebraMap ℝ (RatFunc ℝ))) := fun i j ω' ↦ by
  simp [RatFunc.algebraMap_eq_C]

/-- If `(A, B)` is continuously stabilizable, `(A, C)` is continuously detectable, and
`transferMatrix A B C` has no imaginary-axis poles, then `(A.charpoly.map ofRealHom).eval (I * ω)`
is nonzero for every `ω : ℝ`. -/
theorem eval_charpoly_imag_ne_zero_of_hasNoImagPole {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hstab : A.IsContinuousStabilizable B) (hdet : A.IsContinuousDetectable C)
    (hpole : HasNoImagPole (transferMatrix A B C)) (ω : ℝ) :
    (A.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := by
  classical
  obtain ⟨K_f, hKf⟩ := Matrix.isContinuousStabilizable_iff.mp hstab
  obtain ⟨L_o, hLo⟩ := Matrix.isContinuousDetectable_iff.mp hdet
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set s : RatFunc ℝ := RatFunc.X
  set M_A : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - A.map φ
  set M_F : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - (A + B * K_f).map φ
  set M_L : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - (A + L_o * C).map φ
  have hMA_u : IsUnit M_A := (Matrix.isUnit_iff_isUnit_det M_A).mpr (isUnit_X_smul_one_sub_det A)
  have hMF_u : IsUnit M_F :=
    (Matrix.isUnit_iff_isUnit_det M_F).mpr (isUnit_X_smul_one_sub_det (A + B * K_f))
  have hML_u : IsUnit M_L :=
    (Matrix.isUnit_iff_isUnit_det M_L).mpr (isUnit_X_smul_one_sub_det (A + L_o * C))
  have hMA_mul_left : M_A⁻¹ * M_A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)
  have hMA_mul_right : M_A * M_A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)
  have hML_mul_left : M_L⁻¹ * M_L = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hML_u)
  have hMF_mul_right : M_F * M_F⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMF_u)
  have hadd_rat (X Y : Matrix n n ℝ) : (X + Y).map φ = X.map φ + Y.map φ := by
    ext i j; simp [map_add]
  have hMF_diff : M_F = M_A - B.map φ * K_f.map φ := by
    dsimp only [M_F, M_A]; rw [hadd_rat, map_mul_rat_reg]; abel
  have hML_diff : M_L = M_A - L_o.map φ * C.map φ := by
    dsimp only [M_L, M_A]; rw [hadd_rat, map_mul_rat_reg]; abel
  have hAB : M_A⁻¹ * B.map φ =
      M_L⁻¹ * B.map φ - M_L⁻¹ * L_o.map φ * transferMatrix A B C := by
    have h1 : M_L * (M_A⁻¹ * B.map φ) = B.map φ - L_o.map φ * transferMatrix A B C := by
      calc M_L * (M_A⁻¹ * B.map φ)
          = (M_A - L_o.map φ * C.map φ) * (M_A⁻¹ * B.map φ) := by rw [hML_diff]
        _ = (M_A * M_A⁻¹) * B.map φ - L_o.map φ * (C.map φ * M_A⁻¹ * B.map φ) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = B.map φ - L_o.map φ * transferMatrix A B C := by
            rw [hMA_mul_right, Matrix.one_mul]; rfl
    calc M_A⁻¹ * B.map φ = (M_L⁻¹ * M_L) * (M_A⁻¹ * B.map φ) := by rw [hML_mul_left, Matrix.one_mul]
      _ = M_L⁻¹ * (M_L * (M_A⁻¹ * B.map φ)) := by rw [Matrix.mul_assoc]
      _ = M_L⁻¹ * (B.map φ - L_o.map φ * transferMatrix A B C) := by rw [h1]
      _ = M_L⁻¹ * B.map φ - M_L⁻¹ * L_o.map φ * transferMatrix A B C := by
          rw [Matrix.mul_sub, Matrix.mul_assoc]
  have hres : M_A⁻¹ = M_F⁻¹ -
      (M_L⁻¹ * B.map φ - M_L⁻¹ * L_o.map φ * transferMatrix A B C) * K_f.map φ * M_F⁻¹ := by
    have h1 : M_A⁻¹ * M_F = 1 - M_A⁻¹ * B.map φ * K_f.map φ := by
      calc M_A⁻¹ * M_F = M_A⁻¹ * (M_A - B.map φ * K_f.map φ) := by rw [hMF_diff]
        _ = M_A⁻¹ * M_A - M_A⁻¹ * (B.map φ * K_f.map φ) := by rw [Matrix.mul_sub]
        _ = 1 - M_A⁻¹ * B.map φ * K_f.map φ := by rw [hMA_mul_left, Matrix.mul_assoc]
    have h2 : M_A⁻¹ = M_F⁻¹ - M_A⁻¹ * B.map φ * K_f.map φ * M_F⁻¹ := by
      have hmul : (M_A⁻¹ * M_F) * M_F⁻¹ = (1 - M_A⁻¹ * B.map φ * K_f.map φ) * M_F⁻¹ :=
        congrArg (· * M_F⁻¹) h1
      rw [Matrix.mul_assoc, hMF_mul_right, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul] at hmul
      exact hmul
    rw [h2, hAB]
  have h1_map : (1 : Matrix n n ℝ).map φ = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite φ]
  have hMF_eq : transferMatrix (A + B * K_f) 1 1 = M_F⁻¹ := by
    rw [transferMatrix_def, h1_map, Matrix.one_mul, Matrix.mul_one]
  have hML_eq : transferMatrix (A + L_o * C) 1 1 = M_L⁻¹ := by
    rw [transferMatrix_def, h1_map, Matrix.one_mul, Matrix.mul_one]
  have hMF_im : HasNoImagPole M_F⁻¹ := by
    rw [← hMF_eq]
    exact (memRH2_transferMatrix_of_isHurwitzStable (A + B * K_f) 1 1 hKf).memRL2.2
  have hML_im : HasNoImagPole M_L⁻¹ := by
    rw [← hML_eq]
    exact (memRH2_transferMatrix_of_isHurwitzStable (A + L_o * C) 1 1 hLo).memRL2.2
  have hMA_inv_im : HasNoImagPole M_A⁻¹ := by
    rw [hres]
    exact hasNoImagPole_sub hMF_im (hasNoImagPole_mul (hasNoImagPole_mul
      (hasNoImagPole_sub (hasNoImagPole_mul hML_im (hasNoImagPole_map_real B))
        (hasNoImagPole_mul (hasNoImagPole_mul hML_im (hasNoImagPole_map_real L_o)) hpole))
      (hasNoImagPole_map_real K_f)) hMF_im)
  have hMA_im : HasNoImagPole M_A := fun i j ω' ↦ by
    by_cases hij : i = j
    · subst hij
      have heq : M_A i i = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (A i i)) := by
        dsimp only [M_A, φ, s]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.map_apply, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
        rfl
      rw [heq]
      exact evalEntry_denom_dvd
        ((RatFunc.denom_dvd one_ne_zero).2 ⟨Polynomial.X - Polynomial.C (A i i), by simp⟩)
        (by simp)
    · have heq : M_A i j = RatFunc.C (-A i j) := by
        simp [M_A, φ, hij, RatFunc.algebraMap_eq_C]
      rw [heq]; simp
  have hunit_lam := (evalTransfer_inv_eq hMA_u
    (fun i j ↦ hMA_im i j ω) (fun i j ↦ hMA_inv_im i j ω)).1
  have heval_MA : evalTransfer M_A (Complex.I * ω) =
      (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have heq : M_A i i = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (A i i)) := by
        dsimp only [M_A, φ, s]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.map_apply, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
        rfl
      rw [evalTransfer_apply, heq, evalEntry_algebraMap_poly]
      simp
    · have heq : M_A i j = RatFunc.C (-A i j) := by
        simp [M_A, φ, hij, RatFunc.algebraMap_eq_C]
      rw [evalTransfer_apply, heq, evalEntry_C]
      simp [hij]
  rw [heval_MA] at hunit_lam
  have hdet_eq : ((A.map Complex.ofRealHom).charpoly).eval (Complex.I * ω) =
      ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)).det := by
    rw [Matrix.charpoly]
    have h1 : (A.map Complex.ofRealHom).charmatrix.map (Polynomial.evalRingHom (Complex.I * ω)) =
        (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
    exact (RingHom.map_det (Polynomial.evalRingHom (Complex.I * ω))
      (A.map Complex.ofRealHom).charmatrix).trans (congrArg Matrix.det h1)
  rw [Matrix.charpoly_map] at hdet_eq
  rw [hdet_eq]
  exact isUnit_iff_ne_zero.mp hunit_lam

end ImagRegularity

end Papers.arxiv_2211_16291
