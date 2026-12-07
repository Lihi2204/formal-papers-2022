module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Geng, Shoumin Liu, Xumin Wang,
   "Characteristic polynomials and finitely dimensional representations of simple Lie Algebras",
   arXiv:2211.00979, https://arxiv.org/abs/2211.00979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.InnerAutomorphism

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Section 2 Classical Symplectic Conjugation and Killing Forms

Conjugation action `spConj` of `Matrix.symplecticGroup l ℂ` on
`LieAlgebra.Symplectic.sp l ℂ`, the proof that every such conjugation lies in
`TauCeti.intLieAlgebra ℂ (LieAlgebra.Symplectic.sp l ℂ)`, general exponential and
inner-automorphism helpers reused in `Papers/arxiv_2211_00979/Section2Orthogonal.lean`,
and nondegeneracy of the Killing forms of `sp l ℂ` (`∀ l`) and `so n ℂ` (`3 ≤ Fintype.card n`).

These supplement the `Matrix.SpecialLinearGroup n ℂ` instantiation in
`Papers/arxiv_2211_00979/Section2.lean` for Corollary 2.5(i) (`main.tex:527–531`).
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra
open scoped Matrix

/-! ### 1. General inner-automorphism, exponential, and Killing helpers -/

section Helpers

attribute [local instance 100] LieRing.ofAssociativeRing

theorem mem_intLieAlgebra_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂)
    {τ₁ : L₁ ≃ₗ⁅ℂ⁆ L₁} {τ₂ : L₂ ≃ₗ⁅ℂ⁆ L₂}
    (hconj : ∀ A : L₁, e (τ₁ A) = τ₂ (e A)) :
    let _ : LieAlgebra ℚ L₁ := TauCeti.ratLieAlgebra ℂ L₁
    let _ : LieAlgebra ℚ L₂ := TauCeti.ratLieAlgebra ℂ L₂
    LinearMap.GeneralLinearGroup.ofLinearEquiv τ₁.toLinearEquiv ∈ TauCeti.intLieAlgebra ℂ L₁ →
      LinearMap.GeneralLinearGroup.ofLinearEquiv τ₂.toLinearEquiv ∈ TauCeti.intLieAlgebra ℂ L₂ := by
  intro _ _ h₁
  have hτ₂ : τ₂ = e.symm.trans (τ₁.trans e) := by
    ext A
    simp only [LieEquiv.trans_apply]
    simpa using (hconj (e.symm A)).symm
  let Φ : LinearMap.GeneralLinearGroup ℂ L₁ →* LinearMap.GeneralLinearGroup ℂ L₂ :=
    { toFun := fun g ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv
        (e.symm.toLinearEquiv.trans (g.toLinearEquiv.trans e.toLinearEquiv))
      map_one' := by ext A; simp
      map_mul' := fun g₁ g₂ ↦ by ext A; simp [LinearEquiv.trans_apply] }
  have hle : TauCeti.intLieAlgebra ℂ L₁ ≤ (TauCeti.intLieAlgebra ℂ L₂).comap Φ := by
    rw [TauCeti.intLieAlgebra_le_iff]
    intro x hx
    have hex : IsNilpotent (LieAlgebra.ad ℂ L₂ (e x)) :=
      (e : L₁ →ₗ⁅ℂ⁆ L₂).isNilpotent_ad_of_surjective e.surjective hx
    have hEq : Φ (LinearMap.GeneralLinearGroup.ofLinearEquiv
          (TauCeti.expAd x hx.exists_pow_apply_eq_zero).toLinearEquiv) =
        LinearMap.GeneralLinearGroup.ofLinearEquiv
          (TauCeti.expAd (e x) hex.exists_pow_apply_eq_zero).toLinearEquiv := by
      ext A
      change (e : L₁ →ₗ⁅ℂ⁆ L₂)
          ((TauCeti.expAd x hx.exists_pow_apply_eq_zero) (e.symm A)) =
        TauCeti.expAd (e x) hex.exists_pow_apply_eq_zero A
      rw [LieHom.map_expAd (e : L₁ →ₗ⁅ℂ⁆ L₂) hx.exists_pow_apply_eq_zero
        hex.exists_pow_apply_eq_zero (e.symm A)]
      simp
    change Φ _ ∈ TauCeti.intLieAlgebra ℂ L₂
    rw [hEq]
    exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra (e x) hex
  have hΦτ : Φ (LinearMap.GeneralLinearGroup.ofLinearEquiv τ₁.toLinearEquiv) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv τ₂.toLinearEquiv := by
    ext A
    change e (τ₁ (e.symm A)) = τ₂ A
    rw [hτ₂]
    rfl
  rw [← hΦτ]
  exact hle h₁

theorem ad_isNilpotent_of_matrix_isNilpotent {m : Type*} [Fintype m] [DecidableEq m]
    (L : LieSubalgebra ℂ (Matrix m m ℂ)) {e : L} (he : IsNilpotent (e : Matrix m m ℂ)) :
    IsNilpotent (LieAlgebra.ad ℂ L e) := by
  obtain ⟨k, hk⟩ := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) he
  refine ⟨k, LinearMap.ext fun A ↦ Subtype.ext ?_⟩
  have hpow : ∀ (r : ℕ) (B : L),
      ((LieAlgebra.ad ℂ L e ^ r) B : Matrix m m ℂ) =
        (LieAlgebra.ad ℂ (Matrix m m ℂ) (e : Matrix m m ℂ) ^ r) (B : Matrix m m ℂ) := by
    intro r
    induction r with
    | zero => intro B; rfl
    | succ r ih =>
      intro B
      simp only [pow_succ', mul_apply_eq_comp]
      change ⁅e, (LieAlgebra.ad ℂ L e ^ r) B⁆.1 =
        (LieAlgebra.ad ℂ (Matrix m m ℂ) (e : Matrix m m ℂ))
          ((LieAlgebra.ad ℂ (Matrix m m ℂ) (e : Matrix m m ℂ) ^ r) (B : Matrix m m ℂ))
      rw [LieSubalgebra.coe_bracket, ih B, LieAlgebra.ad_apply]
  rw [hpow k A, hk, LinearMap.zero_apply]
  rfl

theorem mem_intLieAlgebra_of_lieSubalgebra_exp {m : Type*} [Fintype m] [DecidableEq m]
    (L : LieSubalgebra ℂ (Matrix m m ℂ)) {e : L} (he : IsNilpotent (e : Matrix m m ℂ))
    (τ : L ≃ₗ⁅ℂ⁆ L)
    (hτ : ∀ A : L, (τ A : Matrix m m ℂ) =
      IsNilpotent.exp (e : Matrix m m ℂ) * (A : Matrix m m ℂ) *
        IsNilpotent.exp (-(e : Matrix m m ℂ))) :
    let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra ℂ L
    LinearMap.GeneralLinearGroup.ofLinearEquiv τ.toLinearEquiv ∈ TauCeti.intLieAlgebra ℂ L := by
  intro _
  have had : IsNilpotent (LieAlgebra.ad ℂ L e) := ad_isNilpotent_of_matrix_isNilpotent L he
  have hAmb := LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) he
  have hEq : τ = TauCeti.expAd e had.exists_pow_apply_eq_zero := by
    refine LieEquiv.ext fun A ↦ Subtype.ext ?_
    rw [hτ A]
    have hmap := LieHom.map_expAd L.incl had.exists_pow_apply_eq_zero
      hAmb.exists_pow_apply_eq_zero A
    change _ = (L.incl (TauCeti.expAd e had.exists_pow_apply_eq_zero A) : Matrix m m ℂ)
    rw [hmap]
    exact (TauCeti.expAd_apply_eq_exp_mul_exp_neg (K := ℂ) he).symm
  rw [hEq]
  exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra e had

theorem exp_sq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℂ} (hX : X * X = 0) :
    IsNilpotent.exp X = 1 + X := by
  have h2 : X ^ 2 = 0 := by simpa [sq] using hX
  rw [IsNilpotent.exp_eq_sum h2, Finset.sum_range_succ, Finset.sum_range_one]
  simp

theorem exp_cube_zero {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℂ} (hX : X * X * X = 0) :
    IsNilpotent.exp X = 1 + X + (2⁻¹ : ℂ) • (X * X) := by
  have h3 : X ^ 3 = 0 := by simpa [pow_succ, mul_assoc] using hX
  rw [IsNilpotent.exp_eq_sum h3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat, pow_two]
  ext i j
  simp [Rat.smul_def]

theorem exists_sq_eq_complex (d : ℂ) : ∃ r : ℂ, r * r = d := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C d)
    (by rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]; norm_num)
  refine ⟨r, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  simpa [sq] using hr

private theorem mem_sp_iff_transpose_mul_J_add {l : Type*} [DecidableEq l] [Fintype l]
    {A : Matrix (l ⊕ l) (l ⊕ l) ℂ} :
    A ∈ LieAlgebra.Symplectic.sp l ℂ ↔ Aᵀ * Matrix.J l ℂ + Matrix.J l ℂ * A = 0 := by
  change A ∈ skewAdjointMatricesSubmodule (Matrix.J l ℂ) ↔ _
  rw [mem_skewAdjointMatricesSubmodule]
  change Aᵀ * Matrix.J l ℂ = Matrix.J l ℂ * (-A) ↔ _
  rw [Matrix.mul_neg, add_eq_zero_iff_eq_neg]

private theorem mem_sp_iff_mul_J_add {l : Type*} [DecidableEq l] [Fintype l]
    {A : Matrix (l ⊕ l) (l ⊕ l) ℂ} :
    A ∈ LieAlgebra.Symplectic.sp l ℂ ↔ A * Matrix.J l ℂ + Matrix.J l ℂ * Aᵀ = 0 := by
  rw [mem_sp_iff_transpose_mul_J_add]
  constructor
  · intro h
    have h1 := congrArg (fun M ↦ Matrix.J l ℂ * M * Matrix.J l ℂ) h
    have h1' : (Matrix.J l ℂ * Aᵀ) * (Matrix.J l ℂ * Matrix.J l ℂ) +
        (Matrix.J l ℂ * Matrix.J l ℂ) * (A * Matrix.J l ℂ) = 0 := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_assoc] using h1
    rw [Matrix.J_squared] at h1'
    simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at h1'
    linear_combination (norm := abel) -h1'
  · intro h
    have h1 := congrArg (fun M ↦ Matrix.J l ℂ * M * Matrix.J l ℂ) h
    have h1' : (Matrix.J l ℂ * A) * (Matrix.J l ℂ * Matrix.J l ℂ) +
        (Matrix.J l ℂ * Matrix.J l ℂ) * (Aᵀ * Matrix.J l ℂ) = 0 := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.mul_assoc] using h1
    rw [Matrix.J_squared] at h1'
    simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at h1'
    linear_combination (norm := abel) -h1'

private theorem vecMulVec_J_mulVec_mul_J {l : Type*} [DecidableEq l] [Fintype l]
    (a b : l ⊕ l → ℂ) :
    Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ b) * Matrix.J l ℂ = Matrix.vecMulVec a b := by
  ext i k
  have h1 : (Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ b) * Matrix.J l ℂ) i k =
      a i * ((Matrix.J l ℂ *ᵥ b) ᵥ* Matrix.J l ℂ) k := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
  rw [h1, ← Matrix.mulVec_transpose, Matrix.J_transpose, Matrix.neg_mulVec, Matrix.mulVec_mulVec,
    Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  rfl

private theorem J_mul_vecMulVec_J_mulVec_transpose {l : Type*} [DecidableEq l] [Fintype l]
    (a b : l ⊕ l → ℂ) :
    Matrix.J l ℂ * (Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ b))ᵀ = -Matrix.vecMulVec b a := by
  rw [Matrix.transpose_vecMulVec]
  ext i j
  have h1 : (Matrix.J l ℂ * Matrix.vecMulVec (Matrix.J l ℂ *ᵥ b) a) i j =
      (Matrix.J l ℂ *ᵥ (Matrix.J l ℂ *ᵥ b)) i * a j := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec,
    Pi.neg_apply, neg_mul]
  rfl

private theorem symmetric_vecMulVec_J_mem_sp {l : Type*} [DecidableEq l] [Fintype l]
    (a b : l ⊕ l → ℂ) :
    Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ b) + Matrix.vecMulVec b (Matrix.J l ℂ *ᵥ a) ∈
      LieAlgebra.Symplectic.sp l ℂ := by
  rw [mem_sp_iff_mul_J_add, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add,
    vecMulVec_J_mulVec_mul_J, vecMulVec_J_mulVec_mul_J,
    J_mul_vecMulVec_J_mulVec_transpose, J_mul_vecMulVec_J_mulVec_transpose]
  abel

private theorem trace_sp_eq_zero {l : Type*} [DecidableEq l] [Fintype l]
    {A : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hA : A ∈ LieAlgebra.Symplectic.sp l ℂ) :
    A.trace = 0 := by
  have h : Aᵀ * Matrix.J l ℂ + Matrix.J l ℂ * A = 0 := mem_sp_iff_transpose_mul_J_add.mp hA
  have hconj : A = Matrix.J l ℂ * Aᵀ * Matrix.J l ℂ := by
    have h' : Matrix.J l ℂ * A = -(Aᵀ * Matrix.J l ℂ) := eq_neg_of_add_eq_zero_right h
    calc A = (-1 : Matrix (l ⊕ l) (l ⊕ l) ℂ) * (-A) := by simp
      _ = (Matrix.J l ℂ * Matrix.J l ℂ) * (-A) := by rw [Matrix.J_squared]
      _ = -(Matrix.J l ℂ * (Matrix.J l ℂ * A)) := by simp [Matrix.mul_assoc]
      _ = -(Matrix.J l ℂ * (-(Aᵀ * Matrix.J l ℂ))) := by rw [h']
      _ = Matrix.J l ℂ * Aᵀ * Matrix.J l ℂ := by simp [Matrix.mul_assoc]
  have htr : A.trace = (Matrix.J l ℂ * Aᵀ * Matrix.J l ℂ).trace := congrArg Matrix.trace hconj
  rw [Matrix.trace_mul_cycle, Matrix.J_squared, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg,
    Matrix.trace_transpose] at htr
  have h2 : (2 : ℂ) * A.trace = 0 := by linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `LieAlgebra.Symplectic.sp l ℂ` has nondegenerate Killing form for every finite `l`. -/
theorem isKilling_sp (l : Type*) [DecidableEq l] [Fintype l] :
    LieAlgebra.IsKilling ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
  cases isEmpty_or_nonempty l
  · have : Subsingleton (LieAlgebra.Symplectic.sp l ℂ) :=
      ⟨fun _ _ ↦ Subtype.ext <| Matrix.ext fun i _ ↦ isEmptyElim i⟩
    infer_instance
  · have htriv : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
      have : Nontrivial (l ⊕ l → ℂ) := by
        obtain ⟨i₀⟩ := ‹Nonempty l›
        exact ⟨⟨Pi.single (Sum.inl i₀) 1, 0, by simp⟩⟩
      have : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) := by
        refine LieModule.IsIrreducible.mk fun N hbot ↦ ?_
        have hbotS : (N : Submodule ℂ (l ⊕ l → ℂ)) ≠ ⊥ := by
          intro h
          apply hbot
          ext x
          exact (congrArg (x ∈ ·) h).to_iff
        obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbotS
        have hmem : ∀ A : Matrix (l ⊕ l) (l ⊕ l) ℂ, A ∈ LieAlgebra.Symplectic.sp l ℂ →
            A *ᵥ v ∈ N := fun A hA ↦ by
          have h := N.lie_mem (x := ⟨A, hA⟩) hvN
          rwa [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply] at h
        have hJv : Matrix.J l ℂ *ᵥ v ≠ 0 := fun h0 ↦ hv0 <| by
          calc v = -(-v) := (neg_neg v).symm
            _ = -(Matrix.J l ℂ *ᵥ (Matrix.J l ℂ *ᵥ v)) := by
                rw [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]
            _ = 0 := by rw [h0, Matrix.mulVec_zero, neg_zero]
        obtain ⟨p, hp⟩ := Function.ne_iff.mp hJv
        let a : l ⊕ l → ℂ := Pi.single p (((Matrix.J l ℂ *ᵥ v) p)⁻¹)
        have ha : (Matrix.J l ℂ *ᵥ v) ⬝ᵥ a = 1 := by
          rw [dotProduct_comm, single_dotProduct, inv_mul_cancel₀ hp]
        have hdot : (Matrix.J l ℂ *ᵥ a) ⬝ᵥ v = -1 := by
          calc (Matrix.J l ℂ *ᵥ a) ⬝ᵥ v
              = (a ᵥ* (Matrix.J l ℂ)ᵀ) ⬝ᵥ v := by
                rw [Matrix.vecMul_transpose]
            _ = a ⬝ᵥ ((Matrix.J l ℂ)ᵀ *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
            _ = -((Matrix.J l ℂ *ᵥ v) ⬝ᵥ a) := by
                rw [Matrix.J_transpose, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm]
            _ = -1 := by rw [ha]
        have ha_mem : (-2 : ℂ) • a ∈ N := by
          have h := hmem _ (symmetric_vecMulVec_J_mem_sp a a)
          have hvec : (Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ a) +
              Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ a)) *ᵥ v = (-2 : ℂ) • a := by
            rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hdot,
              neg_one_smul, ← neg_add, ← two_smul ℂ a, neg_smul]
          rwa [hvec] at h
        have haN : a ∈ N := by
          have h := N.smul_mem (-2⁻¹ : ℂ) ha_mem
          simpa [smul_smul] using h
        rw [eq_top_iff]
        intro w _
        have hw := hmem _ (symmetric_vecMulVec_J_mem_sp a w)
        have hvec : (Matrix.vecMulVec a (Matrix.J l ℂ *ᵥ w) +
            Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ a)) *ᵥ v =
            ((Matrix.J l ℂ *ᵥ w) ⬝ᵥ v) • a - w := by
          rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec,
            op_smul_eq_smul, op_smul_eq_smul, hdot, neg_one_smul, ← sub_eq_add_neg]
        rw [hvec] at hw
        simpa using N.sub_mem (N.smul_mem ((Matrix.J l ℂ *ᵥ w) ⬝ᵥ v) haN) hw
      have : LieModule.IsFaithful ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) :=
        ⟨fun {x y} hxy ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
          have h := congrFun (congrFun (congrArg DFunLike.coe hxy) (Pi.single j 1)) i
          simpa [Matrix.mulVec_single, mul_one] using h⟩
      refine LieAlgebra.hasTrivialRadical_of_isIrreducible_of_isFaithful ℂ
        (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) fun x ↦ ?_
      have hlin : LieModule.toEnd ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) x =
          Matrix.toLin' (x : Matrix (l ⊕ l) (l ⊕ l) ℂ) := by
        ext v i
        rfl
      rw [hlin, Matrix.trace_toLin'_eq]
      exact trace_sp_eq_zero x.2
    exact inferInstance

private theorem soGen_mem_so {n : Type*} [DecidableEq n] [Fintype n] (u v : n → ℂ) :
    Matrix.vecMulVec u v - Matrix.vecMulVec v u ∈ LieAlgebra.Orthogonal.so n ℂ := by
  rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_sub, Matrix.transpose_vecMulVec,
    Matrix.transpose_vecMulVec]
  abel

/-- `LieAlgebra.Orthogonal.so n ℂ` has nondegenerate Killing form whenever `3 ≤ Fintype.card n`. -/
theorem isKilling_so {n : Type*} [DecidableEq n] [Fintype n] (hn : 3 ≤ Fintype.card n) :
    LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
  have htriv : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
    have hne : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    have : Nontrivial (n → ℂ) := ⟨⟨Pi.single hne.some 1, 0, by simp⟩⟩
    have : LieModule.IsIrreducible ℂ (LieAlgebra.Orthogonal.so n ℂ) (n → ℂ) := by
      refine LieModule.IsIrreducible.mk fun N hbot ↦ ?_
      have hbotS : (N : Submodule ℂ (n → ℂ)) ≠ ⊥ := by
        intro h
        apply hbot
        ext x
        exact (congrArg (x ∈ ·) h).to_iff
      obtain ⟨v, hvN, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbotS
      have hperp_le_of : ∀ y ∈ N, y ≠ 0 → ∀ u : n → ℂ, u ⬝ᵥ y = 0 → u ∈ N := by
        intro y hy hy0 u huy
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hy0
        let z : n → ℂ := Pi.single k (y k)⁻¹
        have hzy : z ⬝ᵥ y = 1 := by simp [z, single_dotProduct, inv_mul_cancel₀ hk]
        have h := N.lie_mem
          (x := ⟨Matrix.vecMulVec u z - Matrix.vecMulVec z u, soGen_mem_so u z⟩) hy
        simpa [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply, Matrix.sub_mulVec,
          Matrix.vecMulVec_mulVec, hzy, huy] using h
      by_cases hnot_perp : ∀ z ∈ N, z ⬝ᵥ v = 0
      · exfalso
        let φ : (n → ℂ) →ₗ[ℂ] ℂ :=
          { toFun := fun u ↦ u ⬝ᵥ v
            map_add' := fun a b ↦ add_dotProduct a b v
            map_smul' := fun c a ↦ smul_dotProduct c a v }
        have hker_rk : 2 ≤ Module.finrank ℂ (LinearMap.ker φ) := by
          have hrk := LinearMap.finrank_range_add_finrank_ker φ
          have hrg : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
            calc Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ ℂ :=
                  Submodule.finrank_le _
              _ = 1 := by simp
          have hdom : Module.finrank ℂ (n → ℂ) = Fintype.card n := by simp
          omega
        have hex_sub : ∀ y ∈ LinearMap.ker φ, ∃ c : ℂ, y = c • v := by
          intro y hy
          by_cases hy0 : y = 0
          · exact ⟨0, by simp [hy0]⟩
          · have hyN : y ∈ N := hperp_le_of v hvN hv0 y (LinearMap.mem_ker.mp hy)
            obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hy0
            let w₀ : n → ℂ := Pi.single k₀ (y k₀)⁻¹
            have hw₀y : w₀ ⬝ᵥ y = 1 := by simp [w₀, single_dotProduct, inv_mul_cancel₀ hk₀]
            have hw₀v : w₀ ⬝ᵥ v ≠ 0 := by
              intro h0
              apply hv0
              ext k
              have hpk : Pi.single k (1 : ℂ) - (Pi.single k (1 : ℂ) ⬝ᵥ y) • w₀ ∈ N :=
                hperp_le_of y hyN hy0 _ (by simp [sub_dotProduct, smul_dotProduct, hw₀y])
              have horth := hnot_perp _ hpk
              simpa [sub_dotProduct, smul_dotProduct, h0] using horth
            refine ⟨(w₀ ⬝ᵥ v)⁻¹, ?_⟩
            have hv_eq : v = (w₀ ⬝ᵥ v) • y := by
              ext k
              have hpk : Pi.single k (1 : ℂ) - (Pi.single k (1 : ℂ) ⬝ᵥ y) • w₀ ∈ N :=
                hperp_le_of y hyN hy0 _ (by simp [sub_dotProduct, smul_dotProduct, hw₀y])
              have horth := hnot_perp _ hpk
              simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul,
                sub_eq_zero] at horth
              calc v k = y k * (w₀ ⬝ᵥ v) := horth
                _ = ((w₀ ⬝ᵥ v) • y) k := by simp [mul_comm]
            calc y = ((w₀ ⬝ᵥ v)⁻¹ * (w₀ ⬝ᵥ v)) • y := by rw [inv_mul_cancel₀ hw₀v, one_smul]
              _ = (w₀ ⬝ᵥ v)⁻¹ • ((w₀ ⬝ᵥ v) • y) := by rw [smul_smul]
              _ = (w₀ ⬝ᵥ v)⁻¹ • v := by rw [← hv_eq]
        have hker_le_one : Module.finrank ℂ (LinearMap.ker φ) ≤ 1 := by
          have hle : LinearMap.ker φ ≤ Submodule.span ℂ {v} := fun y hy ↦ by
            obtain ⟨c, rfl⟩ := hex_sub y hy
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
          calc Module.finrank ℂ (LinearMap.ker φ) ≤ Module.finrank ℂ (Submodule.span ℂ {v}) :=
                Submodule.finrank_mono hle
            _ ≤ 1 := by rw [finrank_span_singleton hv0]
        omega
      · push Not at hnot_perp
        obtain ⟨z, hz, hzv⟩ := hnot_perp
        rw [eq_top_iff]
        intro w _
        have hw_perp : w - ((w ⬝ᵥ v) * (z ⬝ᵥ v)⁻¹) • z ∈ N := by
          apply hperp_le_of v hvN hv0
          simp [sub_dotProduct, smul_dotProduct, mul_assoc, inv_mul_cancel₀ hzv]
        simpa using N.add_mem hw_perp (N.smul_mem ((w ⬝ᵥ v) * (z ⬝ᵥ v)⁻¹) hz)
    have : LieModule.IsFaithful ℂ (LieAlgebra.Orthogonal.so n ℂ) (n → ℂ) :=
      ⟨fun {x y} hxy ↦ Subtype.ext <| Matrix.ext fun i j ↦ by
        have h := congrFun (congrFun (congrArg DFunLike.coe hxy) (Pi.single j 1)) i
        simpa [Matrix.mulVec_single, mul_one] using h⟩
    refine LieAlgebra.hasTrivialRadical_of_isIrreducible_of_isFaithful ℂ
      (LieAlgebra.Orthogonal.so n ℂ) (n → ℂ) fun x ↦ ?_
    have hlin : LieModule.toEnd ℂ (LieAlgebra.Orthogonal.so n ℂ) (n → ℂ) x =
        Matrix.toLin' (x : Matrix n n ℂ) := by
      ext v i
      rfl
    rw [hlin, Matrix.trace_toLin'_eq]
    have hxT : (x : Matrix n n ℂ)ᵀ = -(x : Matrix n n ℂ) :=
      (LieAlgebra.Orthogonal.mem_so n ℂ x.1).mp x.2
    have htr : (x : Matrix n n ℂ).trace = -(x : Matrix n n ℂ).trace := by
      calc (x : Matrix n n ℂ).trace = (x : Matrix n n ℂ)ᵀ.trace := (Matrix.trace_transpose _).symm
        _ = -(x : Matrix n n ℂ).trace := by rw [hxT, Matrix.trace_neg]
    have h2 : (2 : ℂ) * (x : Matrix n n ℂ).trace = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact inferInstance

end Helpers

/-! ### 2. Symplectic conjugation `Sp(2n, ℂ)` on `sp n ℂ` -/

section SymplecticConj

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev SpMat (l : Type*) := Matrix (l ⊕ l) (l ⊕ l) ℂ

private theorem spGroup_inv_mul_coe {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix.symplecticGroup l ℂ) :
    ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * (x : SpMat l) = 1 :=
  congrArg Subtype.val (inv_mul_cancel x)

private theorem spGroup_mul_inv_coe {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix.symplecticGroup l ℂ) :
    (x : SpMat l) * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) = 1 :=
  congrArg Subtype.val (mul_inv_cancel x)

private theorem sp_conj_mem {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix.symplecticGroup l ℂ) {A : SpMat l} (hA : A ∈ LieAlgebra.Symplectic.sp l ℂ) :
    (x : SpMat l) * A * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) ∈
      LieAlgebra.Symplectic.sp l ℂ := by
  rw [mem_sp_iff_mul_J_add] at hA ⊢
  have hinv_coe : ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) =
      (-Matrix.J l ℂ) * (x : SpMat l)ᵀ * Matrix.J l ℂ :=
    SymplecticGroup.coe_inv x
  have hxinv_J : ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * Matrix.J l ℂ =
      Matrix.J l ℂ * (x : SpMat l)ᵀ := by
    calc ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * Matrix.J l ℂ
        = ((-Matrix.J l ℂ) * (x : SpMat l)ᵀ * Matrix.J l ℂ) * Matrix.J l ℂ := by rw [hinv_coe]
      _ = (-Matrix.J l ℂ) * (x : SpMat l)ᵀ * (Matrix.J l ℂ * Matrix.J l ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.J l ℂ * (x : SpMat l)ᵀ := by rw [Matrix.J_squared]; simp
  have hJ_xinvT : Matrix.J l ℂ * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l)ᵀ =
      (x : SpMat l) * Matrix.J l ℂ := by
    calc Matrix.J l ℂ * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l)ᵀ
        = Matrix.J l ℂ * ((-Matrix.J l ℂ) * (x : SpMat l)ᵀ * Matrix.J l ℂ)ᵀ := by rw [hinv_coe]
      _ = -(Matrix.J l ℂ * Matrix.J l ℂ) * (x : SpMat l) * Matrix.J l ℂ := by
          simp [Matrix.transpose_mul, Matrix.J_transpose, Matrix.mul_assoc]
      _ = (x : SpMat l) * Matrix.J l ℂ := by rw [Matrix.J_squared]; simp
  calc (x : SpMat l) * A * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * Matrix.J l ℂ +
        Matrix.J l ℂ * ((x : SpMat l) * A * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l))ᵀ
      = (x : SpMat l) * A * (Matrix.J l ℂ * (x : SpMat l)ᵀ) +
          (Matrix.J l ℂ * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l)ᵀ) * Aᵀ *
            (x : SpMat l)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc, hxinv_J]
    _ = (x : SpMat l) * (A * Matrix.J l ℂ + Matrix.J l ℂ * Aᵀ) * (x : SpMat l)ᵀ := by
          rw [hJ_xinvT]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]

/-- Conjugation action `Ad x : A ↦ x A x⁻¹` of an element `x : Matrix.symplecticGroup l ℂ`
on the symplectic Lie algebra `LieAlgebra.Symplectic.sp l ℂ`. -/
noncomputable def spConj {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix.symplecticGroup l ℂ) :
    LieAlgebra.Symplectic.sp l ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp l ℂ where
  toFun A :=
    ⟨(x : SpMat l) * A.1 * ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l), sp_conj_mem x A.2⟩
  map_add' A B := by ext; simp [mul_add, add_mul]
  map_smul' c A := by ext; simp
  map_lie' {A B} := by
    ext
    have hinv (M : SpMat l) :
        ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * ((x : SpMat l) * M) = M := by
      rw [← Matrix.mul_assoc, spGroup_inv_mul_coe, one_mul]
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_assoc, mul_sub, sub_mul, hinv]
  invFun A :=
    ⟨((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * A.1 * (x : SpMat l), by
      simpa using sp_conj_mem x⁻¹ A.2⟩
  left_inv A := by
    ext
    simp only [Matrix.mul_assoc, spGroup_inv_mul_coe, mul_one]
    simp only [← Matrix.mul_assoc, spGroup_inv_mul_coe, one_mul]
  right_inv A := by
    ext
    simp only [Matrix.mul_assoc, spGroup_mul_inv_coe, mul_one]
    simp only [← Matrix.mul_assoc, spGroup_mul_inv_coe, one_mul]

@[simp]
theorem spConj_apply {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix.symplecticGroup l ℂ) (A : LieAlgebra.Symplectic.sp l ℂ) :
    (spConj x A : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      (x : Matrix (l ⊕ l) (l ⊕ l) ℂ) * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) *
        ((x⁻¹ : Matrix.symplecticGroup l ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) := by
  rfl

@[simp]
theorem spConj_one {l : Type*} [DecidableEq l] [Fintype l] :
    spConj (1 : Matrix.symplecticGroup l ℂ) = LieEquiv.refl := by
  ext A
  simp [spConj_apply]

@[simp]
theorem spConj_mul {l : Type*} [DecidableEq l] [Fintype l]
    (x y : Matrix.symplecticGroup l ℂ) :
    spConj (x * y) = (spConj y).trans (spConj x) := by
  ext A
  simp [spConj_apply, Matrix.mul_assoc]

private def sympForm {l : Type*} [DecidableEq l] [Fintype l] (u v : l ⊕ l → ℂ) : ℂ :=
  u ⬝ᵥ (Matrix.J l ℂ *ᵥ v)

private theorem sympForm_self {l : Type*} [DecidableEq l] [Fintype l] (u : l ⊕ l → ℂ) :
    sympForm u u = 0 := by
  have h : sympForm u u = -sympForm u u := by
    calc sympForm u u = u ⬝ᵥ (Matrix.J l ℂ *ᵥ u) := rfl
      _ = (u ᵥ* Matrix.J l ℂ) ⬝ᵥ u := Matrix.dotProduct_mulVec _ _ _
      _ = ((Matrix.J l ℂ)ᵀ *ᵥ u) ⬝ᵥ u := by rw [Matrix.mulVec_transpose]
      _ = -((Matrix.J l ℂ *ᵥ u) ⬝ᵥ u) := by
          rw [Matrix.J_transpose, Matrix.neg_mulVec, neg_dotProduct]
      _ = -(u ⬝ᵥ (Matrix.J l ℂ *ᵥ u)) := by rw [dotProduct_comm]
      _ = -sympForm u u := rfl
  have h2 : (2 : ℂ) * sympForm u u = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem sympForm_antisymm {l : Type*} [DecidableEq l] [Fintype l] (u v : l ⊕ l → ℂ) :
    sympForm u v = -sympForm v u := by
  calc sympForm u v = (u ᵥ* Matrix.J l ℂ) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
    _ = ((Matrix.J l ℂ)ᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = -((Matrix.J l ℂ *ᵥ u) ⬝ᵥ v) := by rw [Matrix.J_transpose, Matrix.neg_mulVec, neg_dotProduct]
    _ = -(v ⬝ᵥ (Matrix.J l ℂ *ᵥ u)) := by rw [dotProduct_comm]
    _ = -sympForm v u := rfl

private theorem sympForm_add_right {l : Type*} [DecidableEq l] [Fintype l] (u v w : l ⊕ l → ℂ) :
    sympForm u (v + w) = sympForm u v + sympForm u w := by
  simp [sympForm, Matrix.mulVec_add, dotProduct_add]

private theorem sympForm_sub_right {l : Type*} [DecidableEq l] [Fintype l] (u v w : l ⊕ l → ℂ) :
    sympForm u (v - w) = sympForm u v - sympForm u w := by
  simp [sympForm, Matrix.mulVec_sub, dotProduct_sub]

private theorem sympForm_add_left {l : Type*} [DecidableEq l] [Fintype l] (u v w : l ⊕ l → ℂ) :
    sympForm (u + v) w = sympForm u w + sympForm v w := by
  simp [sympForm, add_dotProduct]

private def spTransvectionMat {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) : SpMat l :=
  1 + c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)

private theorem spTransvection_sq_zero {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) :
    (c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) *
      (c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) = 0 := by
  ext i j
  have hw : (Matrix.J l ℂ *ᵥ w) ⬝ᵥ w = 0 := by
    rw [dotProduct_comm]
    exact sympForm_self w
  have hmul : (Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w) *
      Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) i j = 0 := by
    calc (Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w) * Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) i j
        = w i * ((Matrix.J l ℂ *ᵥ w) ⬝ᵥ w) * (Matrix.J l ℂ *ᵥ w) j := by
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hw, mul_zero, zero_mul]
  simp [hmul]

private theorem spTransvectionMat_mem {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) :
    spTransvectionMat w c ∈ Matrix.symplecticGroup l ℂ := by
  rw [SymplecticGroup.mem_iff]
  set X := c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)
  have hXmem : X ∈ LieAlgebra.Symplectic.sp l ℂ := by
    have h := (LieAlgebra.Symplectic.sp l ℂ).smul_mem (c * (2⁻¹ : ℂ))
      (symmetric_vecMulVec_J_mem_sp w w)
    have hEq : (c * (2⁻¹ : ℂ)) • (Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w) +
        Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) = X := by
      rw [← two_smul ℂ, smul_smul]
      simp [X]
    simpa [hEq] using h
  have hXJ : X * Matrix.J l ℂ + Matrix.J l ℂ * Xᵀ = 0 := mem_sp_iff_mul_J_add.mp hXmem
  have hXJX : X * Matrix.J l ℂ * Xᵀ = 0 := by
    have hdot : (Matrix.J l ℂ *ᵥ w) ⬝ᵥ (Matrix.J l ℂ *ᵥ (Matrix.J l ℂ *ᵥ w)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec,
        dotProduct_neg, dotProduct_comm]
      simpa [sympForm] using neg_eq_zero.mpr (sympForm_self w)
    ext i j
    simp only [X, Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    have hmul : (Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w) *
        (Matrix.J l ℂ * Matrix.vecMulVec (Matrix.J l ℂ *ᵥ w) w)) i j =
        w i * ((Matrix.J l ℂ *ᵥ w) ⬝ᵥ (Matrix.J l ℂ *ᵥ (Matrix.J l ℂ *ᵥ w))) * w j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [Matrix.mul_assoc, hmul, hdot]
    ring
  calc (1 + X) * Matrix.J l ℂ * (1 + X)ᵀ
      = Matrix.J l ℂ + (X * Matrix.J l ℂ + Matrix.J l ℂ * Xᵀ) + X * Matrix.J l ℂ * Xᵀ := by
        simp only [add_mul, one_mul, Matrix.transpose_add, Matrix.transpose_one, mul_add, mul_one]
        abel
    _ = Matrix.J l ℂ := by rw [hXJ, hXJX, add_zero, add_zero]

private def spTransvection {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) : Matrix.symplecticGroup l ℂ :=
  ⟨spTransvectionMat w c, spTransvectionMat_mem w c⟩

private theorem spTransvection_inv {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) :
    (spTransvection w c)⁻¹ = spTransvection w (-c) := by
  have hmul : spTransvectionMat w c * spTransvectionMat w (-c) = 1 := by
    dsimp [spTransvectionMat]
    have hsq := spTransvection_sq_zero w c
    simp only [add_mul, mul_add, one_mul, mul_one, neg_smul]
    have h0 : (c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) *
        (-(c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w))) = 0 := by
      rw [Matrix.mul_neg, hsq, neg_zero]
    rw [h0]
    abel
  have hr : spTransvection w c * spTransvection w (-c) = 1 := Subtype.ext hmul
  exact inv_eq_of_mul_eq_one_right hr

private theorem spTransvection_mulVec {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) (v : l ⊕ l → ℂ) :
    (spTransvection w c : SpMat l) *ᵥ v = v + (c * sympForm v w) • w := by
  change (1 + c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) *ᵥ v = _
  ext i
  simp [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    sympForm, dotProduct_comm, mul_assoc]

private theorem spConj_transvection_mem_intLieAlgebra {l : Type*} [DecidableEq l] [Fintype l]
    (w : l ⊕ l → ℂ) (c : ℂ) :
    let _ : LieAlgebra ℚ (LieAlgebra.Symplectic.sp l ℂ) := TauCeti.ratLieAlgebra ℂ _
    LinearMap.GeneralLinearGroup.ofLinearEquiv (spConj (spTransvection w c)).toLinearEquiv ∈
      TauCeti.intLieAlgebra ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
  intro _
  set X : SpMat l := c • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)
  have hXmem : X ∈ LieAlgebra.Symplectic.sp l ℂ := by
    have h := (LieAlgebra.Symplectic.sp l ℂ).smul_mem (c * (2⁻¹ : ℂ))
      (symmetric_vecMulVec_J_mem_sp w w)
    have hEq : (c * (2⁻¹ : ℂ)) • (Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w) +
        Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) = X := by
      rw [← two_smul ℂ, smul_smul]
      simp [X]
    simpa [hEq] using h
  have hX2 : X * X = 0 := spTransvection_sq_zero w c
  have hXnil : IsNilpotent X := ⟨2, by simpa [sq] using hX2⟩
  refine mem_intLieAlgebra_of_lieSubalgebra_exp (LieAlgebra.Symplectic.sp l ℂ)
    (e := ⟨X, hXmem⟩) hXnil (spConj (spTransvection w c)) fun A ↦ ?_
  rw [spConj_apply, spTransvection_inv]
  change (1 + X) * A.1 * (1 + (-c) • Matrix.vecMulVec w (Matrix.J l ℂ *ᵥ w)) = _
  rw [exp_sq_zero hX2, exp_sq_zero (by simpa [neg_mul, mul_neg] using hX2)]
  simp [X, neg_smul]

private theorem exists_spTransvection_prod_mulVec_eq {l : Type*} [DecidableEq l] [Fintype l]
    {u v : l ⊕ l → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ L : List ((l ⊕ l → ℂ) × ℂ),
      ((L.map fun p ↦ spTransvection p.1 p.2).prod : Matrix.symplecticGroup l ℂ) *ᵥ u = v := by
  by_cases huv : sympForm u v ≠ 0
  · refine ⟨[(v - u, (sympForm u v)⁻¹)], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [spTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
      inv_mul_cancel₀ huv, one_smul]
    abel
  · have hex_nz : ∀ x : l ⊕ l → ℂ, x ≠ 0 → ∃ z : l ⊕ l → ℂ, sympForm x z ≠ 0 := fun x hx ↦ by
      have hJx : Matrix.J l ℂ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
        calc x = -(-x) := (neg_neg x).symm
          _ = -(Matrix.J l ℂ *ᵥ (Matrix.J l ℂ *ᵥ x)) := by
              rw [Matrix.mulVec_mulVec, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero, neg_zero]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hJx
      refine ⟨Pi.single i 1, ?_⟩
      rw [sympForm_antisymm]
      have h1 : sympForm (Pi.single i 1) x = (Matrix.J l ℂ *ᵥ x) i := by
        simp [sympForm, single_dotProduct]
      rw [h1]
      exact neg_ne_zero.mpr hi
    obtain ⟨z₁, hz₁⟩ := hex_nz u hu
    obtain ⟨z₂, hz₂⟩ := hex_nz v hv
    have hz_ex : ∃ z : l ⊕ l → ℂ, sympForm u z ≠ 0 ∧ sympForm z v ≠ 0 := by
      by_cases h1 : sympForm z₁ v ≠ 0
      · exact ⟨z₁, hz₁, h1⟩
      · by_cases h2 : sympForm u z₂ ≠ 0
        · exact ⟨z₂, h2, by rw [sympForm_antisymm]; exact neg_ne_zero.mpr hz₂⟩
        · refine ⟨z₁ + z₂, ?_, ?_⟩
          · rw [sympForm_add_right, not_not.mp h2, add_zero]; exact hz₁
          · rw [sympForm_add_left, not_not.mp h1, zero_add, sympForm_antisymm]
            exact neg_ne_zero.mpr hz₂
    obtain ⟨z, huz, hzv⟩ := hz_ex
    refine ⟨[(v - z, (sympForm z v)⁻¹), (z - u, (sympForm u z)⁻¹)], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    have hstep1 : (spTransvection (z - u) (sympForm u z)⁻¹ : SpMat l) *ᵥ u = z := by
      rw [spTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
        inv_mul_cancel₀ huz, one_smul]
      abel
    have hstep2 : (spTransvection (v - z) (sympForm z v)⁻¹ : SpMat l) *ᵥ z = v := by
      rw [spTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
        inv_mul_cancel₀ hzv, one_smul]
      abel
    rw [hstep1, hstep2]

private def liftSpVec {m : ℕ} (w : Fin m ⊕ Fin m → ℂ) : Fin (m + 1) ⊕ Fin (m + 1) → ℂ :=
  Sum.elim (Fin.cons 0 (w ∘ Sum.inl)) (Fin.cons 0 (w ∘ Sum.inr))

private theorem J_liftSpVec {m : ℕ} (w : Fin m ⊕ Fin m → ℂ) :
    Matrix.J (Fin (m + 1)) ℂ *ᵥ liftSpVec w = liftSpVec (Matrix.J (Fin m) ℂ *ᵥ w) := by
  ext (i | i) <;> cases i using Fin.cases <;>
    simp [liftSpVec, Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]

private theorem symplecticGroup_fin_eq_closure_spTransvection :
    ∀ (m : ℕ) (x : Matrix.symplecticGroup (Fin m) ℂ),
      ∃ L : List ((Fin m ⊕ Fin m → ℂ) × ℂ),
        x = (L.map fun p ↦ spTransvection p.1 p.2).prod := by
  intro m
  induction m with
  | zero =>
    intro x
    refine ⟨[], Subtype.ext <| Matrix.ext fun i _ ↦ ?_⟩
    rcases i with i | i <;> exact Fin.elim0 i
  | succ m ih =>
    intro x
    let e₀ : Fin (m + 1) ⊕ Fin (m + 1) → ℂ := Pi.single (Sum.inl 0) 1
    let f₀ : Fin (m + 1) ⊕ Fin (m + 1) → ℂ := Pi.single (Sum.inr 0) 1
    have hJf₀ : Matrix.J (Fin (m + 1)) ℂ *ᵥ f₀ = -e₀ := by
      ext (i | i) <;>
        simp [e₀, f₀, Matrix.J, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm]
    have he₀f₀ : sympForm e₀ f₀ = -1 := by simp [sympForm, hJf₀, e₀]
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by
      have h0 := congrFun h (Sum.inl 0)
      simp [e₀] at h0
    have hxe₀_ne : (x : SpMat (Fin (m + 1))) *ᵥ e₀ ≠ 0 := fun h ↦ he₀_ne <| by
      calc e₀ = ((x⁻¹ : Matrix.symplecticGroup (Fin (m + 1)) ℂ) : SpMat (Fin (m + 1))) *ᵥ
            ((x : SpMat (Fin (m + 1))) *ᵥ e₀) := by
            rw [Matrix.mulVec_mulVec, spGroup_inv_mul_coe, Matrix.one_mulVec]
        _ = 0 := by rw [h, Matrix.mulVec_zero]
    obtain ⟨L₁, hL₁⟩ := exists_spTransvection_prod_mulVec_eq hxe₀_ne he₀_ne
    let y₁ : Matrix.symplecticGroup (Fin (m + 1)) ℂ :=
      (L₁.map fun p ↦ spTransvection p.1 p.2).prod * x
    have hy₁e₀ : (y₁ : SpMat (Fin (m + 1))) *ᵥ e₀ = e₀ := by
      simpa [y₁, Submonoid.coe_mul, Matrix.mulVec_mulVec] using hL₁
    have hy₁_pres : ∀ a b,
        sympForm ((y₁ : SpMat (Fin (m + 1))) *ᵥ a) ((y₁ : SpMat (Fin (m + 1))) *ᵥ b) =
          sympForm a b := fun a b ↦ by
      have hy1 : (y₁ : SpMat (Fin (m + 1)))ᵀ * Matrix.J (Fin (m + 1)) ℂ *
          (y₁ : SpMat (Fin (m + 1))) = Matrix.J (Fin (m + 1)) ℂ :=
        (SymplecticGroup.mem_iff').mp y₁.2
      have hvec : (y₁ : SpMat (Fin (m + 1))) *ᵥ a = a ᵥ* (y₁ : SpMat (Fin (m + 1)))ᵀ := by
        rw [Matrix.vecMul_transpose]
      calc sympForm ((y₁ : SpMat (Fin (m + 1))) *ᵥ a) ((y₁ : SpMat (Fin (m + 1))) *ᵥ b)
          = (a ᵥ* (y₁ : SpMat (Fin (m + 1)))ᵀ) ⬝ᵥ
              (Matrix.J (Fin (m + 1)) ℂ *ᵥ ((y₁ : SpMat (Fin (m + 1))) *ᵥ b)) := by
            rw [sympForm, hvec]
        _ = a ⬝ᵥ (((y₁ : SpMat (Fin (m + 1)))ᵀ * Matrix.J (Fin (m + 1)) ℂ *
              (y₁ : SpMat (Fin (m + 1)))) *ᵥ b) := by
            simp only [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = sympForm a b := by rw [hy1]; rfl
    let v := (y₁ : SpMat (Fin (m + 1))) *ᵥ f₀
    have he₀v : sympForm e₀ v = -1 := by
      have h := hy₁_pres e₀ f₀
      rwa [hy₁e₀, he₀f₀] at h
    have hexL₂ : ∃ L₂ : List ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) × ℂ),
        ((L₂.map fun p ↦ spTransvection p.1 p.2).prod * y₁ : SpMat (Fin (m + 1))) *ᵥ e₀ = e₀ ∧
        ((L₂.map fun p ↦ spTransvection p.1 p.2).prod * y₁ : SpMat (Fin (m + 1))) *ᵥ f₀ =
          f₀ := by
      by_cases hvf₀ : sympForm v f₀ ≠ 0
      · let w := f₀ - v
        refine ⟨[(w, (sympForm v f₀)⁻¹)], ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            ← Matrix.mulVec_mulVec, hy₁e₀]
          rw [spTransvection_mulVec, sympForm_sub_right, he₀f₀, he₀v, sub_self, mul_zero,
            zero_smul, add_zero]
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            ← Matrix.mulVec_mulVec]
          change (spTransvection w (sympForm v f₀)⁻¹ : SpMat (Fin (m + 1))) *ᵥ v = f₀
          rw [spTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
            inv_mul_cancel₀ hvf₀, one_smul]
          dsimp [w]; abel
      · have hvf₀0 : sympForm v f₀ = 0 := not_not.mp hvf₀
        let v' := (spTransvection e₀ 1 : SpMat (Fin (m + 1))) *ᵥ v
        have hv' : v' = v + e₀ := by
          dsimp [v']
          rw [spTransvection_mulVec, sympForm_antisymm v e₀, he₀v]
          simp
        have he₀v' : sympForm e₀ v' = -1 := by
          rw [hv', sympForm_add_right, he₀v, sympForm_self, add_zero]
        have hv'f₀ : sympForm v' f₀ = -1 := by
          rw [hv', sympForm_add_left, hvf₀0, he₀f₀, zero_add]
        have hv'f₀_ne : sympForm v' f₀ ≠ 0 := by rw [hv'f₀]; norm_num
        let w := f₀ - v'
        refine ⟨[(w, (sympForm v' f₀)⁻¹), (e₀, 1)], ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            Submonoid.coe_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hy₁e₀]
          have h1 : (spTransvection e₀ 1 : SpMat (Fin (m + 1))) *ᵥ e₀ = e₀ := by
            rw [spTransvection_mulVec, sympForm_self, mul_zero, zero_smul, add_zero]
          rw [h1, spTransvection_mulVec, sympForm_sub_right, he₀f₀, he₀v', sub_self, mul_zero,
            zero_smul, add_zero]
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            Submonoid.coe_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          change (spTransvection w (sympForm v' f₀)⁻¹ : SpMat (Fin (m + 1))) *ᵥ v' = f₀
          rw [spTransvection_mulVec, sympForm_sub_right, sympForm_self, sub_zero,
            inv_mul_cancel₀ hv'f₀_ne, one_smul]
          dsimp [w]; abel
    obtain ⟨L₂, hy₂e₀, hy₂f₀⟩ := hexL₂
    let y₂ : Matrix.symplecticGroup (Fin (m + 1)) ℂ :=
      (L₂.map fun p ↦ spTransvection p.1 p.2).prod * y₁
    let sub : Fin m ⊕ Fin m → Fin (m + 1) ⊕ Fin (m + 1) := Sum.map Fin.succ Fin.succ
    let y₂' : SpMat (Fin m) := (y₂ : SpMat (Fin (m + 1))).submatrix sub sub
    have hy₂col_e : ∀ p, (y₂ : SpMat (Fin (m + 1))) p (Sum.inl 0) =
        if p = Sum.inl 0 then 1 else 0 := fun p ↦ by
      have h := congrFun hy₂e₀ p
      simpa [y₂, Submonoid.coe_mul, e₀, Matrix.mulVec_single, Pi.single_apply, eq_comm] using h
    have hy₂col_f : ∀ p, (y₂ : SpMat (Fin (m + 1))) p (Sum.inr 0) =
        if p = Sum.inr 0 then 1 else 0 := fun p ↦ by
      have h := congrFun hy₂f₀ p
      simpa [y₂, Submonoid.coe_mul, f₀, Matrix.mulVec_single, Pi.single_apply, eq_comm] using h
    have hy₂row_e : ∀ q, (y₂ : SpMat (Fin (m + 1))) (Sum.inl 0) (sub q) = 0 := by
      intro q
      have hpres : (y₂ : SpMat (Fin (m + 1)))ᵀ * Matrix.J (Fin (m + 1)) ℂ *
          (y₂ : SpMat (Fin (m + 1))) = Matrix.J (Fin (m + 1)) ℂ :=
        (SymplecticGroup.mem_iff').mp y₂.2
      have hdot := congrArg (fun M : SpMat (Fin (m + 1)) ↦ M (Sum.inr 0) (sub q)) hpres
      have hrhs : Matrix.J (Fin (m + 1)) ℂ (Sum.inr 0) (sub q) = 0 := by
        rcases q with q | q <;> simp [sub, Matrix.J, (Fin.succ_ne_zero q).symm]
      rw [hrhs] at hdot
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hdot
      have hsum : ∑ i, (∑ k, (y₂ : SpMat (Fin (m + 1))) k (Sum.inr 0) *
            Matrix.J (Fin (m + 1)) ℂ k i) * (y₂ : SpMat (Fin (m + 1))) i (sub q) =
          (y₂ : SpMat (Fin (m + 1))) (Sum.inl 0) (sub q) := by
        have hcol_inr : ∀ i, ∑ k, (y₂ : SpMat (Fin (m + 1))) k (Sum.inr 0) *
              Matrix.J (Fin (m + 1)) ℂ k i = if i = Sum.inl 0 then 1 else 0 := by
          intro i
          rw [Finset.sum_eq_single (Sum.inr 0)]
          · rw [hy₂col_f (Sum.inr 0)]
            rcases i with i | i <;> by_cases hi : i = 0 <;> simp [hi, eq_comm, Matrix.J]
          · intro k _ hk; simp [hy₂col_f k, hk]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        simp_rw [hcol_inr]
        rw [Finset.sum_eq_single (Sum.inl 0)]
        · simp
        · intro i _ hi; simp [hi]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [hsum] at hdot
      exact hdot
    have hy₂row_f : ∀ q, (y₂ : SpMat (Fin (m + 1))) (Sum.inr 0) (sub q) = 0 := by
      intro q
      have hpres : (y₂ : SpMat (Fin (m + 1)))ᵀ * Matrix.J (Fin (m + 1)) ℂ *
          (y₂ : SpMat (Fin (m + 1))) = Matrix.J (Fin (m + 1)) ℂ :=
        (SymplecticGroup.mem_iff').mp y₂.2
      have hdot := congrArg (fun M : SpMat (Fin (m + 1)) ↦ M (Sum.inl 0) (sub q)) hpres
      have hrhs : Matrix.J (Fin (m + 1)) ℂ (Sum.inl 0) (sub q) = 0 := by
        rcases q with q | q <;> simp [sub, Matrix.J, (Fin.succ_ne_zero q).symm]
      rw [hrhs] at hdot
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hdot
      have hsum : ∑ i, (∑ k, (y₂ : SpMat (Fin (m + 1))) k (Sum.inl 0) *
            Matrix.J (Fin (m + 1)) ℂ k i) * (y₂ : SpMat (Fin (m + 1))) i (sub q) =
          -(y₂ : SpMat (Fin (m + 1))) (Sum.inr 0) (sub q) := by
        have hcol_inl : ∀ i, ∑ k, (y₂ : SpMat (Fin (m + 1))) k (Sum.inl 0) *
              Matrix.J (Fin (m + 1)) ℂ k i = if i = Sum.inr 0 then -1 else 0 := by
          intro i
          rw [Finset.sum_eq_single (Sum.inl 0)]
          · rw [hy₂col_e (Sum.inl 0)]
            rcases i with i | i <;> by_cases hi : i = 0 <;> simp [hi, eq_comm, Matrix.J]
          · intro k _ hk; simp [hy₂col_e k, hk]
          · intro hk; exact (hk (Finset.mem_univ _)).elim
        simp_rw [hcol_inl]
        rw [Finset.sum_eq_single (Sum.inr 0)]
        · simp
        · intro i _ hi; simp [hi]
        · intro hk; exact (hk (Finset.mem_univ _)).elim
      rw [hsum] at hdot
      exact neg_eq_zero.mp hdot
    have hy₂'_mem : y₂' ∈ Matrix.symplecticGroup (Fin m) ℂ := by
      rw [SymplecticGroup.mem_iff']
      ext p q
      have hpres := congrArg (fun M : SpMat (Fin (m + 1)) ↦ M (sub p) (sub q))
        ((SymplecticGroup.mem_iff').mp y₂.2)
      have hJsub : (Matrix.J (Fin (m + 1)) ℂ).submatrix sub sub = Matrix.J (Fin m) ℂ := by
        ext (i | i) (j | j) <;> simp [sub, Matrix.J, Matrix.one_apply]
      have hlhs : ((y₂ : SpMat (Fin (m + 1)))ᵀ * Matrix.J (Fin (m + 1)) ℂ *
          (y₂ : SpMat (Fin (m + 1)))) (sub p) (sub q) =
          (y₂'ᵀ * Matrix.J (Fin m) ℂ * y₂') p q := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, y₂', Matrix.submatrix_apply]
        rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [hy₂row_e, hy₂row_f, mul_zero, zero_add]
        simp only [Fintype.sum_sum_type, Fin.sum_univ_succ, hy₂row_e, hy₂row_f, zero_mul,
          zero_add]
        rw [← hJsub]
        simp [sub, Matrix.submatrix_apply]
      rw [← hlhs, hpres, ← hJsub]
      rfl
    obtain ⟨L', hL'⟩ := ih ⟨y₂', hy₂'_mem⟩
    have hlift_trans : ∀ p : (Fin m ⊕ Fin m → ℂ) × ℂ,
        let T := spTransvection (liftSpVec p.1) p.2
        ((T : SpMat (Fin (m + 1))).submatrix sub sub = (spTransvection p.1 p.2 : SpMat (Fin m))) ∧
        (∀ r, (T : SpMat (Fin (m + 1))) r (Sum.inl 0) = if r = Sum.inl 0 then 1 else 0) ∧
        (∀ r, (T : SpMat (Fin (m + 1))) r (Sum.inr 0) = if r = Sum.inr 0 then 1 else 0) ∧
        (∀ c, (T : SpMat (Fin (m + 1))) (Sum.inl 0) c = if c = Sum.inl 0 then 1 else 0) ∧
        (∀ c, (T : SpMat (Fin (m + 1))) (Sum.inr 0) c = if c = Sum.inr 0 then 1 else 0) := by
      intro ⟨w, c⟩
      dsimp only
      have h0l : liftSpVec w (Sum.inl 0) = 0 := rfl
      have h0r : liftSpVec w (Sum.inr 0) = 0 := rfl
      have hJ0l : (Matrix.J (Fin (m + 1)) ℂ *ᵥ liftSpVec w) (Sum.inl 0) = 0 := by
        rw [J_liftSpVec]; rfl
      have hJ0r : (Matrix.J (Fin (m + 1)) ℂ *ᵥ liftSpVec w) (Sum.inr 0) = 0 := by
        rw [J_liftSpVec]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext r s
        simp only [spTransvection, spTransvectionMat, Matrix.submatrix_apply, Matrix.add_apply,
          Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, J_liftSpVec]
        rcases r with r | r <;> rcases s with s | s <;> simp [liftSpVec, sub]
      · intro r
        simp [spTransvection, spTransvectionMat, Matrix.vecMulVec_apply, hJ0l, Matrix.one_apply]
      · intro r
        simp [spTransvection, spTransvectionMat, Matrix.vecMulVec_apply, hJ0r, Matrix.one_apply]
      · intro s
        simp [spTransvection, spTransvectionMat, Matrix.vecMulVec_apply, h0l, Matrix.one_apply,
          eq_comm]
      · intro s
        simp [spTransvection, spTransvectionMat, Matrix.vecMulVec_apply, h0r, Matrix.one_apply,
          eq_comm]
    have hprod_lift : ∀ L : List ((Fin m ⊕ Fin m → ℂ) × ℂ),
        let M := ((L.map fun p ↦ spTransvection (liftSpVec p.1) p.2).prod :
          Matrix.symplecticGroup (Fin (m + 1)) ℂ)
        ((M : SpMat (Fin (m + 1))).submatrix sub sub =
          ((L.map fun p ↦ spTransvection p.1 p.2).prod : Matrix.symplecticGroup (Fin m) ℂ)) ∧
        (∀ r, (M : SpMat (Fin (m + 1))) r (Sum.inl 0) = if r = Sum.inl 0 then 1 else 0) ∧
        (∀ r, (M : SpMat (Fin (m + 1))) r (Sum.inr 0) = if r = Sum.inr 0 then 1 else 0) ∧
        (∀ c, (M : SpMat (Fin (m + 1))) (Sum.inl 0) c = if c = Sum.inl 0 then 1 else 0) ∧
        (∀ c, (M : SpMat (Fin (m + 1))) (Sum.inr 0) c = if c = Sum.inr 0 then 1 else 0) := by
      intro L
      induction L with
      | nil =>
        refine ⟨by ext r s; rcases r with r | r <;> rcases s with s | s <;>
          simp [sub, Matrix.one_apply], ?_, ?_, ?_, ?_⟩ <;>
          intro i <;> simp [Matrix.one_apply, eq_comm]
      | cons p t iht =>
        dsimp only
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
        obtain ⟨hs1, hcl1, hcr1, hrl1, hrr1⟩ := hlift_trans p
        obtain ⟨hs2, hcl2, hcr2, hrl2, hrr2⟩ := iht
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · ext a b
          simp only [Submonoid.coe_mul, Matrix.submatrix_apply, Matrix.mul_apply]
          rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
          rcases a with a | a <;>
            simp [hcl1, hcr1, Fintype.sum_sum_type, ← hs1, ← hs2, sub, Fin.succ_ne_zero]
        · intro r
          simp only [Submonoid.coe_mul, Matrix.mul_apply, hcl2]
          rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp [hcl1]
        · intro r
          simp only [Submonoid.coe_mul, Matrix.mul_apply, hcr2]
          rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp [hcr1]
        · intro s
          simp only [Submonoid.coe_mul, Matrix.mul_apply, hrl1]
          rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp [hrl2]
        · intro s
          simp only [Submonoid.coe_mul, Matrix.mul_apply, hrr1]
          rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp [hrr2]
    obtain ⟨hsL', hclL', hcrL', hrlL', hrrL'⟩ := hprod_lift L'
    have hy₂_eq : y₂ = (L'.map fun p ↦ spTransvection (liftSpVec p.1) p.2).prod := by
      apply Subtype.ext
      ext (i | i) (j | j)
      · cases i using Fin.cases <;> cases j using Fin.cases
        · simp [hy₂col_e, hclL']
        · rename_i k; simpa [hrlL', sub] using hy₂row_e (Sum.inl k)
        · simp [hy₂col_e, hclL']
        · rename_i k₁ k₂
          have h := congrArg (fun M : SpMat (Fin m) ↦ M (Sum.inl k₁) (Sum.inl k₂))
              ((congrArg Subtype.val hL').trans hsL'.symm)
          simpa [y₂', sub] using h
      · cases i using Fin.cases <;> cases j using Fin.cases
        · simp [hy₂col_f, hcrL']
        · rename_i k; simpa [hrlL', sub] using hy₂row_e (Sum.inr k)
        · simp [hy₂col_f, hcrL']
        · rename_i k₁ k₂
          have h := congrArg (fun M : SpMat (Fin m) ↦ M (Sum.inl k₁) (Sum.inr k₂))
              ((congrArg Subtype.val hL').trans hsL'.symm)
          simpa [y₂', sub] using h
      · cases i using Fin.cases <;> cases j using Fin.cases
        · simp [hy₂col_e, hclL']
        · rename_i k; simpa [hrrL', sub] using hy₂row_f (Sum.inl k)
        · simp [hy₂col_e, hclL']
        · rename_i k₁ k₂
          have h := congrArg (fun M : SpMat (Fin m) ↦ M (Sum.inr k₁) (Sum.inl k₂))
              ((congrArg Subtype.val hL').trans hsL'.symm)
          simpa [y₂', sub] using h
      · cases i using Fin.cases <;> cases j using Fin.cases
        · simp [hy₂col_f, hcrL']
        · rename_i k; simpa [hrrL', sub] using hy₂row_f (Sum.inr k)
        · simp [hy₂col_f, hcrL']
        · rename_i k₁ k₂
          have h := congrArg (fun M : SpMat (Fin m) ↦ M (Sum.inr k₁) (Sum.inr k₂))
              ((congrArg Subtype.val hL').trans hsL'.symm)
          simpa [y₂', sub] using h
    let invList : List ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) × ℂ) →
        List ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) × ℂ) :=
      fun L ↦ L.reverse.map fun p ↦ (p.1, -p.2)
    have hinv_prod : ∀ L : List ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) × ℂ),
        ((invList L).map fun p ↦ spTransvection p.1 p.2).prod *
          (L.map fun p ↦ spTransvection p.1 p.2).prod = 1 := by
      intro L
      induction L with
      | nil => simp [invList]
      | cons p t iht =>
        dsimp [invList] at iht ⊢
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← spTransvection_inv,
          mul_assoc]
        rw [inv_mul_cancel_left]
        simpa [← List.map_map] using iht
    refine ⟨invList L₁ ++ invList L₂ ++ L'.map (fun p ↦ (liftSpVec p.1, p.2)), ?_⟩
    simp only [List.map_append, List.prod_append, List.map_map, Function.comp_def]
    rw [← hy₂_eq]
    dsimp [y₂, y₁]
    simp only [← mul_assoc]
    rw [mul_assoc ((invList L₁).map _).prod,
      show ((invList L₂).map fun p ↦ spTransvection p.1 p.2).prod *
        (L₂.map fun p ↦ spTransvection p.1 p.2).prod = 1 from hinv_prod L₂, mul_one]
    rw [hinv_prod L₁, one_mul]

/-- Every conjugation `spConj x` (`x : Matrix.symplecticGroup l ℂ`) lies in the inner
automorphism group `TauCeti.intLieAlgebra ℂ (LieAlgebra.Symplectic.sp l ℂ)`. -/
theorem spConj_mem_intLieAlgebra {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix.symplecticGroup l ℂ) :
    let _ : LieAlgebra ℚ (LieAlgebra.Symplectic.sp l ℂ) := TauCeti.ratLieAlgebra ℂ _
    LinearMap.GeneralLinearGroup.ofLinearEquiv (spConj x).toLinearEquiv ∈
      TauCeti.intLieAlgebra ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
  intro _
  let n := Fintype.card l
  let e : l ≃ Fin n := Fintype.equivFin l
  let esum : (l ⊕ l) ≃ (Fin n ⊕ Fin n) := Equiv.sumCongr e e
  let re : SpMat l ≃ₐ[ℂ] SpMat (Fin n) := Matrix.reindexAlgEquiv ℂ ℂ esum
  have hJ : re (Matrix.J l ℂ) = Matrix.J (Fin n) ℂ := Matrix.reindex_sumCongr_J ℂ e
  have hreT : ∀ M : SpMat l, (re M)ᵀ = re Mᵀ := fun M ↦ Matrix.transpose_reindex esum esum M
  have hreT_symm : ∀ M : SpMat (Fin n), (re.symm M)ᵀ = re.symm Mᵀ := fun M ↦ by
    apply re.injective
    rw [← hreT, re.apply_symm_apply, re.apply_symm_apply]
  let eL : LieAlgebra.Symplectic.sp l ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Symplectic.sp (Fin n) ℂ :=
    { toFun := fun A ↦ ⟨re (A : SpMat l), by
        rw [mem_sp_iff_transpose_mul_J_add, ← hJ, hreT, ← map_mul re, ← map_mul re,
          ← map_add re, mem_sp_iff_transpose_mul_J_add.mp A.2, map_zero re]⟩
      map_add' := fun A B ↦ Subtype.ext (map_add re _ _)
      map_smul' := fun c A ↦ Subtype.ext (map_smul re _ _)
      map_lie' := fun {A B} ↦ Subtype.ext (by
        simp [LieSubalgebra.coe_bracket, Ring.lie_def])
      invFun := fun B ↦ ⟨re.symm (B : SpMat (Fin n)), by
        rw [mem_sp_iff_transpose_mul_J_add]
        have hJs : re.symm (Matrix.J (Fin n) ℂ) = Matrix.J l ℂ := by rw [← hJ, re.symm_apply_apply]
        rw [← hJs, hreT_symm, ← map_mul re.symm, ← map_mul re.symm, ← map_add re.symm,
          mem_sp_iff_transpose_mul_J_add.mp B.2, map_zero re.symm]⟩
      left_inv := fun A ↦ Subtype.ext (re.symm_apply_apply _)
      right_inv := fun B ↦ Subtype.ext (re.apply_symm_apply _) }
  let y : Matrix.symplecticGroup (Fin n) ℂ :=
    ⟨re (x : SpMat l), by
      rw [SymplecticGroup.mem_iff, ← hJ, hreT, ← map_mul re, ← map_mul re,
        (SymplecticGroup.mem_iff).mp x.2]⟩
  obtain ⟨L, hL⟩ := symplecticGroup_fin_eq_closure_spTransvection n y
  let _ : LieAlgebra ℚ (LieAlgebra.Symplectic.sp (Fin n) ℂ) := TauCeti.ratLieAlgebra ℂ _
  have hy_mem : LinearMap.GeneralLinearGroup.ofLinearEquiv (spConj y).toLinearEquiv ∈
      TauCeti.intLieAlgebra ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) := by
    rw [hL]
    clear hL y
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, spConj_one]
      exact one_mem _
    | cons p t ih =>
      simp only [List.map_cons, List.prod_cons, spConj_mul]
      have hcomp : LinearMap.GeneralLinearGroup.ofLinearEquiv
          ((spConj (t.map fun q ↦ spTransvection q.1 q.2).prod).trans
            (spConj (spTransvection p.1 p.2))).toLinearEquiv =
          LinearMap.GeneralLinearGroup.ofLinearEquiv
            (spConj (spTransvection p.1 p.2)).toLinearEquiv *
          LinearMap.GeneralLinearGroup.ofLinearEquiv
            (spConj (t.map fun q ↦ spTransvection q.1 q.2).prod).toLinearEquiv := rfl
      rw [hcomp]
      exact mul_mem (spConj_transvection_mem_intLieAlgebra p.1 p.2) ih
  have hyinv : ((y⁻¹ : Matrix.symplecticGroup (Fin n) ℂ) : SpMat (Fin n)) =
      re ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) := by
    have hmul : re ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * (y : SpMat (Fin n)) = 1 := by
      dsimp [y]
      rw [← map_mul re, spGroup_inv_mul_coe, map_one re]
    calc ((y⁻¹ : Matrix.symplecticGroup (Fin n) ℂ) : SpMat (Fin n))
        = 1 * ((y⁻¹ : Matrix.symplecticGroup (Fin n) ℂ) : SpMat (Fin n)) := (one_mul _).symm
      _ = (re ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) * (y : SpMat (Fin n))) *
            ((y⁻¹ : Matrix.symplecticGroup (Fin n) ℂ) : SpMat (Fin n)) := by rw [hmul]
      _ = re ((x⁻¹ : Matrix.symplecticGroup l ℂ) : SpMat l) := by
          rw [Matrix.mul_assoc, spGroup_mul_inv_coe, mul_one]
  refine mem_intLieAlgebra_of_lieEquiv eL.symm (τ₁ := spConj y) (τ₂ := spConj x) ?_ hy_mem
  intro A
  apply Subtype.ext
  have heL : ∀ B : LieAlgebra.Symplectic.sp l ℂ,
      (eL B : SpMat (Fin n)) = re (B : SpMat l) := fun _ ↦ rfl
  apply re.injective
  have heLsymm : ∀ C : LieAlgebra.Symplectic.sp (Fin n) ℂ,
      re (eL.symm C : SpMat l) = (C : SpMat (Fin n)) := fun C ↦ by
    rw [← heL (eL.symm C), LieEquiv.apply_symm_apply]
  rw [heLsymm, spConj_apply, spConj_apply, map_mul re, map_mul re, heLsymm, hyinv]

end SymplecticConj

end Papers.arxiv_2211_00979
