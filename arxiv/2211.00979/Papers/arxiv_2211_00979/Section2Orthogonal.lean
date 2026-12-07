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
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.InnerAutomorphism

import Mathlib.Analysis.Complex.Polynomial.Basic
import Papers.arxiv_2211_00979.Section2Classical
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Generation
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
import TauCeti.RingTheory.Nilpotent.Exp.Basic

/-!
# Section 2 Classical Orthogonal Conjugations (`SO(n, ℂ)` and `SO(J_D, ℂ)`)

Conjugation actions `soConj` of `Matrix.specialOrthogonalGroup n ℂ` on
`LieAlgebra.Orthogonal.so n ℂ` and `typeDConj` of complex special orthogonal matrices preserving
`LieAlgebra.Orthogonal.JD l ℂ` on `LieAlgebra.Orthogonal.typeD l ℂ`, together with proofs that
all such conjugations lie in the respective inner automorphism groups `TauCeti.intLieAlgebra ℂ`,
and nondegeneracy of the Killing form of `typeD l ℂ` (`2 ≤ Fintype.card l`).

These supplement `Papers/arxiv_2211_00979/Section2Classical.lean` and
`Papers/arxiv_2211_00979/Section2.lean` for Corollary 2.5(i) (`main.tex:527–531`).
-/

public section

namespace Papers.arxiv_2211_00979

open LieAlgebra
open scoped Matrix

/-! ### 1. Special orthogonal conjugation `SO(n, ℂ)` on `so n ℂ` -/

section SpecialOrthogonalConj

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem soGroup_inv_mul_coe {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) :
    ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) * (x : Matrix n n ℂ) = 1 :=
  congrArg Subtype.val (inv_mul_cancel x)

private theorem soGroup_mul_inv_coe {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) :
    (x : Matrix n n ℂ) * ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) = 1 :=
  congrArg Subtype.val (mul_inv_cancel x)

private theorem soGroup_coe_inv {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) :
    ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) = (x : Matrix n n ℂ)ᵀ := by
  have hxxT : (x : Matrix n n ℂ) * (x : Matrix n n ℂ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff n ℂ).mp x.2.1
  calc ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ)
      = ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) *
          ((x : Matrix n n ℂ) * (x : Matrix n n ℂ)ᵀ) := by rw [hxxT, Matrix.mul_one]
    _ = (((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) * (x : Matrix n n ℂ)) *
          (x : Matrix n n ℂ)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (x : Matrix n n ℂ)ᵀ := by rw [soGroup_inv_mul_coe x, Matrix.one_mul]

private theorem so_conj_mem {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) {A : Matrix n n ℂ}
    (hA : A ∈ LieAlgebra.Orthogonal.so n ℂ) :
    (x : Matrix n n ℂ) * A * ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) ∈
      LieAlgebra.Orthogonal.so n ℂ := by
  rw [LieAlgebra.Orthogonal.mem_so, soGroup_coe_inv x, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    (LieAlgebra.Orthogonal.mem_so n ℂ A).mp hA]
  simp [Matrix.mul_assoc]

/-- Conjugation action `Ad x : A ↦ x A x⁻¹` of an element
`x : Matrix.specialOrthogonalGroup n ℂ` on `LieAlgebra.Orthogonal.so n ℂ`. -/
noncomputable def soConj {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) :
    LieAlgebra.Orthogonal.so n ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so n ℂ where
  toFun A :=
    ⟨(x : Matrix n n ℂ) * A.1 * ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ),
      so_conj_mem x A.2⟩
  map_add' _ _ := by ext; simp [mul_add, add_mul]
  map_smul' _ _ := by ext; simp
  map_lie' {A B} := by
    ext
    have hinv (M : Matrix n n ℂ) :
        ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) *
          ((x : Matrix n n ℂ) * M) = M := by
      rw [← Matrix.mul_assoc, soGroup_inv_mul_coe, one_mul]
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_assoc, mul_sub, sub_mul, hinv]
  invFun A :=
    ⟨((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) * A.1 * (x : Matrix n n ℂ), by
      simpa using so_conj_mem x⁻¹ A.2⟩
  left_inv A := by
    ext
    simp only [Matrix.mul_assoc, soGroup_inv_mul_coe, mul_one]
    simp only [← Matrix.mul_assoc, soGroup_inv_mul_coe, one_mul]
  right_inv A := by
    ext
    simp only [Matrix.mul_assoc, soGroup_mul_inv_coe, mul_one]
    simp only [← Matrix.mul_assoc, soGroup_mul_inv_coe, one_mul]

@[simp]
theorem soConj_apply {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) (A : LieAlgebra.Orthogonal.so n ℂ) :
    (soConj x A : Matrix n n ℂ) =
      (x : Matrix n n ℂ) * (A : Matrix n n ℂ) *
        ((x⁻¹ : Matrix.specialOrthogonalGroup n ℂ) : Matrix n n ℂ) := by
  rfl

@[simp]
theorem soConj_one {n : Type*} [DecidableEq n] [Fintype n] :
    soConj (1 : Matrix.specialOrthogonalGroup n ℂ) = LieEquiv.refl := by
  ext A; simp [soConj_apply]

@[simp]
theorem soConj_mul {n : Type*} [DecidableEq n] [Fintype n]
    (x y : Matrix.specialOrthogonalGroup n ℂ) :
    soConj (x * y) = (soConj y).trans (soConj x) := by
  ext A; simp [soConj_apply, mul_inv_rev, Matrix.mul_assoc]

private theorem soConj_card_le_one_eq_refl {n : Type*} [DecidableEq n] [Fintype n]
    (hn : Fintype.card n ≤ 1) (x : Matrix.specialOrthogonalGroup n ℂ) :
    soConj x = LieEquiv.refl := by
  have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine LieEquiv.ext fun A ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_
  rw [Subsingleton.elim j i]
  have hdiag : ∀ B : LieAlgebra.Orthogonal.so n ℂ, ∀ k : n, (B : Matrix n n ℂ) k k = 0 := by
    intro B k
    have hB : (B : Matrix n n ℂ)ᵀ = -(B : Matrix n n ℂ) :=
      (LieAlgebra.Orthogonal.mem_so n ℂ B.1).mp B.2
    have hk := congrFun (congrFun hB k) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hk
    have h2 : (2 : ℂ) * (B : Matrix n n ℂ) k k = 0 := by linear_combination hk
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [LieEquiv.refl_apply, hdiag (soConj x A) i, hdiag A i]

private theorem soConj_card_two_eq_refl {n : Type*} [DecidableEq n] [Fintype n]
    (hn : Fintype.card n = 2) (x : Matrix.specialOrthogonalGroup n ℂ) :
    soConj x = LieEquiv.refl := by
  let e : n ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  let re : Matrix n n ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hreT : ∀ M : Matrix n n ℂ, (re M)ᵀ = re Mᵀ := fun M ↦ Matrix.transpose_reindex e e M
  let y : Matrix (Fin 2) (Fin 2) ℂ := re (x : Matrix n n ℂ)
  have hy_mem : y ∈ Matrix.specialOrthogonalGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff (Fin 2) ℂ]
    refine ⟨?_, ?_⟩
    · rw [hreT, ← map_mul re, (Matrix.mem_orthogonalGroup_iff n ℂ).mp x.2.1, map_one re]
    · simpa [y, re] using x.2.2
  obtain ⟨hy00, hy01, hydet⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hy_mem
  refine LieEquiv.ext fun A ↦ Subtype.ext <| re.injective ?_
  have hAT : (re A.1)ᵀ = -(re A.1) := by
    rw [hreT, (LieAlgebra.Orthogonal.mem_so n ℂ A.1).mp A.2, map_neg re]
  have hdiag : ∀ k : Fin 2, re A.1 k k = 0 := fun k ↦ by
    have hk := congrFun (congrFun hAT k) k
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hk
    have h2 : (2 : ℂ) * re A.1 k k = 0 := by linear_combination hk
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hA10 : re A.1 1 0 = -(re A.1 0 1) := by
    have hk := congrFun (congrFun hAT 0) 1
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using hk
  have hlhs : re ((soConj x A : LieAlgebra.Orthogonal.so n ℂ) : Matrix n n ℂ) =
      y * re A.1 * yᵀ := by
    rw [soConj_apply, soGroup_coe_inv x, map_mul re, map_mul re, ← hreT]
  rw [hlhs]
  change y * re A.1 * yᵀ = re A.1
  have hent : ∀ i j : Fin 2, (y * re A.1 * yᵀ) i j = re A.1 i j := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, hdiag 0, hdiag 1,
        hA10, hy00, hy01]
    · ring
    · rw [hy00, hy01] at hydet
      linear_combination (re A.1 0 1) * hydet
    · rw [hy00, hy01] at hydet
      linear_combination -(re A.1 0 1) * hydet
    · ring
  exact Matrix.ext hent

private theorem exp_cube_zero_transpose_mul_self {n : Type*} [DecidableEq n] [Fintype n]
    {X : Matrix n n ℂ} (hXT : Xᵀ = -X) (hX3 : X * X * X = 0) :
    (IsNilpotent.exp X)ᵀ * IsNilpotent.exp X = 1 := by
  rw [exp_cube_zero hX3, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
    hXT, Matrix.transpose_smul, Matrix.transpose_mul, hXT, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, ← Matrix.mul_assoc, hX3, Matrix.zero_apply, smul_zero, add_zero]
  ring

private theorem exp_skew_mem_so_intLieAlgebra {n : Type*} [DecidableEq n] [Fintype n]
    {E : Matrix n n ℂ} (hET : Eᵀ = -E) (hE3 : E * E * E = 0) :
    ∃ (hmem : IsNilpotent.exp E ∈ Matrix.specialOrthogonalGroup n ℂ),
      let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so n ℂ) := TauCeti.ratLieAlgebra ℂ _
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (soConj ⟨IsNilpotent.exp E, hmem⟩).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
  have htT : ∀ t : ℂ, (t • E)ᵀ = -(t • E) := fun t ↦ by
    rw [Matrix.transpose_smul, hET, smul_neg]
  have ht3 : ∀ t : ℂ, (t • E) * (t • E) * (t • E) = 0 := fun t ↦ by
    simp only [Matrix.smul_mul, Matrix.mul_smul, hE3, smul_zero]
  have horth_t : ∀ t : ℂ, (IsNilpotent.exp (t • E))ᵀ * IsNilpotent.exp (t • E) = 1 :=
    fun t ↦ exp_cube_zero_transpose_mul_self (htT t) (ht3 t)
  have hdet_one : (IsNilpotent.exp E).det = 1 := by
    let Qmat : Matrix n n (Polynomial ℂ) := Matrix.of fun i j ↦
      Polynomial.C (if i = j then (1 : ℂ) else 0) + Polynomial.C (E i j) * Polynomial.X +
        Polynomial.C ((2⁻¹ : ℂ) * (E * E) i j) * Polynomial.X ^ 2
    let P : Polynomial ℂ := Qmat.det
    have heval : ∀ t : ℂ, P.eval t = (IsNilpotent.exp (t • E)).det := fun t ↦ by
      have hm : Qmat.map (Polynomial.evalRingHom t) = IsNilpotent.exp (t • E) := by
        rw [exp_cube_zero (ht3 t)]
        ext i j
        simp only [Qmat, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul]
        ring
      change (Polynomial.evalRingHom t) Qmat.det = _
      rw [RingHom.map_det]
      exact congrArg Matrix.det hm
    have hsq_t : ∀ t : ℂ, (P ^ 2 - 1).eval t = 0 := fun t ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, heval t]
      have hd := congrArg Matrix.det (horth_t t)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
      linear_combination hd
    have hP2 : P ^ 2 = 1 := by
      rw [← sub_eq_zero]
      by_contra hne
      obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset
        (Set.infinite_univ : (Set.univ : Set ℂ).Infinite) (P ^ 2 - 1).roots.toFinset
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by simpa using hsq_t t)))
    have hfac : (P - 1) * (P + 1) = 0 := by linear_combination hP2
    rcases mul_eq_zero.mp hfac with h1 | h1
    · have hP : P = 1 := sub_eq_zero.mp h1
      simpa [hP] using (heval 1).symm
    · exfalso
      have hP : P = -1 := eq_neg_of_add_eq_zero_left h1
      have h0 := heval 0
      rw [hP, Polynomial.eval_neg, Polynomial.eval_one, zero_smul, IsNilpotent.exp_zero,
        Matrix.det_one] at h0
      norm_num at h0
  have hmem : IsNilpotent.exp E ∈ Matrix.specialOrthogonalGroup n ℂ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff' n ℂ]
    refine ⟨?_, hdet_one⟩
    simpa using horth_t 1
  refine ⟨hmem, ?_⟩
  have hEmem : E ∈ LieAlgebra.Orthogonal.so n ℂ := (LieAlgebra.Orthogonal.mem_so n ℂ E).mpr hET
  have hEnil : IsNilpotent E := ⟨3, by simpa [pow_succ, pow_zero] using hE3⟩
  refine mem_intLieAlgebra_of_lieSubalgebra_exp (LieAlgebra.Orthogonal.so n ℂ)
    (e := ⟨E, hEmem⟩) hEnil (soConj ⟨IsNilpotent.exp E, hmem⟩) fun A ↦ ?_
  rw [soConj_apply, soGroup_coe_inv ⟨IsNilpotent.exp E, hmem⟩]
  have hneg3 : (-E) * (-E) * (-E) = 0 := by simp [hE3]
  have hET_eq : (IsNilpotent.exp E)ᵀ = IsNilpotent.exp (-E) := by
    rw [exp_cube_zero hE3, exp_cube_zero hneg3, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_one, hET, Matrix.transpose_smul, Matrix.transpose_mul, hET,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hET_eq]

private theorem skew_rank2_cube_zero {n : Type*} [Fintype n]
    {a b : n → ℂ} (ha : a ⬝ᵥ a = 0) (hab : a ⬝ᵥ b = 0) (hb : b ⬝ᵥ b = 1) :
    (Matrix.vecMulVec a b - Matrix.vecMulVec b a) *
      (Matrix.vecMulVec a b - Matrix.vecMulVec b a) *
      (Matrix.vecMulVec a b - Matrix.vecMulVec b a) = 0 := by
  let M := Matrix.vecMulVec a b - Matrix.vecMulVec b a
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, hab]
  have hM2 : M * M = -Matrix.vecMulVec a a := by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.neg_apply, Matrix.sub_apply]
    have h1 : ∑ k, (a i * b k) * (a k * b j) = a i * (b ⬝ᵥ a) * b j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k, (a i * b k) * (b k * a j) = a i * (b ⬝ᵥ b) * a j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∑ k, (b i * a k) * (a k * b j) = b i * (a ⬝ᵥ a) * b j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h4 : ∑ k, (b i * a k) * (b k * a j) = b i * (a ⬝ᵥ b) * a j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2, h3, h4, ha, hab, hba, hb]
    ring
  change M * M * M = 0
  rw [hM2]
  ext i j
  simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.zero_apply]
  have h1 : ∑ k, (a i * a k) * (a k * b j) = a i * (a ⬝ᵥ a) * b j := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ k, (a i * a k) * (b k * a j) = a i * (a ⬝ᵥ b) * a j := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp only [neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib, h1, h2, ha, hab]
  ring

private theorem pair_reflection_mem_so_exp_of_dot_sq_eq_one {n : Type*} [DecidableEq n] [Fintype n]
    {u v : n → ℂ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : (u ⬝ᵥ v) ^ 2 = 1) :
    let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so n ℂ) := TauCeti.ratLieAlgebra ℂ _
    ∃ (hmem : TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2 ∈
        Matrix.specialOrthogonalGroup n ℂ),
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (soConj ⟨TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2,
            hmem⟩).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
  have hcases : u ⬝ᵥ v = 1 ∨ u ⬝ᵥ v = -1 := sq_eq_one_iff.mp huv
  obtain ⟨v', hv'1, huv', hRv⟩ : ∃ v' : n → ℂ, v' ⬝ᵥ v' = 1 ∧ u ⬝ᵥ v' = 1 ∧
      TauCeti.reflectionMatrix v' 2 = TauCeti.reflectionMatrix v 2 := by
    rcases hcases with h1 | h1
    · exact ⟨v, hv, h1, rfl⟩
    · refine ⟨-v, by simp [hv], by simp [h1], ?_⟩
      ext i j; simp [TauCeti.reflectionMatrix_apply]
  rw [← hRv]
  let z : n → ℂ := v' - u
  have huz : u ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, hu, huv']
  have hzu : z ⬝ᵥ u = 0 := by rw [dotProduct_comm, huz]
  have hzz : z ⬝ᵥ z = 0 := by
    simp only [z, sub_dotProduct, dotProduct_sub, hu, hv'1, huv', dotProduct_comm v' u]
    ring
  let E : Matrix n n ℂ := (2 : ℂ) • (Matrix.vecMulVec u z - Matrix.vecMulVec z u)
  have hET : Eᵀ = -E := by
    ext i j; simp [E, Matrix.vecMulVec_apply]; ring
  have hE2 : E * E = -(4 : ℂ) • Matrix.vecMulVec z z := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    have h1 : ∑ k, (u i * z k) * (u k * z j) = u i * (z ⬝ᵥ u) * z j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k, (u i * z k) * (z k * u j) = u i * (z ⬝ᵥ z) * u j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h3 : ∑ k, (z i * u k) * (u k * z j) = z i * (u ⬝ᵥ u) * z j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h4 : ∑ k, (z i * u k) * (z k * u j) = z i * (u ⬝ᵥ z) * u j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hrew : ∀ k, (2 * (u i * z k - z i * u k)) * (2 * (u k * z j - z k * u j)) =
        4 * ((u i * z k) * (u k * z j) - (u i * z k) * (z k * u j) -
          ((z i * u k) * (u k * z j) - (z i * u k) * (z k * u j))) := fun k ↦ by ring
    simp only [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2, h3, h4, hu, huz, hzu, hzz]
    ring
  have hE3 : E * E * E = 0 := by
    rw [hE2]
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    have h1 : ∑ k, (z i * z k) * (u k * z j) = z i * (z ⬝ᵥ u) * z j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ k, (z i * z k) * (z k * u j) = z i * (z ⬝ᵥ z) * u j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm : ∀ k, ((-(4 : ℂ) • Matrix.vecMulVec z z) i k) * (E k j) =
        (-8 : ℂ) * ((z i * z k) * (u k * z j) - (z i * z k) * (z k * u j)) := fun k ↦ by
      simp [E, Matrix.vecMulVec_apply]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2,
      hzu, hzz]
    ring
  have hexp_eq : IsNilpotent.exp E =
      TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v' 2 := by
    rw [exp_cube_zero hE3, hE2]
    ext i j
    have hv' : ∀ k, v' k = u k + z k := fun k ↦ by simp [z]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, E, smul_eq_mul, Matrix.mul_apply, TauCeti.reflectionMatrix_apply]
    have hsum : ∑ k, ((if i = k then (1 : ℂ) else 0) - 2 * (u i * u k)) *
        ((if k = j then 1 else 0) - 2 * (v' k * v' j)) =
        (if i = j then 1 else 0) - 2 * (u i * u j) - 2 * (v' i * v' j) +
          4 * u i * (u ⬝ᵥ v') * v' j := by
      have huu' : ∑ k, 2 * (u i * u k) * (2 * (v' k * v' j)) = 4 * u i * (u ⬝ᵥ v') * v' j := by
        have hterm : ∀ k, 2 * (u i * u k) * (2 * (v' k * v' j)) =
            (4 * u i * v' j) * (u k * v' k) := fun k ↦ by ring
        simp only [hterm, ← Finset.mul_sum, dotProduct]
        ring
      simp only [mul_sub, sub_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [huu']
      ring
    rw [hsum, huv', hv' i, hv' j]
    ring
  obtain ⟨hmemE, hintE⟩ := exp_skew_mem_so_intLieAlgebra hET hE3
  have hmem : TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v' 2 ∈
      Matrix.specialOrthogonalGroup n ℂ := hexp_eq ▸ hmemE
  refine ⟨hmem, ?_⟩
  have hEq : (⟨TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v' 2, hmem⟩ :
      Matrix.specialOrthogonalGroup n ℂ) = ⟨IsNilpotent.exp E, hmemE⟩ :=
    Subtype.ext hexp_eq.symm
  rw [hEq]
  exact hintE

private def symSq3 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![M 0 0 ^ 2, M 0 0 * M 0 1, M 0 1 ^ 2;
     2 * M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * M 0 1 * M 1 1;
     M 1 0 ^ 2, M 1 0 * M 1 1, M 1 1 ^ 2]

private theorem exists_orthonormal_third {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {e₁ e₂ : n → ℂ} (h11 : e₁ ⬝ᵥ e₁ = 1)
    (h12 : e₁ ⬝ᵥ e₂ = 0) (h22 : e₂ ⬝ᵥ e₂ = 1) :
    ∃ e₃ : n → ℂ, e₁ ⬝ᵥ e₃ = 0 ∧ e₂ ⬝ᵥ e₃ = 0 ∧ e₃ ⬝ᵥ e₃ = 1 := by
  classical
  let φ : (n → ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun w ↦ (e₁ ⬝ᵥ w, e₂ ⬝ᵥ w)
      map_add' := fun a b ↦ by simp [dotProduct_add]
      map_smul' := fun c a ↦ by simp [dotProduct_smul] }
  have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℂ (LinearMap.range φ) ≤ 2 := by
      calc Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ (ℂ × ℂ) := Submodule.finrank_le _
        _ = 2 := by simp [Module.finrank_prod]
    have hdom : Module.finrank ℂ (n → ℂ) = Fintype.card n := by simp
    omega
  have hne : (LinearMap.ker φ : Submodule ℂ (n → ℂ)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨w₀, hw₀ker, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hw₀1 : e₁ ⬝ᵥ w₀ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hw₀ker)
  have hw₀2 : e₂ ⬝ᵥ w₀ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hw₀ker)
  have hex_noniso : ∃ w : n → ℂ, e₁ ⬝ᵥ w = 0 ∧ e₂ ⬝ᵥ w = 0 ∧ w ⬝ᵥ w ≠ 0 := by
    by_cases hww : w₀ ⬝ᵥ w₀ ≠ 0
    · exact ⟨w₀, hw₀1, hw₀2, hww⟩
    · rw [not_not] at hww
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hw₀ne
      let z : n → ℂ := Pi.single k 1 - (e₁ k) • e₁ - (e₂ k) • e₂
      have h21 : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h12]
      have hz1 : e₁ ⬝ᵥ z = 0 := by
        simp [z, dotProduct_sub, dotProduct_smul, dotProduct_single, h11, h12]
      have hz2 : e₂ ⬝ᵥ z = 0 := by
        simp [z, dotProduct_sub, dotProduct_smul, dotProduct_single, h21, h22]
      have hzw₀ : z ⬝ᵥ w₀ = w₀ k := by
        simp only [z, sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
          hw₀1, hw₀2, mul_zero, sub_zero]
      have hz_ne : z ⬝ᵥ w₀ ≠ 0 := hzw₀ ▸ hk
      have hw₀z : w₀ ⬝ᵥ z = z ⬝ᵥ w₀ := dotProduct_comm _ _
      by_cases h1 : (w₀ + z) ⬝ᵥ (w₀ + z) ≠ 0
      · exact ⟨w₀ + z, by simp [dotProduct_add, hw₀1, hz1],
          by simp [dotProduct_add, hw₀2, hz2], h1⟩
      · rw [not_not] at h1
        have h2 : (w₀ + (2 : ℂ) • z) ⬝ᵥ (w₀ + (2 : ℂ) • z) ≠ 0 := by
          intro h0
          have heq1 : 2 * (z ⬝ᵥ w₀) + z ⬝ᵥ z = 0 := by
            simp only [add_dotProduct, dotProduct_add, hww, hw₀z] at h1
            linear_combination h1
          have heq2 : 4 * (z ⬝ᵥ w₀) + 4 * (z ⬝ᵥ z) = 0 := by
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hww,
              hw₀z, smul_eq_mul] at h0
            linear_combination h0
          apply hz_ne
          linear_combination (-4⁻¹ : ℂ) * (heq2 - 4 * heq1)
        exact ⟨w₀ + (2 : ℂ) • z, by simp [dotProduct_add, dotProduct_smul, hw₀1, hz1],
          by simp [dotProduct_add, dotProduct_smul, hw₀2, hz2], h2⟩
  obtain ⟨w, hw1, hw2, hww⟩ := hex_noniso
  obtain ⟨r, hr⟩ := exists_sq_eq_complex (w ⬝ᵥ w)⁻¹
  refine ⟨r • w, by simp [dotProduct_smul, hw1], by simp [dotProduct_smul, hw2], ?_⟩
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [show r * (r * (w ⬝ᵥ w)) = (r * r) * (w ⬝ᵥ w) by ring, hr, inv_mul_cancel₀ hww]

private theorem pair_reflection_mem_so_exp_of_dot_sq_ne_one {n : Type*} [DecidableEq n] [Fintype n]
    (hn : 3 ≤ Fintype.card n) {u v : n → ℂ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : (u ⬝ᵥ v) ^ 2 ≠ 1) :
    let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so n ℂ) := TauCeti.ratLieAlgebra ℂ _
    ∃ (hmem : TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2 ∈
        Matrix.specialOrthogonalGroup n ℂ),
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (soConj ⟨TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2,
            hmem⟩).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
  let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so n ℂ) := TauCeti.ratLieAlgebra ℂ _
  let c : ℂ := u ⬝ᵥ v
  obtain ⟨s, hs⟩ := exists_sq_eq_complex (1 - c ^ 2)
  have hs0 : s ≠ 0 := fun h0 ↦ huv <| by
    have hs' : 1 - c ^ 2 = 0 := by rw [← hs, h0, zero_mul]
    linear_combination -hs'
  let e₁ : n → ℂ := u
  let e₂ : n → ℂ := s⁻¹ • (v - c • u)
  have h11 : e₁ ⬝ᵥ e₁ = 1 := hu
  have h12 : e₁ ⬝ᵥ e₂ = 0 := by
    dsimp [e₁, e₂]
    rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu]
    simp [c]
  have h22 : e₂ ⬝ᵥ e₂ = 1 := by
    have hvu : v ⬝ᵥ u = c := dotProduct_comm v u
    have hsub : (v - c • u) ⬝ᵥ (v - c • u) = s * s := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hu, hv, hvu]
      rw [show (c : ℂ) = u ⬝ᵥ v from rfl, hs]
      ring
    simp only [e₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsub]
    field_simp [hs0]
  obtain ⟨e₃, h13, h23, h33⟩ := exists_orthonormal_third hn h11 h12 h22
  have h21 : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h12]
  have h31 : e₃ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h13]
  have h32 : e₃ ⬝ᵥ e₂ = 0 := by rw [dotProduct_comm, h23]
  let p₀ : n → ℂ := e₁ + Complex.I • e₂
  let p₂ : n → ℂ := e₁ - Complex.I • e₂
  let q₀ : n → ℂ := p₀
  let q₁ : n → ℂ := Complex.I • e₃
  let q₂ : n → ℂ := p₂
  have hp₀0 : p₀ ⬝ᵥ p₀ = 0 := by
    simp [p₀, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h11, h12, h21, h22]
  have hp₂2 : p₂ ⬝ᵥ p₂ = 0 := by
    simp [p₂, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h11, h12, h21, h22]
  have hp₀3 : p₀ ⬝ᵥ e₃ = 0 := by simp [p₀, add_dotProduct, smul_dotProduct, h13, h23]
  have hp₂3 : p₂ ⬝ᵥ e₃ = 0 := by simp [p₂, sub_dotProduct, smul_dotProduct, h13, h23]
  have hp₀2 : p₀ ⬝ᵥ p₂ = 2 := by
    simp [p₀, p₂, add_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h11, h12, h21,
      h22]
    norm_num
  have hp₂0 : p₂ ⬝ᵥ p₀ = 2 := by rw [dotProduct_comm, hp₀2]
  have h3p₀ : e₃ ⬝ᵥ p₀ = 0 := by rw [dotProduct_comm, hp₀3]
  have h3p₂ : e₃ ⬝ᵥ p₂ = 0 := by rw [dotProduct_comm, hp₂3]
  let E : Matrix n n ℂ := (-Complex.I) • (Matrix.vecMulVec p₀ e₃ - Matrix.vecMulVec e₃ p₀)
  let F : Matrix n n ℂ := (-Complex.I) • (Matrix.vecMulVec p₂ e₃ - Matrix.vecMulVec e₃ p₂)
  have hET : Eᵀ = -E := by
    ext i j; simp [E, Matrix.vecMulVec_apply]; ring
  have hFT : Fᵀ = -F := by
    ext i j; simp [F, Matrix.vecMulVec_apply]; ring
  have hE3 : E * E * E = 0 := by
    simp only [E, Matrix.smul_mul, Matrix.mul_smul, skew_rank2_cube_zero hp₀0 hp₀3 h33, smul_zero]
  have hF3 : F * F * F = 0 := by
    simp only [F, Matrix.smul_mul, Matrix.mul_smul, skew_rank2_cube_zero hp₂2 hp₂3 h33, smul_zero]
  have hEt3 : ∀ t : ℂ, (t • E) * (t • E) * (t • E) = 0 := fun t ↦ by
    simp only [Matrix.smul_mul, Matrix.mul_smul, hE3, smul_zero]
  have hFt3 : ∀ t : ℂ, (t • F) * (t • F) * (t • F) = 0 := fun t ↦ by
    simp only [Matrix.smul_mul, Matrix.mul_smul, hF3, smul_zero]
  have hEq0 : E *ᵥ q₀ = 0 := by
    simp only [E, q₀, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, h3p₀, hp₀0, zero_smul, sub_zero, smul_zero]
  have hEq1 : E *ᵥ q₁ = q₀ := by
    simp only [E, q₀, q₁, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_smul, h33, hp₀3, smul_eq_mul, mul_one, mul_zero, zero_smul,
      sub_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hEq2 : E *ᵥ q₂ = (2 : ℂ) • q₁ := by
    ext k
    simp only [E, q₁, q₂, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, h3p₂, hp₀2, zero_smul, zero_sub, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFq0 : F *ᵥ q₀ = (2 : ℂ) • q₁ := by
    ext k
    simp only [F, q₀, q₁, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, h3p₀, hp₂0, zero_smul, zero_sub, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFq1 : F *ᵥ q₁ = q₂ := by
    simp only [F, q₁, q₂, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_smul, h33, hp₂3, smul_eq_mul, mul_one, mul_zero, zero_smul,
      sub_zero, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hFq2 : F *ᵥ q₂ = 0 := by
    simp only [F, q₂, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, h3p₂, hp₂2, zero_smul, sub_zero, smul_zero]
  have hEperp : ∀ z : n → ℂ, e₁ ⬝ᵥ z = 0 → e₂ ⬝ᵥ z = 0 → e₃ ⬝ᵥ z = 0 → E *ᵥ z = 0 :=
    fun z hz1 hz2 hz3 ↦ by
      have hpz : p₀ ⬝ᵥ z = 0 := by simp [p₀, add_dotProduct, smul_dotProduct, hz1, hz2]
      simp only [E, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, hpz, hz3, zero_smul, sub_zero, smul_zero]
  have hFperp : ∀ z : n → ℂ, e₁ ⬝ᵥ z = 0 → e₂ ⬝ᵥ z = 0 → e₃ ⬝ᵥ z = 0 → F *ᵥ z = 0 :=
    fun z hz1 hz2 hz3 ↦ by
      have hpz : p₂ ⬝ᵥ z = 0 := by simp [p₂, sub_dotProduct, smul_dotProduct, hz1, hz2]
      simp only [F, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
        op_smul_eq_smul, hpz, hz3, zero_smul, sub_zero, smul_zero]
  have hexpE_act : ∀ (t : ℂ) (c₀ c₁ c₂ : ℂ) (z : n → ℂ),
      e₁ ⬝ᵥ z = 0 → e₂ ⬝ᵥ z = 0 → e₃ ⬝ᵥ z = 0 →
      let M := !![(1 : ℂ), t; 0, 1]
      IsNilpotent.exp (t • E) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) =
        (symSq3 M *ᵥ ![c₀, c₁, c₂]) 0 • q₀ + (symSq3 M *ᵥ ![c₀, c₁, c₂]) 1 • q₁ +
          (symSq3 M *ᵥ ![c₀, c₁, c₂]) 2 • q₂ + z := by
    intro t c₀ c₁ c₂ z hz1 hz2 hz3 M
    have hE_sum : E *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) =
        c₁ • q₀ + ((2 : ℂ) * c₂) • q₁ := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hEq0, hEq1, hEq2, hEperp z hz1 hz2 hz3,
        smul_zero, zero_add, add_zero, smul_smul]
      module
    have hE2_sum : (E * E) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) = ((2 : ℂ) * c₂) • q₀ := by
      rw [← Matrix.mulVec_mulVec, hE_sum]
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, hEq0, hEq1]
    have hex : IsNilpotent.exp (t • E) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) =
        (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) + t • (E *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z)) +
          ((2⁻¹ : ℂ) * (t * t)) • ((E * E) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z)) := by
      rw [exp_cube_zero (hEt3 t)]
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
    rw [hex, hE_sum, hE2_sum]
    simp [M, symSq3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    module
  have hexpF_act : ∀ (t : ℂ) (c₀ c₁ c₂ : ℂ) (z : n → ℂ),
      e₁ ⬝ᵥ z = 0 → e₂ ⬝ᵥ z = 0 → e₃ ⬝ᵥ z = 0 →
      let M := !![(1 : ℂ), 0; t, 1]
      IsNilpotent.exp (t • F) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) =
        (symSq3 M *ᵥ ![c₀, c₁, c₂]) 0 • q₀ + (symSq3 M *ᵥ ![c₀, c₁, c₂]) 1 • q₁ +
          (symSq3 M *ᵥ ![c₀, c₁, c₂]) 2 • q₂ + z := by
    intro t c₀ c₁ c₂ z hz1 hz2 hz3 M
    have hF_sum : F *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) =
        ((2 : ℂ) * c₀) • q₁ + c₁ • q₂ := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hFq0, hFq1, hFq2, hFperp z hz1 hz2 hz3,
        smul_zero, add_zero, smul_smul]
      module
    have hF2_sum : (F * F) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) = ((2 : ℂ) * c₀) • q₂ := by
      rw [← Matrix.mulVec_mulVec, hF_sum]
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, hFq1, hFq2]
    have hex : IsNilpotent.exp (t • F) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) =
        (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z) + t • (F *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z)) +
          ((2⁻¹ : ℂ) * (t * t)) • ((F * F) *ᵥ (c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z)) := by
      rw [exp_cube_zero (hFt3 t)]
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
    rw [hex, hF_sum, hF2_sum]
    simp [M, symSq3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    module
  let μ : ℂ := c + Complex.I * s
  have hμinv : μ * (c - Complex.I * s) = 1 := by
    calc (c + Complex.I * s) * (c - Complex.I * s)
        = c ^ 2 + s * s := by ring_nf; rw [Complex.I_sq]; ring
      _ = 1 := by rw [hs]; ring
  have hμ : μ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hμinv; exact zero_ne_one hμinv
  have hμinv_eq : μ⁻¹ = c - Complex.I * s := inv_eq_of_mul_eq_one_right hμinv
  have memE : ∀ t : ℂ, ∃ (hm : IsNilpotent.exp (t • E) ∈ Matrix.specialOrthogonalGroup n ℂ),
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (soConj ⟨IsNilpotent.exp (t • E), hm⟩).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := fun t ↦
    exp_skew_mem_so_intLieAlgebra (by rw [Matrix.transpose_smul, hET, smul_neg]) (hEt3 t)
  have memF : ∀ t : ℂ, ∃ (hm : IsNilpotent.exp (t • F) ∈ Matrix.specialOrthogonalGroup n ℂ),
      LinearMap.GeneralLinearGroup.ofLinearEquiv
          (soConj ⟨IsNilpotent.exp (t • F), hm⟩).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := fun t ↦
    exp_skew_mem_so_intLieAlgebra (by rw [Matrix.transpose_smul, hFT, smul_neg]) (hFt3 t)
  obtain ⟨hm1, hi1⟩ := memE μ
  obtain ⟨hm2, hi2⟩ := memF (-μ⁻¹)
  obtain ⟨hm3, hi3⟩ := memE μ
  obtain ⟨hm4, hi4⟩ := memE (-1)
  obtain ⟨hm5, hi5⟩ := memF 1
  obtain ⟨hm6, hi6⟩ := memE (-1)
  let x₁ : Matrix.specialOrthogonalGroup n ℂ := ⟨IsNilpotent.exp (μ • E), hm1⟩
  let x₂ : Matrix.specialOrthogonalGroup n ℂ := ⟨IsNilpotent.exp ((-μ⁻¹) • F), hm2⟩
  let x₃ : Matrix.specialOrthogonalGroup n ℂ := ⟨IsNilpotent.exp (μ • E), hm3⟩
  let x₄ : Matrix.specialOrthogonalGroup n ℂ := ⟨IsNilpotent.exp ((-1 : ℂ) • E), hm4⟩
  let x₅ : Matrix.specialOrthogonalGroup n ℂ := ⟨IsNilpotent.exp ((1 : ℂ) • F), hm5⟩
  let x₆ : Matrix.specialOrthogonalGroup n ℂ := ⟨IsNilpotent.exp ((-1 : ℂ) • E), hm6⟩
  let prod_x := x₁ * x₂ * x₃ * x₄ * x₅ * x₆
  have hprod_eq : (prod_x : Matrix n n ℂ) =
      TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2 := by
    refine Matrix.ext fun i j ↦ ?_
    have hmul : (prod_x : Matrix n n ℂ) *ᵥ Pi.single j 1 =
        (TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2) *ᵥ Pi.single j 1 := by
      let w : n → ℂ := Pi.single j 1
      let a₁ := w ⬝ᵥ e₁
      let a₂ := w ⬝ᵥ e₂
      let a₃ := w ⬝ᵥ e₃
      let z : n → ℂ := w - a₁ • e₁ - a₂ • e₂ - a₃ • e₃
      have hz1 : e₁ ⬝ᵥ z = 0 := by
        simp [z, a₁, a₂, a₃, dotProduct_sub, dotProduct_smul, h11, h12, h13, dotProduct_comm w e₁]
      have hz2 : e₂ ⬝ᵥ z = 0 := by
        simp [z, a₁, a₂, a₃, dotProduct_sub, dotProduct_smul, h21, h22, h23, dotProduct_comm w e₂]
      have hz3 : e₃ ⬝ᵥ z = 0 := by
        simp [z, a₁, a₂, a₃, dotProduct_sub, dotProduct_smul, h31, h32, h33, dotProduct_comm w e₃]
      let c₀ : ℂ := (2⁻¹ : ℂ) * (a₁ - Complex.I * a₂)
      let c₁ : ℂ := -Complex.I * a₃
      let c₂ : ℂ := (2⁻¹ : ℂ) * (a₁ + Complex.I * a₂)
      have hw_dec : w = c₀ • q₀ + c₁ • q₁ + c₂ • q₂ + z := by
        ext k
        simp only [c₀, c₁, c₂, q₀, q₁, q₂, p₀, p₂, z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hLHS : (prod_x : Matrix n n ℂ) *ᵥ w =
          (μ ^ 2 * c₀) • q₀ + c₁ • q₁ + ((μ⁻¹) ^ 2 * c₂) • q₂ + z := by
        dsimp [prod_x, x₁, x₂, x₃, x₄, x₅, x₆]
        simp only [← Matrix.mulVec_mulVec]
        rw [hw_dec, hexpE_act (-1) c₀ c₁ c₂ z hz1 hz2 hz3]
        rw [hexpF_act 1 _ _ _ z hz1 hz2 hz3]
        rw [hexpE_act (-1) _ _ _ z hz1 hz2 hz3]
        rw [hexpE_act μ _ _ _ z hz1 hz2 hz3]
        rw [hexpF_act (-μ⁻¹) _ _ _ z hz1 hz2 hz3]
        rw [hexpE_act μ _ _ _ z hz1 hz2 hz3]
        simp [symSq3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_two]
        congr 1
        · congr 1
          · congr 1; field_simp [hμ]; ring
          · congr 1; field_simp [hμ]; ring
        · congr 1; field_simp [hμ]; ring
      have hRHS : (TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2) *ᵥ w =
          (μ ^ 2 * c₀) • q₀ + c₁ • q₁ + ((μ⁻¹) ^ 2 * c₂) • q₂ + z := by
        rw [← Matrix.mulVec_mulVec, hw_dec]
        have hv_eq : v = c • e₁ + s • e₂ := by
          have hs' : s • e₂ = v - c • u := by
            simp only [e₂, smul_smul, mul_inv_cancel₀ hs0, one_smul]
          calc v = c • u + (v - c • u) := by module
            _ = c • e₁ + s • e₂ := by rw [hs']
        have hRu : ∀ x : n → ℂ, ∀ a b d : ℂ, ∀ y : n → ℂ,
            x = a • e₁ + b • e₂ + d • e₃ + y → e₁ ⬝ᵥ y = 0 →
            TauCeti.reflectionMatrix u 2 *ᵥ x = (-a) • e₁ + b • e₂ + d • e₃ + y := by
          intro x a b d y hx hy1
          rw [TauCeti.reflectionMatrix_mulVec, hx]
          have hux : u ⬝ᵥ (a • e₁ + b • e₂ + d • e₃ + y) = a := by
            simp [e₁, dotProduct_add, dotProduct_smul, h11, h12, h13, hy1]
          rw [hux]
          change a • e₁ + b • e₂ + d • e₃ + y - (2 * a) • e₁ = _
          module
        have hRv_act : ∀ x : n → ℂ, ∀ a b d : ℂ, ∀ y : n → ℂ,
            x = a • e₁ + b • e₂ + d • e₃ + y → e₁ ⬝ᵥ y = 0 → e₂ ⬝ᵥ y = 0 →
            TauCeti.reflectionMatrix v 2 *ᵥ x =
              (a - 2 * c * (c * a + s * b)) • e₁ + (b - 2 * s * (c * a + s * b)) • e₂ +
                d • e₃ + y := by
          intro x a b d y hx hy1 hy2
          rw [TauCeti.reflectionMatrix_mulVec, hx, hv_eq]
          have hvx : (c • e₁ + s • e₂) ⬝ᵥ (a • e₁ + b • e₂ + d • e₃ + y) = c * a + s * b := by
            simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              h11, h12, h13, h21, h22, h23, hy1, hy2]
            ring
          rw [hvx]
          simp only [smul_add, smul_smul]
          module
        have hs_sq : s ^ 2 = 1 - c ^ 2 := by rw [sq, hs]
        have hRuv : ∀ a b d : ℂ, ∀ y : n → ℂ, e₁ ⬝ᵥ y = 0 → e₂ ⬝ᵥ y = 0 →
            TauCeti.reflectionMatrix u 2 *ᵥ (TauCeti.reflectionMatrix v 2 *ᵥ
              (a • e₁ + b • e₂ + d • e₃ + y)) =
              ((c ^ 2 - s ^ 2) * a + 2 * c * s * b) • e₁ +
                (-2 * c * s * a + (c ^ 2 - s ^ 2) * b) • e₂ + d • e₃ + y := by
          intro a b d y hy1 hy2
          rw [hRv_act _ a b d y rfl hy1 hy2, hRu _ _ _ d y rfl hy1]
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring_nf
          rw [hs_sq]
          ring
        have hq0_R : TauCeti.reflectionMatrix u 2 *ᵥ (TauCeti.reflectionMatrix v 2 *ᵥ q₀) =
            μ ^ 2 • q₀ := by
          have hq : q₀ = (1 : ℂ) • e₁ + Complex.I • e₂ + (0 : ℂ) • e₃ + 0 := by
            simp [q₀, p₀]
          rw [hq, hRuv 1 Complex.I 0 0 (by simp) (by simp)]
          simp only [zero_smul, add_zero, smul_add, smul_smul, μ]
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hI3 : Complex.I ^ 3 = -Complex.I := by
            calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
              _ = -Complex.I := by rw [Complex.I_sq]; ring
          ring_nf
          rw [Complex.I_sq, hI3]
          ring
        have hq1_R : TauCeti.reflectionMatrix u 2 *ᵥ (TauCeti.reflectionMatrix v 2 *ᵥ q₁) = q₁ := by
          have hq : q₁ = (0 : ℂ) • e₁ + (0 : ℂ) • e₂ + Complex.I • e₃ + 0 := by
            simp [q₁]
          rw [hq, hRuv 0 0 Complex.I 0 (by simp) (by simp)]
          simp
        have hq2_R : TauCeti.reflectionMatrix u 2 *ᵥ (TauCeti.reflectionMatrix v 2 *ᵥ q₂) =
            (μ⁻¹) ^ 2 • q₂ := by
          have hq : q₂ = (1 : ℂ) • e₁ + (-Complex.I) • e₂ + (0 : ℂ) • e₃ + 0 := by
            simp [q₂, p₂, sub_eq_add_neg, neg_smul]
          rw [hq, hRuv 1 (-Complex.I) 0 0 (by simp) (by simp)]
          simp only [zero_smul, add_zero, hμinv_eq]
          ext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hI3 : Complex.I ^ 3 = -Complex.I := by
            calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
              _ = -Complex.I := by rw [Complex.I_sq]; ring
          ring_nf
          rw [Complex.I_sq, hI3]
          ring
        have hz_R : TauCeti.reflectionMatrix u 2 *ᵥ (TauCeti.reflectionMatrix v 2 *ᵥ z) = z := by
          have hz0 : z = (0 : ℂ) • e₁ + (0 : ℂ) • e₂ + (0 : ℂ) • e₃ + z := by simp
          rw [hz0, hRuv 0 0 0 z hz1 hz2]
          simp
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hq0_R, hq1_R, hq2_R, hz_R, smul_smul,
          mul_comm c₀ _, mul_comm c₂ _]
      exact hLHS.trans hRHS.symm
    have hij := congrFun hmul i
    simpa [Matrix.mulVec_single, mul_one] using hij
  have hmem : TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2 ∈
      Matrix.specialOrthogonalGroup n ℂ := hprod_eq ▸ prod_x.2
  refine ⟨hmem, ?_⟩
  have hprod_sub : (⟨TauCeti.reflectionMatrix u 2 * TauCeti.reflectionMatrix v 2, hmem⟩ :
      Matrix.specialOrthogonalGroup n ℂ) = prod_x := Subtype.ext hprod_eq.symm
  rw [hprod_sub]
  have hmul : ∀ A B : Matrix.specialOrthogonalGroup n ℂ,
      LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj A).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) →
      LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj B).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) →
      LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj (A * B)).toLinearEquiv ∈
        TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
    intro A B hA hB
    have hcomp : LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj (A * B)).toLinearEquiv =
        LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj A).toLinearEquiv *
          LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj B).toLinearEquiv :=
      Units.ext <| LinearMap.ext fun M ↦ by simp [soConj_mul]
    rw [hcomp]
    exact mul_mem hA hB
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hi1 hi2) hi3) hi4) hi5) hi6

/-- Every conjugation `soConj x` (`x : Matrix.specialOrthogonalGroup n ℂ`) lies in the inner
automorphism group `TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ)`. -/
theorem soConj_mem_intLieAlgebra {n : Type*} [DecidableEq n] [Fintype n]
    (x : Matrix.specialOrthogonalGroup n ℂ) :
    let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so n ℂ) := TauCeti.ratLieAlgebra ℂ _
    LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj x).toLinearEquiv ∈
      TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
  let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so n ℂ) := TauCeti.ratLieAlgebra ℂ _
  by_cases hn1 : Fintype.card n ≤ 1
  · have hid : LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj x).toLinearEquiv = 1 :=
      Units.ext (LinearMap.ext fun A ↦ by rw [soConj_card_le_one_eq_refl hn1 x]; rfl)
    rw [hid]
    exact one_mem _
  · by_cases hn2 : Fintype.card n = 2
    · have hid : LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj x).toLinearEquiv = 1 :=
        Units.ext (LinearMap.ext fun A ↦ by rw [soConj_card_two_eq_refl hn2 x]; rfl)
      rw [hid]
      exact one_mem _
    · have hn3 : 3 ≤ Fintype.card n := by omega
      have hx_mem : (x : Matrix n n ℂ) ∈
          Submonoid.closure {A : Matrix n n ℂ |
            ∃ (v w : n → ℂ) (_ : Invertible (Matrix.toQuadraticForm' (1 : Matrix n n ℂ) v))
              (_ : Invertible (Matrix.toQuadraticForm' (1 : Matrix n n ℂ) w)),
              LinearMap.toMatrix' (TauCeti.QuadraticMap.reflection
                  (Matrix.toQuadraticForm' (1 : Matrix n n ℂ)) v).toLinearMap *
                LinearMap.toMatrix' (TauCeti.QuadraticMap.reflection
                  (Matrix.toQuadraticForm' (1 : Matrix n n ℂ)) w).toLinearMap = A} := by
        rw [TauCeti.closure_reflection_mul_eq_matrixSpecialOrthogonalGroup]
        exact x.2
      have hclos : ∀ (A : Matrix n n ℂ),
          (hA : A ∈ Submonoid.closure {A : Matrix n n ℂ |
            ∃ (v w : n → ℂ) (_ : Invertible (Matrix.toQuadraticForm' (1 : Matrix n n ℂ) v))
              (_ : Invertible (Matrix.toQuadraticForm' (1 : Matrix n n ℂ) w)),
              LinearMap.toMatrix' (TauCeti.QuadraticMap.reflection
                  (Matrix.toQuadraticForm' (1 : Matrix n n ℂ)) v).toLinearMap *
                LinearMap.toMatrix' (TauCeti.QuadraticMap.reflection
                  (Matrix.toQuadraticForm' (1 : Matrix n n ℂ)) w).toLinearMap = A}) →
          ∃ hso : A ∈ Matrix.specialOrthogonalGroup n ℂ,
            LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj ⟨A, hso⟩).toLinearEquiv ∈
              TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.so n ℂ) := by
        intro A hA
        induction hA using Submonoid.closure_induction with
        | mem A hgen =>
          rcases hgen with ⟨v, w, hv, hw, rfl⟩
          rw [TauCeti.toMatrix'_reflection v, TauCeti.toMatrix'_reflection w]
          have hvv_ne : v ⬝ᵥ v ≠ 0 := by
            have := @isUnit_of_invertible _ _ (Matrix.toQuadraticForm' (1 : Matrix n n ℂ) v) hv
            simpa [TauCeti.toQuadraticForm'_one_apply] using this.ne_zero
          have hww_ne : w ⬝ᵥ w ≠ 0 := by
            have := @isUnit_of_invertible _ _ (Matrix.toQuadraticForm' (1 : Matrix n n ℂ) w) hw
            simpa [TauCeti.toQuadraticForm'_one_apply] using this.ne_zero
          obtain ⟨rv, hrv⟩ := exists_sq_eq_complex (v ⬝ᵥ v)⁻¹
          obtain ⟨rw_, hrw⟩ := exists_sq_eq_complex (w ⬝ᵥ w)⁻¹
          let u₁ : n → ℂ := rv • v
          let u₂ : n → ℂ := rw_ • w
          have hu₁ : u₁ ⬝ᵥ u₁ = 1 := by
            simp only [u₁, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [show rv * (rv * (v ⬝ᵥ v)) = (rv * rv) * (v ⬝ᵥ v) by ring, hrv,
              inv_mul_cancel₀ hvv_ne]
          have hu₂ : u₂ ⬝ᵥ u₂ = 1 := by
            simp only [u₂, smul_dotProduct, dotProduct_smul, smul_eq_mul]
            rw [show rw_ * (rw_ * (w ⬝ᵥ w)) = (rw_ * rw_) * (w ⬝ᵥ w) by ring, hrw,
              inv_mul_cancel₀ hww_ne]
          have hinv_v : ⅟(Matrix.toQuadraticForm' (1 : Matrix n n ℂ) v) = (v ⬝ᵥ v)⁻¹ := by
            rw [invOf_eq_inv, TauCeti.toQuadraticForm'_one_apply]
          have hinv_w : ⅟(Matrix.toQuadraticForm' (1 : Matrix n n ℂ) w) = (w ⬝ᵥ w)⁻¹ := by
            rw [invOf_eq_inv, TauCeti.toQuadraticForm'_one_apply]
          have hRu₁ : TauCeti.reflectionMatrix v
              (2 * ⅟(Matrix.toQuadraticForm' (1 : Matrix n n ℂ) v)) =
              TauCeti.reflectionMatrix u₁ 2 := by
            rw [show u₁ = fun i ↦ rv * v i from rfl, TauCeti.reflectionMatrix_smul,
              hinv_v, hrv, mul_comm 2 _]
          have hRu₂ : TauCeti.reflectionMatrix w
              (2 * ⅟(Matrix.toQuadraticForm' (1 : Matrix n n ℂ) w)) =
              TauCeti.reflectionMatrix u₂ 2 := by
            rw [show u₂ = fun i ↦ rw_ * w i from rfl, TauCeti.reflectionMatrix_smul,
              hinv_w, hrw, mul_comm 2 _]
          rw [hRu₁, hRu₂]
          by_cases hdot : (u₁ ⬝ᵥ u₂) ^ 2 = 1
          · exact pair_reflection_mem_so_exp_of_dot_sq_eq_one hu₁ hu₂ hdot
          · exact pair_reflection_mem_so_exp_of_dot_sq_ne_one hn3 hu₁ hu₂ hdot
        | one =>
          refine ⟨one_mem _, ?_⟩
          have h1 : (⟨(1 : Matrix n n ℂ), one_mem _⟩ : Matrix.specialOrthogonalGroup n ℂ) = 1 :=
            rfl
          rw [h1, soConj_one]
          exact one_mem _
        | mul A B _ _ ihA ihB =>
          obtain ⟨hAso, hintA⟩ := ihA
          obtain ⟨hBso, hintB⟩ := ihB
          refine ⟨mul_mem hAso hBso, ?_⟩
          have hcomp : ∀ u v : Matrix.specialOrthogonalGroup n ℂ,
              LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj (u * v)).toLinearEquiv =
              LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj u).toLinearEquiv *
                LinearMap.GeneralLinearGroup.ofLinearEquiv (soConj v).toLinearEquiv :=
            fun u v ↦ Units.ext <| LinearMap.ext fun M ↦ by simp [soConj_mul]
          rw [show (⟨A * B, mul_mem hAso hBso⟩ : Matrix.specialOrthogonalGroup n ℂ) =
            ⟨A, hAso⟩ * ⟨B, hBso⟩ from rfl, hcomp]
          exact mul_mem hintA hintB
      obtain ⟨hso, hint⟩ := hclos (x : Matrix n n ℂ) hx_mem
      have hx_eq : x = ⟨(x : Matrix n n ℂ), hso⟩ := Subtype.ext rfl
      rw [hx_eq]
      exact hint

end SpecialOrthogonalConj

/-! ### 2. Split even orthogonal conjugation `SO(J_D, ℂ)` on `typeD l ℂ` -/

section TypeDConj

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem JD_mul_JD (l : Type*) [DecidableEq l] [Fintype l] :
    LieAlgebra.Orthogonal.JD l ℂ * LieAlgebra.Orthogonal.JD l ℂ = 1 := by
  rw [LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_multiply]
  simp

private noncomputable def typeDEquivSoSelf (l : Type*) [DecidableEq l] [Fintype l] :
    LieAlgebra.Orthogonal.typeD l ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (l ⊕ l) ℂ :=
  (LieAlgebra.Orthogonal.typeDEquivSo' l ℂ).trans
    (LieAlgebra.Orthogonal.soIndefiniteEquiv l l ℂ Complex.I_mul_I)

/-- `LieAlgebra.Orthogonal.typeD l ℂ` has nondegenerate Killing form whenever
`2 ≤ Fintype.card l`. -/
theorem isKilling_typeD (l : Type*) [DecidableEq l] [Fintype l] (hl : 2 ≤ Fintype.card l) :
    LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.typeD l ℂ) := by
  have hcard : 3 ≤ Fintype.card (l ⊕ l) := by simp; omega
  have _ : LieAlgebra.IsKilling ℂ (LieAlgebra.Orthogonal.so (l ⊕ l) ℂ) := isKilling_so hcard
  exact LieAlgebra.isKilling_of_equiv (typeDEquivSoSelf l).symm

private theorem typeD_conj_mem {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (_hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ)
    {A : Matrix (l ⊕ l) (l ⊕ l) ℂ} (hA : A ∈ LieAlgebra.Orthogonal.typeD l ℂ) :
    x * A * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) ∈
      LieAlgebra.Orthogonal.typeD l ℂ := by
  change A ∈ skewAdjointMatricesSubmodule (LieAlgebra.Orthogonal.JD l ℂ) at hA
  rw [mem_skewAdjointMatricesSubmodule] at hA
  change Aᵀ * LieAlgebra.Orthogonal.JD l ℂ = LieAlgebra.Orthogonal.JD l ℂ * (-A) at hA
  change _ ∈ skewAdjointMatricesSubmodule (LieAlgebra.Orthogonal.JD l ℂ)
  rw [mem_skewAdjointMatricesSubmodule]
  change (x * A * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ))ᵀ *
      LieAlgebra.Orthogonal.JD l ℂ =
    LieAlgebra.Orthogonal.JD l ℂ *
      (-(x * A * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ)))
  have hJD_T : (LieAlgebra.Orthogonal.JD l ℂ)ᵀ = LieAlgebra.Orthogonal.JD l ℂ := by
    rw [LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_transpose]; simp
  have h1 : xᵀ * LieAlgebra.Orthogonal.JD l ℂ =
      LieAlgebra.Orthogonal.JD l ℂ *
        (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by
    calc xᵀ * LieAlgebra.Orthogonal.JD l ℂ
        = (LieAlgebra.Orthogonal.JD l ℂ * LieAlgebra.Orthogonal.JD l ℂ) *
            (xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by
          rw [JD_mul_JD, Matrix.one_mul]
      _ = LieAlgebra.Orthogonal.JD l ℂ *
            (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by
          simp only [Matrix.mul_assoc]
  calc (x * A * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ))ᵀ *
        LieAlgebra.Orthogonal.JD l ℂ
      = LieAlgebra.Orthogonal.JD l ℂ * x * LieAlgebra.Orthogonal.JD l ℂ * Aᵀ *
          (xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hJD_T, Matrix.mul_assoc]
    _ = LieAlgebra.Orthogonal.JD l ℂ * x * LieAlgebra.Orthogonal.JD l ℂ *
          (Aᵀ * LieAlgebra.Orthogonal.JD l ℂ) *
          (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by
        rw [h1]
        simp only [Matrix.mul_assoc]
    _ = LieAlgebra.Orthogonal.JD l ℂ * x *
          ((LieAlgebra.Orthogonal.JD l ℂ * LieAlgebra.Orthogonal.JD l ℂ) * (-A)) *
          (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by
        rw [hA]
        simp [Matrix.mul_assoc]
    _ = LieAlgebra.Orthogonal.JD l ℂ *
          (-(x * A * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ))) := by
        rw [JD_mul_JD, Matrix.one_mul]
        simp [Matrix.mul_assoc]

private theorem typeD_inv_props {l : Type*} [DecidableEq l] [Fintype l]
    {x : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ) :
    x⁻¹ = LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ ∧
    x⁻¹ * x = 1 ∧ x * x⁻¹ = 1 ∧
    (x⁻¹)ᵀ * LieAlgebra.Orthogonal.JD l ℂ * x⁻¹ = LieAlgebra.Orthogonal.JD l ℂ := by
  have hl : (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) * x = 1 := by
    calc (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) * x
        = LieAlgebra.Orthogonal.JD l ℂ * (xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hxO, JD_mul_JD]
  have hr : x * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) = 1 :=
    mul_eq_one_comm.mp hl
  have hinv : x⁻¹ = LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ :=
    Matrix.inv_eq_right_inv hr
  have hinv_T : (x⁻¹)ᵀ = LieAlgebra.Orthogonal.JD l ℂ * x * LieAlgebra.Orthogonal.JD l ℂ := by
    have hJD_T : (LieAlgebra.Orthogonal.JD l ℂ)ᵀ = LieAlgebra.Orthogonal.JD l ℂ := by
      rw [LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_transpose]; simp
    rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJD_T,
      Matrix.mul_assoc]
  refine ⟨hinv, hinv.symm ▸ hl, hinv.symm ▸ hr, ?_⟩
  calc (x⁻¹)ᵀ * LieAlgebra.Orthogonal.JD l ℂ * x⁻¹
      = (LieAlgebra.Orthogonal.JD l ℂ * x * LieAlgebra.Orthogonal.JD l ℂ) *
          LieAlgebra.Orthogonal.JD l ℂ *
          (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ) := by rw [hinv_T, hinv]
    _ = LieAlgebra.Orthogonal.JD l ℂ *
          (x * (LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (LieAlgebra.Orthogonal.JD l ℂ) (LieAlgebra.Orthogonal.JD l ℂ),
          JD_mul_JD, Matrix.one_mul]
    _ = LieAlgebra.Orthogonal.JD l ℂ := by rw [hr, Matrix.mul_one]

private theorem typeD_inv_eq {l : Type*} [DecidableEq l] [Fintype l]
    {x : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ) :
    x⁻¹ = LieAlgebra.Orthogonal.JD l ℂ * xᵀ * LieAlgebra.Orthogonal.JD l ℂ :=
  (typeD_inv_props hxO).1

private theorem typeD_inv_mul {l : Type*} [DecidableEq l] [Fintype l]
    {x : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ) :
    x⁻¹ * x = 1 :=
  (typeD_inv_props hxO).2.1

private theorem typeD_mul_inv {l : Type*} [DecidableEq l] [Fintype l]
    {x : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ) :
    x * x⁻¹ = 1 :=
  (typeD_inv_props hxO).2.2.1

private theorem typeD_inv_orth {l : Type*} [DecidableEq l] [Fintype l]
    {x : Matrix (l ⊕ l) (l ⊕ l) ℂ}
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ) :
    (x⁻¹)ᵀ * LieAlgebra.Orthogonal.JD l ℂ * x⁻¹ = LieAlgebra.Orthogonal.JD l ℂ :=
  (typeD_inv_props hxO).2.2.2

/-- Conjugation action `Ad x : A ↦ x A x⁻¹` of a matrix `x` preserving
`LieAlgebra.Orthogonal.JD l ℂ` (`xᵀ * JD l ℂ * x = JD l ℂ`) on `LieAlgebra.Orthogonal.typeD l ℂ`.
-/
noncomputable def typeDConj {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ) :
    LieAlgebra.Orthogonal.typeD l ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.typeD l ℂ where
  toFun A := ⟨x * A.1 * x⁻¹, by
    rw [typeD_inv_eq hxO]
    exact typeD_conj_mem x hxO A.2⟩
  map_add' _ _ := Subtype.ext <| by simp [mul_add, add_mul]
  map_smul' _ _ := Subtype.ext <| by simp
  map_lie' {A B} := Subtype.ext <| by
    have hx := typeD_inv_mul hxO
    change x * (A.1 * B.1 - B.1 * A.1) * x⁻¹ =
      (x * A.1 * x⁻¹) * (x * B.1 * x⁻¹) - (x * B.1 * x⁻¹) * (x * A.1 * x⁻¹)
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc x * (A.1 * B.1) * x⁻¹ - x * (B.1 * A.1) * x⁻¹
        = x * (A.1 * 1 * B.1) * x⁻¹ - x * (B.1 * 1 * A.1) * x⁻¹ := by simp only [Matrix.mul_one]
      _ = _ := by rw [← hx]; simp only [Matrix.mul_assoc]
  invFun A := ⟨x⁻¹ * A.1 * x, by
    have hinv_inv : (x⁻¹)⁻¹ = x := Matrix.inv_eq_right_inv (typeD_inv_mul hxO)
    have hxinvO := typeD_inv_orth hxO
    have h := typeD_conj_mem x⁻¹ hxinvO A.2
    rwa [← typeD_inv_eq hxinvO, hinv_inv] at h⟩
  left_inv A := Subtype.ext <| by
    have hl := typeD_inv_mul hxO
    change x⁻¹ * (x * A.1 * x⁻¹) * x = A.1
    simp only [Matrix.mul_assoc, hl, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  right_inv A := Subtype.ext <| by
    have hr := typeD_mul_inv hxO
    change x * (x⁻¹ * A.1 * x) * x⁻¹ = A.1
    simp only [Matrix.mul_assoc, hr, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hr, Matrix.one_mul]

@[simp]
theorem typeDConj_apply {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ)
    (A : LieAlgebra.Orthogonal.typeD l ℂ) :
    (typeDConj x hxO A : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      x * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * x⁻¹ := by
  rfl

/-- Every special orthogonal conjugation `typeDConj x hxO` (`xᵀ * JD l ℂ * x = JD l ℂ` and
`x.det = 1`) lies in `TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.typeD l ℂ)`. -/
theorem typeDConj_mem_intLieAlgebra {l : Type*} [DecidableEq l] [Fintype l]
    (x : Matrix (l ⊕ l) (l ⊕ l) ℂ)
    (hxO : xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x = LieAlgebra.Orthogonal.JD l ℂ)
    (hxdet : x.det = 1) :
    let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.typeD l ℂ) := TauCeti.ratLieAlgebra ℂ _
    LinearMap.GeneralLinearGroup.ofLinearEquiv (typeDConj x hxO).toLinearEquiv ∈
      TauCeti.intLieAlgebra ℂ (LieAlgebra.Orthogonal.typeD l ℂ) := by
  let _ : LieAlgebra ℚ (LieAlgebra.Orthogonal.so (l ⊕ l) ℂ) := TauCeti.ratLieAlgebra ℂ _
  let PD := LieAlgebra.Orthogonal.PD l ℂ
  let Pso := LieAlgebra.Orthogonal.Pso l l ℂ Complex.I
  let PsoInv := LieAlgebra.Orthogonal.Pso l l ℂ (-Complex.I)
  let PDInv := (2⁻¹ : ℂ) • PDᵀ
  let P := PD * Pso
  let Pinv := PsoInv * PDInv
  have hPD_r : PD * PDInv = 1 := by
    dsimp [PDInv, PD]
    simpa [invOf_eq_inv] using LieAlgebra.Orthogonal.pd_inv l ℂ
  have hPso_r : Pso * PsoInv = 1 := LieAlgebra.Orthogonal.pso_inv l l ℂ Complex.I_mul_I
  have hP_r : P * Pinv = 1 := by
    calc (PD * Pso) * (PsoInv * PDInv) = PD * (Pso * PsoInv) * PDInv := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hPso_r, Matrix.mul_one, hPD_r]
  have hP_l : Pinv * P = 1 := mul_eq_one_comm.mp hP_r
  have hPTJP : Pᵀ * LieAlgebra.Orthogonal.JD l ℂ * P = (2 : ℂ) • 1 := by
    have hPso_T : Psoᵀ = Pso := by simp [Pso, LieAlgebra.Orthogonal.Pso]
    calc (PD * Pso)ᵀ * LieAlgebra.Orthogonal.JD l ℂ * (PD * Pso)
        = Psoᵀ * (PDᵀ * LieAlgebra.Orthogonal.JD l ℂ * PD) * Pso := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Psoᵀ * ((2 : ℂ) • LieAlgebra.Orthogonal.S l ℂ) * Pso := by
          rw [LieAlgebra.Orthogonal.jd_transform]
      _ = (2 : ℂ) • (Psoᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal l l ℂ * Pso) := by
          simp [LieAlgebra.Orthogonal.S]
      _ = (2 : ℂ) • 1 := by
          rw [LieAlgebra.Orthogonal.indefiniteDiagonal_transform l l ℂ Complex.I_mul_I]
  have hPinv_orth : Pinvᵀ * Pinv = (2⁻¹ : ℂ) • LieAlgebra.Orthogonal.JD l ℂ := by
    have hl' : Pinvᵀ * Pᵀ = 1 := by
      rw [← Matrix.transpose_mul, hP_r, Matrix.transpose_one]
    calc Pinvᵀ * Pinv
        = Pinvᵀ * (1 * Pinv) := by rw [Matrix.one_mul]
      _ = Pinvᵀ * (((2⁻¹ : ℂ) • ((2 : ℂ) • (1 : Matrix (l ⊕ l) (l ⊕ l) ℂ))) * Pinv) := by
          rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = (2⁻¹ : ℂ) • (Pinvᵀ * ((Pᵀ * LieAlgebra.Orthogonal.JD l ℂ * P) * Pinv)) := by
          rw [← hPTJP, Matrix.smul_mul, Matrix.mul_smul]
      _ = (2⁻¹ : ℂ) • ((Pinvᵀ * Pᵀ) * LieAlgebra.Orthogonal.JD l ℂ * (P * Pinv)) := by
          simp only [Matrix.mul_assoc]
      _ = (2⁻¹ : ℂ) • LieAlgebra.Orthogonal.JD l ℂ := by
          rw [hl', hP_r, Matrix.one_mul, Matrix.mul_one]
  let hP_inv_inst : Invertible P := invertibleOfRightInverse P Pinv hP_r
  have hso_eq : skewAdjointMatricesLieSubalgebra (Pᵀ * LieAlgebra.Orthogonal.JD l ℂ * P) =
      LieAlgebra.Orthogonal.so (l ⊕ l) ℂ := by
    ext A
    rw [hPTJP, ← val_unitOfInvertible (2 : ℂ), ← Units.smul_def,
      mem_skewAdjointMatricesLieSubalgebra_unit_smul]
    rfl
  have hso_coe :
      (skewAdjointMatricesLieSubalgebra (Pᵀ * LieAlgebra.Orthogonal.JD l ℂ * P) :
        Set (Matrix (l ⊕ l) (l ⊕ l) ℂ)) =
      (LieAlgebra.Orthogonal.so (l ⊕ l) ℂ : Set (Matrix (l ⊕ l) (l ⊕ l) ℂ)) :=
    congrArg SetLike.coe hso_eq
  let eD : LieAlgebra.Orthogonal.typeD l ℂ ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so (l ⊕ l) ℂ :=
    (skewAdjointMatricesLieSubalgebraEquiv (LieAlgebra.Orthogonal.JD l ℂ) P hP_inv_inst).trans
      (LieEquiv.ofEq _ _ hso_coe)
  let y_mat : Matrix (l ⊕ l) (l ⊕ l) ℂ := Pinv * x * P
  have hy_orth : y_matᵀ * y_mat = 1 := by
    calc (Pinv * x * P)ᵀ * (Pinv * x * P)
        = Pᵀ * xᵀ * (Pinvᵀ * Pinv) * x * P := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (2⁻¹ : ℂ) • (Pᵀ * (xᵀ * LieAlgebra.Orthogonal.JD l ℂ * x) * P) := by
          rw [hPinv_orth]
          simp [Matrix.mul_assoc]
      _ = (2⁻¹ : ℂ) • (Pᵀ * LieAlgebra.Orthogonal.JD l ℂ * P) := by rw [hxO]
      _ = (2⁻¹ : ℂ) • (2 : ℂ) • (1 : Matrix (l ⊕ l) (l ⊕ l) ℂ) := by rw [hPTJP]
      _ = 1 := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hy_det : y_mat.det = 1 := by
    have hPdet : Pinv.det * P.det = 1 := by
      rw [← Matrix.det_mul, hP_l, Matrix.det_one]
    calc (Pinv * x * P).det = Pinv.det * x.det * P.det := by simp [Matrix.det_mul]
      _ = Pinv.det * P.det * x.det := by ring
      _ = 1 := by rw [hPdet, hxdet, one_mul]
  have hy_mem : y_mat ∈ Matrix.specialOrthogonalGroup (l ⊕ l) ℂ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (l ⊕ l) ℂ).mpr hy_orth, hy_det⟩
  let y : Matrix.specialOrthogonalGroup (l ⊕ l) ℂ := ⟨y_mat, hy_mem⟩
  have hP_inv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hP_r
  have heD_apply : ∀ A : LieAlgebra.Orthogonal.typeD l ℂ,
      (eD A : Matrix (l ⊕ l) (l ⊕ l) ℂ) = Pinv * A.1 * P := fun A ↦ by
    let A' : skewAdjointMatricesLieSubalgebra (LieAlgebra.Orthogonal.JD l ℂ) := ⟨A.1, A.2⟩
    change ((skewAdjointMatricesLieSubalgebraEquiv (LieAlgebra.Orthogonal.JD l ℂ) P hP_inv_inst
      A' : skewAdjointMatricesLieSubalgebra (Pᵀ * LieAlgebra.Orthogonal.JD l ℂ * P)) :
      Matrix (l ⊕ l) (l ⊕ l) ℂ) = Pinv * A.1 * P
    rw [skewAdjointMatricesLieSubalgebraEquiv_apply, hP_inv_eq]
  have hy_inv_eq : ((y⁻¹ : Matrix.specialOrthogonalGroup (l ⊕ l) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      Pinv * x⁻¹ * P := by
    have hmul : (Pinv * x⁻¹ * P) * (y : Matrix (l ⊕ l) (l ⊕ l) ℂ) = 1 := by
      calc (Pinv * x⁻¹ * P) * (Pinv * x * P)
          = Pinv * x⁻¹ * (P * Pinv) * x * P := by simp [Matrix.mul_assoc]
        _ = Pinv * (x⁻¹ * x) * P := by rw [hP_r, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [typeD_inv_mul hxO, Matrix.mul_one, hP_l]
    calc ((y⁻¹ : Matrix.specialOrthogonalGroup (l ⊕ l) ℂ) : Matrix (l ⊕ l) (l ⊕ l) ℂ)
        = (Pinv * x⁻¹ * P) * (y : Matrix (l ⊕ l) (l ⊕ l) ℂ) *
            ((y⁻¹ : Matrix.specialOrthogonalGroup (l ⊕ l) ℂ) :
              Matrix (l ⊕ l) (l ⊕ l) ℂ) := by
          rw [hmul, Matrix.one_mul]
      _ = Pinv * x⁻¹ * P := by rw [Matrix.mul_assoc, soGroup_mul_inv_coe y, Matrix.mul_one]
  refine mem_intLieAlgebra_of_lieEquiv eD.symm (τ₁ := soConj y) (τ₂ := typeDConj x hxO) ?_
    (soConj_mem_intLieAlgebra y)
  intro A
  apply Subtype.ext
  have heDsymm : ∀ C : LieAlgebra.Orthogonal.so (l ⊕ l) ℂ,
      Pinv * (eD.symm C : Matrix (l ⊕ l) (l ⊕ l) ℂ) * P =
        (C : Matrix (l ⊕ l) (l ⊕ l) ℂ) := fun C ↦ by
    rw [← heD_apply (eD.symm C), LieEquiv.apply_symm_apply]
  have hinj : ∀ M₁ M₂ : Matrix (l ⊕ l) (l ⊕ l) ℂ, Pinv * M₁ * P = Pinv * M₂ * P → M₁ = M₂ := by
    intro M₁ M₂ h
    calc M₁ = (P * Pinv) * M₁ * (P * Pinv) := by rw [hP_r, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Pinv * M₁ * P) * Pinv := by simp [Matrix.mul_assoc]
      _ = P * (Pinv * M₂ * P) * Pinv := by rw [h]
      _ = (P * Pinv) * M₂ * (P * Pinv) := by simp only [Matrix.mul_assoc]
      _ = M₂ := by rw [hP_r, Matrix.one_mul, Matrix.mul_one]
  apply hinj
  rw [heDsymm, soConj_apply, typeDConj_apply, hy_inv_eq]
  change (Pinv * x * P) * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * (Pinv * x⁻¹ * P) =
    Pinv * (x * (eD.symm A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * x⁻¹) * P
  have h1 : (Pinv * x * P) * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * (Pinv * x⁻¹ * P) =
      Pinv * x * (P * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * Pinv) * x⁻¹ * P := by
    simp [Matrix.mul_assoc]
  have h2 : P * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * Pinv =
      (eD.symm A : Matrix (l ⊕ l) (l ⊕ l) ℂ) := by
    calc P * (A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * Pinv
        = P * (Pinv * (eD.symm A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * P) * Pinv := by
          rw [heDsymm]
      _ = (P * Pinv) * (eD.symm A : Matrix (l ⊕ l) (l ⊕ l) ℂ) * (P * Pinv) := by
          simp only [Matrix.mul_assoc]
      _ = (eD.symm A : Matrix (l ⊕ l) (l ⊕ l) ℂ) := by
          rw [hP_r, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2]
  simp [Matrix.mul_assoc]

end TypeDConj

end Papers.arxiv_2211_00979

