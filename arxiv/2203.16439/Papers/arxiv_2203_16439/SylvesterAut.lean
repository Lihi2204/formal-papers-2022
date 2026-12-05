module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Yaya Li, Wei Cheng, Dean
   Crnković, Denis Krotov, Patrick Solé, "Self-dual Hadamard bent sequences", arXiv:2203.16439,
   https://arxiv.org/abs/2203.16439, DOI: https://doi.org/10.1007/s11424-023-2276-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16439.MonomialAut
public import PaperLib.LinearAlgebra.Matrix.OrthogonalF2
public import Mathlib.InformationTheory.Hamming

/-!
# Automorphism Group and Strong Automorphism Group of the Sylvester Matrix

This module formalizes Section 3.1 (lines 220–309) of Shi et al., "Self-dual Hadamard bent
sequences" (`arXiv:2203.16439v1`), characterizing the extended affine transformations in
`hadamardAut (Matrix.sylvesterZMod2 m)` and `hadamardSAut (Matrix.sylvesterZMod2 m)`:

1. **Extended affine transforms `T_{A,b,d,c}`**: `extAffineTransform`, `extAffineMatrix`,
   `extAffineMatrix_mulVec`, `extAffineMonomial`, `invTransposeGL`, and `dualExtAffineSign`.
2. **Intertwining identity & Theorem 1 (erratum + repair)**:
   - `sylvesterZMod2_mul_extAffineMatrix` and `extAffineMatrix_mul_sylvesterZMod2` prove
     `S_v * T_{A,b,d,c} = T_{(A⁻¹)ᵀ, d, b, c(-1)^{⟨b,d⟩}} * S_v`.
   - `thmOne_literal_witness` and `thmOne_literal_disproof` refute the literal claim
     `(P, op Q) ∈ Aut(S_v)` at `m = 2` (`v = 4`), where `P * S_4 * Q = -S_4 ≠ S_4`.
   - `thmOne_repaired_aut` proves `(P, op Q⁻¹) ∈ hadamardAut (Matrix.sylvesterZMod2 m)`.
3. **Parameter injectivity & Corollary 1**: `extAffineMatrix_inj`,
   `even_hammingWeight_iff_dotProduct_self_eq_zero`, and `coroOne_extAffine_mem_sAut_iff`.
4. **Count `|O_m| * 2^m`, permutation centralizer, and small-`m` errata**: `extAffineSAutSet`,
   `card_extAffineSAutSet` (`1 ≤ m`) with sharpness `card_extAffineSAutSet_zero` (`= 2`),
   `orthogonalGLSubtypeEquiv`, `hadamardPermCentralizerSylvesterEquiv`, Janusz's formulas
   (`card_orthogonalGroup_zmodTwo_even`, `card_orthogonalGroup_zmodTwo_odd`), small-`m` counts
   (`orthogonalGroup_zmodTwo_small_cards`), and refutations of `8, 768, 1474560` at
   `m = 3, 5, 7` (`orthogonalGroup_zmodTwo_three_ne_eight`,
   `orthogonalGroup_zmodTwo_five_ne_768`, `orthogonalGroup_zmodTwo_seven_ne_1474560`,
   `remark_small_odd_errata_disproof`).

## Verification

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_16439

open scoped Matrix

section ZModTwoHelpers

private lemma zmodTwo_dichotomy : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private lemma zmodTwo_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

private lemma zmodTwo_vec_add_self {m : ℕ} (u : Fin m → ZMod 2) : u + u = 0 :=
  funext fun i ↦ zmodTwo_add_self (u i)

private lemma zmodTwo_add_cancel_right {m : ℕ} (u v : Fin m → ZMod 2) : u + v + v = u := by
  rw [add_assoc, zmodTwo_vec_add_self, add_zero]

private lemma zmodTwo_sign_mul (u v : ZMod 2) :
    (if u = 0 then (1 : ℝ) else -1) * (if v = 0 then 1 else -1) =
      if u + v = 0 then 1 else -1 := by
  rcases zmodTwo_dichotomy u with rfl | rfl <;> rcases zmodTwo_dichotomy v with rfl | rfl <;>
    simp [show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma zmodTwo_sign_sq (u : ZMod 2) :
    (if u = 0 then (1 : ℝ) else -1) * (if u = 0 then 1 else -1) = 1 := by
  rw [zmodTwo_sign_mul, zmodTwo_add_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private lemma zmodTwo_sign_eq_iff {u v : ZMod 2} :
    (if u = 0 then (1 : ℝ) else -1) = (if v = 0 then 1 else -1) ↔ u = v := by
  rcases zmodTwo_dichotomy u with rfl | rfl <;> rcases zmodTwo_dichotomy v with rfl | rfl <;>
    simp [show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide] <;> norm_num

private lemma zmodTwo_sign_mul_mem_signs {c : ℝ} (hc : c = 1 ∨ c = -1) (u : ZMod 2) :
    c * (if u = 0 then 1 else -1) = 1 ∨ c * (if u = 0 then 1 else -1) = -1 := by
  rcases hc with rfl | rfl <;> rcases zmodTwo_dichotomy u with rfl | rfl <;>
    simp [show (1 : ZMod 2) ≠ 0 by decide]

private lemma gl_mul_inv_mulVec {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (x : Fin m → ZMod 2) : A.1 *ᵥ (A⁻¹.1 *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

private lemma gl_inv_mul_mulVec {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (x : Fin m → ZMod 2) : A⁻¹.1 *ᵥ (A.1 *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end ZModTwoHelpers

section ExtendedAffineTransform

/-- Action of `T_{A,b,d,c}`: `x ↦ f (A⁻¹ x + A⁻¹ b) * (-1) ^ ⟨d, x⟩ * c`. -/
def extAffineTransform {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (f : (Fin m → ZMod 2) → ℝ) : (Fin m → ZMod 2) → ℝ :=
  fun x ↦ f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if d ⬝ᵥ x = 0 then 1 else -1) * c

/-- Definitional unfolding of `extAffineTransform`. -/
theorem extAffineTransform_def {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (f : (Fin m → ZMod 2) → ℝ) :
    extAffineTransform A b d c f =
      fun x ↦ f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if d ⬝ᵥ x = 0 then 1 else -1) * c := by rfl

/-- Pointwise evaluation of `extAffineTransform`. -/
@[simp, grind =]
theorem extAffineTransform_apply {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (f : (Fin m → ZMod 2) → ℝ) (x : Fin m → ZMod 2) :
    extAffineTransform A b d c f x =
      f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if d ⬝ᵥ x = 0 then 1 else -1) * c := by rfl

/-- Matrix representation `T_{A,b,d,c}` satisfying `*ᵥ f = extAffineTransform A b d c f`. -/
def extAffineMatrix {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ :=
  Matrix.of fun x z ↦
    if z = A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b then c * (if d ⬝ᵥ x = 0 then 1 else -1) else 0

/-- Definitional unfolding of `extAffineMatrix`. -/
theorem extAffineMatrix_def {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) :
    extAffineMatrix A b d c = Matrix.of fun x z ↦
      if z = A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b then c * (if d ⬝ᵥ x = 0 then 1 else -1) else 0 := by rfl

/-- Entrywise evaluation of `extAffineMatrix`. -/
@[simp, grind =]
theorem extAffineMatrix_apply {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (x z : Fin m → ZMod 2) :
    extAffineMatrix A b d c x z =
      if z = A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b then c * (if d ⬝ᵥ x = 0 then 1 else -1) else 0 := by rfl

/-- Left multiplication by `extAffineMatrix A b d c` equals `extAffineTransform A b d c`. -/
theorem extAffineMatrix_mulVec {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (f : (Fin m → ZMod 2) → ℝ) :
    extAffineMatrix A b d c *ᵥ f = extAffineTransform A b d c f := by
  ext x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) fun z hz ↦ by
    rw [extAffineMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hz h).elim, zero_mul]]
  rw [extAffineMatrix_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, extAffineTransform_apply]
  ring

private def affineZMod2Perm {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b : Fin m → ZMod 2) : Equiv.Perm (Fin m → ZMod 2) where
  toFun z := A.1 *ᵥ z + b
  invFun x := A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b
  left_inv z := by dsimp; rw [Matrix.mulVec_add, gl_inv_mul_mulVec, zmodTwo_add_cancel_right]
  right_inv x := by
    dsimp; rw [Matrix.mulVec_add, gl_mul_inv_mulVec, gl_mul_inv_mulVec, zmodTwo_add_cancel_right]

/-- For `c ∈ {1, -1}`, `extAffineMatrix A b d c` is a real generalized permutation matrix. -/
theorem extAffineMatrix_isGeneralizedPermutation {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (b d : Fin m → ZMod 2)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    (extAffineMatrix A b d c).IsGeneralizedPermutation := by
  rw [Matrix.isGeneralizedPermutation_iff]
  let σ : Equiv.Perm (Fin m → ZMod 2) := affineZMod2Perm A b
  let w : (Fin m → ZMod 2) → ℝ := fun x ↦ c * (if d ⬝ᵥ x = 0 then 1 else -1)
  refine ⟨σ, w, fun x ↦ ?_, fun x z ↦ ?_⟩
  · rcases zmodTwo_sign_mul_mem_signs hc (d ⬝ᵥ x) with h | h <;> dsimp [w] <;> rw [h] <;> norm_num
  · have hiff : σ z = x ↔ z = A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b := (Equiv.eq_symm_apply σ).symm
    rw [extAffineMatrix_apply]; simp only [hiff, w]

/-- The extended affine transform `T_{A,b,d,c}` bundled in `monomialSubgroup`. -/
def extAffineMonomial {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    monomialSubgroup (Fin m → ZMod 2) :=
  mkMonomial (extAffineMatrix A b d c) (extAffineMatrix_isGeneralizedPermutation A b d hc)

/-- Underlying real matrix of `extAffineMonomial A b d c hc`. -/
@[simp]
theorem coe_extAffineMonomial {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) (c : ℝ) (hc : c = 1 ∨ c = -1) :
    (((extAffineMonomial A b d c hc : monomialSubgroup (Fin m → ZMod 2)) :
      Matrix.unitaryGroup (Fin m → ZMod 2) ℝ) :
      Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ) = extAffineMatrix A b d c :=
  coe_mkMonomial _ _

/-- Inverse-transpose `(A⁻¹)ᵀ` of `A : GL (Fin m) (ZMod 2)`. -/
def invTransposeGL {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    Matrix.GeneralLinearGroup (Fin m) (ZMod 2) where
  val := (A⁻¹.1)ᵀ
  inv := A.1ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Underlying matrix of `invTransposeGL A` is `(A⁻¹.1)ᵀ`. -/
@[simp] theorem coe_invTransposeGL {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    (invTransposeGL A).1 = (A⁻¹.1)ᵀ := by rfl

/-- Underlying matrix of `(invTransposeGL A)⁻¹` is `A.1ᵀ`. -/
theorem coe_inv_invTransposeGL {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) : ((invTransposeGL A)⁻¹).1 = A.1ᵀ := by rfl

/-- `invTransposeGL` is an involution on `Matrix.GeneralLinearGroup (Fin m) (ZMod 2)`. -/
@[simp] theorem invTransposeGL_invTransposeGL {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) :
    invTransposeGL (invTransposeGL A) = A :=
  Units.ext (by rw [coe_invTransposeGL, coe_inv_invTransposeGL, Matrix.transpose_transpose])

/-- `invTransposeGL 1 = 1`. -/
@[simp] theorem invTransposeGL_one {m : ℕ} :
    invTransposeGL (1 : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) = 1 :=
  Units.ext (by rw [coe_invTransposeGL]; simp)

/-- Dual scalar sign `c * (-1) ^ ⟨b, d⟩` appearing in Theorem 1. -/
def dualExtAffineSign {m : ℕ} (b d : Fin m → ZMod 2) (c : ℝ) : ℝ :=
  c * (if b ⬝ᵥ d = 0 then 1 else -1)

/-- Definitional unfolding of `dualExtAffineSign`. -/
theorem dualExtAffineSign_def {m : ℕ} (b d : Fin m → ZMod 2) (c : ℝ) :
    dualExtAffineSign b d c = c * (if b ⬝ᵥ d = 0 then 1 else -1) := by rfl

/-- Evaluation of `dualExtAffineSign`. -/
@[simp, grind =] theorem dualExtAffineSign_apply {m : ℕ} (b d : Fin m → ZMod 2) (c : ℝ) :
    dualExtAffineSign b d c = c * (if b ⬝ᵥ d = 0 then 1 else -1) := by rfl

/-- If `c ∈ {1, -1}`, then `dualExtAffineSign b d c ∈ {1, -1}`. -/
theorem dualExtAffineSign_mem_signs {m : ℕ} (b d : Fin m → ZMod 2) {c : ℝ}
    (hc : c = 1 ∨ c = -1) : dualExtAffineSign b d c = 1 ∨ dualExtAffineSign b d c = -1 :=
  zmodTwo_sign_mul_mem_signs hc (b ⬝ᵥ d)

/-- Applying `dualExtAffineSign` twice with swapped arguments recovers `c`. -/
theorem dualExtAffineSign_involutive {m : ℕ} (b d : Fin m → ZMod 2) (c : ℝ) :
    dualExtAffineSign d b (dualExtAffineSign b d c) = c := by
  rw [dualExtAffineSign_apply, dualExtAffineSign_apply, dotProduct_comm d b, mul_assoc,
    zmodTwo_sign_sq, mul_one]

end ExtendedAffineTransform

section IntertwiningAndTheoremOne

/-- **Intertwining calculation (vector level)**:
`S_v (T_{A,b,d,c} f) = T_{(A⁻¹)ᵀ, d, b, c'} (S_v f)` where `c' = c * (-1) ^ ⟨b, d⟩`. -/
theorem sylvesterZMod2_mulVec_extAffineTransform {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (b d : Fin m → ZMod 2) (c : ℝ)
    (f : (Fin m → ZMod 2) → ℝ) :
    Matrix.sylvesterZMod2 m *ᵥ extAffineTransform A b d c f =
      extAffineTransform (invTransposeGL A) d b (dualExtAffineSign b d c)
        (Matrix.sylvesterZMod2 m *ᵥ f) := by
  ext y
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ x : Fin m → ZMod 2,
      Matrix.sylvesterZMod2 m y x * extAffineTransform A b d c f x =
        c * (f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if (y + d) ⬝ᵥ x = 0 then 1 else -1)) := fun x ↦ by
    rw [Matrix.sylvesterZMod2_apply, extAffineTransform_apply]
    calc (if y ⬝ᵥ x = 0 then (1 : ℝ) else -1) *
          (f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if d ⬝ᵥ x = 0 then 1 else -1) * c)
        = c * (f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) *
            ((if y ⬝ᵥ x = 0 then (1 : ℝ) else -1) * (if d ⬝ᵥ x = 0 then 1 else -1))) := by ring
      _ = c * (f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if (y + d) ⬝ᵥ x = 0 then 1 else -1)) := by
            rw [zmodTwo_sign_mul, add_dotProduct]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  let σ := affineZMod2Perm A b
  have hsum : ∑ x : Fin m → ZMod 2,
        f (A⁻¹.1 *ᵥ x + A⁻¹.1 *ᵥ b) * (if (y + d) ⬝ᵥ x = 0 then 1 else -1) =
      ∑ x' : Fin m → ZMod 2,
        f x' * (if (y + d) ⬝ᵥ (A.1 *ᵥ x' + b) = 0 then 1 else -1) := by
    refine Fintype.sum_equiv σ.symm _ _ fun x ↦ ?_
    change f (σ.symm x) * (if (y + d) ⬝ᵥ x = 0 then 1 else -1) =
      f (σ.symm x) * (if (y + d) ⬝ᵥ (σ (σ.symm x)) = 0 then 1 else -1)
    rw [σ.apply_symm_apply]
  have hsign : ∀ x' : Fin m → ZMod 2,
      (if (y + d) ⬝ᵥ (A.1 *ᵥ x' + b) = 0 then (1 : ℝ) else -1) =
        (if b ⬝ᵥ d = 0 then 1 else -1) * (if b ⬝ᵥ y = 0 then 1 else -1) *
          (if (A.1ᵀ *ᵥ y + A.1ᵀ *ᵥ d) ⬝ᵥ x' = 0 then 1 else -1) := fun x' ↦ by
    have hdot : (y + d) ⬝ᵥ (A.1 *ᵥ x' + b) =
        b ⬝ᵥ d + (b ⬝ᵥ y + (A.1ᵀ *ᵥ y + A.1ᵀ *ᵥ d) ⬝ᵥ x') := by
      rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_add,
        add_dotProduct, dotProduct_comm (y + d) b, dotProduct_add]
      ring
    rw [hdot, ← zmodTwo_sign_mul, ← zmodTwo_sign_mul, mul_assoc]
  have hfactor : ∑ x' : Fin m → ZMod 2,
        f x' * (if (y + d) ⬝ᵥ (A.1 *ᵥ x' + b) = 0 then (1 : ℝ) else -1) =
      (if b ⬝ᵥ d = 0 then (1 : ℝ) else -1) * (if b ⬝ᵥ y = 0 then 1 else -1) *
        ∑ x' : Fin m → ZMod 2,
          f x' * (if (A.1ᵀ *ᵥ y + A.1ᵀ *ᵥ d) ⬝ᵥ x' = 0 then 1 else -1) := by
    simp_rw [hsign]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_; ring
  have hsyl : ∑ x' : Fin m → ZMod 2,
        f x' * (if (A.1ᵀ *ᵥ y + A.1ᵀ *ᵥ d) ⬝ᵥ x' = 0 then 1 else -1) =
      (Matrix.sylvesterZMod2 m *ᵥ f) (A.1ᵀ *ᵥ y + A.1ᵀ *ᵥ d) := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x' _ ↦ by rw [Matrix.sylvesterZMod2_apply, mul_comm]
  rw [hsum, hfactor, hsyl, extAffineTransform_apply, coe_inv_invTransposeGL,
    dualExtAffineSign_apply]
  ring

/-- **Intertwining identity (matrix form I)**:
`S_v * T_{A,b,d,c} = T_{(A⁻¹)ᵀ, d, b, c(-1)^{⟨b,d⟩}} * S_v`. -/
theorem sylvesterZMod2_mul_extAffineMatrix {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (b d : Fin m → ZMod 2) (c : ℝ) :
    Matrix.sylvesterZMod2 m * extAffineMatrix A b d c =
      extAffineMatrix (invTransposeGL A) d b (dualExtAffineSign b d c) *
        Matrix.sylvesterZMod2 m := by
  ext x z
  have hv :
      (Matrix.sylvesterZMod2 m * extAffineMatrix A b d c) *ᵥ Pi.single z 1 =
        (extAffineMatrix (invTransposeGL A) d b (dualExtAffineSign b d c) *
          Matrix.sylvesterZMod2 m) *ᵥ Pi.single z 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, extAffineMatrix_mulVec,
      extAffineMatrix_mulVec, sylvesterZMod2_mulVec_extAffineTransform]
  simpa [Matrix.mulVec_single_one] using congrFun hv x

/-- **Intertwining identity (matrix form II)**:
`T_{A,b,d,c} * S_v = S_v * T_{(A⁻¹)ᵀ, d, b, c(-1)^{⟨b,d⟩}}`. -/
theorem extAffineMatrix_mul_sylvesterZMod2 {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (b d : Fin m → ZMod 2) (c : ℝ) :
    extAffineMatrix A b d c * Matrix.sylvesterZMod2 m =
      Matrix.sylvesterZMod2 m *
        extAffineMatrix (invTransposeGL A) d b (dualExtAffineSign b d c) := by
  have h := sylvesterZMod2_mul_extAffineMatrix (invTransposeGL A) d b (dualExtAffineSign b d c)
  rw [invTransposeGL_invTransposeGL, dualExtAffineSign_involutive] at h
  exact h.symm

/-- **Erratum witness for Theorem 1 at `m = 2` (`v = 4`)**: Taking `A = 1`, `b = d = ![1, 0]`,
and `c = 1`, `Q = T_{1, b, b, -1}` satisfies `Q^2 = -1`, so `P * S_4 * Q = -S_4 ≠ S_4`. -/
theorem thmOne_literal_witness :
    let A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := 1
    let b : Fin 2 → ZMod 2 := ![1, 0]
    let hc : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    (extAffineMonomial A b b 1 hc,
      MulOpposite.op (extAffineMonomial (invTransposeGL A) b b
        (dualExtAffineSign b b 1) (dualExtAffineSign_mem_signs b b hc))) ∉
      hadamardAut (Matrix.sylvesterZMod2 2) := by
  intro A b hc hmem
  rw [mem_hadamardAut_iff, coe_extAffineMonomial, coe_extAffineMonomial] at hmem
  have hbd : b ⬝ᵥ b = 1 := by simp [b, dotProduct, Fin.sum_univ_two]
  have hsign : dualExtAffineSign b b 1 = -1 := by rw [dualExtAffineSign_apply, hbd]; norm_num
  have hQsq : extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1) *
        extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1) = -1 := by
    ext x z
    have hv : (extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1) *
          extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1)) *ᵥ Pi.single z 1 =
        (-1 : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℝ) *ᵥ Pi.single z 1 := by
      rw [← Matrix.mulVec_mulVec, extAffineMatrix_mulVec, extAffineMatrix_mulVec]
      ext u; dsimp only [A]
      rw [extAffineTransform_apply, extAffineTransform_apply, invTransposeGL_one, hsign]
      simp only [inv_one, Units.val_one, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.neg_apply]
      rw [zmodTwo_add_cancel_right, dotProduct_add b u b, hbd]
      rcases zmodTwo_dichotomy (b ⬝ᵥ u) with hbu | hbu <;>
        simp [hbu, show (1 : ZMod 2) ≠ 0 by decide, show (1 : ZMod 2) + 1 = 0 by decide]
    simpa [Matrix.mulVec_single_one] using congrFun hv x
  have hS : -Matrix.sylvesterZMod2 2 = Matrix.sylvesterZMod2 2 := by
    calc -Matrix.sylvesterZMod2 2
        = Matrix.sylvesterZMod2 2 *
            (extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1) *
              extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1)) := by
            rw [hQsq, Matrix.mul_neg, Matrix.mul_one]
      _ = (extAffineMatrix A b b 1 * Matrix.sylvesterZMod2 2) *
            extAffineMatrix (invTransposeGL A) b b (dualExtAffineSign b b 1) := by
            rw [← Matrix.mul_assoc, ← extAffineMatrix_mul_sylvesterZMod2 A b b 1]
      _ = Matrix.sylvesterZMod2 2 := hmem
  have h00 := congrFun (congrFun hS 0) 0
  simp only [Matrix.neg_apply, Matrix.sylvesterZMod2_apply, dotProduct_zero, ↓reduceIte] at h00
  norm_num at h00

/-- **Explicit disproof of the literal Theorem 1**: `(T_{A,b,d,c}, T_{(A⁻¹)ᵀ,d,b,c'})` fails
to lie in `Aut(S_{2^m})` in general. -/
theorem thmOne_literal_disproof :
    ¬ (∀ (m : ℕ) (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
      (b d : Fin m → ZMod 2) (c : ℝ) (hc : c = 1 ∨ c = -1),
      (extAffineMonomial A b d c hc,
        MulOpposite.op (extAffineMonomial (invTransposeGL A) d b
          (dualExtAffineSign b d c) (dualExtAffineSign_mem_signs b d hc))) ∈
        hadamardAut (Matrix.sylvesterZMod2 m)) :=
  fun hfor ↦ thmOne_literal_witness (hfor 2 1 ![1, 0] ![1, 0] 1 (Or.inl rfl))

/-- **Repaired Theorem 1**: `(T_{A,b,d,c}, op (T_{(A⁻¹)ᵀ, d, b, c(-1)^{⟨b,d⟩}})⁻¹)` lies in
`hadamardAut (Matrix.sylvesterZMod2 m)` (i.e., `P * S_v * Qᵀ = S_v`). -/
theorem thmOne_repaired_aut {m : ℕ} (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2))
    (b d : Fin m → ZMod 2) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    (extAffineMonomial A b d c hc,
      MulOpposite.op (extAffineMonomial (invTransposeGL A) d b
        (dualExtAffineSign b d c) (dualExtAffineSign_mem_signs b d hc))⁻¹) ∈
      hadamardAut (Matrix.sylvesterZMod2 m) := by
  rw [mem_hadamardAut_iff, coe_monomialSubgroup_inv, coe_extAffineMonomial,
    coe_extAffineMonomial, extAffineMatrix_mul_sylvesterZMod2, Matrix.mul_assoc]
  have hmul := monomialSubgroup_mul_transpose
    (extAffineMonomial (invTransposeGL A) d b (dualExtAffineSign b d c)
      (dualExtAffineSign_mem_signs b d hc))
  rw [coe_extAffineMonomial] at hmul; rw [hmul, Matrix.mul_one]

end IntertwiningAndTheoremOne

section ParameterInjectivityAndCorollaryOne

/-- **Parameter uniqueness for `extAffineMatrix`** when `c₁, c₂ ∈ {1, -1}`. -/
theorem extAffineMatrix_inj {m : ℕ}
    {A₁ A₂ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)}
    {b₁ b₂ d₁ d₂ : Fin m → ZMod 2} {c₁ c₂ : ℝ}
    (hc₁ : c₁ = 1 ∨ c₁ = -1) (hc₂ : c₂ = 1 ∨ c₂ = -1) :
    extAffineMatrix A₁ b₁ d₁ c₁ = extAffineMatrix A₂ b₂ d₂ c₂ ↔
      A₁ = A₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  have haff : ∀ x : Fin m → ZMod 2,
      A₁⁻¹.1 *ᵥ x + A₁⁻¹.1 *ᵥ b₁ = A₂⁻¹.1 *ᵥ x + A₂⁻¹.1 *ᵥ b₂ := fun x ↦ by
    have hne : extAffineMatrix A₁ b₁ d₁ c₁ x (A₁⁻¹.1 *ᵥ x + A₁⁻¹.1 *ᵥ b₁) ≠ 0 := by
      rw [extAffineMatrix_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 rfl).elim]
      rcases zmodTwo_sign_mul_mem_signs hc₁ (d₁ ⬝ᵥ x) with h1 | h1 <;> rw [h1] <;> norm_num
    rw [h, extAffineMatrix_apply] at hne
    by_contra hne_z; exact hne (ite_eq_right_iff.mpr fun hz ↦ (hne_z hz).elim)
  have hb_inv : A₁⁻¹.1 *ᵥ b₁ = A₂⁻¹.1 *ᵥ b₂ := by simpa using haff 0
  have hA : A₁ = A₂ := inv_injective <| Units.ext <| by
    ext i j; have hx := haff (Pi.single j 1); rw [hb_inv] at hx
    simpa [Matrix.mulVec_single_one] using congrFun (add_right_cancel hx) i
  subst hA
  have hb : b₁ = b₂ := by simpa [gl_mul_inv_mulVec] using congrArg (A₁.1 *ᵥ ·) hb_inv
  subst hb
  have hc : c₁ = c₂ := by
    simpa [extAffineMatrix_apply] using congrFun (congrFun h 0) (A₁⁻¹.1 *ᵥ b₁)
  subst hc
  have hc₁_ne : c₁ ≠ 0 := by rcases hc₁ with rfl | rfl <;> norm_num
  refine ⟨rfl, rfl, ?_, rfl⟩
  ext i
  have hx := congrFun (congrFun h (Pi.single i 1)) (A₁⁻¹.1 *ᵥ Pi.single i 1 + A₁⁻¹.1 *ᵥ b₁)
  simp only [extAffineMatrix_apply, ↓reduceIte] at hx
  simpa [dotProduct_single, mul_one] using zmodTwo_sign_eq_iff.mp (mul_left_cancel₀ hc₁_ne hx)

/-- Parameter uniqueness for `extAffineMonomial`. -/
theorem extAffineMonomial_inj {m : ℕ}
    {A₁ A₂ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)}
    {b₁ b₂ d₁ d₂ : Fin m → ZMod 2} {c₁ c₂ : ℝ}
    (hc₁ : c₁ = 1 ∨ c₁ = -1) (hc₂ : c₂ = 1 ∨ c₂ = -1) :
    extAffineMonomial A₁ b₁ d₁ c₁ hc₁ = extAffineMonomial A₂ b₂ d₂ c₂ hc₂ ↔
      A₁ = A₂ ∧ b₁ = b₂ ∧ d₁ = d₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ (extAffineMatrix_inj hc₁ hc₂).mp ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  simpa [coe_extAffineMonomial] using congrArg (fun P : monomialSubgroup (Fin m → ZMod 2) ↦
    ((P : Matrix.unitaryGroup (Fin m → ZMod 2) ℝ) :
      Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ)) h

/-- Cast of the Hamming weight `hammingNorm b` to `ZMod 2` equals `∑ i, b i`. -/
theorem hammingNorm_zmodTwo_cast {m : ℕ} (b : Fin m → ZMod 2) :
    ((hammingNorm b : ℕ) : ZMod 2) = ∑ i : Fin m, b i := by
  rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases zmodTwo_dichotomy (b i) with h | h <;> simp [h]

/-- Over `ZMod 2`, `Even (hammingNorm b) ↔ b ⬝ᵥ b = 0`. -/
theorem even_hammingWeight_iff_dotProduct_self_eq_zero {m : ℕ} (b : Fin m → ZMod 2) :
    Even (hammingNorm b) ↔ b ⬝ᵥ b = 0 := by
  rw [Matrix.dotProduct_self_zmodTwo, ← hammingNorm_zmodTwo_cast, ZMod.natCast_eq_zero_iff,
    even_iff_two_dvd]

/-- **Corollary 1**: `extAffineMonomial A b d c hc ∈ hadamardSAut (Matrix.sylvesterZMod2 m)` iff
`A.1ᵀ = A⁻¹.1`, `b = d`, and `Even (hammingNorm b)`. -/
theorem coroOne_extAffine_mem_sAut_iff {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (b d : Fin m → ZMod 2)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    extAffineMonomial A b d c hc ∈ hadamardSAut (Matrix.sylvesterZMod2 m) ↔
      A.1ᵀ = A⁻¹.1 ∧ b = d ∧ Even (hammingNorm b) := by
  rw [mem_hadamardSAut_iff, coe_extAffineMonomial, extAffineMatrix_mul_sylvesterZMod2]
  have hSS : Matrix.sylvesterZMod2 m * Matrix.sylvesterZMod2 m =
      (2 ^ m : ℝ) • (1 : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ) := by
    have hmul := (Matrix.isHadamard_sylvesterZMod2 m).mul_transpose
    rw [(Matrix.isSymm_sylvesterZMod2 m).eq] at hmul
    simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using hmul
  have hcancel : ∀ X Y : Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℝ,
      Matrix.sylvesterZMod2 m * X = Matrix.sylvesterZMod2 m * Y ↔ X = Y := fun X Y ↦
    ⟨fun h ↦ by
      have h2 := congrArg (((2 ^ m : ℝ)⁻¹ • Matrix.sylvesterZMod2 m) * ·) h
      rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSS,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, smul_smul, smul_smul,
        inv_mul_cancel₀ (by positivity), one_smul, one_smul] at h2
      exact h2, fun h ↦ by rw [h]⟩
  rw [hcancel, extAffineMatrix_inj (dualExtAffineSign_mem_signs b d hc) hc]
  have hA_iff : invTransposeGL A = A ↔ A.1ᵀ = A⁻¹.1 :=
    ⟨fun h ↦ by
      simpa [coe_invTransposeGL, Matrix.transpose_transpose] using (congrArg
        (fun u : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) ↦
          (u : Matrix (Fin m) (Fin m) (ZMod 2))ᵀ) h).symm,
     fun h ↦ Units.ext (by rw [coe_invTransposeGL, ← h, Matrix.transpose_transpose])⟩
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  rw [hA_iff]
  constructor
  · rintro ⟨hA, -, hbd, hsign⟩
    rw [← hbd, dualExtAffineSign_apply] at hsign
    have hite : (if b ⬝ᵥ b = 0 then (1 : ℝ) else -1) = 1 :=
      mul_left_cancel₀ hc_ne (by simpa using hsign)
    have hb_dot : b ⬝ᵥ b = 0 := by
      by_contra hne; rw [ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim] at hite; norm_num at hite
    exact ⟨hA, hbd, (even_hammingWeight_iff_dotProduct_self_eq_zero b).mpr hb_dot⟩
  · rintro ⟨hA, hbd, heven⟩
    have hb_dot : b ⬝ᵥ d = 0 := hbd ▸ (even_hammingWeight_iff_dotProduct_self_eq_zero b).mp heven
    exact ⟨hA, hbd.symm, hbd, by
      rw [dualExtAffineSign_apply, ite_eq_left_iff.mpr fun h0 ↦ (h0 hb_dot).elim, mul_one]⟩

/-- **Corollary 1 (orthogonal-group form)**: `extAffineMonomial A b d c hc ∈ hadamardSAut S_v`
iff `A.1 ∈ Matrix.orthogonalGroup (Fin m) (ZMod 2)`, `b = d`, and `Even (hammingNorm b)`. -/
theorem coroOne_extAffine_mem_sAut_iff_orthogonalGroup {m : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) (b d : Fin m → ZMod 2)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    extAffineMonomial A b d c hc ∈ hadamardSAut (Matrix.sylvesterZMod2 m) ↔
      A.1 ∈ Matrix.orthogonalGroup (Fin m) (ZMod 2) ∧ b = d ∧ Even (hammingNorm b) := by
  rw [coroOne_extAffine_mem_sAut_iff, Matrix.mem_orthogonalGroup_zmodTwo_iff]
  have hiff : A.1ᵀ = A⁻¹.1 ↔ A.1 * A.1ᵀ = 1 :=
    ⟨fun h ↦ by rw [h, Units.mul_inv], fun h ↦ by
      rw [← Matrix.one_mul A.1ᵀ, ← Units.inv_mul A, Matrix.mul_assoc, h, Matrix.mul_one]⟩
  rw [hiff]

/-- **Corollary 1 + Proposition 1**: Extended affine transformations satisfying Corollary 1
preserve self-dual bent sequences of `Matrix.sylvesterZMod2 m`. -/
theorem coroOne_extAffine_preserves_selfDualBent {m : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)} {b : Fin m → ZMod 2}
    {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hA : A.1 ∈ Matrix.orthogonalGroup (Fin m) (ZMod 2)) (hb : Even (hammingNorm b))
    {X : (Fin m → ZMod 2) → ℝ} (hX : (Matrix.sylvesterZMod2 m).IsSelfDualBentSeq X) :
    (Matrix.sylvesterZMod2 m).IsSelfDualBentSeq (extAffineTransform A b b c X) := by
  rw [← extAffineMatrix_mulVec, ← coe_extAffineMonomial A b b c hc]
  exact propOne_sAut_preserves_selfDualBentSeq hX
    ((coroOne_extAffine_mem_sAut_iff_orthogonalGroup A b b hc).mpr ⟨hA, rfl, hb⟩)

end ParameterInjectivityAndCorollaryOne

section RemarkAndOrthogonalGroupCount

/-- Scoped group structure on `{A : GL (Fin m) (ZMod 2) // A.1 * A.1ᵀ = 1}`. -/
scoped instance instGroupOrthogonalGLSubtype (m : ℕ) :
    Group {A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) // A.1 * A.1ᵀ = 1} where
  mul A B := ⟨A.1 * B.1, by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc B.1.1, B.2, Matrix.one_mul, A.2]⟩
  one := ⟨1, by simp⟩
  inv A := ⟨A.1⁻¹, by
    have hinv_eq : A.1⁻¹.1 = A.1.1ᵀ := by
      calc A.1⁻¹.1 = A.1⁻¹.1 * (A.1.1 * A.1.1ᵀ) := by rw [A.2, Matrix.mul_one]
        _ = (A.1⁻¹.1 * A.1.1) * A.1.1ᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = A.1.1ᵀ := by rw [Units.inv_mul, Matrix.one_mul]
    rw [hinv_eq, Matrix.transpose_transpose, ← hinv_eq, Units.inv_mul]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

/-- Group isomorphism `{A : GL (Fin m) (ZMod 2) // A.1 * A.1ᵀ = 1} ≃* O_m(F_2)`. -/
def orthogonalGLSubtypeEquiv (m : ℕ) :
    {A : Matrix.GeneralLinearGroup (Fin m) (ZMod 2) // A.1 * A.1ᵀ = 1} ≃*
      Matrix.orthogonalGroup (Fin m) (ZMod 2) where
  toFun A := ⟨A.1.1, Matrix.mem_orthogonalGroup_zmodTwo_iff.mpr A.2⟩
  invFun A :=
    ⟨⟨A.1, A.1ᵀ, Matrix.mem_orthogonalGroup_zmodTwo_iff.mp A.2,
        Matrix.mem_orthogonalGroup_zmodTwo_iff_transpose_mul.mp A.2⟩,
      Matrix.mem_orthogonalGroup_zmodTwo_iff.mp A.2⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext (by rfl)

/-- The set of extended affine transformations in `hadamardSAut (Matrix.sylvesterZMod2 m)`. -/
def extAffineSAutSet (m : ℕ) : Set (monomialSubgroup (Fin m → ZMod 2)) :=
  {P | (∃ A b d c hc, P = extAffineMonomial A b d c hc) ∧
    P ∈ hadamardSAut (Matrix.sylvesterZMod2 m)}

/-- Definitional unfolding of `extAffineSAutSet`. -/
theorem extAffineSAutSet_def (m : ℕ) :
    extAffineSAutSet m =
      {P | (∃ A b d c hc, P = extAffineMonomial A b d c hc) ∧
        P ∈ hadamardSAut (Matrix.sylvesterZMod2 m)} := by rfl

/-- Membership characterization for `extAffineSAutSet`. -/
@[simp, grind =] theorem mem_extAffineSAutSet_iff {m : ℕ}
    {P : monomialSubgroup (Fin m → ZMod 2)} :
    P ∈ extAffineSAutSet m ↔
      (∃ A b d c hc, P = extAffineMonomial A b d c hc) ∧
        P ∈ hadamardSAut (Matrix.sylvesterZMod2 m) := Iff.rfl

private def orthogonalToGL {m : ℕ} (A : Matrix.orthogonalGroup (Fin m) (ZMod 2)) :
    Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
  ⟨A.1, A.1ᵀ, Matrix.mem_orthogonalGroup_zmodTwo_iff.mp A.2,
    Matrix.mem_orthogonalGroup_zmodTwo_iff_transpose_mul.mp A.2⟩

private noncomputable def extAffineSAutSetEquivProd (m : ℕ) :
    extAffineSAutSet m ≃
      Matrix.orthogonalGroup (Fin m) (ZMod 2) ×
        {b : Fin m → ZMod 2 // Even (hammingNorm b)} ×
        {c : ℝ // c = 1 ∨ c = -1} := by
  let ψ : Matrix.orthogonalGroup (Fin m) (ZMod 2) ×
      {b : Fin m → ZMod 2 // Even (hammingNorm b)} × {c : ℝ // c = 1 ∨ c = -1} →
      extAffineSAutSet m := fun p ↦
    ⟨extAffineMonomial (orthogonalToGL p.1) p.2.1.1 p.2.1.1 p.2.2.1 p.2.2.2,
      mem_extAffineSAutSet_iff.mpr
        ⟨⟨orthogonalToGL p.1, p.2.1.1, p.2.1.1, p.2.2.1, p.2.2.2, rfl⟩,
          (coroOne_extAffine_mem_sAut_iff_orthogonalGroup
            (orthogonalToGL p.1) p.2.1.1 p.2.1.1 p.2.2.2).mpr ⟨p.1.2, rfl, p.2.1.2⟩⟩⟩
  refine (Equiv.ofBijective ψ ⟨?_, ?_⟩).symm
  · rintro ⟨A₁, b₁, c₁⟩ ⟨A₂, b₂, c₂⟩ h
    obtain ⟨hA, hb, -, hc⟩ := (extAffineMonomial_inj c₁.2 c₂.2).mp
      (congrArg (fun P : extAffineSAutSet m ↦ P.1) h)
    exact Prod.ext (Subtype.ext (congrArg Units.val hA))
      (Prod.ext (Subtype.ext hb) (Subtype.ext hc))
  · rintro ⟨P, hmem⟩
    obtain ⟨⟨A, b, d, c, hc, rfl⟩, hP⟩ := mem_extAffineSAutSet_iff.mp hmem
    obtain ⟨hA, rfl, hb⟩ := (coroOne_extAffine_mem_sAut_iff_orthogonalGroup A b d hc).mp hP
    refine ⟨(⟨A.1, hA⟩, ⟨b, hb⟩, ⟨c, hc⟩), Subtype.ext ?_⟩
    exact congrArg (fun u ↦ extAffineMonomial u b b c hc) (Units.ext rfl)

private lemma card_signReal : Nat.card {c : ℝ // c = 1 ∨ c = -1} = 2 := by
  let e : {c : ℝ // c = 1 ∨ c = -1} ≃ Bool :=
    { toFun := fun c ↦ decide (c.1 = 1)
      invFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨-1, Or.inr rfl⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| by
        rcases hc with rfl | rfl <;> simp [show (-1 : ℝ) ≠ 1 by norm_num]
      right_inv := fun b ↦ by cases b <;> simp [show (-1 : ℝ) ≠ 1 by norm_num] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_evenHammingNorm_succ (k : ℕ) :
    Nat.card {b : Fin (k + 1) → ZMod 2 // Even (hammingNorm b)} = 2 ^ k := by
  let e : (Fin k → ZMod 2) ≃ {b : Fin (k + 1) → ZMod 2 // Even (hammingNorm b)} :=
    { toFun := fun x ↦ ⟨Fin.cons (∑ i : Fin k, x i) x, by
        rw [even_hammingWeight_iff_dotProduct_self_eq_zero, Matrix.dotProduct_self_zmodTwo,
          Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]; exact zmodTwo_add_self _⟩
      invFun := fun b i ↦ b.1 i.succ
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun ⟨b, hb⟩ ↦ Subtype.ext <| by
        have hsum : b 0 + ∑ i : Fin k, b i.succ = 0 := by
          rw [← Fin.sum_univ_succ, ← Matrix.dotProduct_self_zmodTwo,
            ← even_hammingWeight_iff_dotProduct_self_eq_zero]
          exact hb
        have hb0 : b 0 = ∑ i : Fin k, b i.succ := by
          have h1 := congrArg (· + ∑ i : Fin k, b i.succ) hsum
          rw [add_assoc, zmodTwo_add_self, add_zero, zero_add] at h1; exact h1
        ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [hb0] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- **Remark (`1 ≤ m`)**: `Nat.card (extAffineSAutSet m) = |O_m(F_2)| * 2^m`. -/
theorem card_extAffineSAutSet {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (extAffineSAutSet m) =
      Nat.card (Matrix.orthogonalGroup (Fin m) (ZMod 2)) * 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.card_congr (extAffineSAutSetEquivProd (k + 1)), Nat.card_prod, Nat.card_prod,
    card_evenHammingNorm_succ k, card_signReal]
  ring

/-- **Sharpness at `m = 0`**: `Nat.card (extAffineSAutSet 0) = 2`, whereas
`|O_0(F_2)| * 2^0 = 1`. -/
theorem card_extAffineSAutSet_zero : Nat.card (extAffineSAutSet 0) = 2 := by
  have : Unique {b : Fin 0 → ZMod 2 // Even (hammingNorm b)} :=
    { default := ⟨0, by rw [hammingNorm_zero]; exact ⟨0, rfl⟩⟩
      uniq := fun ⟨b, _⟩ ↦ Subtype.ext (Subsingleton.elim b 0) }
  rw [Nat.card_congr (extAffineSAutSetEquivProd 0), Nat.card_prod, Nat.card_prod, Nat.card_unique,
    Nat.card_unique, card_signReal]

/-- Explicit sharpness inequality showing `card_extAffineSAutSet` fails at `m = 0`. -/
theorem card_extAffineSAutSet_zero_ne :
    Nat.card (extAffineSAutSet 0) ≠
      Nat.card (Matrix.orthogonalGroup (Fin 0) (ZMod 2)) * 2 ^ 0 := by
  rw [card_extAffineSAutSet_zero, Nat.card_unique]; decide

private lemma permCentralizer_sylvester_add {m : ℕ} {σ : Equiv.Perm (Fin m → ZMod 2)}
    (hσ : σ ∈ hadamardPermCentralizer (Matrix.sylvesterZMod2 m)) (x y : Fin m → ZMod 2) :
    σ (x + y) = σ x + σ y := by
  have hdot : ∀ u v : Fin m → ZMod 2, σ u ⬝ᵥ σ v = u ⬝ᵥ v := fun u v ↦
    zmodTwo_sign_eq_iff.mp (by simpa [Matrix.sylvesterZMod2_apply] using
      mem_hadamardPermCentralizer_iff.mp hσ u v)
  have hdiff : ∀ z : Fin m → ZMod 2, (σ (x + y) + σ x + σ y) ⬝ᵥ z = 0 := fun z ↦ by
    obtain ⟨w, rfl⟩ := σ.surjective z
    rw [add_dotProduct, add_dotProduct, hdot, hdot, hdot, add_dotProduct]
    calc x ⬝ᵥ w + y ⬝ᵥ w + x ⬝ᵥ w + y ⬝ᵥ w
        = (x ⬝ᵥ w + x ⬝ᵥ w) + (y ⬝ᵥ w + y ⬝ᵥ w) := by ring
      _ = 0 := by rw [zmodTwo_add_self, zmodTwo_add_self, add_zero]
  ext i
  have hi : σ (x + y) i + (σ x i + σ y i) = 0 := by
    simpa [add_assoc, dotProduct_single, mul_one, Pi.add_apply] using hdiff (Pi.single i 1)
  have h1 := congrArg (· + (σ x i + σ y i)) hi
  rwa [add_assoc, zmodTwo_add_self, add_zero, zero_add] at h1

/-- Group isomorphism `hadamardPermCentralizer (Matrix.sylvesterZMod2 m) ≃* O_m(F_2)`. -/
noncomputable def hadamardPermCentralizerSylvesterEquiv (m : ℕ) :
    hadamardPermCentralizer (Matrix.sylvesterZMod2 m) ≃*
      Matrix.orthogonalGroup (Fin m) (ZMod 2) where
  toFun σ :=
    let e : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      { toFun := σ.1
        map_add' := permCentralizer_sylvester_add σ.2
        map_smul' := fun r x ↦ by
          rcases zmodTwo_dichotomy r with rfl | rfl
          · have h0 := permCentralizer_sylvester_add σ.2 0 0; rw [add_zero] at h0
            have h1 := congrArg (· + σ.1 0) h0
            rw [add_assoc, zmodTwo_vec_add_self, add_zero] at h1; simpa using h1.symm
          · simp }
    ⟨LinearMap.toMatrix' e, (Matrix.toMatrix'_mem_orthogonalGroup_zmodTwo_iff e).mpr fun x y ↦
      zmodTwo_sign_eq_iff.mp (by
        change (if σ.1 x ⬝ᵥ σ.1 y = 0 then (1 : ℝ) else -1) = if x ⬝ᵥ y = 0 then 1 else -1
        simpa [Matrix.sylvesterZMod2_apply] using mem_hadamardPermCentralizer_iff.mp σ.2 x y)⟩
  invFun A :=
    ⟨(Matrix.orthogonalGroupToLinearEquiv A).toEquiv, by
      rw [mem_hadamardPermCentralizer_iff]; intro x y
      simp only [Matrix.sylvesterZMod2_apply, LinearEquiv.coe_toEquiv,
        Matrix.orthogonalGroupToLinearEquiv_apply,
        (Matrix.mem_orthogonalGroup_zmodTwo_iff_dotProduct.mp A.2) x y]⟩
  left_inv σ := Subtype.ext <| Equiv.ext fun x ↦ by
    change (Matrix.orthogonalGroupToLinearEquiv _).toEquiv x = σ.1 x
    rw [LinearEquiv.coe_toEquiv, Matrix.orthogonalGroupToLinearEquiv_apply,
      LinearMap.toMatrix'_mulVec]; rfl
  right_inv A := by
    apply Subtype.ext; rw [← LinearMap.toMatrix'_toLin' A.1]; ext x; simp [Matrix.toLin'_apply]
  map_mul' σ τ := by
    apply Subtype.ext
    change LinearMap.toMatrix' _ = LinearMap.toMatrix' _ * LinearMap.toMatrix' _
    rw [← LinearMap.toMatrix'_comp]; rfl

/-- Exact cardinality of `hadamardPermCentralizer (Matrix.sylvesterZMod2 m)`. -/
theorem card_hadamardPermCentralizer_sylvester (m : ℕ) :
    Nat.card (hadamardPermCentralizer (Matrix.sylvesterZMod2 m)) =
      Nat.card (Matrix.orthogonalGroup (Fin m) (ZMod 2)) :=
  Nat.card_congr (hadamardPermCentralizerSylvesterEquiv m).toEquiv

/-- **Remark (Janusz's even formula)**: `|O_{2k}(F_2)| = 2^{k^2} * ∏_{i < k-1} (2^{2(i+1)} - 1)`. -/
theorem card_orthogonalGroup_zmodTwo_even (k : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin (2 * k)) (ZMod 2)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range (k - 1), (2 ^ (2 * (i + 1)) - 1) :=
  Matrix.natCard_orthogonalGroup_zmodTwo_two_mul k

/-- **Remark (Janusz's odd formula)**: `|O_{2k+1}(F_2)| = 2^{k^2} * ∏_{i < k} (2^{2(i+1)} - 1)`. -/
theorem card_orthogonalGroup_zmodTwo_odd (k : ℕ) :
    Nat.card (Matrix.orthogonalGroup (Fin (2 * k + 1)) (ZMod 2)) =
      2 ^ (k ^ 2) * ∏ i ∈ Finset.range k, (2 ^ (2 * (i + 1)) - 1) := by
  rw [Nat.card_eq_fintype_card]; exact Matrix.card_orthogonalGroup_zmodTwo_two_mul_add_one k

/-- Exact values of `|O_m(F_2)|` for `m = 1..8`: `1, 2, 6, 48, 720, 23040, 1451520, 185794560`. -/
theorem orthogonalGroup_zmodTwo_small_cards :
    Fintype.card (Matrix.orthogonalGroup (Fin 1) (ZMod 2)) = 1 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 2)) = 2 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 3) (ZMod 2)) = 6 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 4) (ZMod 2)) = 48 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 5) (ZMod 2)) = 720 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 6) (ZMod 2)) = 23040 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 7) (ZMod 2)) = 1451520 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 8) (ZMod 2)) = 185794560 :=
  ⟨Matrix.card_orthogonalGroup_zmodTwo_one, Matrix.card_orthogonalGroup_zmodTwo_two,
   Matrix.card_orthogonalGroup_zmodTwo_three, Matrix.card_orthogonalGroup_zmodTwo_four,
   Matrix.card_orthogonalGroup_zmodTwo_five, Matrix.card_orthogonalGroup_zmodTwo_six,
   Matrix.card_orthogonalGroup_zmodTwo_seven, Matrix.card_orthogonalGroup_zmodTwo_eight⟩

/-- **Remark erratum at `m = 3`**: `|O_3(F_2)| = 6 ≠ 8`. -/
theorem orthogonalGroup_zmodTwo_three_ne_eight :
    Fintype.card (Matrix.orthogonalGroup (Fin 3) (ZMod 2)) ≠ 8 :=
  Matrix.card_orthogonalGroup_zmodTwo_three_ne_eight

/-- **Remark erratum at `m = 5`**: `|O_5(F_2)| = 720 ≠ 768`. -/
theorem orthogonalGroup_zmodTwo_five_ne_768 :
    Fintype.card (Matrix.orthogonalGroup (Fin 5) (ZMod 2)) ≠ 768 :=
  Matrix.card_orthogonalGroup_zmodTwo_five_ne_768

/-- **Remark erratum at `m = 7`**: `|O_7(F_2)| = 1451520 ≠ 1474560`. -/
theorem orthogonalGroup_zmodTwo_seven_ne_1474560 :
    Fintype.card (Matrix.orthogonalGroup (Fin 7) (ZMod 2)) ≠ 1474560 :=
  Matrix.card_orthogonalGroup_zmodTwo_seven_ne_1474560

/-- Combined refutation of `8, 768, 1474560` at `m = 3, 5, 7`, together with the true
`extAffineSAutSet` counts `48, 23040, 185794560`. -/
theorem remark_small_odd_errata_disproof :
    Fintype.card (Matrix.orthogonalGroup (Fin 3) (ZMod 2)) ≠ 8 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 5) (ZMod 2)) ≠ 768 ∧
      Fintype.card (Matrix.orthogonalGroup (Fin 7) (ZMod 2)) ≠ 1474560 ∧
      Nat.card (extAffineSAutSet 3) = 48 ∧
      Nat.card (extAffineSAutSet 5) = 23040 ∧
      Nat.card (extAffineSAutSet 7) = 185794560 := by
  refine ⟨orthogonalGroup_zmodTwo_three_ne_eight, orthogonalGroup_zmodTwo_five_ne_768,
    orthogonalGroup_zmodTwo_seven_ne_1474560, ?_, ?_, ?_⟩
  · rw [card_extAffineSAutSet (by decide), Nat.card_eq_fintype_card,
      Matrix.card_orthogonalGroup_zmodTwo_three]; decide
  · rw [card_extAffineSAutSet (by decide), Nat.card_eq_fintype_card,
      Matrix.card_orthogonalGroup_zmodTwo_five]; decide
  · rw [card_extAffineSAutSet (by decide), Nat.card_eq_fintype_card,
      Matrix.card_orthogonalGroup_zmodTwo_seven]; decide

end RemarkAndOrthogonalGroupCount

end Papers.arxiv_2203_16439
