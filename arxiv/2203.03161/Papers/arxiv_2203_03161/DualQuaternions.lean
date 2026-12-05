module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Ling, Liqun Qi, Hong Yan, "Minimax
   principle for right eigenvalues of dual quaternion matrices and their generalized inverses"
   (v2 title: "Minimax principle for eigenvalues of dual quaternion Hermitian matrices and
   generalized inverses of dual quaternion matrices"), arXiv:2203.03161 (v2),
   https://arxiv.org/abs/2203.03161. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.DualQuaternion
public import PaperLib.LinearAlgebra.Quaternion.DualComplexAdjoint
public import Papers.arxiv_2203_03161.QuaternionsAndDualNumbers

/-!
# Dual Quaternions, Dual Quaternion Magnitude, Vectors, and Matrices

Formalization of the first half of Subsection 2.3 of Chen Ling, Liqun Qi, and
Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian matrices and generalized
inverses of dual quaternion matrices* (`arXiv:2203.03161v2`).

## Main declarations

- **Standard & infinitesimal parts and units**: `dualSt`, `dualInf`, `dualMk`, `IsAppreciable`,
  `IsInfinitesimal`, `coe_dualNumber_commutes`, `eq_coe_re_iff_im_eq_zero`,
  `eq_coe_re_iff_star_eq`, `exists_coe_dualNumber_eq_iff`, `isUnit_dualQuat_iff_isAppreciable`,
  `ringInverse_dualQuat_of_isAppreciable`.
- **Dual quaternion magnitude**: `dualQuatAbs`, `dualQuatAbs_of_isAppreciable`,
  `dualQuatAbs_of_isInfinitesimal`, `star_mul_self_eq_coe_sq_dualQuatAbs`,
  `mul_star_self_eq_coe_sq_dualQuatAbs`, `sq_dualQuatAbs`, `dualQuatAbs_mul`,
  `dualAbs_re_le_dualQuatAbs`.
- **Dual quaternion vectors & matrices**: `quatDualFst_apply_eq_dualSt`,
  `quatDualSnd_apply_eq_dualInf`, `quatDualMk_apply_eq_dualMk`, `dualVecSt`, `dualVecInf`,
  `dualVecMk`, `IsAppreciableVec`, `IsInfinitesimalVec`, `IsAppreciableMat`, `IsInfinitesimalMat`.

## Source correspondence

`main.tex` (, `arXiv:2203.03161v2`):
dual quaternion standard/infinitesimal decomposition and explicit inverse (`dualSt`, `dualInf`,
`isUnit_dualQuat_iff_isAppreciable`, `ringInverse_dualQuat_of_isAppreciable`),
(`dualQuatAbs`, `star_mul_self_eq_coe_sq_dualQuatAbs`, `dualQuatAbs_mul`),
(Proposition 2.6, `dualAbs_re_le_dualQuatAbs`), and appreciable/infinitesimal dual quaternion
vectors and matrices (`IsAppreciableVec`, `IsInfinitesimalVec`, `IsAppreciableMat`,
`IsInfinitesimalMat`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix DualNumber DualNumber.Order

namespace Papers.arxiv_2203_03161

/-! ### 1. Standard and infinitesimal parts, real-part characterizations, and inverses -/

/-- Standard quaternion part `q_st ∈ ℍ[ℝ]` of `q : ℍ[ℝ[ε]]`. -/
def dualSt (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).fst

/-- Infinitesimal quaternion part `q_I ∈ ℍ[ℝ]` of `q : ℍ[ℝ[ε]]`. -/
def dualInf (q : ℍ[ℝ[ε]]) : ℍ[ℝ] := (Quaternion.dualNumberEquiv q).snd

/-- Assemble a dual quaternion `a + b ε : ℍ[ℝ[ε]]` from standard and infinitesimal parts. -/
def dualMk (a b : ℍ[ℝ]) : ℍ[ℝ[ε]] := Quaternion.dualNumberEquiv.symm (a, b)

/-- A dual quaternion `q : ℍ[ℝ[ε]]` is *appreciable* when `dualSt q ≠ 0`. -/
def IsAppreciable (q : ℍ[ℝ[ε]]) : Prop := dualSt q ≠ 0

/-- A dual quaternion `q : ℍ[ℝ[ε]]` is *infinitesimal* when `dualSt q = 0`. -/
def IsInfinitesimal (q : ℍ[ℝ[ε]]) : Prop := dualSt q = 0

/-- Definitional formula for `dualSt`. -/
theorem dualSt_def (q : ℍ[ℝ[ε]]) : dualSt q = (Quaternion.dualNumberEquiv q).fst := rfl

/-- Definitional formula for `dualInf`. -/
theorem dualInf_def (q : ℍ[ℝ[ε]]) : dualInf q = (Quaternion.dualNumberEquiv q).snd := rfl

/-- Definitional formula for `dualMk`. -/
theorem dualMk_def (a b : ℍ[ℝ]) : dualMk a b = Quaternion.dualNumberEquiv.symm (a, b) := rfl

@[simp, grind =] theorem isAppreciable_iff {q : ℍ[ℝ[ε]]} :
    IsAppreciable q ↔ dualSt q ≠ 0 := Iff.rfl

@[simp, grind =] theorem isInfinitesimal_iff {q : ℍ[ℝ[ε]]} :
    IsInfinitesimal q ↔ dualSt q = 0 := Iff.rfl

@[simp, grind =] theorem dualSt_dualMk (a b : ℍ[ℝ]) : dualSt (dualMk a b) = a :=
  congrArg TrivSqZeroExt.fst (Quaternion.dualNumberEquiv.apply_symm_apply (a, b))

@[simp, grind =] theorem dualInf_dualMk (a b : ℍ[ℝ]) : dualInf (dualMk a b) = b :=
  congrArg TrivSqZeroExt.snd (Quaternion.dualNumberEquiv.apply_symm_apply (a, b))

@[simp, grind =] theorem dualMk_dualSt_dualInf (q : ℍ[ℝ[ε]]) : dualMk (dualSt q) (dualInf q) = q :=
  Quaternion.dualNumberEquiv.symm_apply_apply q

/-- Extensionality for dual quaternions via `dualSt` and `dualInf`. -/
theorem ext_dual {q₁ q₂ : ℍ[ℝ[ε]]} (h₁ : dualSt q₁ = dualSt q₂)
    (h₂ : dualInf q₁ = dualInf q₂) : q₁ = q₂ := by
  rw [← dualMk_dualSt_dualInf q₁, ← dualMk_dualSt_dualInf q₂, h₁, h₂]

@[simp, grind =] theorem dualMk_inj {a₁ b₁ a₂ b₂ : ℍ[ℝ]} :
    dualMk a₁ b₁ = dualMk a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg dualSt h, by simpa using congrArg dualInf h⟩,
   fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

@[simp, grind =] theorem dualSt_zero : dualSt (0 : ℍ[ℝ[ε]]) = 0 := by simp [dualSt_def]

@[simp, grind =] theorem dualInf_zero : dualInf (0 : ℍ[ℝ[ε]]) = 0 := by simp [dualInf_def]

@[simp, grind =] theorem dualMk_zero : dualMk 0 0 = 0 := ext_dual (by simp) (by simp)

@[simp, grind =] theorem dualSt_one : dualSt (1 : ℍ[ℝ[ε]]) = 1 := by simp [dualSt_def]

@[simp, grind =] theorem dualInf_one : dualInf (1 : ℍ[ℝ[ε]]) = 0 := by simp [dualInf_def]

@[simp, grind =] theorem dualMk_one_zero : dualMk 1 0 = 1 := ext_dual (by simp) (by simp)

@[simp, grind =] theorem dualSt_add (p q : ℍ[ℝ[ε]]) : dualSt (p + q) = dualSt p + dualSt q := by
  simp [dualSt_def]

@[simp, grind =] theorem dualInf_add (p q : ℍ[ℝ[ε]]) : dualInf (p + q) = dualInf p + dualInf q := by
  simp [dualInf_def]

@[simp, grind =] theorem dualMk_add (a₁ b₁ a₂ b₂ : ℍ[ℝ]) :
    dualMk a₁ b₁ + dualMk a₂ b₂ = dualMk (a₁ + a₂) (b₁ + b₂) := ext_dual (by simp) (by simp)

@[simp, grind =] theorem dualSt_sub (p q : ℍ[ℝ[ε]]) : dualSt (p - q) = dualSt p - dualSt q := by
  simp [dualSt_def]

@[simp, grind =] theorem dualInf_sub (p q : ℍ[ℝ[ε]]) : dualInf (p - q) = dualInf p - dualInf q := by
  simp [dualInf_def]

@[simp, grind =] theorem dualMk_sub (a₁ b₁ a₂ b₂ : ℍ[ℝ]) :
    dualMk a₁ b₁ - dualMk a₂ b₂ = dualMk (a₁ - a₂) (b₁ - b₂) := ext_dual (by simp) (by simp)

@[simp, grind =] theorem dualSt_neg (q : ℍ[ℝ[ε]]) : dualSt (-q) = -dualSt q := by simp [dualSt_def]

@[simp, grind =] theorem dualInf_neg (q : ℍ[ℝ[ε]]) : dualInf (-q) = -dualInf q := by
  simp [dualInf_def]

@[simp, grind =] theorem dualMk_neg (a b : ℍ[ℝ]) : -dualMk a b = dualMk (-a) (-b) :=
  ext_dual (by simp) (by simp)

@[simp, grind =] theorem dualSt_smul_real (r : ℝ) (q : ℍ[ℝ[ε]]) :
    dualSt (r • q) = r • dualSt q := by simp [dualSt_def]

@[simp, grind =] theorem dualInf_smul_real (r : ℝ) (q : ℍ[ℝ[ε]]) :
    dualInf (r • q) = r • dualInf q := by simp [dualInf_def]

@[simp, grind =] theorem dualSt_mul (p q : ℍ[ℝ[ε]]) : dualSt (p * q) = dualSt p * dualSt q := by
  simp [dualSt_def]

@[simp, grind =] theorem dualInf_mul (p q : ℍ[ℝ[ε]]) :
    dualInf (p * q) = dualSt p * dualInf q + dualInf p * dualSt q := by
  simp [dualInf_def, dualSt_def]

@[simp, grind =] theorem dualMk_mul (a₁ b₁ a₂ b₂ : ℍ[ℝ]) :
    dualMk a₁ b₁ * dualMk a₂ b₂ = dualMk (a₁ * a₂) (a₁ * b₂ + b₁ * a₂) :=
  ext_dual (by simp) (by simp)

@[simp, grind =] theorem dualSt_star (q : ℍ[ℝ[ε]]) : dualSt (star q) = star (dualSt q) := by
  rw [dualSt_def, dualSt_def]; ext <;> simp

@[simp, grind =] theorem dualInf_star (q : ℍ[ℝ[ε]]) : dualInf (star q) = star (dualInf q) := by
  rw [dualInf_def, dualInf_def]; ext <;> simp

@[simp, grind =] theorem dualMk_star (a b : ℍ[ℝ]) :
    star (dualMk a b) = dualMk (star a) (star b) := ext_dual (by simp) (by simp)

@[simp, grind =] theorem re_dualMk (a b : ℍ[ℝ]) : (dualMk a b).re = ⟨a.re, b.re⟩ := rfl
@[simp, grind =] theorem imI_dualMk (a b : ℍ[ℝ]) : (dualMk a b).imI = ⟨a.imI, b.imI⟩ := rfl
@[simp, grind =] theorem imJ_dualMk (a b : ℍ[ℝ]) : (dualMk a b).imJ = ⟨a.imJ, b.imJ⟩ := rfl
@[simp, grind =] theorem imK_dualMk (a b : ℍ[ℝ]) : (dualMk a b).imK = ⟨a.imK, b.imK⟩ := rfl
theorem fst_re_eq_re_dualSt (q : ℍ[ℝ[ε]]) : q.re.fst = (dualSt q).re := rfl
theorem snd_re_eq_re_dualInf (q : ℍ[ℝ[ε]]) : q.re.snd = (dualInf q).re := rfl

@[simp, grind =] theorem dualSt_coe_dualNumber (d : ℝ[ε]) :
    dualSt (d : ℍ[ℝ[ε]]) = (d.fst : ℍ[ℝ]) := by rw [dualSt_def]; ext <;> simp

@[simp, grind =] theorem dualInf_coe_dualNumber (d : ℝ[ε]) :
    dualInf (d : ℍ[ℝ[ε]]) = (d.snd : ℍ[ℝ]) := by rw [dualInf_def]; ext <;> simp

@[simp, grind =] theorem dualSt_smul_dual (d : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    dualSt (d • q) = d.fst • dualSt q := by
  rw [← Quaternion.coe_mul_eq_smul, dualSt_mul, dualSt_coe_dualNumber, Quaternion.coe_mul_eq_smul]

@[simp, grind =] theorem dualInf_smul_dual (d : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    dualInf (d • q) = d.fst • dualInf q + d.snd • dualSt q := by
  rw [← Quaternion.coe_mul_eq_smul, dualInf_mul, dualSt_coe_dualNumber, dualInf_coe_dualNumber,
    Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]

@[simp, grind =] theorem dualMk_coe_real (a b : ℝ) : dualMk (a : ℍ[ℝ]) (b : ℍ[ℝ]) =
    ((TrivSqZeroExt.inl a + TrivSqZeroExt.inr b : ℝ[ε]) : ℍ[ℝ[ε]]) := by
  apply ext_dual <;> [rw [dualSt_dualMk, dualSt_coe_dualNumber];
    rw [dualInf_dualMk, dualInf_coe_dualNumber]] <;> simp

/-- Every coerced dual number commutes with every dual quaternion. -/
theorem coe_dualNumber_commutes (d : ℝ[ε]) (q : ℍ[ℝ[ε]]) :
    (d : ℍ[ℝ[ε]]) * q = q * (d : ℍ[ℝ[ε]]) := Quaternion.coe_commutes d q

/-- A dual quaternion equals its coerced real part iff its imaginary part vanishes. -/
theorem eq_coe_re_iff_im_eq_zero (q : ℍ[ℝ[ε]]) : q = (q.re : ℍ[ℝ[ε]]) ↔ q.im = 0 := by
  refine ⟨fun h ↦ by rw [h, Quaternion.im_coe], fun h ↦ ?_⟩
  nth_rw 1 [← Quaternion.re_add_im q]; rw [h, add_zero]

private theorem neg_eq_self_dualNumber_iff {d : ℝ[ε]} : -d = d ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_zero]⟩
  have hadd : d + d = 0 := by
    calc d + d = d + -d := by nth_rw 2 [← h]
      _ = 0 := add_neg_cancel d
  rw [← two_smul ℝ d] at hadd
  have hinv : (2⁻¹ : ℝ) • ((2 : ℝ) • d) = 0 := by rw [hadd, smul_zero]
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hinv

/-- A dual quaternion equals its coerced real part iff `star q = q`. -/
theorem eq_coe_re_iff_star_eq (q : ℍ[ℝ[ε]]) : q = (q.re : ℍ[ℝ[ε]]) ↔ star q = q := by
  rw [eq_coe_re_iff_im_eq_zero]
  constructor
  · intro h; have hq : q = (q.re : ℍ[ℝ[ε]]) := (eq_coe_re_iff_im_eq_zero q).mpr h
    calc star q = star (q.re : ℍ[ℝ[ε]]) := congrArg star hq
      _ = (q.re : ℍ[ℝ[ε]]) := Quaternion.star_coe q.re
      _ = q := hq.symm
  · intro h
    have him : star q.im = q.im := by simpa [Quaternion.im_star] using congrArg Quaternion.im h
    rw [Quaternion.star_im] at him
    exact Quaternion.ext q.im 0 (Quaternion.re_im q)
      (neg_eq_self_dualNumber_iff.mp (congrArg QuaternionAlgebra.imI him))
      (neg_eq_self_dualNumber_iff.mp (congrArg QuaternionAlgebra.imJ him))
      (neg_eq_self_dualNumber_iff.mp (congrArg QuaternionAlgebra.imK him))

/-- A dual quaternion lies in the range of `ℝ[ε] → ℍ[ℝ[ε]]` iff `q = (q.re : ℍ[ℝ[ε]])`. -/
theorem exists_coe_dualNumber_eq_iff (q : ℍ[ℝ[ε]]) :
    (∃ d : ℝ[ε], (d : ℍ[ℝ[ε]]) = q) ↔ q = (q.re : ℍ[ℝ[ε]]) :=
  ⟨fun ⟨d, hd⟩ ↦ by rw [← hd, Quaternion.re_coe], fun h ↦ ⟨q.re, h.symm⟩⟩

private theorem mul_dualInv_eq_one {q : ℍ[ℝ[ε]]} (h0 : dualSt q ≠ 0) :
    q * dualMk (dualSt q)⁻¹ (-((dualSt q)⁻¹ * dualInf q * (dualSt q)⁻¹)) = 1 := by
  refine ext_dual (by rw [dualSt_mul, dualSt_dualMk, dualSt_one, mul_inv_cancel₀ h0]) ?_
  rw [dualInf_mul, dualSt_dualMk, dualInf_dualMk, dualInf_one, mul_neg,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul, neg_add_cancel]

private theorem dualInv_mul_eq_one {q : ℍ[ℝ[ε]]} (h0 : dualSt q ≠ 0) :
    dualMk (dualSt q)⁻¹ (-((dualSt q)⁻¹ * dualInf q * (dualSt q)⁻¹)) * q = 1 := by
  refine ext_dual (by rw [dualSt_mul, dualSt_dualMk, dualSt_one, inv_mul_cancel₀ h0]) ?_
  rw [dualInf_mul, dualSt_dualMk, dualInf_dualMk, dualInf_one, neg_mul,
    mul_assoc ((dualSt q)⁻¹ * dualInf q) (dualSt q)⁻¹ (dualSt q), inv_mul_cancel₀ h0, mul_one,
    add_neg_cancel]

/-- A dual quaternion `q : ℍ[ℝ[ε]]` is invertible iff it is appreciable (`dualSt q ≠ 0`). -/
theorem isUnit_dualQuat_iff_isAppreciable (q : ℍ[ℝ[ε]]) : IsUnit q ↔ IsAppreciable q := by
  rw [isAppreciable_iff]
  refine ⟨fun ⟨u, hu⟩ h0 ↦ ?_, fun h0 ↦ ⟨⟨q, _, mul_dualInv_eq_one h0, dualInv_mul_eq_one h0⟩, rfl⟩⟩
  have h1 := congrArg dualSt u.val_inv
  rw [hu, dualSt_mul, dualSt_one, h0, zero_mul] at h1; exact zero_ne_one h1

/-- Explicit inverse `q⁻¹ = q_st⁻¹ - (q_st⁻¹ * q_I * q_st⁻¹) ε` for appreciable `q : ℍ[ℝ[ε]]`. -/
theorem ringInverse_dualQuat_of_isAppreciable {q : ℍ[ℝ[ε]]} (hq : IsAppreciable q) :
    Ring.inverse q = dualMk (dualSt q)⁻¹ (-((dualSt q)⁻¹ * dualInf q * (dualSt q)⁻¹)) := by
  have hunit : IsUnit q := (isUnit_dualQuat_iff_isAppreciable q).mpr hq
  let w : ℍ[ℝ[ε]] := dualMk (dualSt q)⁻¹ (-((dualSt q)⁻¹ * dualInf q * (dualSt q)⁻¹))
  calc Ring.inverse q = Ring.inverse q * 1 := (mul_one _).symm
    _ = Ring.inverse q * (q * w) := by rw [mul_dualInv_eq_one hq]
    _ = (Ring.inverse q * q) * w := (mul_assoc _ _ _).symm
    _ = w := by rw [Ring.inverse_mul_cancel q hunit, one_mul]

/-- Right inverse cancellation for an appreciable dual quaternion. -/
theorem mul_ringInverse_dualQuat_of_isAppreciable {q : ℍ[ℝ[ε]]} (hq : IsAppreciable q) :
    q * Ring.inverse q = 1 :=
  Ring.mul_inverse_cancel q ((isUnit_dualQuat_iff_isAppreciable q).mpr hq)

/-- Left inverse cancellation for an appreciable dual quaternion. -/
theorem ringInverse_mul_dualQuat_of_isAppreciable {q : ℍ[ℝ[ε]]} (hq : IsAppreciable q) :
    Ring.inverse q * q = 1 :=
  Ring.inverse_mul_cancel q ((isUnit_dualQuat_iff_isAppreciable q).mpr hq)

/-- Entrywise bridge between `Matrix.quatDualFst` and `dualSt`. -/
theorem quatDualFst_apply_eq_dualSt {m n : Type*} (A : Matrix m n ℍ[ℝ[ε]]) (i : m) (j : n) :
    A.quatDualFst i j = dualSt (A i j) := Matrix.quatDualFst_apply A i j

/-- Entrywise bridge between `Matrix.quatDualSnd` and `dualInf`. -/
theorem quatDualSnd_apply_eq_dualInf {m n : Type*} (A : Matrix m n ℍ[ℝ[ε]]) (i : m) (j : n) :
    A.quatDualSnd i j = dualInf (A i j) := Matrix.quatDualSnd_apply A i j

/-- Entrywise bridge between `Matrix.quatDualMk` and `dualMk`. -/
theorem quatDualMk_apply_eq_dualMk {m n : Type*} (A B : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    Matrix.quatDualMk A B i j = dualMk (A i j) (B i j) := Matrix.quatDualMk_apply A B i j

/-! ### 2. Dual quaternion magnitude `|q|` -/

private theorem eq_of_sq_eq_of_isAppreciable {a b : ℝ[ε]} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : DualNumber.IsAppreciable a) (hba : DualNumber.IsAppreciable b) (hsq : a ^ 2 = b ^ 2) :
    a = b := by
  have hsqrt := congrArg DualNumber.dualSqrt hsq
  rwa [DualNumber.dualSqrt_sq_eq_dualAbs haa, DualNumber.dualSqrt_sq_eq_dualAbs hba,
    DualNumber.dualAbs_eq_self.mp ha, DualNumber.dualAbs_eq_self.mp hb] at hsqrt

/-- Dual-number magnitude `|q| : ℝ[ε]` of a dual quaternion `q : ℍ[ℝ[ε]]`. -/
noncomputable def dualQuatAbs (q : ℍ[ℝ[ε]]) : ℝ[ε] :=
  @ite ℝ[ε] (dualSt q ≠ 0) (Classical.propDecidable _)
    (TrivSqZeroExt.inl ‖dualSt q‖ +
      TrivSqZeroExt.inr ((dualSt q * star (dualInf q) + dualInf q * star (dualSt q)).re /
        (2 * ‖dualSt q‖)))
    (TrivSqZeroExt.inr ‖dualInf q‖)

/-- Definitional formula for `dualQuatAbs`. -/
theorem dualQuatAbs_def (q : ℍ[ℝ[ε]]) : dualQuatAbs q =
    @ite ℝ[ε] (dualSt q ≠ 0) (Classical.propDecidable _)
      (TrivSqZeroExt.inl ‖dualSt q‖ +
        TrivSqZeroExt.inr ((dualSt q * star (dualInf q) + dualInf q * star (dualSt q)).re /
          (2 * ‖dualSt q‖)))
      (TrivSqZeroExt.inr ‖dualInf q‖) := rfl

/-- Explicit formula for `dualQuatAbs q` when `q` is appreciable. -/
theorem dualQuatAbs_of_isAppreciable {q : ℍ[ℝ[ε]]} (hq : IsAppreciable q) : dualQuatAbs q =
    ⟨‖dualSt q‖,
      (dualSt q * star (dualInf q) + dualInf q * star (dualSt q)).re / (2 * ‖dualSt q‖)⟩ := by
  rw [dualQuatAbs_def, ite_eq_left (isAppreciable_iff.mp hq)]; apply TrivSqZeroExt.ext <;> simp

/-- Explicit formula for `dualQuatAbs q` when `q` is infinitesimal. -/
theorem dualQuatAbs_of_isInfinitesimal {q : ℍ[ℝ[ε]]} (hq : IsInfinitesimal q) :
    dualQuatAbs q = ⟨0, ‖dualInf q‖⟩ := by
  rw [dualQuatAbs_def, ite_eq_right (not_not.mpr (isInfinitesimal_iff.mp hq))]
  apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatAbs_zero : dualQuatAbs (0 : ℍ[ℝ[ε]]) = 0 := by
  rw [dualQuatAbs_of_isInfinitesimal dualSt_zero]; apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatAbs_one : dualQuatAbs (1 : ℍ[ℝ[ε]]) = 1 := by
  rw [dualQuatAbs_of_isAppreciable (by rw [isAppreciable_iff, dualSt_one]; exact one_ne_zero)]
  apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatAbs_neg (q : ℍ[ℝ[ε]]) : dualQuatAbs (-q) = dualQuatAbs q := by
  by_cases hq : IsAppreciable q
  · have hnq : IsAppreciable (-q) := by rw [isAppreciable_iff, dualSt_neg]; exact neg_ne_zero.mpr hq
    rw [dualQuatAbs_of_isAppreciable hq, dualQuatAbs_of_isAppreciable hnq]
    apply TrivSqZeroExt.ext <;> simp
  · have hq' : IsInfinitesimal q := not_not.mp hq
    rw [dualQuatAbs_of_isInfinitesimal hq',
      dualQuatAbs_of_isInfinitesimal (by simp [isInfinitesimal_iff.mp hq'])]
    apply TrivSqZeroExt.ext <;> simp

@[simp, grind =] theorem dualQuatAbs_star (q : ℍ[ℝ[ε]]) : dualQuatAbs (star q) = dualQuatAbs q := by
  by_cases hq : IsAppreciable q
  · have hsq : IsAppreciable (star q) := by
      rw [isAppreciable_iff, dualSt_star, star_ne_zero]; exact hq
    rw [dualQuatAbs_of_isAppreciable hq, dualQuatAbs_of_isAppreciable hsq]
    have h1 : (star (dualSt q) * dualInf q).re = (dualSt q * star (dualInf q)).re := by
      rw [← Quaternion.re_star (star (dualSt q) * dualInf q), star_mul, star_star,
        QuaternionAlgebra.re_mul_comm]
    have h2 : (star (dualInf q) * dualSt q).re = (dualInf q * star (dualSt q)).re := by
      rw [← Quaternion.re_star (dualInf q * star (dualSt q)), star_mul, star_star,
        QuaternionAlgebra.re_mul_comm]
    apply TrivSqZeroExt.ext <;> [simp; (simp only [TrivSqZeroExt.snd_mk, dualSt_star,
      dualInf_star, star_star, Quaternion.norm_star, Quaternion.re_add]; rw [h1, h2])]
  · have hq' : IsInfinitesimal q := not_not.mp hq
    rw [dualQuatAbs_of_isInfinitesimal hq',
      dualQuatAbs_of_isInfinitesimal (by simp [isInfinitesimal_iff.mp hq'])]
    apply TrivSqZeroExt.ext <;> simp

/-- Lexicographic nonnegativity of `dualQuatAbs`. -/
theorem dualQuatAbs_nonneg (q : ℍ[ℝ[ε]]) : 0 ≤ dualQuatAbs q := by
  by_cases hq : IsAppreciable q
  · rw [dualQuatAbs_of_isAppreciable hq]
    exact (DualNumber.lt_of_fst_lt (by simpa using norm_pos_iff.mpr hq)).le
  · rw [dualQuatAbs_of_isInfinitesimal (not_not.mp hq)]
    exact DualNumber.nonneg_iff.mpr (Or.inr ⟨rfl, norm_nonneg _⟩)

/-- Definiteness of `dualQuatAbs`: `dualQuatAbs q = 0 ↔ q = 0`. -/
theorem dualQuatAbs_eq_zero_iff (q : ℍ[ℝ[ε]]) : dualQuatAbs q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, dualQuatAbs_zero]⟩
  by_cases hq : IsAppreciable q
  · rw [dualQuatAbs_of_isAppreciable hq] at h
    have h0 := congrArg TrivSqZeroExt.fst h
    simp only [TrivSqZeroExt.fst_mk, TrivSqZeroExt.fst_zero, norm_eq_zero] at h0
    exact False.elim (hq h0)
  · have hq' : IsInfinitesimal q := not_not.mp hq
    rw [dualQuatAbs_of_isInfinitesimal hq'] at h
    have h0 := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_zero, norm_eq_zero] at h0
    exact ext_dual (by simpa using hq') (by simpa using h0)

/-- Strict positivity characterization of `dualQuatAbs`. -/
theorem dualQuatAbs_pos_iff (q : ℍ[ℝ[ε]]) : 0 < dualQuatAbs q ↔ q ≠ 0 :=
  ⟨fun h hq ↦ by subst hq; simp at h,
   fun hq ↦ lt_of_le_of_ne (dualQuatAbs_nonneg q) (Ne.symm (mt (dualQuatAbs_eq_zero_iff q).mp hq))⟩

/-- `dualQuatAbs q` is appreciable as a dual number iff `q` is appreciable as a dual quaternion. -/
theorem isAppreciable_dualQuatAbs_iff (q : ℍ[ℝ[ε]]) :
    DualNumber.IsAppreciable (dualQuatAbs q) ↔ IsAppreciable q := by
  rw [DualNumber.isAppreciable_iff, isAppreciable_iff]
  by_cases hq : dualSt q = 0
  · rw [dualQuatAbs_of_isInfinitesimal hq]; simp [hq]
  · rw [dualQuatAbs_of_isAppreciable hq]; simp [hq]

/-- On coerced dual numbers `(d : ℍ[ℝ[ε]])`, `dualQuatAbs` reduces to `DualNumber.dualAbs d`. -/
theorem dualQuatAbs_coe_dualNumber (d : ℝ[ε]) :
    dualQuatAbs (d : ℍ[ℝ[ε]]) = DualNumber.dualAbs d := by
  by_cases hd : d.fst = 0
  · rw [dualQuatAbs_of_isInfinitesimal (by simp [hd]), DualNumber.dualAbs_def, ite_eq_left hd]
    apply TrivSqZeroExt.ext <;> simp [Real.norm_eq_abs]
  · have happ : IsAppreciable (d : ℍ[ℝ[ε]]) := by
      rw [isAppreciable_iff, dualSt_coe_dualNumber]; exact mt Quaternion.coe_inj.mp hd
    rw [dualQuatAbs_of_isAppreciable happ,
      DualNumber.dualAbs_of_isAppreciable_real (DualNumber.isAppreciable_iff.mpr hd)]
    apply TrivSqZeroExt.ext <;> [simp [Real.norm_eq_abs];
      (simp only [TrivSqZeroExt.snd_mk, dualSt_coe_dualNumber, dualInf_coe_dualNumber,
        Quaternion.star_coe, ← Quaternion.coe_mul, ← Quaternion.coe_add, Quaternion.re_coe,
        Quaternion.norm_coe, Real.norm_eq_abs]
       rcases lt_or_gt_of_ne hd with hneg | hpos
       · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; field_simp [hneg.ne]; ring
       · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; field_simp [hpos.ne']; ring)]

/-- On pure-standard quaternions `dualMk a 0`, `dualQuatAbs (dualMk a 0) = ⟨‖a‖, 0⟩`. -/
theorem dualQuatAbs_dualMk_zero (a : ℍ[ℝ]) : dualQuatAbs (dualMk a 0) = ⟨‖a‖, 0⟩ := by
  by_cases ha : a = 0
  · subst ha; rw [dualMk_zero, dualQuatAbs_zero]; apply TrivSqZeroExt.ext <;> simp
  · rw [dualQuatAbs_of_isAppreciable (by simpa using ha)]; apply TrivSqZeroExt.ext <;> simp

/-- Fundamental square identity `star q * q = ((dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]])`. -/
theorem star_mul_self_eq_coe_sq_dualQuatAbs (q : ℍ[ℝ[ε]]) :
    star q * q = ((dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
  refine ext_dual ?_ ?_
  · rw [dualSt_mul, dualSt_star, dualSt_coe_dualNumber, TrivSqZeroExt.fst_pow]
    by_cases hq : dualSt q = 0
    · rw [hq, star_zero, mul_zero, dualQuatAbs_of_isInfinitesimal hq]; simp
    · rw [dualQuatAbs_of_isAppreciable hq]; simp only [TrivSqZeroExt.fst_mk]
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq, Quaternion.coe_mul]
  · rw [dualInf_mul, dualSt_star, dualInf_star, dualInf_coe_dualNumber, pow_two, DualNumber.snd_mul]
    by_cases hq : dualSt q = 0
    · rw [hq, star_zero, zero_mul, mul_zero, add_zero, dualQuatAbs_of_isInfinitesimal hq]; simp
    · have hre2 : (star (dualSt q) * dualInf q).re = (dualSt q * star (dualInf q)).re := by
        rw [← Quaternion.re_star (star (dualSt q) * dualInf q), star_mul, star_star,
          QuaternionAlgebra.re_mul_comm]
      have hsum : (dualSt q * star (dualInf q) + dualInf q * star (dualSt q)).re =
          2 * (dualSt q * star (dualInf q)).re := by
        rw [← show star (dualSt q * star (dualInf q)) = dualInf q * star (dualSt q) by simp,
          Quaternion.self_add_star', Quaternion.re_coe]
      have hre : star (dualSt q) * dualInf q + star (dualInf q) * dualSt q =
          (((dualSt q * star (dualInf q) + dualInf q * star (dualSt q)).re : ℝ) : ℍ[ℝ]) := by
        rw [← show star (star (dualSt q) * dualInf q) = star (dualInf q) * dualSt q by simp,
          Quaternion.self_add_star', hre2, hsum]
      rw [hre, dualQuatAbs_of_isAppreciable hq]; simp only [TrivSqZeroExt.fst_mk,
        TrivSqZeroExt.snd_mk]
      congr 1; field_simp [norm_ne_zero_iff.mpr hq]; ring

/-- Fundamental square identity `q * star q = ((dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]])`. -/
theorem mul_star_self_eq_coe_sq_dualQuatAbs (q : ℍ[ℝ[ε]]) :
    q * star q = ((dualQuatAbs q ^ 2 : ℝ[ε]) : ℍ[ℝ[ε]]) := by
  simpa using star_mul_self_eq_coe_sq_dualQuatAbs (star q)

/-- `dualQuatAbs q ^ 2 = (star q * q).re`. -/
theorem sq_dualQuatAbs (q : ℍ[ℝ[ε]]) : dualQuatAbs q ^ 2 = (star q * q).re := by
  rw [star_mul_self_eq_coe_sq_dualQuatAbs, Quaternion.re_coe]

/-- `dualQuatAbs q ^ 2 = Quaternion.normSq q`. -/
theorem sq_dualQuatAbs_eq_normSq (q : ℍ[ℝ[ε]]) : dualQuatAbs q ^ 2 = Quaternion.normSq q := by
  have hcomm : star q * q = q * star q := by rw [Quaternion.star_mul_self, Quaternion.self_mul_star]
  rw [sq_dualQuatAbs, hcomm, Quaternion.normSq_def]

/-- Multiplicativity of `dualQuatAbs`. -/
theorem dualQuatAbs_mul (p q : ℍ[ℝ[ε]]) :
    dualQuatAbs (p * q) = dualQuatAbs p * dualQuatAbs q := by
  by_cases hp : dualSt p = 0
  · by_cases hq : dualSt q = 0
    · rw [dualQuatAbs_def, ite_eq_right (not_not.mpr (by simp [hp, hq])), dualQuatAbs_def,
        ite_eq_right (not_not.mpr hp), dualQuatAbs_def, ite_eq_right (not_not.mpr hq),
        TrivSqZeroExt.inr_mul_inr]; simp [hp, hq]
    · rw [dualQuatAbs_def, ite_eq_right (not_not.mpr (by simp [hp])), dualQuatAbs_def,
        ite_eq_right (not_not.mpr hp), dualQuatAbs_def, ite_eq_left hq]
      apply TrivSqZeroExt.ext <;> [simp; (rw [DualNumber.snd_mul]; simp [hp, norm_mul, mul_comm])]
  · by_cases hq : dualSt q = 0
    · rw [dualQuatAbs_def, ite_eq_right (not_not.mpr (by simp [hq])), dualQuatAbs_def,
        ite_eq_left hp, dualQuatAbs_def, ite_eq_right (not_not.mpr hq)]
      apply TrivSqZeroExt.ext <;> [simp; (rw [DualNumber.snd_mul]; simp [hq, norm_mul])]
    · refine eq_of_sq_eq_of_isAppreciable (dualQuatAbs_nonneg _)
        (DualNumber.mul_nonneg (dualQuatAbs_nonneg _) (dualQuatAbs_nonneg _))
        ((isAppreciable_dualQuatAbs_iff _).mpr (by simp [mul_ne_zero hp hq])) (by
          rw [DualNumber.isAppreciable_iff, TrivSqZeroExt.fst_mul]
          exact mul_ne_zero
            (DualNumber.isAppreciable_iff.mp ((isAppreciable_dualQuatAbs_iff _).mpr hp))
            (DualNumber.isAppreciable_iff.mp ((isAppreciable_dualQuatAbs_iff _).mpr hq))) ?_
      rw [sq_dualQuatAbs_eq_normSq, map_mul, ← sq_dualQuatAbs_eq_normSq,
        ← sq_dualQuatAbs_eq_normSq, mul_pow]

private theorem abs_re_le_norm_quat (a : ℍ[ℝ]) : |a.re| ≤ ‖a‖ := by
  have hsq : a.re ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [pow_two ‖a‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    linarith [show 0 ≤ a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 by positivity]
  nlinarith [norm_nonneg a, abs_nonneg a.re, sq_abs a.re]

/-- For every dual quaternion `q : ℍ[ℝ[ε]]`, `|q.re| ≤ |q|` in `ℝ[ε]`. -/
theorem dualAbs_re_le_dualQuatAbs (q : ℍ[ℝ[ε]]) : DualNumber.dualAbs q.re ≤ dualQuatAbs q := by
  by_cases hq : dualSt q = 0
  · rw [dualQuatAbs_of_isInfinitesimal hq, DualNumber.dualAbs_def,
      ite_eq_left (by simp [fst_re_eq_re_dualSt, hq])]
    exact DualNumber.le_def.mpr
      (Or.inr ⟨rfl, by simpa [snd_re_eq_re_dualInf] using abs_re_le_norm_quat (dualInf q)⟩)
  · by_cases hre : (dualSt q).re = 0
    · rw [dualQuatAbs_of_isAppreciable hq, DualNumber.dualAbs_def,
        ite_eq_left (by simp [fst_re_eq_re_dualSt, hre])]
      exact (DualNumber.lt_of_fst_lt (by simpa using norm_pos_iff.mpr hq)).le
    · by_cases him : (dualSt q).im = 0
      · have hcoe : dualSt q = ((dualSt q).re : ℍ[ℝ]) :=
          (Quaternion.re_add_im (dualSt q)).symm.trans (by rw [him, add_zero])
        rw [dualQuatAbs_of_isAppreciable hq,
          DualNumber.dualAbs_of_isAppreciable_real (by simpa [fst_re_eq_re_dualSt] using hre)]
        apply le_of_eq; apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_mk, fst_re_eq_re_dualSt]
          conv_rhs => rw [hcoe]; simp [Real.norm_eq_abs]
        · conv_rhs => rw [hcoe]
          simp only [TrivSqZeroExt.snd_mk, Quaternion.star_coe, Quaternion.coe_mul_eq_smul,
            Quaternion.mul_coe_eq_smul, Quaternion.re_add, Quaternion.re_smul,
            Quaternion.re_star, Quaternion.norm_coe, Real.norm_eq_abs, smul_eq_mul,
            fst_re_eq_re_dualSt, snd_re_eq_re_dualInf]
          rcases lt_or_gt_of_ne hre with hneg | hpos
          · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; field_simp [hneg.ne]; ring
          · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; field_simp [hpos.ne']; ring
      · have hlt : |(dualSt q).re| < ‖dualSt q‖ := by
          refine lt_of_le_of_ne (abs_re_le_norm_quat (dualSt q)) fun heq ↦ him ?_
          have hsq : (dualSt q).re ^ 2 = ‖dualSt q‖ ^ 2 := by rw [← sq_abs, heq]
          rw [pow_two ‖dualSt q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
            at hsq
          have him_sq : (dualSt q).imI ^ 2 + (dualSt q).imJ ^ 2 + (dualSt q).imK ^ 2 = 0 := by
            linarith
          ext <;> simp <;> nlinarith [sq_nonneg (dualSt q).imI, sq_nonneg (dualSt q).imJ,
            sq_nonneg (dualSt q).imK]
        rw [dualQuatAbs_of_isAppreciable hq,
          DualNumber.dualAbs_of_isAppreciable_real (by simpa [fst_re_eq_re_dualSt] using hre)]
        exact (DualNumber.lt_of_fst_lt (by simpa [fst_re_eq_re_dualSt] using hlt)).le

/-! ### 3. Dual quaternion vectors and matrices -/

/-- Standard quaternion vector part `x_st : Fin m → ℍ[ℝ]` of `x : Fin m → ℍ[ℝ[ε]]`. -/
def dualVecSt {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : Fin m → ℍ[ℝ] := fun i ↦ dualSt (x i)

/-- Infinitesimal quaternion vector part `x_I : Fin m → ℍ[ℝ]` of `x`. -/
def dualVecInf {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : Fin m → ℍ[ℝ] := fun i ↦ dualInf (x i)

/-- Assemble a dual quaternion vector `a + b ε : Fin m → ℍ[ℝ[ε]]`. -/
def dualVecMk {m : ℕ} (a b : Fin m → ℍ[ℝ]) : Fin m → ℍ[ℝ[ε]] := fun i ↦ dualMk (a i) (b i)

/-- A dual quaternion vector `x` is *appreciable* when `dualVecSt x ≠ 0`. -/
def IsAppreciableVec {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : Prop := dualVecSt x ≠ 0

/-- A dual quaternion vector `x` is *infinitesimal* when `dualVecSt x = 0`. -/
def IsInfinitesimalVec {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : Prop := dualVecSt x = 0

/-- Definitional formula for `dualVecSt`. -/
theorem dualVecSt_def {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : dualVecSt x = fun i ↦ dualSt (x i) := rfl

/-- Definitional formula for `dualVecInf`. -/
theorem dualVecInf_def {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) : dualVecInf x = fun i ↦ dualInf (x i) := rfl

/-- Definitional formula for `dualVecMk`. -/
theorem dualVecMk_def {m : ℕ} (a b : Fin m → ℍ[ℝ]) :
    dualVecMk a b = fun i ↦ dualMk (a i) (b i) := rfl

@[simp, grind =] theorem isAppreciableVec_iff {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]} :
    IsAppreciableVec x ↔ dualVecSt x ≠ 0 := Iff.rfl

@[simp, grind =] theorem isInfinitesimalVec_iff {m : ℕ} {x : Fin m → ℍ[ℝ[ε]]} :
    IsInfinitesimalVec x ↔ dualVecSt x = 0 := Iff.rfl

@[simp, grind =] theorem dualVecSt_apply {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) (i : Fin m) :
    dualVecSt x i = dualSt (x i) := rfl

@[simp, grind =] theorem dualVecInf_apply {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) (i : Fin m) :
    dualVecInf x i = dualInf (x i) := rfl

@[simp, grind =] theorem dualVecMk_apply {m : ℕ} (a b : Fin m → ℍ[ℝ]) (i : Fin m) :
    dualVecMk a b i = dualMk (a i) (b i) := rfl

@[simp, grind =] theorem dualVecSt_dualVecMk {m : ℕ} (a b : Fin m → ℍ[ℝ]) :
    dualVecSt (dualVecMk a b) = a := by funext i; simp

@[simp, grind =] theorem dualVecInf_dualVecMk {m : ℕ} (a b : Fin m → ℍ[ℝ]) :
    dualVecInf (dualVecMk a b) = b := by funext i; simp

@[simp, grind =] theorem dualVecMk_dualVecSt_dualVecInf {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecMk (dualVecSt x) (dualVecInf x) = x := by funext i; simp

/-- Extensionality for dual quaternion vectors via `dualVecSt` and `dualVecInf`. -/
theorem ext_dualVec {m : ℕ} {x y : Fin m → ℍ[ℝ[ε]]} (h₁ : dualVecSt x = dualVecSt y)
    (h₂ : dualVecInf x = dualVecInf y) : x = y := by
  rw [← dualVecMk_dualVecSt_dualVecInf x, ← dualVecMk_dualVecSt_dualVecInf y, h₁, h₂]

@[simp, grind =] theorem dualVecMk_inj {m : ℕ} {a₁ b₁ a₂ b₂ : Fin m → ℍ[ℝ]} :
    dualVecMk a₁ b₁ = dualVecMk a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg dualVecSt h, by simpa using congrArg dualVecInf h⟩,
   fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

@[simp, grind =] theorem dualVecSt_zero {m : ℕ} :
    dualVecSt (0 : Fin m → ℍ[ℝ[ε]]) = 0 := by funext i; simp

@[simp, grind =] theorem dualVecInf_zero {m : ℕ} :
    dualVecInf (0 : Fin m → ℍ[ℝ[ε]]) = 0 := by funext i; simp

@[simp, grind =] theorem dualVecMk_zero {m : ℕ} :
    dualVecMk (0 : Fin m → ℍ[ℝ]) 0 = 0 := ext_dualVec (by simp) (by simp)

@[simp, grind =] theorem dualVecSt_add {m : ℕ} (x y : Fin m → ℍ[ℝ[ε]]) :
    dualVecSt (x + y) = dualVecSt x + dualVecSt y := by funext i; simp

@[simp, grind =] theorem dualVecInf_add {m : ℕ} (x y : Fin m → ℍ[ℝ[ε]]) :
    dualVecInf (x + y) = dualVecInf x + dualVecInf y := by funext i; simp

@[simp, grind =] theorem dualVecMk_add {m : ℕ} (a₁ b₁ a₂ b₂ : Fin m → ℍ[ℝ]) :
    dualVecMk a₁ b₁ + dualVecMk a₂ b₂ = dualVecMk (a₁ + a₂) (b₁ + b₂) :=
  ext_dualVec (by simp) (by simp)

@[simp, grind =] theorem dualVecSt_sub {m : ℕ} (x y : Fin m → ℍ[ℝ[ε]]) :
    dualVecSt (x - y) = dualVecSt x - dualVecSt y := by funext i; simp

@[simp, grind =] theorem dualVecInf_sub {m : ℕ} (x y : Fin m → ℍ[ℝ[ε]]) :
    dualVecInf (x - y) = dualVecInf x - dualVecInf y := by funext i; simp

@[simp, grind =] theorem dualVecMk_sub {m : ℕ} (a₁ b₁ a₂ b₂ : Fin m → ℍ[ℝ]) :
    dualVecMk a₁ b₁ - dualVecMk a₂ b₂ = dualVecMk (a₁ - a₂) (b₁ - b₂) :=
  ext_dualVec (by simp) (by simp)

@[simp, grind =] theorem dualVecSt_neg {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecSt (-x) = -dualVecSt x := by funext i; simp

@[simp, grind =] theorem dualVecInf_neg {m : ℕ} (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecInf (-x) = -dualVecInf x := by funext i; simp

@[simp, grind =] theorem dualVecMk_neg {m : ℕ} (a b : Fin m → ℍ[ℝ]) :
    -dualVecMk a b = dualVecMk (-a) (-b) := ext_dualVec (by simp) (by simp)

@[simp, grind =] theorem dualVecSt_smul_real {m : ℕ} (r : ℝ) (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecSt (r • x) = r • dualVecSt x := by funext i; simp

@[simp, grind =] theorem dualVecInf_smul_real {m : ℕ} (r : ℝ) (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecInf (r • x) = r • dualVecInf x := by funext i; simp

@[simp, grind =] theorem dualVecSt_smul_dual {m : ℕ} (c : ℝ[ε]) (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecSt (c • x) = c.fst • dualVecSt x := by funext i; simp

@[simp, grind =] theorem dualVecInf_smul_dual {m : ℕ} (c : ℝ[ε]) (x : Fin m → ℍ[ℝ[ε]]) :
    dualVecInf (c • x) = c.fst • dualVecInf x + c.snd • dualVecSt x := by funext i; simp

@[simp, grind =] theorem dualVecSt_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (x : Fin n → ℍ[ℝ[ε]]) : dualVecSt (A *ᵥ x) = A.quatDualFst *ᵥ dualVecSt x := by
  funext i; simp only [dualVecSt_apply, Matrix.mulVec, dotProduct, dualSt_def, map_sum,
    TrivSqZeroExt.fst_sum, Matrix.quatDualFst_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, TrivSqZeroExt.fst_mul]

@[simp, grind =] theorem dualVecInf_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]])
    (x : Fin n → ℍ[ℝ[ε]]) :
    dualVecInf (A *ᵥ x) = A.quatDualFst *ᵥ dualVecInf x + A.quatDualSnd *ᵥ dualVecSt x := by
  funext i; simp only [dualVecInf_apply, Pi.add_apply, Matrix.mulVec, dotProduct, dualInf_def,
    map_sum, TrivSqZeroExt.snd_sum, Matrix.quatDualFst_apply, Matrix.quatDualSnd_apply,
    dualVecSt_apply, dualSt_def]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, DualNumber.snd_mul]

/-- A dual quaternion matrix `A` is *appreciable* when `A.quatDualFst ≠ 0`. -/
def IsAppreciableMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : Prop := A.quatDualFst ≠ 0

/-- A dual quaternion matrix `A` is *infinitesimal* when `A.quatDualFst = 0`. -/
def IsInfinitesimalMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) : Prop := A.quatDualFst = 0

@[simp, grind =] theorem isAppreciableMat_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    IsAppreciableMat A ↔ A.quatDualFst ≠ 0 := Iff.rfl

@[simp, grind =] theorem isInfinitesimalMat_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℍ[ℝ[ε]]) :
    IsInfinitesimalMat A ↔ A.quatDualFst = 0 := Iff.rfl

end Papers.arxiv_2203_03161
