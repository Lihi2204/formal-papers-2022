module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Lyubimtsev, Askar Tuganbaev,
   "Centrally Essential Semirings", arXiv:2204.10503, https://arxiv.org/abs/2204.10503. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.CentrallyEssential.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Example 2.6 (Part 1): The Centrally Essential 7×7 Matrix Ring `R₂₆`

This file formalizes the `7 × 7` upper-triangular integer matrix family `mat26` and the
non-commutative centrally essential subring `R₂₆` of `Matrix (Fin 7) (Fin 7) ℤ` from Example 2.6 of
Oleg Lyubimtsev and Askar Tuganbaev, *Centrally Essential Semirings* (`arXiv:2204.10503`).

## Main declarations

* `Papers.arxiv_2204_10503.mat26`: the `7 × 7` upper-triangular integer matrix parameterized by
  `(α, a, b, c, d, e, f)`.
* `Papers.arxiv_2204_10503.R₂₆`: the `7 × 7` integer matrix subring of all `mat26` matrices.
* `Papers.arxiv_2204_10503.mem_center_R₂₆_iff`,
  `Papers.arxiv_2204_10503.R₂₆_not_commutative`,
  `Papers.arxiv_2204_10503.R₂₆_centrallyEssential`: center characterization, non-commutativity,
  and central essentiality of `R₂₆`.

## Source correspondence

* `main.tex`:
  * Example 2.6 (lines 155–167): `mat26`, `R₂₆`, `mem_center_R₂₆_iff`, `R₂₆_not_commutative`,
    `not_isMulCommutative_R₂₆`, `R₂₆_centrallyEssential`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10503

open Semiring

/-! ### The 7×7 Matrix Family `mat26` -/

/-- The `7 × 7` upper-triangular integer matrix parameterized by `(α, a, b, c, d, e, f)`. -/
@[expose, nolint defsWithUnderscore] def mat26 (α a b c d e f : ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => α
    | 0, 1 | 4, 6 => a
    | 0, 2 | 1, 3 | 5, 6 => b
    | 0, 3 => c
    | 0, 4 | 1, 6 => d
    | 0, 5 | 2, 6 => e
    | 0, 6 => f
    | _, _ => 0

private def uA : Matrix (Fin 7) (Fin 7) ℤ := Matrix.single 0 1 1 + Matrix.single 4 6 1
private def uB : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.single 0 2 1 + Matrix.single 1 3 1 + Matrix.single 5 6 1
private def uC : Matrix (Fin 7) (Fin 7) ℤ := Matrix.single 0 3 1
private def uD : Matrix (Fin 7) (Fin 7) ℤ := Matrix.single 0 4 1 + Matrix.single 1 6 1
private def uE : Matrix (Fin 7) (Fin 7) ℤ := Matrix.single 0 5 1 + Matrix.single 2 6 1
private def uF : Matrix (Fin 7) (Fin 7) ℤ := Matrix.single 0 6 1

private def uN (a b c d e f : ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
  a • uA + b • uB + c • uC + d • uD + e • uE + f • uF

/-- `(0, 0)` entry of `mat26`. -/
@[simp]
theorem mat26_00 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 0 = α := rfl

/-- `(0, 1)` entry of `mat26`. -/
@[simp]
theorem mat26_01 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 1 = a := rfl

/-- `(0, 2)` entry of `mat26`. -/
@[simp]
theorem mat26_02 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 2 = b := rfl

/-- `(0, 3)` entry of `mat26`. -/
@[simp]
theorem mat26_03 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 3 = c := rfl

/-- `(0, 4)` entry of `mat26`. -/
@[simp]
theorem mat26_04 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 4 = d := rfl

/-- `(0, 5)` entry of `mat26`. -/
@[simp]
theorem mat26_05 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 5 = e := rfl

/-- `(0, 6)` entry of `mat26`. -/
@[simp]
theorem mat26_06 (α a b c d e f : ℤ) : mat26 α a b c d e f 0 6 = f := rfl

/-- Equality of two `mat26` matrices reduces to equality of their seven parameters. -/
theorem mat26_eq_iff {α₁ a₁ b₁ c₁ d₁ e₁ f₁ α₂ a₂ b₂ c₂ d₂ e₂ f₂ : ℤ} :
    mat26 α₁ a₁ b₁ c₁ d₁ e₁ f₁ = mat26 α₂ a₂ b₂ c₂ d₂ e₂ f₂ ↔
      α₁ = α₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ ∧ f₁ = f₂ := by
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
      congrFun (congrFun h 0) 2, congrFun (congrFun h 0) 3,
      congrFun (congrFun h 0) 4, congrFun (congrFun h 0) 5,
      congrFun (congrFun h 0) 6⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

private lemma mat26_eq_add_uN (α a b c d e f : ℤ) :
    mat26 α a b c d e f = α • 1 + uN a b c d e f := by
  ext i j
  simp only [mat26, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    uN, uA, uB, uC, uD, uE, uF, Matrix.single_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp

/-- `mat26 0 0 0 0 0 0 0` is the zero matrix. -/
@[simp]
theorem mat26_zero : mat26 0 0 0 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `mat26 1 0 0 0 0 0 0` is the identity matrix. -/
@[simp]
theorem mat26_one : mat26 1 0 0 0 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Addition formula for `mat26`. -/
@[simp]
theorem mat26_add (α₁ a₁ b₁ c₁ d₁ e₁ f₁ α₂ a₂ b₂ c₂ d₂ e₂ f₂ : ℤ) :
    mat26 α₁ a₁ b₁ c₁ d₁ e₁ f₁ + mat26 α₂ a₂ b₂ c₂ d₂ e₂ f₂ =
      mat26 (α₁ + α₂) (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) (e₁ + e₂) (f₁ + f₂) := by
  simp only [mat26_eq_add_uN, uN, add_smul]
  abel

/-- Negation formula for `mat26`. -/
@[simp]
theorem mat26_neg (α a b c d e f : ℤ) :
    -mat26 α a b c d e f = mat26 (-α) (-a) (-b) (-c) (-d) (-e) (-f) := by
  simp only [mat26_eq_add_uN, uN, neg_smul]
  abel

/-- Subtraction formula for `mat26`. -/
@[simp]
theorem mat26_sub (α₁ a₁ b₁ c₁ d₁ e₁ f₁ α₂ a₂ b₂ c₂ d₂ e₂ f₂ : ℤ) :
    mat26 α₁ a₁ b₁ c₁ d₁ e₁ f₁ - mat26 α₂ a₂ b₂ c₂ d₂ e₂ f₂ =
      mat26 (α₁ - α₂) (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) (e₁ - e₂) (f₁ - f₂) := by
  rw [sub_eq_add_neg, mat26_neg, mat26_add]
  simp only [sub_eq_add_neg]

private lemma single_mul_single_ite (i j k l : Fin 7) :
    (Matrix.single i j (1 : ℤ)) * Matrix.single k l 1 =
      if j = k then Matrix.single i l 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Matrix.single_mul_single_of_ne (1 : ℤ) i j k h 1

private lemma uA_mul_uN (a b c d e f : ℤ) : uA * uN a b c d e f = b • uC + d • uF := by
  simp only [uN, uA, uB, uC, uD, uE, uF, mul_add, add_mul, mul_smul_comm,
    single_mul_single_ite, Fin.ext_iff]
  simp [add_comm]

private lemma uB_mul_uN (a b c d e f : ℤ) : uB * uN a b c d e f = e • uF := by
  simp only [uN, uA, uB, uC, uD, uE, uF, mul_add, add_mul, mul_smul_comm,
    single_mul_single_ite, Fin.ext_iff]
  simp

private lemma uC_mul_uN (a b c d e f : ℤ) : uC * uN a b c d e f = 0 := by
  simp only [uN, uA, uB, uC, uD, uE, uF, mul_add, mul_smul_comm,
    single_mul_single_ite, Fin.ext_iff]
  simp

private lemma uD_mul_uN (a b c d e f : ℤ) : uD * uN a b c d e f = a • uF := by
  simp only [uN, uA, uB, uC, uD, uE, uF, mul_add, add_mul, mul_smul_comm,
    single_mul_single_ite, Fin.ext_iff]
  simp

private lemma uE_mul_uN (a b c d e f : ℤ) : uE * uN a b c d e f = b • uF := by
  simp only [uN, uA, uB, uC, uD, uE, uF, mul_add, add_mul, mul_smul_comm,
    single_mul_single_ite, Fin.ext_iff]
  simp

private lemma uF_mul_uN (a b c d e f : ℤ) : uF * uN a b c d e f = 0 := by
  simp only [uN, uA, uB, uC, uD, uE, uF, mul_add, mul_smul_comm,
    single_mul_single_ite, Fin.ext_iff]
  simp

private lemma uN_mul_uN (a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : ℤ) :
    uN a₁ b₁ c₁ d₁ e₁ f₁ * uN a₂ b₂ c₂ d₂ e₂ f₂ =
      uN 0 0 (a₁ * b₂) 0 0 (a₁ * d₂ + b₁ * e₂ + d₁ * a₂ + e₁ * b₂) := by
  calc
    uN a₁ b₁ c₁ d₁ e₁ f₁ * uN a₂ b₂ c₂ d₂ e₂ f₂
        = a₁ • (uA * uN a₂ b₂ c₂ d₂ e₂ f₂) + b₁ • (uB * uN a₂ b₂ c₂ d₂ e₂ f₂) +
            c₁ • (uC * uN a₂ b₂ c₂ d₂ e₂ f₂) + d₁ • (uD * uN a₂ b₂ c₂ d₂ e₂ f₂) +
            e₁ • (uE * uN a₂ b₂ c₂ d₂ e₂ f₂) + f₁ • (uF * uN a₂ b₂ c₂ d₂ e₂ f₂) := by
          simp only [uN, add_mul, smul_mul_assoc]
    _ = a₁ • (b₂ • uC + d₂ • uF) + b₁ • (e₂ • uF) + 0 +
            d₁ • (a₂ • uF) + e₁ • (b₂ • uF) + 0 := by
          rw [uA_mul_uN, uB_mul_uN, uC_mul_uN, uD_mul_uN, uE_mul_uN, uF_mul_uN,
            smul_zero, smul_zero]
    _ = uN 0 0 (a₁ * b₂) 0 0 (a₁ * d₂ + b₁ * e₂ + d₁ * a₂ + e₁ * b₂) := by
          simp only [uN, smul_add, smul_smul, zero_smul, add_zero, zero_add, add_smul]
          abel

/-- Multiplication formula for `mat26`. -/
@[simp]
theorem mat26_mul (α₁ a₁ b₁ c₁ d₁ e₁ f₁ α₂ a₂ b₂ c₂ d₂ e₂ f₂ : ℤ) :
    mat26 α₁ a₁ b₁ c₁ d₁ e₁ f₁ * mat26 α₂ a₂ b₂ c₂ d₂ e₂ f₂ =
      mat26 (α₁ * α₂) (α₁ * a₂ + a₁ * α₂) (α₁ * b₂ + b₁ * α₂)
        (α₁ * c₂ + c₁ * α₂ + a₁ * b₂) (α₁ * d₂ + d₁ * α₂) (α₁ * e₂ + e₁ * α₂)
        (α₁ * f₂ + f₁ * α₂ + a₁ * d₂ + b₁ * e₂ + d₁ * a₂ + e₁ * b₂) := by
  rw [mat26_eq_add_uN, mat26_eq_add_uN, mat26_eq_add_uN]
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, one_mul, smul_smul, uN_mul_uN]
  simp only [uN, smul_add, smul_smul, zero_smul, add_zero, zero_add, add_smul]
  rw [mul_comm α₂ a₁, mul_comm α₂ b₁, mul_comm α₂ c₁, mul_comm α₂ d₁, mul_comm α₂ e₁,
    mul_comm α₂ f₁]
  abel

/-! ### The Centrally Essential Ring `R₂₆` -/

/-- The `7 × 7` integer matrix ring `R₂₆` consisting of all `mat26` matrices over `ℤ`. -/
@[nolint defsWithUnderscore]
def R₂₆ : Subring (Matrix (Fin 7) (Fin 7) ℤ) where
  carrier := {M | ∃ α a b c d e f : ℤ, M = mat26 α a b c d e f}
  zero_mem' := ⟨0, 0, 0, 0, 0, 0, 0, by simp⟩
  one_mem' := ⟨1, 0, 0, 0, 0, 0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α₁, a₁, b₁, c₁, d₁, e₁, f₁, rfl⟩ ⟨α₂, a₂, b₂, c₂, d₂, e₂, f₂, rfl⟩
    exact ⟨α₁ + α₂, a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, e₁ + e₂, f₁ + f₂, by simp⟩
  neg_mem' := by
    rintro _ ⟨α, a, b, c, d, e, f, rfl⟩
    exact ⟨-α, -a, -b, -c, -d, -e, -f, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨α₁, a₁, b₁, c₁, d₁, e₁, f₁, rfl⟩ ⟨α₂, a₂, b₂, c₂, d₂, e₂, f₂, rfl⟩
    exact ⟨α₁ * α₂, α₁ * a₂ + a₁ * α₂, α₁ * b₂ + b₁ * α₂,
      α₁ * c₂ + c₁ * α₂ + a₁ * b₂, α₁ * d₂ + d₁ * α₂, α₁ * e₂ + e₁ * α₂,
      α₁ * f₂ + f₁ * α₂ + a₁ * d₂ + b₁ * e₂ + d₁ * a₂ + e₁ * b₂, by simp⟩

/-- Membership characterization of `R₂₆`. -/
theorem mem_R₂₆_iff {M : Matrix (Fin 7) (Fin 7) ℤ} :
    M ∈ R₂₆ ↔ ∃ α a b c d e f : ℤ, M = mat26 α a b c d e f :=
  Iff.rfl

/-- `R₂₆` is non-commutative. -/
theorem R₂₆_not_commutative : ∃ x y : R₂₆, x * y ≠ y * x := by
  let x : R₂₆ := ⟨mat26 0 1 0 0 0 0 0, ⟨0, 1, 0, 0, 0, 0, 0, rfl⟩⟩
  let y : R₂₆ := ⟨mat26 0 0 1 0 0 0 0, ⟨0, 0, 1, 0, 0, 0, 0, rfl⟩⟩
  refine ⟨x, y, fun heq ↦ ?_⟩
  have h03 := congrArg (fun M : R₂₆ ↦ M.1 0 3) heq
  simp [x, y] at h03

/-- `R₂₆` does not satisfy `IsMulCommutative`. -/
theorem not_isMulCommutative_R₂₆ : ¬ IsMulCommutative R₂₆ := by
  intro h
  obtain ⟨x, y, hxy⟩ := R₂₆_not_commutative
  exact hxy (h.is_comm.comm x y)

/-- The center of `R₂₆` consists of matrices `mat26 α 0 0 c d e f` (`α, c, d, e, f : ℤ`). -/
theorem mem_center_R₂₆_iff {x : R₂₆} :
    x ∈ Subsemiring.center R₂₆ ↔
      ∃ α c d e f : ℤ, (x : Matrix (Fin 7) (Fin 7) ℤ) = mat26 α 0 0 c d e f := by
  rw [Subsemiring.mem_center_iff]
  constructor
  · intro hx
    obtain ⟨α, a, b, c, d, e, f, hM⟩ := mem_R₂₆_iff.mp x.2
    let eA : R₂₆ := ⟨mat26 0 1 0 0 0 0 0, ⟨0, 1, 0, 0, 0, 0, 0, rfl⟩⟩
    let eB : R₂₆ := ⟨mat26 0 0 1 0 0 0 0, ⟨0, 0, 1, 0, 0, 0, 0, rfl⟩⟩
    have h1 := congrArg (fun M : R₂₆ ↦ M.1 0 3) (hx eA)
    have h2 := congrArg (fun M : R₂₆ ↦ M.1 0 3) (hx eB)
    simp only [eA, eB, Subring.coe_mul, hM, mat26_mul, mat26_03] at h1 h2
    have hb0 : b = 0 := by linarith
    have ha0 : a = 0 := by linarith
    subst ha0 hb0
    exact ⟨α, c, d, e, f, hM⟩
  · rintro ⟨α, c, d, e, f, hM⟩ y
    obtain ⟨α', a', b', c', d', e', f', hy⟩ := mem_R₂₆_iff.mp y.2
    apply Subtype.ext
    simp only [Subring.coe_mul, hM, hy, mat26_mul]
    rw [mat26_eq_iff]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- `R₂₆` is a centrally essential ring. -/
theorem R₂₆_centrallyEssential : IsCentrallyEssential R₂₆ where
  exists_mul_mem_center_ne_zero {x} hx := by
    obtain ⟨α, a, b, c, d, e, f, hM⟩ := mem_R₂₆_iff.mp x.2
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha hb
        exact ⟨1, one_mem _, x, mem_center_R₂₆_iff.mpr ⟨α, c, d, e, f, hM⟩, one_ne_zero, hx,
          mul_one x⟩
      · let y : R₂₆ := ⟨mat26 0 0 0 0 0 1 0, ⟨0, 0, 0, 0, 0, 1, 0, rfl⟩⟩
        have hyc : y ∈ Subsemiring.center R₂₆ :=
          mem_center_R₂₆_iff.mpr ⟨0, 0, 0, 1, 0, rfl⟩
        have hy0 : y ≠ 0 := by
          intro h0
          have := congrArg (fun M : R₂₆ ↦ M.1 0 5) h0
          simp [y] at this
        have hxy_M : ((x * y : R₂₆) : Matrix (Fin 7) (Fin 7) ℤ) = mat26 0 0 0 0 0 α b := by
          simp only [y, Subring.coe_mul, hM, mat26_mul]
          rw [mat26_eq_iff]
          refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
        have hxyc : x * y ∈ Subsemiring.center R₂₆ :=
          mem_center_R₂₆_iff.mpr ⟨0, 0, 0, α, b, hxy_M⟩
        have hxy0 : x * y ≠ 0 := by
          intro h0
          have h06 := congrArg (fun M : R₂₆ ↦ M.1 0 6) h0
          simp only [ZeroMemClass.coe_zero, Matrix.zero_apply] at h06
          rw [hxy_M, mat26_06] at h06
          exact hb h06
        exact ⟨y, hyc, x * y, hxyc, hy0, hxy0, rfl⟩
    · let y : R₂₆ := ⟨mat26 0 0 0 0 1 0 0, ⟨0, 0, 0, 0, 1, 0, 0, rfl⟩⟩
      have hyc : y ∈ Subsemiring.center R₂₆ :=
        mem_center_R₂₆_iff.mpr ⟨0, 0, 1, 0, 0, rfl⟩
      have hy0 : y ≠ 0 := by
        intro h0
        have := congrArg (fun M : R₂₆ ↦ M.1 0 4) h0
        simp [y] at this
      have hxy_M : ((x * y : R₂₆) : Matrix (Fin 7) (Fin 7) ℤ) = mat26 0 0 0 0 α 0 a := by
        simp only [y, Subring.coe_mul, hM, mat26_mul]
        rw [mat26_eq_iff]
        refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hxyc : x * y ∈ Subsemiring.center R₂₆ :=
        mem_center_R₂₆_iff.mpr ⟨0, 0, α, 0, a, hxy_M⟩
      have hxy0 : x * y ≠ 0 := by
        intro h0
        have h06 := congrArg (fun M : R₂₆ ↦ M.1 0 6) h0
        simp only [ZeroMemClass.coe_zero, Matrix.zero_apply] at h06
        rw [hxy_M, mat26_06] at h06
        exact ha h06
      exact ⟨y, hyc, x * y, hxyc, hy0, hxy0, rfl⟩

/-- `IsCentrallyEssential` instance for `R₂₆`. -/
instance : IsCentrallyEssential R₂₆ := R₂₆_centrallyEssential

end Papers.arxiv_2204_10503
