module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Invariant
   and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane",
   arXiv:2211.16055 (v2), https://arxiv.org/abs/2211.16055. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16055.SkewFieldRatio

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Invariant Transforms for the Cross-Ratio over Division Rings

This module formalizes Section 2 of Zaka and Peters, *Invariant and Preserving Transforms for
Cross Ratio of 4-Points in a line on Desargues Affine Plane* (`arXiv:2211.16055v2`), establishing
invariance of the skew-field cross-ratio under natural translations, natural dilations,
inversions, reflections about `0`, and Möbius transforms on `OnePoint K`, together with concrete
non-vacuity witnesses over the non-commutative division ring `Quaternion ℝ`.

## Main declarations

* `Papers.«arxiv-2211.16055».inversionMap`, `Papers.«arxiv-2211.16055».reflectionMap`,
  `Papers.«arxiv-2211.16055».naturalTranslation`, `Papers.«arxiv-2211.16055».naturalDilation`,
  `Papers.«arxiv-2211.16055».mobiusTransform`: the five point transformations of Section 2.
* `Papers.«arxiv-2211.16055».crossRatio_naturalTranslation`: cross-ratio invariance under
  `x ↦ p + x`.
* `Papers.«arxiv-2211.16055».crossRatio_naturalDilation`,
  `Papers.«arxiv-2211.16055».crossRatio_naturalDilation_of_charZero`,
  `Papers.«arxiv-2211.16055».crossRatio_naturalDilation_of_neg`: cross-ratio invariance under
  `x ↦ n • x` when `(n : K) ≠ 0` (including the negative-dilation reflection proof).
* `Papers.«arxiv-2211.16055».crossRatio_inversionMap`: cross-ratio invariance under `x ↦ p * x`
  for `p ≠ 0`.
* `Papers.«arxiv-2211.16055».crossRatio_reflectionMap`: cross-ratio invariance under
  `x ↦ (-1) * x = -x`.
* `Papers.«arxiv-2211.16055».crossRatio_mobiusTransform`: cross-ratio invariance under the
  Möbius transform `μ(x) = c_r(x, b; c, d)` on `OnePoint K`.
* `Papers.«arxiv-2211.16055».quaternion_crossRatio_invariance_witness`: non-vacuity witness on
  four pairwise distinct, non-commuting quaternions in `Quaternion ℝ`.
-/

public section

namespace Papers.arxiv_2211_16055

open scoped OnePoint

section Definitions

variable {K : Type*} [DivisionRing K]

/-- Left inversion (left multiplication) map `j_p(x) = p * x` on a division ring `K`. -/
@[expose] def inversionMap (p x : K) : K :=
  p * x

/-- Explicit defining formula for `inversionMap`. -/
theorem inversionMap_def (p x : K) : inversionMap p x = p * x :=
  rfl

/-- Simplification rule for `inversionMap`. -/
@[simp, grind =]
theorem inversionMap_apply (p x : K) : inversionMap p x = p * x :=
  rfl

/-- Reflection about `0` in a division ring `K`, defined by `j_{-1}(x) = (-1) * x`. -/
@[expose] def reflectionMap (x : K) : K :=
  (-1 : K) * x

/-- Explicit defining formula for `reflectionMap`. -/
theorem reflectionMap_def (x : K) : reflectionMap x = (-1 : K) * x :=
  rfl

/-- Simplification rule for `reflectionMap`. -/
@[simp, grind =]
theorem reflectionMap_apply (x : K) : reflectionMap x = (-1 : K) * x :=
  rfl

/-- Reflection about `0` coincides with `inversionMap (-1)`. -/
theorem reflectionMap_eq_inversionMap (x : K) :
    reflectionMap x = inversionMap (-1) x :=
  rfl

/-- Reflection about `0` equals additive negation: `reflectionMap x = -x`. -/
theorem reflectionMap_eq_neg (x : K) :
    reflectionMap x = -x :=
  neg_one_mul x

/-- Natural translation by `p` on a division ring `K`, defined by `φ_p(x) = p + x`. -/
@[expose] def naturalTranslation (p x : K) : K :=
  p + x

/-- Explicit defining formula for `naturalTranslation`. -/
theorem naturalTranslation_def (p x : K) : naturalTranslation p x = p + x :=
  rfl

/-- Simplification rule for `naturalTranslation`. -/
@[simp, grind =]
theorem naturalTranslation_apply (p x : K) : naturalTranslation p x = p + x :=
  rfl

/-- Natural dilation by `n : ℤ` on a division ring `K`, defined by `δ_n(x) = n • x`. -/
@[expose] def naturalDilation (n : ℤ) (x : K) : K :=
  n • x

/-- Explicit defining formula for `naturalDilation`. -/
theorem naturalDilation_def (n : ℤ) (x : K) : naturalDilation n x = n • x :=
  rfl

/-- Simplification rule for `naturalDilation`. -/
@[simp, grind =]
theorem naturalDilation_apply (n : ℤ) (x : K) : naturalDilation n x = n • x :=
  rfl

/-- For `0 < n`, `naturalDilation n x` is the `n.toNat`-fold natural multiple `n.toNat • x`. -/
theorem naturalDilation_of_pos {n : ℤ} (hn : 0 < n) (x : K) :
    naturalDilation n x = n.toNat • x := by
  rw [naturalDilation_def, ← natCast_zsmul, Int.toNat_of_nonneg (le_of_lt hn)]

/-- For `n < 0`, `naturalDilation n x` is `(-n).toNat • (-x)`. -/
theorem naturalDilation_of_neg {n : ℤ} (hn : n < 0) (x : K) :
    naturalDilation n x = (-n).toNat • (-x) := by
  have hnonneg : 0 ≤ -n := neg_nonneg.mpr (le_of_lt hn)
  rw [naturalDilation_def, ← neg_smul_neg, ← natCast_zsmul, Int.toNat_of_nonneg hnonneg]

/-- Möbius transform `μ(x) = c_r(x, b; c, d)` on `OnePoint K` associated with three fixed points
`b, c, d : K`. -/
@[expose] noncomputable def mobiusTransform (b c d : K) (x : OnePoint K) : OnePoint K :=
  crossRatioOnePoint x (b : OnePoint K) (c : OnePoint K) (d : OnePoint K)

/-- Explicit defining formula for `mobiusTransform`. -/
theorem mobiusTransform_def (b c d : K) (x : OnePoint K) :
    mobiusTransform b c d x =
      crossRatioOnePoint x (b : OnePoint K) (c : OnePoint K) (d : OnePoint K) :=
  rfl

/-- Simplification rule for `mobiusTransform`. -/
@[simp, grind =]
theorem mobiusTransform_apply (b c d : K) (x : OnePoint K) :
    mobiusTransform b c d x =
      crossRatioOnePoint x (b : OnePoint K) (c : OnePoint K) (d : OnePoint K) :=
  rfl

end Definitions

section InvarianceTheorems

variable {K : Type*} [DivisionRing K]

/-- **Invariance under natural translation**: for every `p, a, b, c, d : K`,
`c_r(φ_p(a), φ_p(b); φ_p(c), φ_p(d)) = c_r(a, b; c, d)`. -/
theorem crossRatio_naturalTranslation (p a b c d : K) :
    crossRatio (naturalTranslation p a) (naturalTranslation p b)
      (naturalTranslation p c) (naturalTranslation p d) = crossRatio a b c d := by
  simp only [naturalTranslation_apply, crossRatio_def, add_sub_add_left_eq_sub]

/-- **Invariance under inversion**: for every `p ≠ 0` and `a, b, c, d : K`,
`c_r(j_p(a), j_p(b); j_p(c), j_p(d)) = c_r(a, b; c, d)`. -/
theorem crossRatio_inversionMap {p : K} (hp : p ≠ 0) (a b c d : K) :
    crossRatio (inversionMap p a) (inversionMap p b)
      (inversionMap p c) (inversionMap p d) = crossRatio a b c d := by
  have h1 : (p * a - p * d)⁻¹ * (p * b - p * d) = (a - d)⁻¹ * (b - d) := by
    rw [← mul_sub p a d, ← mul_sub p b d, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ hp]
  have h2 : (p * b - p * c)⁻¹ * (p * a - p * c) = (b - c)⁻¹ * (a - c) := by
    rw [← mul_sub p b c, ← mul_sub p a c, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left₀ hp]
  simp only [inversionMap_apply, crossRatio_def, h1, h2]

/-- **Invariance under reflection about `0`**: for every `a, b, c, d : K`,
`c_r(j_{-1}(a), j_{-1}(b); j_{-1}(c), j_{-1}(d)) = c_r(a, b; c, d)`. -/
theorem crossRatio_reflectionMap (a b c d : K) :
    crossRatio (reflectionMap a) (reflectionMap b)
      (reflectionMap c) (reflectionMap d) = crossRatio a b c d :=
  crossRatio_inversionMap (neg_ne_zero.mpr one_ne_zero) a b c d

/-- **Invariance under natural dilation**: for every `n : ℤ` with `(n : K) ≠ 0` and
`a, b, c, d : K`, `c_r(δ_n(a), δ_n(b); δ_n(c), δ_n(d)) = c_r(a, b; c, d)`. -/
theorem crossRatio_naturalDilation {n : ℤ} (hn : (n : K) ≠ 0) (a b c d : K) :
    crossRatio (naturalDilation n a) (naturalDilation n b)
      (naturalDilation n c) (naturalDilation n d) = crossRatio a b c d := by
  have h_eq : ∀ x : K, naturalDilation n x = inversionMap (n : K) x := fun x ↦ by
    rw [naturalDilation_def, inversionMap_def, zsmul_eq_mul]
  rw [h_eq a, h_eq b, h_eq c, h_eq d]
  exact crossRatio_inversionMap hn a b c d

/-- Invariance under natural dilation in characteristic zero for any nonzero integer `n ≠ 0`. -/
theorem crossRatio_naturalDilation_of_charZero [CharZero K] {n : ℤ} (hn : n ≠ 0)
    (a b c d : K) :
    crossRatio (naturalDilation n a) (naturalDilation n b)
      (naturalDilation n c) (naturalDilation n d) = crossRatio a b c d :=
  crossRatio_naturalDilation (Int.cast_ne_zero.mpr hn) a b c d

/-- Alternative proof of natural dilation invariance for negative `n < 0` via `m = -n > 0`
and negation invariance `crossRatio_neg` ("Another Proof of Case 2"). -/
theorem crossRatio_naturalDilation_of_neg {n : ℤ} (hn : n < 0) (hnK : (n : K) ≠ 0)
    (a b c d : K) :
    crossRatio (naturalDilation n a) (naturalDilation n b)
      (naturalDilation n c) (naturalDilation n d) = crossRatio a b c d := by
  have hm_pos : 0 < -n := neg_pos.mpr hn
  have hmK : ((-n : ℤ) : K) ≠ 0 := by
    rw [Int.cast_neg]
    exact neg_ne_zero.mpr hnK
  have hneg_step : ∀ x : K, naturalDilation n x = -naturalDilation (-n) x := fun x ↦ by
    rw [naturalDilation_def, naturalDilation_def, neg_smul, neg_neg]
  rw [hneg_step a, hneg_step b, hneg_step c, hneg_step d, crossRatio_neg]
  exact crossRatio_naturalDilation hmK a b c d

/-- Evaluation of the Möbius transform `μ(x) = c_r(x, b; c, d)` at `x = b` when `b ≠ d` and
`b ≠ c`: `μ(b) = 1`. -/
theorem mobiusTransform_coe_first {b c d : K} (hbd : b ≠ d) (hbc : b ≠ c) :
    mobiusTransform b c d (b : OnePoint K) = ((1 : K) : OnePoint K) := by
  rw [mobiusTransform_apply, crossRatioOnePoint_coe_of_ne hbd, crossRatio_def,
    inv_mul_cancel₀ (sub_ne_zero.mpr hbd), inv_mul_cancel₀ (sub_ne_zero.mpr hbc), mul_one]

/-- Evaluation of the Möbius transform `μ(x) = c_r(x, b; c, d)` at `x = c` when `c ≠ d`:
`μ(c) = 0`. -/
theorem mobiusTransform_coe_second {b c d : K} (hcd : c ≠ d) :
    mobiusTransform b c d (c : OnePoint K) = ((0 : K) : OnePoint K) := by
  rw [mobiusTransform_apply, crossRatioOnePoint_coe_of_ne hcd, crossRatio_def,
    sub_self, mul_zero, mul_zero]

/-- Evaluation of the Möbius transform `μ(x) = c_r(x, b; c, d)` at `x = d`: `μ(d) = ∞`. -/
theorem mobiusTransform_coe_third (b c d : K) :
    mobiusTransform b c d (d : OnePoint K) = ∞ := by
  rw [mobiusTransform_apply, crossRatioOnePoint_coe_self]

/-- **Invariance under Möbius transform**: for distinct base points `b, c, d` and `a ≠ d`,
`c_r(μ(a), μ(b); μ(c), μ(d)) = c_r(a, b; c, d)`. -/
theorem crossRatio_mobiusTransform {a b c d : K}
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (had : a ≠ d) :
    crossRatioOnePoint
      (mobiusTransform b c d (a : OnePoint K))
      (mobiusTransform b c d (b : OnePoint K))
      (mobiusTransform b c d (c : OnePoint K))
      (mobiusTransform b c d (d : OnePoint K)) =
      OnePoint.some (crossRatio a b c d) := by
  have hμa : mobiusTransform b c d (a : OnePoint K) = OnePoint.some (crossRatio a b c d) := by
    rw [mobiusTransform_apply, crossRatioOnePoint_coe_of_ne had]
  rw [hμa, mobiusTransform_coe_first hbd hbc, mobiusTransform_coe_second hcd,
    mobiusTransform_coe_third]
  exact crossRatioOnePoint_coe_one_zero_infty (crossRatio a b c d)

end InvarianceTheorems

section QuaternionNonVacuity

private def quatA : Quaternion ℝ := ⟨1, 1, 0, 0⟩
private def quatB : Quaternion ℝ := ⟨0, 0, 1, 0⟩
private def quatC : Quaternion ℝ := ⟨0, 0, 0, 1⟩
private def quatD : Quaternion ℝ := ⟨1, 0, 1, 1⟩

private theorem quatA_mul_quatB_ne_comm : quatA * quatB ≠ quatB * quatA := by
  intro h
  have himK : (quatA * quatB).imK = (quatB * quatA).imK :=
    congrArg QuaternionAlgebra.imK h
  simp [quatA, quatB] at himK
  norm_num at himK

private theorem quatA_ne_zero : quatA ≠ 0 := by
  intro h
  have hre : quatA.re = (0 : Quaternion ℝ).re := congrArg QuaternionAlgebra.re h
  simp [quatA] at hre

private theorem quatB_ne_quatC : quatB ≠ quatC := by
  intro h
  have himJ : quatB.imJ = quatC.imJ := congrArg QuaternionAlgebra.imJ h
  simp [quatB, quatC] at himJ

private theorem quatB_ne_quatD : quatB ≠ quatD := by
  intro h
  have hre : quatB.re = quatD.re := congrArg QuaternionAlgebra.re h
  simp [quatB, quatD] at hre

private theorem quatC_ne_quatD : quatC ≠ quatD := by
  intro h
  have hre : quatC.re = quatD.re := congrArg QuaternionAlgebra.re h
  simp [quatC, quatD] at hre

private theorem quatA_ne_quatD : quatA ≠ quatD := by
  intro h
  have himI : quatA.imI = quatD.imI := congrArg QuaternionAlgebra.imI h
  simp [quatA, quatD] at himI

private theorem quatA_ne_quatB : quatA ≠ quatB := by
  intro h
  have hre : quatA.re = quatB.re := congrArg QuaternionAlgebra.re h
  simp [quatA, quatB] at hre

private theorem quatA_ne_quatC : quatA ≠ quatC := by
  intro h
  have hre : quatA.re = quatC.re := congrArg QuaternionAlgebra.re h
  simp [quatA, quatC] at hre

/-- Intended-domain non-vacuity check over the non-commutative division ring `Quaternion ℝ`:
there exist four pairwise distinct, non-commuting quaternions `a, b, c, d` and a non-commuting
nonzero element `p` on which all five cross-ratio invariance theorems hold simultaneously. -/
theorem quaternion_crossRatio_invariance_witness :
    ∃ a b c d p : Quaternion ℝ,
      a * b ≠ b * a ∧
      p ≠ 0 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      crossRatio (naturalTranslation p a) (naturalTranslation p b)
        (naturalTranslation p c) (naturalTranslation p d) = crossRatio a b c d ∧
      crossRatio (naturalDilation (-3) a) (naturalDilation (-3) b)
        (naturalDilation (-3) c) (naturalDilation (-3) d) = crossRatio a b c d ∧
      crossRatio (inversionMap p a) (inversionMap p b)
        (inversionMap p c) (inversionMap p d) = crossRatio a b c d ∧
      crossRatio (reflectionMap a) (reflectionMap b)
        (reflectionMap c) (reflectionMap d) = crossRatio a b c d ∧
      crossRatioOnePoint
        (mobiusTransform b c d (a : OnePoint (Quaternion ℝ)))
        (mobiusTransform b c d (b : OnePoint (Quaternion ℝ)))
        (mobiusTransform b c d (c : OnePoint (Quaternion ℝ)))
        (mobiusTransform b c d (d : OnePoint (Quaternion ℝ))) =
        OnePoint.some (crossRatio a b c d) := by
  have hn3 : ((-3 : ℤ) : Quaternion ℝ) ≠ 0 := by
    intro h
    have hre : ((-3 : ℤ) : Quaternion ℝ).re = (0 : Quaternion ℝ).re :=
      congrArg QuaternionAlgebra.re h
    rw [Int.cast_neg, Int.cast_ofNat, Quaternion.re_neg, QuaternionAlgebra.re_ofNat,
      Quaternion.re_zero] at hre
    norm_num at hre
  refine ⟨quatA, quatB, quatC, quatD, quatA,
    quatA_mul_quatB_ne_comm, quatA_ne_zero,
    quatA_ne_quatB, quatA_ne_quatC, quatA_ne_quatD,
    quatB_ne_quatC, quatB_ne_quatD, quatC_ne_quatD,
    crossRatio_naturalTranslation quatA quatA quatB quatC quatD,
    crossRatio_naturalDilation hn3 quatA quatB quatC quatD,
    crossRatio_inversionMap quatA_ne_zero quatA quatB quatC quatD,
    crossRatio_reflectionMap quatA quatB quatC quatD,
    crossRatio_mobiusTransform quatB_ne_quatC quatB_ne_quatD quatC_ne_quatD quatA_ne_quatD⟩

end QuaternionNonVacuity

end Papers.arxiv_2211_16055

end
