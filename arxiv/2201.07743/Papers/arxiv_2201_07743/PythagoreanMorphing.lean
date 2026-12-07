module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "Conway's Nightmare:
   Brahmagupta and Butterflies", arXiv:2201.07743 (v4), https://arxiv.org/abs/2201.07743.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.SignedArea

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic

/-!
# Setting the Stage: Morphing Proof of the Pythagorean Theorem and Signed Distance

This module formalizes the introductory geometric constructions from Richard Evan Schwartz's
*Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v4`, "Setting the Stage",
`brahma.tex` lines 106--163, Figure `pic2.eps`):

* **Planar right triangles (`IsRightTriangle`) and fixed-angle area scaling**: for any genuine
  right triangle `T : Polygon (EuclideanSpace ℝ (Fin 2)) 3` with right angle at vertex `2`
  (`⟪T 0 -ᵥ T 2, T 1 -ᵥ T 2⟫ = 0`, `T 0 ≠ T 2`, `T 1 ≠ T 2`), the legs satisfy
  `b = c * cos (triangleAngle T 0)` and `a = c * cos (triangleAngle T 1)`, so every right triangle
  `S` sharing the angles of `T` satisfies
  `|S.signedArea stdPlaneOrientation| = pythagoreanAreaFactor T * (S.edgeLength 0) ^ 2`.
* **Geometric altitude subdivision and morphing proof of the Pythagorean theorem**: dropping the
  orthogonal projection `altitudeFoot T` from the right-angle vertex `T 2` onto `hypotenuseLine T`
  (the affine line through `T 0` and `T 1`) subdivides `T` into two smaller right triangles
  `subtriangleA T` and `subtriangleB T` having the same angles as `T` and hypotenuses
  `a = T.edgeLength 1` and `b = T.edgeLength 2`. Area additivity and positivity of
  `pythagoreanAreaFactor T` yield `c ^ 2 = a ^ 2 + b ^ 2`.
* **Signed distance (`signedDistance`)**: the inner product `⟪p - q, u⟫` of `p - q` against a
  chosen unit direction vector `u` along a line, recovering `|signedDistance u p q| = dist p q`
  when `p - q` is collinear with `u`.

## Main declarations

* `Papers.arxiv_2201_07743.IsRightTriangle`: planar `3`-gon right triangle with right angle at
  vertex `2`.
* `Papers.arxiv_2201_07743.triangleAngle`, `Papers.arxiv_2201_07743.triangleAngle_sum_eq_pi`:
  unoriented interior angles of a planar `3`-gon and the angle-sum theorem `α + β + γ = π`.
* `Papers.arxiv_2201_07743.pythagoreanAreaFactor`,
  `Papers.arxiv_2201_07743.IsRightTriangle.abs_signedArea_eq_factor_mul_sq`: angle-dependent area
  scaling `|area| = λ(T) * c ^ 2` for right triangles sharing the angles of `T`.
* `Papers.arxiv_2201_07743.altitudeFoot`, `Papers.arxiv_2201_07743.subtriangleA`,
  `Papers.arxiv_2201_07743.subtriangleB`,
  `Papers.arxiv_2201_07743.IsRightTriangle.abs_signedArea_subdivision`: geometric altitude
  projection and area additivity.
* `Papers.arxiv_2201_07743.pythagorean_via_morphing`: Schwartz's morphing proof of
  `c ^ 2 = a ^ 2 + b ^ 2`.
* `Papers.arxiv_2201_07743.signedDistance`: signed distance `⟪p - q, u⟫` along a unit vector.

## Source correspondence

* `brahma.tex` lines 106--140 (`pic2.eps`):
  `IsRightTriangle`, `triangleAngle`, `triangleAngle_sum_eq_pi`, `pythagoreanAreaFactor`,
  `IsRightTriangle.abs_signedArea_eq_factor_mul_sq`, `hypotenuseLine`, `altitudeFoot`,
  `subtriangleA`, `subtriangleB`, `IsRightTriangle.triangleAngle_subtriangleA`,
  `IsRightTriangle.triangleAngle_subtriangleB`, `IsRightTriangle.abs_signedArea_subdivision`,
  `pythagorean_via_morphing`, `rightTriangleThreeFourFive`.
* `brahma.tex` lines 151--162:
  `signedDistance`, `signedDistance_swap`, `signedDistance_add`, `signedDistance_of_vsub_eq_smul`,
  `abs_signedDistance_eq_dist`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2201_07743

/-! ### Planar Right Triangles and Triangle Angle Sum -/

/-- A genuine planar right triangle `T : Polygon (EuclideanSpace ℝ (Fin 2)) 3` with nondegenerate
legs at vertex `2` and right angle `⟪T 0 -ᵥ T 2, T 1 -ᵥ T 2⟫ = 0`, so `T.edgeLength 0` is the
hypotenuse and `T.edgeLength 1`, `T.edgeLength 2` are the legs (`brahma.tex` lines 108--127). -/
def IsRightTriangle (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) : Prop :=
  T 0 ≠ T 2 ∧ T 1 ≠ T 2 ∧ ⟪T 0 -ᵥ T 2, T 1 -ᵥ T 2⟫ = 0

/-- Definitional unfolding of `IsRightTriangle`. -/
theorem isRightTriangle_def (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    IsRightTriangle T ↔ T 0 ≠ T 2 ∧ T 1 ≠ T 2 ∧ ⟪T 0 -ᵥ T 2, T 1 -ᵥ T 2⟫ = 0 :=
  Iff.rfl

private lemma lagrange_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ ^ 2 + stdPlaneOrientation.areaForm u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [PiLp.inner_apply, stdPlaneOrientation_areaForm_apply, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial]
  ring

private lemma areaForm_right_vertex_eq (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    stdPlaneOrientation.areaForm (T 0 -ᵥ T 2) (T 1 -ᵥ T 2) =
      2 * T.signedArea stdPlaneOrientation := by
  rw [Polygon.signedArea_three]
  have h1 : T 1 -ᵥ T 0 = (T 1 -ᵥ T 2) - (T 0 -ᵥ T 2) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have h2 : T 2 -ᵥ T 0 = -(T 0 -ᵥ T 2) := (neg_vsub_eq_vsub_rev _ _).symm
  rw [h1, h2]
  simp only [map_sub, map_neg, LinearMap.sub_apply,
    stdPlaneOrientation.areaForm_apply_self, sub_zero]
  rw [stdPlaneOrientation.areaForm_swap (T 1 -ᵥ T 2) (T 0 -ᵥ T 2)]
  ring

private lemma areaForm_eq_norm_mul_norm_mul_sin_oangle (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u v = ‖u‖ * ‖v‖ * (stdPlaneOrientation.oangle u v).sin := by
  by_cases hu : u = 0; · simp [hu]
  by_cases hv : v = 0; · simp [hv]
  rw [Orientation.oangle, Real.Angle.sin_coe, Complex.sin_arg, stdPlaneOrientation.norm_kahler]
  simp only [Orientation.kahler_apply_apply, Complex.real_smul, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im]
  simp [field]

private lemma toReal_oangle_mem_Ioo_of_areaForm_pos {u v : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < stdPlaneOrientation.areaForm u v) :
    0 < (stdPlaneOrientation.oangle u v).toReal ∧ (stdPlaneOrientation.oangle u v).toReal < π := by
  rw [areaForm_eq_norm_mul_norm_mul_sin_oangle u v] at h
  have hsin_pos : 0 < (stdPlaneOrientation.oangle u v).sin := by
    by_contra hle
    push Not at hle
    have hle0 : ‖u‖ * ‖v‖ * (stdPlaneOrientation.oangle u v).sin ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg u) (norm_nonneg v)) hle
    linarith
  rw [← (stdPlaneOrientation.oangle u v).coe_toReal, Real.Angle.sin_coe] at hsin_pos
  have hle_pi := Real.Angle.toReal_le_pi (stdPlaneOrientation.oangle u v)
  have hgt_neg_pi := Real.Angle.neg_pi_lt_toReal (stdPlaneOrientation.oangle u v)
  refine ⟨?_, ?_⟩
  · by_contra hle0
    push Not at hle0
    have hsin_le := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 (le_of_lt hgt_neg_pi)
    linarith
  · by_contra hge_pi
    push Not at hge_pi
    have heq : (stdPlaneOrientation.oangle u v).toReal = π := le_antisymm hle_pi hge_pi
    rw [heq, Real.sin_pi] at hsin_pos
    linarith

namespace IsRightTriangle

/-- Both endpoints of the hypotenuse of a right triangle are distinct (`T 0 ≠ T 1`). -/
theorem ne_zero_one {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3} (hT : IsRightTriangle T) :
    T 0 ≠ T 1 := by
  intro h01
  have hv : T 0 -ᵥ T 2 = T 1 -ᵥ T 2 := by rw [h01]
  have h0 : ⟪T 0 -ᵥ T 2, T 0 -ᵥ T 2⟫ = 0 := by
    simpa only [← hv] using hT.2.2
  have hne : T 0 -ᵥ T 2 ≠ 0 := vsub_ne_zero.mpr hT.1
  exact hne (inner_self_eq_zero.mp h0)

/-- A planar right triangle has strictly nonzero signed area. -/
theorem signedArea_ne_zero {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3} (hT : IsRightTriangle T) :
    T.signedArea stdPlaneOrientation ≠ 0 := by
  have hlag := lagrange_fin2 (T 0 -ᵥ T 2) (T 1 -ᵥ T 2)
  rw [hT.2.2, zero_pow two_ne_zero, zero_add, areaForm_right_vertex_eq] at hlag
  have hu : 0 < ‖T 0 -ᵥ T 2‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hT.1)
  have hv : 0 < ‖T 1 -ᵥ T 2‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hT.2.1)
  intro hzero
  rw [hzero, mul_zero, zero_pow two_ne_zero] at hlag
  nlinarith [sq_pos_of_pos hu, sq_pos_of_pos hv]

/-- The unsigned area `|T.signedArea stdPlaneOrientation|` of a right triangle equals half the
product of its two legs `2⁻¹ * T.edgeLength 1 * T.edgeLength 2`. -/
theorem abs_signedArea_eq_half_mul_legs {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    |T.signedArea stdPlaneOrientation| = 2⁻¹ * T.edgeLength 1 * T.edgeLength 2 := by
  have hlag := lagrange_fin2 (T 0 -ᵥ T 2) (T 1 -ᵥ T 2)
  rw [hT.2.2, zero_pow two_ne_zero, zero_add, areaForm_right_vertex_eq] at hlag
  have hnorm2 : ‖T 0 -ᵥ T 2‖ = T.edgeLength 2 := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (2 + 1 : Fin 3) = 0 by decide,
      dist_eq_norm_vsub' (EuclideanSpace ℝ (Fin 2)) (T 2) (T 0)]
  have hnorm1 : ‖T 1 -ᵥ T 2‖ = T.edgeLength 1 := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (1 + 1 : Fin 3) = 2 by decide,
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (T 1) (T 2)]
  rw [hnorm2, hnorm1] at hlag
  have hsq : |2 * T.signedArea stdPlaneOrientation| ^ 2 =
      (T.edgeLength 1 * T.edgeLength 2) ^ 2 := by
    rw [sq_abs]
    linarith
  have habs : |2 * T.signedArea stdPlaneOrientation| = T.edgeLength 1 * T.edgeLength 2 :=
    (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (T.edgeLength_nonneg 1) (T.edgeLength_nonneg 2))).mp hsq
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at habs
  linarith

end IsRightTriangle

/-- Unoriented interior angle at vertex `i : Fin 3` of a `3`-gon in `EuclideanSpace ℝ (Fin 2)`,
measured between the outgoing and incoming edge vectors at `T i`. -/
noncomputable def triangleAngle (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) (i : Fin 3) : ℝ :=
  InnerProductGeometry.angle (T (finRotate 3 i) -ᵥ T i) (T ((finRotate 3).symm i) -ᵥ T i)

/-- Definitional unfolding of `triangleAngle`. -/
theorem triangleAngle_def (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) (i : Fin 3) :
    triangleAngle T i =
      InnerProductGeometry.angle
        (T (finRotate 3 i) -ᵥ T i) (T ((finRotate 3).symm i) -ᵥ T i) := by
  rfl

/-- Explicit vertex-index formulas for `triangleAngle T 0`, `1`, and `2`. -/
theorem triangleAngle_apply_fin3 (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    triangleAngle T 0 = InnerProductGeometry.angle (T 1 -ᵥ T 0) (T 2 -ᵥ T 0) ∧
      triangleAngle T 1 = InnerProductGeometry.angle (T 2 -ᵥ T 1) (T 0 -ᵥ T 1) ∧
      triangleAngle T 2 = InnerProductGeometry.angle (T 0 -ᵥ T 2) (T 1 -ᵥ T 2) := by
  simp only [triangleAngle_def]
  exact ⟨rfl, rfl, rfl⟩

/-- At vertex `2` of a right triangle `T`, `triangleAngle T 2 = π / 2`. -/
theorem IsRightTriangle.triangleAngle_two_eq_pi_div_two {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    triangleAngle T 2 = π / 2 := by
  rw [(triangleAngle_apply_fin3 T).2.2]
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp hT.2.2

/-- **Euclidean triangle angle-sum theorem**: for any nondegenerate planar triangle
(`T.signedArea stdPlaneOrientation ≠ 0`), the three interior angles sum to `π`. -/
theorem triangleAngle_sum_eq_pi {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : T.signedArea stdPlaneOrientation ≠ 0) :
    triangleAngle T 0 + triangleAngle T 1 + triangleAngle T 2 = π := by
  have h1 : T 1 -ᵥ T 0 ≠ 0 := by
    intro h0
    rw [Polygon.signedArea_three, h0, map_zero, LinearMap.zero_apply, mul_zero] at hT
    exact hT rfl
  have h2 : T 2 -ᵥ T 1 ≠ 0 := by
    intro h0
    have h12 : T 2 -ᵥ T 0 = T 1 -ᵥ T 0 := by
      rw [← vsub_add_vsub_cancel (T 2) (T 1) (T 0), h0, zero_add]
    rw [Polygon.signedArea_three, h12, stdPlaneOrientation.areaForm_apply_self, mul_zero] at hT
    exact hT rfl
  have h0 : T 0 -ᵥ T 2 ≠ 0 := by
    intro h0'
    have h20 : T 2 -ᵥ T 0 = 0 := by rw [← neg_vsub_eq_vsub_rev (T 0) (T 2), h0', neg_zero]
    rw [Polygon.signedArea_three, h20, map_zero, mul_zero] at hT
    exact hT rfl
  have ha01 : stdPlaneOrientation.areaForm (T 1 -ᵥ T 0) (T 2 -ᵥ T 0) =
      2 * T.signedArea stdPlaneOrientation := by
    rw [Polygon.signedArea_three]; ring
  have ha12 : stdPlaneOrientation.areaForm (T 2 -ᵥ T 1) (T 0 -ᵥ T 1) =
      2 * T.signedArea stdPlaneOrientation := by
    have hs1 : T 2 -ᵥ T 1 = (T 2 -ᵥ T 0) - (T 1 -ᵥ T 0) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    have hs2 : T 0 -ᵥ T 1 = -(T 1 -ᵥ T 0) := (neg_vsub_eq_vsub_rev _ _).symm
    rw [hs1, hs2]
    simp only [map_sub, map_neg, LinearMap.sub_apply,
      stdPlaneOrientation.areaForm_apply_self, sub_zero]
    rw [stdPlaneOrientation.areaForm_swap (T 2 -ᵥ T 0) (T 1 -ᵥ T 0), ha01]
    ring
  have ha20 : stdPlaneOrientation.areaForm (T 0 -ᵥ T 2) (T 1 -ᵥ T 2) =
      2 * T.signedArea stdPlaneOrientation :=
    areaForm_right_vertex_eq T
  obtain ⟨h0_ang, h1_ang, h2_ang⟩ := triangleAngle_apply_fin3 T
  have sum_eq_of_coe : ∀ {a b c : ℝ}, (0 < a ∧ a < π) → (0 < b ∧ b < π) → (0 < c ∧ c < π) →
      ((a : Real.Angle) + (b : Real.Angle) + (c : Real.Angle) = π) → a + b + c = π := by
    intro a b c ha hb hc hcoe
    have hcoe' : ((a + b + c - π : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_add, hcoe, sub_self]
    rw [Real.Angle.coe_eq_zero_iff] at hcoe'
    obtain ⟨k, hk⟩ := hcoe'
    rw [zsmul_eq_mul] at hk
    have hlow : -(2 * π) < (k : ℝ) * (2 * π) := by linarith [ha.1, hb.1, hc.1, Real.pi_pos]
    have hhigh : (k : ℝ) * (2 * π) < 2 * π := by linarith [ha.2, hb.2, hc.2, Real.pi_pos]
    have hk_gt : ((-1 : ℤ) : ℝ) < (k : ℝ) := by
      simp only [Int.cast_neg, Int.cast_one]
      nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < ((1 : ℤ) : ℝ) := by
      simp only [Int.cast_one]
      nlinarith [Real.pi_pos]
    have hk_int_gt : (-1 : ℤ) < k := Int.cast_lt.mp hk_gt
    have hk_int_lt : k < 1 := Int.cast_lt.mp hk_lt
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  have h0' : T 2 -ᵥ T 0 ≠ 0 := neg_vsub_eq_vsub_rev (T 0) (T 2) ▸ neg_ne_zero.mpr h0
  have h1' : T 0 -ᵥ T 1 ≠ 0 := neg_vsub_eq_vsub_rev (T 1) (T 0) ▸ neg_ne_zero.mpr h1
  have h2' : T 1 -ᵥ T 2 ≠ 0 := neg_vsub_eq_vsub_rev (T 2) (T 1) ▸ neg_ne_zero.mpr h2
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · have hb0 : 0 < stdPlaneOrientation.areaForm (T 2 -ᵥ T 0) (T 1 -ᵥ T 0) := by
      rw [stdPlaneOrientation.areaForm_swap]; linarith
    have hb1 : 0 < stdPlaneOrientation.areaForm (T 0 -ᵥ T 1) (T 2 -ᵥ T 1) := by
      rw [stdPlaneOrientation.areaForm_swap]; linarith
    have hb2 : 0 < stdPlaneOrientation.areaForm (T 1 -ᵥ T 2) (T 0 -ᵥ T 2) := by
      rw [stdPlaneOrientation.areaForm_swap]; linarith
    have hm0 := toReal_oangle_mem_Ioo_of_areaForm_pos hb0
    have hm1 := toReal_oangle_mem_Ioo_of_areaForm_pos hb1
    have hm2 := toReal_oangle_mem_Ioo_of_areaForm_pos hb2
    have he0 : triangleAngle T 0 =
        (stdPlaneOrientation.oangle (T 2 -ᵥ T 0) (T 1 -ᵥ T 0)).toReal := by
      rw [h0_ang, InnerProductGeometry.angle_comm,
        stdPlaneOrientation.angle_eq_abs_oangle_toReal h0' h1, abs_of_pos hm0.1]
    have he1 : triangleAngle T 1 =
        (stdPlaneOrientation.oangle (T 0 -ᵥ T 1) (T 2 -ᵥ T 1)).toReal := by
      rw [h1_ang, InnerProductGeometry.angle_comm,
        stdPlaneOrientation.angle_eq_abs_oangle_toReal h1' h2, abs_of_pos hm1.1]
    have he2 : triangleAngle T 2 =
        (stdPlaneOrientation.oangle (T 1 -ᵥ T 2) (T 0 -ᵥ T 2)).toReal := by
      rw [h2_ang, InnerProductGeometry.angle_comm,
        stdPlaneOrientation.angle_eq_abs_oangle_toReal h2' h0, abs_of_pos hm2.1]
    have hcyc := stdPlaneOrientation.oangle_add_cyc3_neg_left h1 h2 h0
    have hn0 : -(T 0 -ᵥ T 2) = T 2 -ᵥ T 0 := neg_vsub_eq_vsub_rev _ _
    have hn1 : -(T 1 -ᵥ T 0) = T 0 -ᵥ T 1 := neg_vsub_eq_vsub_rev _ _
    have hn2 : -(T 2 -ᵥ T 1) = T 1 -ᵥ T 2 := neg_vsub_eq_vsub_rev _ _
    rw [hn0, hn1, hn2] at hcyc
    refine sum_eq_of_coe (he0 ▸ hm0) (he1 ▸ hm1) (he2 ▸ hm2) ?_
    rw [he0, he1, he2, Real.Angle.coe_toReal, Real.Angle.coe_toReal, Real.Angle.coe_toReal,
      ← hcyc]
    abel
  · have ha0p : 0 < stdPlaneOrientation.areaForm (T 1 -ᵥ T 0) (T 2 -ᵥ T 0) := by linarith
    have ha1p : 0 < stdPlaneOrientation.areaForm (T 2 -ᵥ T 1) (T 0 -ᵥ T 1) := by linarith
    have ha2p : 0 < stdPlaneOrientation.areaForm (T 0 -ᵥ T 2) (T 1 -ᵥ T 2) := by linarith
    have hm0 := toReal_oangle_mem_Ioo_of_areaForm_pos ha0p
    have hm1 := toReal_oangle_mem_Ioo_of_areaForm_pos ha1p
    have hm2 := toReal_oangle_mem_Ioo_of_areaForm_pos ha2p
    have he0 : triangleAngle T 0 =
        (stdPlaneOrientation.oangle (T 1 -ᵥ T 0) (T 2 -ᵥ T 0)).toReal := by
      rw [h0_ang, stdPlaneOrientation.angle_eq_abs_oangle_toReal h1 h0', abs_of_pos hm0.1]
    have he1 : triangleAngle T 1 =
        (stdPlaneOrientation.oangle (T 2 -ᵥ T 1) (T 0 -ᵥ T 1)).toReal := by
      rw [h1_ang, stdPlaneOrientation.angle_eq_abs_oangle_toReal h2 h1', abs_of_pos hm1.1]
    have he2 : triangleAngle T 2 =
        (stdPlaneOrientation.oangle (T 0 -ᵥ T 2) (T 1 -ᵥ T 2)).toReal := by
      rw [h2_ang, stdPlaneOrientation.angle_eq_abs_oangle_toReal h0 h2', abs_of_pos hm2.1]
    have hcyc := stdPlaneOrientation.oangle_add_cyc3_neg_right h1 h0 h2
    have hn0 : -(T 0 -ᵥ T 2) = T 2 -ᵥ T 0 := neg_vsub_eq_vsub_rev _ _
    have hn1 : -(T 1 -ᵥ T 0) = T 0 -ᵥ T 1 := neg_vsub_eq_vsub_rev _ _
    have hn2 : -(T 2 -ᵥ T 1) = T 1 -ᵥ T 2 := neg_vsub_eq_vsub_rev _ _
    rw [hn0, hn1, hn2] at hcyc
    refine sum_eq_of_coe (he0 ▸ hm0) (he1 ▸ hm1) (he2 ▸ hm2) ?_
    rw [he0, he1, he2, Real.Angle.coe_toReal, Real.Angle.coe_toReal, Real.Angle.coe_toReal,
      ← hcyc]
    abel

namespace IsRightTriangle

/-! ### Fixed-Angle Similarity Area Factor `λ(T)` -/

/-- The leg `b = T.edgeLength 2` adjacent to vertex `0` equals `c * cos (triangleAngle T 0)`. -/
theorem edgeLength_two_eq_cos_mul_hypotenuse {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    T.edgeLength 2 = T.edgeLength 0 * Real.cos (triangleAngle T 0) := by
  have hcos : Real.cos (triangleAngle T 0) =
      ⟪T 1 -ᵥ T 0, T 2 -ᵥ T 0⟫ / (‖T 1 -ᵥ T 0‖ * ‖T 2 -ᵥ T 0‖) := by
    rw [(triangleAngle_apply_fin3 T).1, InnerProductGeometry.cos_angle]
  have hsub : T 1 -ᵥ T 0 = (T 1 -ᵥ T 2) - (T 0 -ᵥ T 2) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have hneg : T 2 -ᵥ T 0 = -(T 0 -ᵥ T 2) := (neg_vsub_eq_vsub_rev _ _).symm
  have hcomm : ⟪T 1 -ᵥ T 2, T 0 -ᵥ T 2⟫ = 0 := by
    rw [real_inner_comm]; exact hT.2.2
  have hinner : ⟪T 1 -ᵥ T 0, T 2 -ᵥ T 0⟫ = ‖T 0 -ᵥ T 2‖ ^ 2 := by
    rw [hsub, hneg, inner_sub_left, inner_neg_right, inner_neg_right, hcomm,
      neg_zero, zero_sub, neg_neg, real_inner_self_eq_norm_sq]
  have h01 : 0 < ‖T 1 -ᵥ T 0‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr (ne_comm.mp hT.ne_zero_one))
  have h02 : 0 < ‖T 0 -ᵥ T 2‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hT.1)
  have h20 : ‖T 2 -ᵥ T 0‖ = ‖T 0 -ᵥ T 2‖ := by
    rw [← neg_vsub_eq_vsub_rev (T 0) (T 2), norm_neg]
  have he0 : T.edgeLength 0 = ‖T 1 -ᵥ T 0‖ := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (0 + 1 : Fin 3) = 1 by decide,
      dist_eq_norm_vsub' (EuclideanSpace ℝ (Fin 2)) (T 0) (T 1)]
  have he2 : T.edgeLength 2 = ‖T 0 -ᵥ T 2‖ := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (2 + 1 : Fin 3) = 0 by decide,
      dist_eq_norm_vsub' (EuclideanSpace ℝ (Fin 2)) (T 2) (T 0)]
  rw [hcos, hinner, h20]
  rw [he0, he2]
  field_simp [ne_of_gt h01, ne_of_gt h02]

/-- The leg `a = T.edgeLength 1` adjacent to vertex `1` equals `c * cos (triangleAngle T 1)`. -/
theorem edgeLength_one_eq_cos_mul_hypotenuse {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    T.edgeLength 1 = T.edgeLength 0 * Real.cos (triangleAngle T 1) := by
  have hcos : Real.cos (triangleAngle T 1) =
      ⟪T 2 -ᵥ T 1, T 0 -ᵥ T 1⟫ / (‖T 2 -ᵥ T 1‖ * ‖T 0 -ᵥ T 1‖) := by
    rw [(triangleAngle_apply_fin3 T).2.1, InnerProductGeometry.cos_angle]
  have hsub : T 0 -ᵥ T 1 = (T 0 -ᵥ T 2) - (T 1 -ᵥ T 2) := (vsub_sub_vsub_cancel_right _ _ _).symm
  have hneg : T 2 -ᵥ T 1 = -(T 1 -ᵥ T 2) := (neg_vsub_eq_vsub_rev _ _).symm
  have hcomm : ⟪T 1 -ᵥ T 2, T 0 -ᵥ T 2⟫ = 0 := by
    rw [real_inner_comm]; exact hT.2.2
  have hinner : ⟪T 2 -ᵥ T 1, T 0 -ᵥ T 1⟫ = ‖T 1 -ᵥ T 2‖ ^ 2 := by
    rw [hsub, hneg, inner_sub_right, inner_neg_left, inner_neg_left, hcomm,
      neg_zero, zero_sub, neg_neg, real_inner_self_eq_norm_sq]
  have h10 : 0 < ‖T 0 -ᵥ T 1‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hT.ne_zero_one)
  have h12 : 0 < ‖T 1 -ᵥ T 2‖ := norm_pos_iff.mpr (vsub_ne_zero.mpr hT.2.1)
  have h21 : ‖T 2 -ᵥ T 1‖ = ‖T 1 -ᵥ T 2‖ := by
    rw [← neg_vsub_eq_vsub_rev (T 1) (T 2), norm_neg]
  have he0 : T.edgeLength 0 = ‖T 0 -ᵥ T 1‖ := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (0 + 1 : Fin 3) = 1 by decide,
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (T 0) (T 1)]
  have he1 : T.edgeLength 1 = ‖T 1 -ᵥ T 2‖ := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (1 + 1 : Fin 3) = 2 by decide,
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (T 1) (T 2)]
  rw [hcos, hinner, h21]
  rw [he0, he1]
  field_simp [ne_of_gt h10, ne_of_gt h12]

end IsRightTriangle

/-- The angle-dependent area proportionality constant
`λ(T) = 2⁻¹ * cos (triangleAngle T 0) * cos (triangleAngle T 1)` for the similarity class of a
right triangle `T` (`brahma.tex` lines 117--119). -/
noncomputable def pythagoreanAreaFactor (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) : ℝ :=
  2⁻¹ * Real.cos (triangleAngle T 0) * Real.cos (triangleAngle T 1)

/-- Definitional unfolding of `pythagoreanAreaFactor`. -/
theorem pythagoreanAreaFactor_def (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    pythagoreanAreaFactor T =
      2⁻¹ * Real.cos (triangleAngle T 0) * Real.cos (triangleAngle T 1) := by
  rfl

namespace IsRightTriangle

/-- For any planar right triangle `T`, the similarity area factor `pythagoreanAreaFactor T` is
strictly positive. -/
theorem pythagoreanAreaFactor_pos {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    0 < pythagoreanAreaFactor T := by
  have he0 : 0 < T.edgeLength 0 := dist_pos.mpr hT.ne_zero_one
  have he1 : 0 < T.edgeLength 1 := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (1 + 1 : Fin 3) = 2 by decide]
    exact dist_pos.mpr hT.2.1
  have he2 : 0 < T.edgeLength 2 := by
    rw [Polygon.edgeLength_def, finRotate_apply, show (2 + 1 : Fin 3) = 0 by decide]
    exact dist_pos.mpr (ne_comm.mp hT.1)
  have hc0 : Real.cos (triangleAngle T 0) = T.edgeLength 2 / T.edgeLength 0 := by
    have h := hT.edgeLength_two_eq_cos_mul_hypotenuse
    field_simp [ne_of_gt he0]; linarith
  have hc1 : Real.cos (triangleAngle T 1) = T.edgeLength 1 / T.edgeLength 0 := by
    have h := hT.edgeLength_one_eq_cos_mul_hypotenuse
    field_simp [ne_of_gt he0]; linarith
  rw [pythagoreanAreaFactor_def, hc0, hc1]
  positivity

/-- **Area proportionality under morphing** (`brahma.tex` lines 108--119): every right triangle
`S` sharing the angles of `T` satisfies
`|S.signedArea stdPlaneOrientation| = pythagoreanAreaFactor T * (S.edgeLength 0) ^ 2`. -/
theorem abs_signedArea_eq_factor_mul_sq {T S : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hS : IsRightTriangle S) (hang : ∀ i : Fin 3, triangleAngle S i = triangleAngle T i) :
    |S.signedArea stdPlaneOrientation| = pythagoreanAreaFactor T * S.edgeLength 0 ^ 2 := by
  rw [hS.abs_signedArea_eq_half_mul_legs, hS.edgeLength_one_eq_cos_mul_hypotenuse,
    hS.edgeLength_two_eq_cos_mul_hypotenuse, pythagoreanAreaFactor_def, ← hang 0, ← hang 1]
  ring

end IsRightTriangle

/-! ### Geometric Altitude Subdivision and Morphing Proof of Pythagoras -/

/-- The affine line through the hypotenuse endpoints `T 0` and `T 1` of a triangle `T`. -/
noncomputable def hypotenuseLine (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' (T 0) (ℝ ∙ (T 1 -ᵥ T 0))

/-- Definitional unfolding of `hypotenuseLine`. -/
theorem hypotenuseLine_def (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    hypotenuseLine T = AffineSubspace.mk' (T 0) (ℝ ∙ (T 1 -ᵥ T 0)) := by
  rfl

/-- The foot of the altitude dropped from the right-angle vertex `T 2` perpendicular to
`hypotenuseLine T` (`brahma.tex` lines 119--121, `pic2.eps`), defined via orthogonal projection
onto the hypotenuse direction `ℝ ∙ (T 1 -ᵥ T 0)`. -/
noncomputable def altitudeFoot (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    EuclideanSpace ℝ (Fin 2) :=
  (ℝ ∙ (T 1 -ᵥ T 0)).starProjection (T 2 -ᵥ T 0) +ᵥ T 0

/-- Definitional unfolding of `altitudeFoot`. -/
theorem altitudeFoot_def (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    altitudeFoot T = (ℝ ∙ (T 1 -ᵥ T 0)).starProjection (T 2 -ᵥ T 0) +ᵥ T 0 := by
  rfl

/-- `altitudeFoot T` lies on `hypotenuseLine T`. -/
theorem altitudeFoot_mem_hypotenuseLine (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    altitudeFoot T ∈ hypotenuseLine T := by
  rw [hypotenuseLine_def, AffineSubspace.mem_mk', altitudeFoot_def, vadd_vsub]
  exact Submodule.starProjection_apply_mem (ℝ ∙ (T 1 -ᵥ T 0)) (T 2 -ᵥ T 0)

/-- The smaller right triangle `T_a` cut off by the altitude onto the hypotenuse, having
hypotenuse `T.edgeLength 1 = dist (T 2) (T 1)` and right angle at `altitudeFoot T`. -/
noncomputable def subtriangleA (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![T 2, T 1, altitudeFoot T]⟩

/-- The smaller right triangle `T_b` cut off by the altitude onto the hypotenuse, having
hypotenuse `T.edgeLength 2 = dist (T 0) (T 2)` and right angle at `altitudeFoot T`. -/
noncomputable def subtriangleB (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![T 0, T 2, altitudeFoot T]⟩

@[simp, grind =] theorem subtriangleA_zero (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    subtriangleA T 0 = T 2 := by rfl

@[simp, grind =] theorem subtriangleA_one (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    subtriangleA T 1 = T 1 := by rfl

@[simp, grind =] theorem subtriangleA_two (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    subtriangleA T 2 = altitudeFoot T := by rfl

@[simp, grind =] theorem subtriangleB_zero (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    subtriangleB T 0 = T 0 := by rfl

@[simp, grind =] theorem subtriangleB_one (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    subtriangleB T 1 = T 2 := by rfl

@[simp, grind =] theorem subtriangleB_two (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    subtriangleB T 2 = altitudeFoot T := by rfl

namespace IsRightTriangle

/-- For a planar right triangle `T`, `altitudeFoot T` lies strictly on the open hypotenuse segment
`(T 0, T 1)`: `altitudeFoot T = t • (T 1 -ᵥ T 0) +ᵥ T 0` with `0 < t < 1`, and the altitude vector
`T 2 -ᵥ altitudeFoot T` is orthogonal to `T 1 -ᵥ T 0`. -/
theorem altitudeFoot_eq_vadd {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ altitudeFoot T = t • (T 1 -ᵥ T 0) +ᵥ T 0 ∧
      ⟪T 1 -ᵥ T 0, T 2 -ᵥ altitudeFoot T⟫ = 0 := by
  have hmemL : altitudeFoot T -ᵥ T 0 ∈ ℝ ∙ (T 1 -ᵥ T 0) := by
    have hm := altitudeFoot_mem_hypotenuseLine T
    rw [hypotenuseLine_def, AffineSubspace.mem_mk'] at hm
    exact hm
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmemL
  have horth : ⟪T 1 -ᵥ T 0, T 2 -ᵥ altitudeFoot T⟫ = 0 := by
    have h0 := Submodule.starProjection_inner_eq_zero (K := ℝ ∙ (T 1 -ᵥ T 0))
      (T 2 -ᵥ T 0) (T 1 -ᵥ T 0) (Submodule.mem_span_singleton_self _)
    rw [real_inner_comm]
    simpa only [altitudeFoot_def, vsub_vadd_eq_vsub_sub] using h0
  have hfoot : altitudeFoot T = t • (T 1 -ᵥ T 0) +ᵥ T 0 := by
    rw [ht, vsub_vadd]
  have hlin : T 2 -ᵥ altitudeFoot T = (T 2 -ᵥ T 0) - t • (T 1 -ᵥ T 0) := by
    rw [hfoot, vsub_vadd_eq_vsub_sub]
  have hw_pos : 0 < ‖T 1 -ᵥ T 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hT.ne_zero_one.symm))
  have hcomm : ⟪T 1 -ᵥ T 2, T 0 -ᵥ T 2⟫ = 0 := by
    rw [real_inner_comm]; exact hT.2.2
  have hleft : ⟪T 1 -ᵥ T 0, T 2 -ᵥ T 0⟫ = ‖T 0 -ᵥ T 2‖ ^ 2 := by
    have hsub : T 1 -ᵥ T 0 = (T 1 -ᵥ T 2) - (T 0 -ᵥ T 2) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    have hneg : T 2 -ᵥ T 0 = -(T 0 -ᵥ T 2) := (neg_vsub_eq_vsub_rev _ _).symm
    rw [hsub, hneg, inner_sub_left, inner_neg_right, inner_neg_right, hcomm,
      neg_zero, zero_sub, neg_neg, real_inner_self_eq_norm_sq]
  have hright : ⟪T 1 -ᵥ T 0, T 1 -ᵥ T 2⟫ = ‖T 1 -ᵥ T 2‖ ^ 2 := by
    have hsub : T 1 -ᵥ T 0 = (T 1 -ᵥ T 2) - (T 0 -ᵥ T 2) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [hsub, inner_sub_left, hT.2.2, sub_zero, real_inner_self_eq_norm_sq]
  have hsum : ⟪T 1 -ᵥ T 0, T 2 -ᵥ T 0⟫ + ⟪T 1 -ᵥ T 0, T 1 -ᵥ T 2⟫ = ‖T 1 -ᵥ T 0‖ ^ 2 := by
    rw [← inner_add_right, add_comm (T 2 -ᵥ T 0), vsub_add_vsub_cancel, real_inner_self_eq_norm_sq]
  have htw : t * ‖T 1 -ᵥ T 0‖ ^ 2 = ‖T 0 -ᵥ T 2‖ ^ 2 := by
    have h0 : ⟪T 1 -ᵥ T 0, T 2 -ᵥ T 0 - t • (T 1 -ᵥ T 0)⟫ = 0 := hlin ▸ horth
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hleft] at h0
    linarith
  have h1tw : (1 - t) * ‖T 1 -ᵥ T 0‖ ^ 2 = ‖T 1 -ᵥ T 2‖ ^ 2 := by
    have h0 := hsum
    rw [hleft, hright] at h0
    linarith
  have hu_pos : 0 < ‖T 0 -ᵥ T 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hT.1))
  have hv_pos : 0 < ‖T 1 -ᵥ T 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (vsub_ne_zero.mpr hT.2.1))
  have ht_pos : 0 < t := by nlinarith
  have h1t_pos : 0 < 1 - t := by nlinarith
  exact ⟨t, ht_pos, by linarith, hfoot, horth⟩

private lemma right_vertex_ne_altitudeFoot {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) : T 2 ≠ altitudeFoot T := by
  obtain ⟨t, _, _, hfoot, _⟩ := hT.altitudeFoot_eq_vadd
  intro heq
  have hspan : T 2 -ᵥ T 0 = t • (T 1 -ᵥ T 0) := by
    rw [heq, hfoot, vadd_vsub]
  have hzero : T.signedArea stdPlaneOrientation = 0 := by
    rw [Polygon.signedArea_three, hspan, map_smul, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero]
  exact hT.signedArea_ne_zero hzero

private lemma sub_vsub_altitudeFoot_one {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3} {t : ℝ}
    (hfoot : altitudeFoot T = t • (T 1 -ᵥ T 0) +ᵥ T 0) :
    T 1 -ᵥ altitudeFoot T = (1 - t) • (T 1 -ᵥ T 0) := by
  rw [hfoot, vsub_vadd_eq_vsub_sub, sub_smul, one_smul]

private lemma sub_vsub_altitudeFoot_zero {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3} {t : ℝ}
    (hfoot : altitudeFoot T = t • (T 1 -ᵥ T 0) +ᵥ T 0) :
    T 0 -ᵥ altitudeFoot T = (-t) • (T 1 -ᵥ T 0) := by
  rw [hfoot, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub, neg_smul]

/-- `subtriangleA T` is a right triangle with right angle at `altitudeFoot T`. -/
theorem isRightTriangle_subtriangleA {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    IsRightTriangle (subtriangleA T) := by
  obtain ⟨t, _, ht1, hfoot, horth⟩ := hT.altitudeFoot_eq_vadd
  refine ⟨hT.right_vertex_ne_altitudeFoot, ?_, ?_⟩
  · simp only [subtriangleA_one, subtriangleA_two]
    intro heq
    have hv : (1 - t) • (T 1 -ᵥ T 0) = 0 := by
      rw [← sub_vsub_altitudeFoot_one hfoot, heq, vsub_self]
    rcases smul_eq_zero.mp hv with h1t | hw
    · linarith
    · exact hT.ne_zero_one.symm (vsub_eq_zero_iff_eq.mp hw)
  · simp only [subtriangleA_zero, subtriangleA_one, subtriangleA_two]
    rw [sub_vsub_altitudeFoot_one hfoot, inner_smul_right, real_inner_comm, horth, mul_zero]

/-- `subtriangleB T` is a right triangle with right angle at `altitudeFoot T`. -/
theorem isRightTriangle_subtriangleB {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    IsRightTriangle (subtriangleB T) := by
  obtain ⟨t, ht0, _, hfoot, horth⟩ := hT.altitudeFoot_eq_vadd
  refine ⟨?_, hT.right_vertex_ne_altitudeFoot, ?_⟩
  · simp only [subtriangleB_zero, subtriangleB_two]
    intro heq
    have hv : (-t) • (T 1 -ᵥ T 0) = 0 := by
      rw [← sub_vsub_altitudeFoot_zero hfoot, heq, vsub_self]
    rcases smul_eq_zero.mp hv with hnt | hw
    · linarith
    · exact hT.ne_zero_one.symm (vsub_eq_zero_iff_eq.mp hw)
  · simp only [subtriangleB_zero, subtriangleB_one, subtriangleB_two]
    rw [sub_vsub_altitudeFoot_zero hfoot, inner_smul_left, horth, mul_zero]

/-- The hypotenuse length of `subtriangleA T` equals the leg `T.edgeLength 1` of `T`. -/
theorem edgeLength_subtriangleA_zero (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    (subtriangleA T).edgeLength 0 = T.edgeLength 1 := by
  rw [Polygon.edgeLength_def, Polygon.edgeLength_def, finRotate_apply, finRotate_apply,
    show (0 + 1 : Fin 3) = 1 by decide, show (1 + 1 : Fin 3) = 2 by decide,
    subtriangleA_zero, subtriangleA_one, dist_comm]

/-- The hypotenuse length of `subtriangleB T` equals the leg `T.edgeLength 2` of `T`. -/
theorem edgeLength_subtriangleB_zero (T : Polygon (EuclideanSpace ℝ (Fin 2)) 3) :
    (subtriangleB T).edgeLength 0 = T.edgeLength 2 := by
  rw [Polygon.edgeLength_def, Polygon.edgeLength_def, finRotate_apply, finRotate_apply,
    show (0 + 1 : Fin 3) = 1 by decide, show (2 + 1 : Fin 3) = 0 by decide,
    subtriangleB_zero, subtriangleB_one, dist_comm]

/-- Each smaller triangle `subtriangleA T` has the exact same interior angles as `T`
(`brahma.tex` lines 122--123). -/
theorem triangleAngle_subtriangleA {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) (i : Fin 3) :
    triangleAngle (subtriangleA T) i = triangleAngle T i := by
  obtain ⟨t, _, ht1, hfoot, _⟩ := hT.altitudeFoot_eq_vadd
  have h1 : triangleAngle (subtriangleA T) 1 = triangleAngle T 1 := by
    rw [(triangleAngle_apply_fin3 (subtriangleA T)).2.1, (triangleAngle_apply_fin3 T).2.1]
    simp only [subtriangleA_zero, subtriangleA_one, subtriangleA_two]
    have hH : altitudeFoot T -ᵥ T 1 = (1 - t) • (T 0 -ᵥ T 1) := by
      have h1 : T 1 -ᵥ altitudeFoot T = (1 - t) • (T 1 -ᵥ T 0) :=
        sub_vsub_altitudeFoot_one hfoot
      rw [← neg_vsub_eq_vsub_rev (T 1) (altitudeFoot T), h1,
        ← neg_vsub_eq_vsub_rev (T 1) (T 0), smul_neg]
    rw [hH, InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith : 0 < 1 - t),
      InnerProductGeometry.angle_comm]
  have h2 : triangleAngle (subtriangleA T) 2 = triangleAngle T 2 := by
    rw [hT.isRightTriangle_subtriangleA.triangleAngle_two_eq_pi_div_two,
      hT.triangleAngle_two_eq_pi_div_two]
  have h0 : triangleAngle (subtriangleA T) 0 = triangleAngle T 0 := by
    have hs1 := triangleAngle_sum_eq_pi hT.isRightTriangle_subtriangleA.signedArea_ne_zero
    have hs2 := triangleAngle_sum_eq_pi hT.signedArea_ne_zero
    linarith
  fin_cases i <;> assumption

/-- Each smaller triangle `subtriangleB T` has the exact same interior angles as `T`
(`brahma.tex` lines 122--123). -/
theorem triangleAngle_subtriangleB {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) (i : Fin 3) :
    triangleAngle (subtriangleB T) i = triangleAngle T i := by
  obtain ⟨t, ht0, _, hfoot, _⟩ := hT.altitudeFoot_eq_vadd
  have h0 : triangleAngle (subtriangleB T) 0 = triangleAngle T 0 := by
    rw [(triangleAngle_apply_fin3 (subtriangleB T)).1, (triangleAngle_apply_fin3 T).1]
    simp only [subtriangleB_zero, subtriangleB_one, subtriangleB_two]
    have hH : altitudeFoot T -ᵥ T 0 = t • (T 1 -ᵥ T 0) := by
      rw [hfoot, vadd_vsub]
    rw [hH, InnerProductGeometry.angle_smul_right_of_pos _ _ ht0, InnerProductGeometry.angle_comm]
  have h2 : triangleAngle (subtriangleB T) 2 = triangleAngle T 2 := by
    rw [hT.isRightTriangle_subtriangleB.triangleAngle_two_eq_pi_div_two,
      hT.triangleAngle_two_eq_pi_div_two]
  have h1 : triangleAngle (subtriangleB T) 1 = triangleAngle T 1 := by
    have hs1 := triangleAngle_sum_eq_pi hT.isRightTriangle_subtriangleB.signedArea_ne_zero
    have hs2 := triangleAngle_sum_eq_pi hT.signedArea_ne_zero
    linarith
  fin_cases i <;> assumption

/-- **Geometric altitude area subdivision** (`brahma.tex` lines 124--125, `pic2.eps`):
dropping the altitude from `T 2` to `altitudeFoot T` partitions `T` into `subtriangleA T` and
`subtriangleB T` with additive unsigned areas. -/
theorem abs_signedArea_subdivision {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    |T.signedArea stdPlaneOrientation| =
      |(subtriangleA T).signedArea stdPlaneOrientation| +
        |(subtriangleB T).signedArea stdPlaneOrientation| := by
  obtain ⟨t, ht0, ht1, hfoot, _⟩ := hT.altitudeFoot_eq_vadd
  have hH0 : altitudeFoot T -ᵥ T 0 = t • (T 1 -ᵥ T 0) := by rw [hfoot, vadd_vsub]
  have hA : (subtriangleA T).signedArea stdPlaneOrientation =
      -(1 - t) * T.signedArea stdPlaneOrientation := by
    rw [Polygon.signedArea_three, Polygon.signedArea_three]
    simp only [subtriangleA_zero, subtriangleA_one, subtriangleA_two]
    have e1 : T 1 -ᵥ T 2 = (T 1 -ᵥ T 0) - (T 2 -ᵥ T 0) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    have e2 : altitudeFoot T -ᵥ T 2 = t • (T 1 -ᵥ T 0) - (T 2 -ᵥ T 0) := by
      rw [← vsub_sub_vsub_cancel_right (altitudeFoot T) (T 2) (T 0), hH0]
    rw [e1, e2]
    simp only [map_sub, map_smul, LinearMap.sub_apply, smul_eq_mul,
      stdPlaneOrientation.areaForm_apply_self]
    rw [stdPlaneOrientation.areaForm_swap (T 2 -ᵥ T 0) (T 1 -ᵥ T 0)]
    ring
  have hB : (subtriangleB T).signedArea stdPlaneOrientation =
      -t * T.signedArea stdPlaneOrientation := by
    rw [Polygon.signedArea_three, Polygon.signedArea_three]
    simp only [subtriangleB_zero, subtriangleB_one, subtriangleB_two]
    rw [hH0, map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_swap]
    ring
  rw [hA, hB, abs_mul, abs_mul, abs_neg, abs_neg,
    abs_of_pos (by linarith : 0 < 1 - t), abs_of_pos ht0]
  ring

end IsRightTriangle

/-- **Schwartz's morphing proof of the Pythagorean theorem** (`brahma.tex` lines 106--140):
writing `|area| = λ(T) * c ^ 2` for `T` and its two similar altitude subtriangles
`subtriangleA T`, `subtriangleB T`, substituting into area additivity
`|area(T)| = |area(T_a)| + |area(T_b)|`, and cancelling the strictly positive factor `λ(T) > 0`
yields `c ^ 2 = a ^ 2 + b ^ 2`. -/
theorem pythagorean_via_morphing {T : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hT : IsRightTriangle T) :
    T.edgeLength 0 ^ 2 = T.edgeLength 1 ^ 2 + T.edgeLength 2 ^ 2 := by
  have hT_area := hT.abs_signedArea_eq_factor_mul_sq (fun _ ↦ rfl)
  have hA_area := hT.isRightTriangle_subtriangleA.abs_signedArea_eq_factor_mul_sq
    hT.triangleAngle_subtriangleA
  have hB_area := hT.isRightTriangle_subtriangleB.abs_signedArea_eq_factor_mul_sq
    hT.triangleAngle_subtriangleB
  rw [IsRightTriangle.edgeLength_subtriangleA_zero T] at hA_area
  rw [IsRightTriangle.edgeLength_subtriangleB_zero T] at hB_area
  have hsub := hT.abs_signedArea_subdivision
  rw [hT_area, hA_area, hB_area, ← mul_add] at hsub
  have hlam : pythagoreanAreaFactor T ≠ 0 := ne_of_gt hT.pythagoreanAreaFactor_pos
  exact mul_left_cancel₀ hlam hsub

/-- Concrete non-vacuity witness for `IsRightTriangle`: the `(3, 4, 5)` right triangle with
vertices `(0, 0)`, `(3, 4)`, `(3, 0)`. -/
noncomputable def rightTriangleThreeFourFive : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 0], !₂[3, 4], !₂[3, 0]]⟩

/-- `rightTriangleThreeFourFive` satisfies `IsRightTriangle` with side lengths `5`, `4`, `3`. -/
theorem isRightTriangle_threeFourFive :
    IsRightTriangle rightTriangleThreeFourFive ∧
      rightTriangleThreeFourFive.edgeLength 0 = 5 ∧
      rightTriangleThreeFourFive.edgeLength 1 = 4 ∧
      rightTriangleThreeFourFive.edgeLength 2 = 3 := by
  have hne0 : rightTriangleThreeFourFive 0 ≠ rightTriangleThreeFourFive 2 := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp [rightTriangleThreeFourFive] at h0
  have hne1 : rightTriangleThreeFourFive 1 ≠ rightTriangleThreeFourFive 2 := by
    intro h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simp [rightTriangleThreeFourFive] at h1
  have hinner : ⟪rightTriangleThreeFourFive 0 -ᵥ rightTriangleThreeFourFive 2,
      rightTriangleThreeFourFive 1 -ᵥ rightTriangleThreeFourFive 2⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [rightTriangleThreeFourFive]
  refine ⟨⟨hne0, hne1, hinner⟩, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (rightTriangleThreeFourFive.edgeLength_nonneg 0) (by norm_num)).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [rightTriangleThreeFourFive, finRotate_apply]; norm_num
  · refine (sq_eq_sq₀ (rightTriangleThreeFourFive.edgeLength_nonneg 1) (by norm_num)).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [rightTriangleThreeFourFive, finRotate_apply]
  · refine (sq_eq_sq₀ (rightTriangleThreeFourFive.edgeLength_nonneg 2) (by norm_num)).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [rightTriangleThreeFourFive, finRotate_apply]

/-! ### Signed Distance Along a Directed Line -/

/-- The signed distance `⟪p - q, u⟫` between two points `p, q` along a chosen unit direction
vector `u` (`brahma.tex` lines 151--155). -/
noncomputable def signedDistance (u p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪p - q, u⟫

/-- Definitional unfolding of `signedDistance`. -/
theorem signedDistance_def (u p q : EuclideanSpace ℝ (Fin 2)) :
    signedDistance u p q = ⟪p - q, u⟫ := by
  rfl

/-- Reversing the endpoint order negates `signedDistance`. -/
theorem signedDistance_swap (u p q : EuclideanSpace ℝ (Fin 2)) :
    signedDistance u p q = -signedDistance u q p := by
  rw [signedDistance_def, signedDistance_def, ← neg_sub, inner_neg_left]

/-- Negating the unit direction vector negates `signedDistance`. -/
@[simp, grind =] theorem signedDistance_neg_dir (u p q : EuclideanSpace ℝ (Fin 2)) :
    signedDistance (-u) p q = -signedDistance u p q := by
  rw [signedDistance_def, signedDistance_def, inner_neg_right]

/-- Additivity of `signedDistance` along a line. -/
theorem signedDistance_add (u p q r : EuclideanSpace ℝ (Fin 2)) :
    signedDistance u p q + signedDistance u q r = signedDistance u p r := by
  rw [signedDistance_def, signedDistance_def, signedDistance_def, ← inner_add_left,
    sub_add_sub_cancel]

/-- When `p - q = t • u` for a unit vector `u` (`‖u‖ = 1`), `signedDistance u p q = t`. -/
theorem signedDistance_of_vsub_eq_smul {u p q : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {t : ℝ}
    (hpq : p - q = t • u) :
    signedDistance u p q = t := by
  rw [signedDistance_def, hpq, inner_smul_left, real_inner_self_eq_norm_sq, hu]
  simp

/-- When `p - q = t • u` for a unit vector `u` (`‖u‖ = 1`), `|signedDistance u p q| = dist p q`. -/
theorem abs_signedDistance_eq_dist {u p q : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {t : ℝ}
    (hpq : p - q = t • u) :
    |signedDistance u p q| = dist p q := by
  rw [signedDistance_of_vsub_eq_smul hu hpq, dist_eq_norm, hpq, norm_smul, hu, Real.norm_eq_abs,
    mul_one]

end Papers.arxiv_2201_07743
