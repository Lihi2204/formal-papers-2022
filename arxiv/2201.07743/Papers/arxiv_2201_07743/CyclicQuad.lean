module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Evan Schwartz, "Conway's Nightmare:
   Brahmagupta and Butterflies", arXiv:2201.07743 (v1), https://arxiv.org/abs/2201.07743.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Quadrilateral

import Mathlib.Geometry.Euclidean.Angle.Sphere

/-!
# Convex Cyclic Quadrilaterals and the Brahmagupta Ratio $C = A^2 / B^2$

This module formalizes the foundational definitions and invariants for convex cyclic quadrilaterals
from Richard Evan Schwartz's *Conway's Nightmare: Brahmagupta and Butterflies*
(`arXiv:2201.07743v1`, `brahma.tex` lines 54--74 and 166--178, Figure `pic3.eps`):

* **Convex cyclic quadrilaterals (`IsConvexCyclicQuad`)**: a `4`-gon
  `Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4` that is strictly positively convex
  (`Q.IsStrictlyPosConvex stdPlaneOrientation`) and whose four vertices lie on a common circle
  (`Q.IsCospherical`).
* **Interior angles (`interiorAngle`) and opposite-angle characterization**: for a strictly
  positively convex `4`-gon, each interior angle `interiorAngle Q i` lies strictly in `(0, π)`,
  and `Q` is cospherical if and only if opposite interior angles sum to `π`
  (`α + γ = β + δ = π`).
* **The Brahmagupta product `brahmaguptaB2` and ratio `brahmaguptaRatio`**:
  `B ^ 2(Q) = ∏ i : Fin 4, (Q.semiperimeter - Q.edgeLength i)` and
  `C(Q) = Q.signedArea stdPlaneOrientation ^ 2 / brahmaguptaB2 Q`, which is strictly positive in
  the denominator on every convex cyclic quadrilateral, invariant under cyclic relabelling,
  reversing orientation, Euclidean isometries, and positive homotheties, and equal to `1` on
  `Polygon.unitSquarePolygon`.

## Main declarations

* `Papers.arxiv_2201_07743.IsConvexCyclicQuad`: convex cyclic quadrilateral predicate.
* `Papers.arxiv_2201_07743.interiorAngle`: interior angle of a planar `4`-gon at vertex `i`.
* `Papers.arxiv_2201_07743.isCospherical_iff_opposite_interiorAngle_add_eq_pi`: equivalence
  between cosphericality and `α + γ = β + δ = π` for convex quadrilaterals.
* `Papers.arxiv_2201_07743.brahmaguptaB2`, `Papers.arxiv_2201_07743.brahmaguptaRatio`: the
  product `B ^ 2 = (s - a)(s - b)(s - c)(s - d)` and ratio `C = A ^ 2 / B ^ 2`.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_unitSquarePolygon`: `C = 1` on the unit square.

## Source correspondence

* `brahma.tex` lines 54--74 (`pic3.eps`): `IsConvexCyclicQuad`,
  `interiorAngle`, `IsConvexCyclicQuad.interiorAngle_zero_add_two`,
  `IsConvexCyclicQuad.interiorAngle_one_add_three`,
  `isCospherical_iff_opposite_interiorAngle_add_eq_pi`, `brahmaguptaB2`, `brahmaguptaRatio`.
* `brahma.tex` lines 166--178:
  `IsConvexCyclicQuad.brahmaguptaB2_pos`, `brahmaguptaRatio_rotate`,
  `brahmaguptaRatio_reverse`, `brahmaguptaRatio_map_affineIsometry`,
  `brahmaguptaRatio_map_homothety`, `brahmaguptaRatio_unitSquarePolygon`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2201_07743

/-! ### Convex Cyclic Quadrilaterals and Interior Angles -/

/-- A positively oriented convex cyclic quadrilateral in `EuclideanSpace ℝ (Fin 2)`: strictly
positively convex (`IsStrictlyPosConvex stdPlaneOrientation`) with all four vertices on a common
circle (`IsCospherical`) (`brahma.tex` lines 54--55). -/
def IsConvexCyclicQuad (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  Q.IsStrictlyPosConvex stdPlaneOrientation ∧ Q.IsCospherical

/-- Definitional unfolding of `IsConvexCyclicQuad`. -/
theorem isConvexCyclicQuad_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsConvexCyclicQuad Q ↔ Q.IsStrictlyPosConvex stdPlaneOrientation ∧ Q.IsCospherical :=
  Iff.rfl

/-- Constructor for `IsConvexCyclicQuad`. -/
theorem IsConvexCyclicQuad.mk {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hconv : Q.IsStrictlyPosConvex stdPlaneOrientation) (hcosp : Q.IsCospherical) :
    IsConvexCyclicQuad Q :=
  ⟨hconv, hcosp⟩

/-- A convex cyclic quadrilateral is strictly positively convex. -/
theorem IsConvexCyclicQuad.isStrictlyPosConvex {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsConvexCyclicQuad Q) : Q.IsStrictlyPosConvex stdPlaneOrientation :=
  h.1

/-- A convex cyclic quadrilateral is cospherical. -/
theorem IsConvexCyclicQuad.isCospherical {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsConvexCyclicQuad Q) : Q.IsCospherical :=
  h.2

/-- A convex cyclic quadrilateral has strictly positive signed area. -/
theorem IsConvexCyclicQuad.signedArea_pos {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsConvexCyclicQuad Q) : 0 < Q.signedArea stdPlaneOrientation :=
  h.1.signedArea_pos

/-- A convex cyclic quadrilateral has nondegenerate edges. -/
theorem IsConvexCyclicQuad.hasNondegenerateEdges {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsConvexCyclicQuad Q) : Q.HasNondegenerateEdges :=
  h.1.isWeaklyPosConvex.hasNondegenerateEdges

/-- The oriented interior angle `∈ (-π, π]` at vertex `i : Fin 4` of a planar `4`-gon, measured
from the outgoing edge `Q (finRotate 4 i) -ᵥ Q i` to the incoming edge
`Q ((finRotate 4).symm i) -ᵥ Q i`. -/
noncomputable def interiorAngle (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) : ℝ :=
  (stdPlaneOrientation.oangle (Q (finRotate 4 i) -ᵥ Q i)
    (Q ((finRotate 4).symm i) -ᵥ Q i)).toReal

/-- Definitional unfolding of `interiorAngle`. -/
theorem interiorAngle_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) :
    interiorAngle Q i =
      (stdPlaneOrientation.oangle (Q (finRotate 4 i) -ᵥ Q i)
        (Q ((finRotate 4).symm i) -ᵥ Q i)).toReal := by
  rfl

/-- Explicit vertex-index formulas for `interiorAngle Q 0`, `1`, `2`, `3`. -/
theorem interiorAngle_apply_fin4 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    interiorAngle Q 0 = (stdPlaneOrientation.oangle (Q 1 -ᵥ Q 0) (Q 3 -ᵥ Q 0)).toReal ∧
      interiorAngle Q 1 = (stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1)).toReal ∧
      interiorAngle Q 2 = (stdPlaneOrientation.oangle (Q 3 -ᵥ Q 2) (Q 1 -ᵥ Q 2)).toReal ∧
      interiorAngle Q 3 = (stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3)).toReal := by
  simp only [interiorAngle_def]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Cyclic relabelling shifts `interiorAngle` along `finRotate 4`. -/
@[simp, grind =] theorem interiorAngle_rotate (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
    (i : Fin 4) :
    interiorAngle Q.rotate i = interiorAngle Q (finRotate 4 i) := by
  rw [interiorAngle_def, interiorAngle_def]
  simp only [Polygon.rotate_apply, Equiv.apply_symm_apply]
  have h1 : (finRotate 4).symm (finRotate 4 i) = i := Equiv.symm_apply_apply _ _
  rw [h1]

/-- At every vertex `i : Fin 4` of a strictly positively convex `4`-gon, the area form of the
outgoing and incoming edge rays is strictly positive. -/
theorem areaForm_interiorRays_pos {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 4) :
    0 < stdPlaneOrientation.areaForm (Q (finRotate 4 i) -ᵥ Q i)
      (Q ((finRotate 4).symm i) -ᵥ Q i) := by
  have hprev := h.areaForm_edgeVec_pos ((finRotate 4).symm i)
  have h1 : finRotate 4 ((finRotate 4).symm i) = i := Equiv.apply_symm_apply _ _
  rw [Polygon.edgeVec_def, Polygon.edgeVec_def, h1] at hprev
  have hneg : Q i -ᵥ Q ((finRotate 4).symm i) = -(Q ((finRotate 4).symm i) -ᵥ Q i) :=
    (neg_vsub_eq_vsub_rev _ _).symm
  rw [hneg, map_neg, LinearMap.neg_apply, stdPlaneOrientation.areaForm_swap, neg_neg] at hprev
  exact hprev

private lemma toReal_oangle_mem_Ioo_of_areaForm_pos {u v : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < stdPlaneOrientation.areaForm u v) :
    0 < (stdPlaneOrientation.oangle u v).toReal ∧ (stdPlaneOrientation.oangle u v).toReal < π := by
  have hsin_eq := stdPlaneOrientation.areaForm_eq_norm_mul_norm_mul_sin_oangle u v
  rw [hsin_eq] at h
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

/-- Every interior angle of a strictly positively convex `4`-gon lies strictly in `(0, π)`. -/
theorem interiorAngle_mem_Ioo {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 4) :
    0 < interiorAngle Q i ∧ interiorAngle Q i < π := by
  rw [interiorAngle_def]
  exact toReal_oangle_mem_Ioo_of_areaForm_pos (areaForm_interiorRays_pos h i)

/-- Every interior angle of a strictly positively convex `4`-gon equals the unoriented angle
between its adjacent edges. -/
theorem interiorAngle_eq_angle {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 4) :
    interiorAngle Q i =
      InnerProductGeometry.angle (Q (finRotate 4 i) -ᵥ Q i)
        (Q ((finRotate 4).symm i) -ᵥ Q i) := by
  have hpos := (interiorAngle_mem_Ioo h i).1
  have ha := areaForm_interiorRays_pos h i
  have hu : Q (finRotate 4 i) -ᵥ Q i ≠ 0 := by
    intro h0
    rw [h0, map_zero, LinearMap.zero_apply] at ha
    exact lt_irrefl 0 ha
  have hv : Q ((finRotate 4).symm i) -ᵥ Q i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha
    exact lt_irrefl 0 ha
  rw [stdPlaneOrientation.angle_eq_abs_oangle_toReal hu hv, ← interiorAngle_def, abs_of_pos hpos]

private lemma add_eq_pi_of_two_zsmul_coe_eq_zero {a b : ℝ}
    (ha : 0 < a ∧ a < π) (hb : 0 < b ∧ b < π)
    (h2 : (2 : ℤ) • ((a : Real.Angle) + (b : Real.Angle)) = 0) :
    a + b = π := by
  have hcoe : (((2 * (a + b) : ℝ)) : Real.Angle) = 0 := by
    have h2' : (2 : ℤ) • (((a + b : ℝ)) : Real.Angle) = 0 := by
      simpa only [Real.Angle.coe_add] using h2
    rw [two_zsmul, ← Real.Angle.coe_add] at h2'
    convert h2' using 2
    ring
  rw [Real.Angle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have hlow : (0 : ℝ) < (k : ℝ) * (2 * π) := by linarith [ha.1, hb.1]
  have hhigh : (k : ℝ) * (2 * π) < 2 * (2 * π) := by linarith [ha.2, hb.2]
  have hk_pos : (0 : ℝ) < k := (mul_pos_iff_of_pos_right (by positivity)).mp hlow
  have hk_lt2 : (k : ℝ) < 2 := (mul_lt_mul_iff_left₀ (by positivity)).mp hhigh
  have hk_int_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
  have hk_int_lt2 : k < 2 := Int.cast_lt.mp hk_lt2
  have hk1 : k = 1 := by omega
  subst hk1
  simp only [Int.cast_one, one_mul] at hk
  linarith

/-- Opposite interior angles at vertices `1` and `3` of a convex cyclic quadrilateral sum to
`π` (`β + δ = π`, `brahma.tex` line 59). -/
theorem IsConvexCyclicQuad.interiorAngle_one_add_three
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsConvexCyclicQuad Q) :
    interiorAngle Q 1 + interiorAngle Q 3 = π := by
  have h2 := h.2.two_zsmul_oangle_add_oangle_eq_zero stdPlaneOrientation h.hasNondegenerateEdges
  have h1 := interiorAngle_mem_Ioo h.1 1
  have h3 := interiorAngle_mem_Ioo h.1 3
  have ha1 : interiorAngle Q 1 =
      (stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1)).toReal :=
    (interiorAngle_apply_fin4 Q).2.1
  have ha3 : interiorAngle Q 3 =
      (stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3)).toReal :=
    (interiorAngle_apply_fin4 Q).2.2.2
  have hc1 : ((interiorAngle Q 1 : ℝ) : Real.Angle) =
      stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1) := by
    rw [ha1, Real.Angle.coe_toReal]
  have hc3 : ((interiorAngle Q 3 : ℝ) : Real.Angle) =
      stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3) := by
    rw [ha3, Real.Angle.coe_toReal]
  rw [← hc1, ← hc3] at h2
  exact add_eq_pi_of_two_zsmul_coe_eq_zero h1 h3 h2

/-- Opposite interior angles at vertices `0` and `2` of a convex cyclic quadrilateral sum to
`π` (`α + γ = π`, `brahma.tex` line 59). -/
theorem IsConvexCyclicQuad.interiorAngle_zero_add_two
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsConvexCyclicQuad Q) :
    interiorAngle Q 0 + interiorAngle Q 2 = π := by
  have hrot : IsConvexCyclicQuad Q.rotate :=
    ⟨(Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q).mpr h.1,
     (Polygon.isCospherical_rotate_iff Q).mpr h.2⟩
  have hr := hrot.interiorAngle_one_add_three
  simp only [interiorAngle_rotate, finRotate_apply, Fin.reduceAdd] at hr
  linarith

/-- A strictly positively convex quadrilateral whose opposite interior angles at vertices `1` and
`3` sum to `π` is cospherical (`brahma.tex` lines 56--59). -/
theorem isCospherical_of_interiorAngle_one_add_three_eq_pi
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hconv : Q.IsStrictlyPosConvex stdPlaneOrientation)
    (hsum : interiorAngle Q 1 + interiorAngle Q 3 = π) :
    Q.IsCospherical := by
  let _ : Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := ⟨stdPlaneOrientation⟩
  have hnd : Q.HasNondegenerateVertices ℝ := hconv.hasNondegenerateVertices
  have haff012 : AffineIndependent ℝ ![Q 0, Q 1, Q 2] := by
    have h0 := hnd 0
    simpa [finRotate_apply] using h0
  have hncol : ¬Collinear ℝ ({Q 0, Q 1, Q 2} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineIndependent_iff_not_collinear_set.mp haff012
  have ha1 : interiorAngle Q 1 = (stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1)).toReal :=
    (interiorAngle_apply_fin4 Q).2.1
  have ha3 : interiorAngle Q 3 = (stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3)).toReal :=
    (interiorAngle_apply_fin4 Q).2.2.2
  have hpi : stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1) +
      stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3) = (π : Real.Angle) := by
    rw [← Real.Angle.coe_toReal (stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1)),
      ← Real.Angle.coe_toReal (stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3)),
      ← ha1, ← ha3, ← Real.Angle.coe_add, hsum]
  have h2z : (2 : ℤ) • ∡ (Q 0) (Q 1) (Q 2) = (2 : ℤ) • ∡ (Q 0) (Q 3) (Q 2) := by
    have ho1 : ∡ (Q 2) (Q 1) (Q 0) =
        stdPlaneOrientation.oangle (Q 2 -ᵥ Q 1) (Q 0 -ᵥ Q 1) := by rfl
    have ho3 : ∡ (Q 0) (Q 3) (Q 2) =
        stdPlaneOrientation.oangle (Q 0 -ᵥ Q 3) (Q 2 -ᵥ Q 3) := by rfl
    have h2pi : (2 : ℤ) • (∡ (Q 2) (Q 1) (Q 0) + ∡ (Q 0) (Q 3) (Q 2)) = 0 := by
      rw [ho1, ho3, hpi, Real.Angle.two_zsmul_coe_pi]
    rw [EuclideanGeometry.oangle_rev (Q 0) (Q 1) (Q 2), smul_add, smul_neg, neg_add_eq_zero] at h2pi
    exact h2pi
  have hcosp := EuclideanGeometry.cospherical_of_two_zsmul_oangle_eq_of_not_collinear h2z hncol
  rw [Polygon.isCospherical_iff]
  refine hcosp.subset ?_
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp

/-- **Characterization of cyclic quadrilaterals (`brahma.tex` lines 54--59)**: a strictly
positively convex quadrilateral is cospherical if and only if both pairs of opposite interior angles
sum to `π`. -/
theorem isCospherical_iff_opposite_interiorAngle_add_eq_pi
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hconv : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    Q.IsCospherical ↔
      interiorAngle Q 0 + interiorAngle Q 2 = π ∧
        interiorAngle Q 1 + interiorAngle Q 3 = π :=
  ⟨fun hc ↦ ⟨(IsConvexCyclicQuad.mk hconv hc).interiorAngle_zero_add_two,
      (IsConvexCyclicQuad.mk hconv hc).interiorAngle_one_add_three⟩,
   fun ⟨_, h13⟩ ↦ isCospherical_of_interiorAngle_one_add_three_eq_pi hconv h13⟩

/-! ### The Brahmagupta Product $B^2$ and Ratio $C = A^2 / B^2$ -/

/-- The Brahmagupta product `B ^ 2 = (s - a)(s - b)(s - c)(s - d)` of a `4`-gon `Q`
(`brahma.tex` lines 67--73). -/
noncomputable def brahmaguptaB2 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  ∏ i : Fin 4, (Q.semiperimeter - Q.edgeLength i)

/-- Definitional unfolding of `brahmaguptaB2`. -/
theorem brahmaguptaB2_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 Q = ∏ i : Fin 4, (Q.semiperimeter - Q.edgeLength i) := by
  rfl

/-- The Brahmagupta ratio `C(Q) = A(Q) ^ 2 / B ^ 2(Q)` (`brahma.tex` line 167). -/
noncomputable def brahmaguptaRatio (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  Q.signedArea stdPlaneOrientation ^ 2 / brahmaguptaB2 Q

/-- Definitional unfolding of `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio Q = Q.signedArea stdPlaneOrientation ^ 2 / brahmaguptaB2 Q := by
  rfl

private lemma zero_lt_semiperimeter_sub_edgeLength_zero
    {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : Q.IsStrictlyPosConvex stdPlaneOrientation) :
    0 < Q.semiperimeter - Q.edgeLength 0 := by
  have hle1 : dist (Q 0) (Q 1) ≤ dist (Q 0) (Q 2) + dist (Q 2) (Q 1) := dist_triangle _ _ _
  have hle2 : dist (Q 0) (Q 2) ≤ dist (Q 0) (Q 3) + dist (Q 3) (Q 2) := dist_triangle _ _ _
  have hlt : dist (Q 0) (Q 1) < dist (Q 0) (Q 2) + dist (Q 2) (Q 1) := by
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    set u : EuclideanSpace ℝ (Fin 2) := Q 2 -ᵥ Q 0
    set v : EuclideanSpace ℝ (Fin 2) := Q 1 -ᵥ Q 2
    have huv : u + v = Q 1 -ᵥ Q 0 := by
      dsimp only [u, v]
      rw [add_comm]
      exact vsub_add_vsub_cancel (Q 1) (Q 2) (Q 0)
    have hnorm : ‖u + v‖ = ‖u‖ + ‖v‖ := by
      rw [huv, ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (Q 1) (Q 0),
        ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (Q 2) (Q 0),
        ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) (Q 1) (Q 2),
        dist_comm (Q 1) (Q 0), dist_comm (Q 2) (Q 0), dist_comm (Q 1) (Q 2)]
      exact heq
    have hsq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := congrArg (· ^ 2) hnorm
    rw [norm_add_sq_real] at hsq
    have hinn : ⟪u, v⟫ = ‖u‖ * ‖v‖ := by linarith
    have hlag := stdPlaneOrientation.inner_sq_add_areaForm_sq u v
    rw [hinn, mul_pow] at hlag
    have harea0 : stdPlaneOrientation.areaForm u v = 0 := by nlinarith
    have harea_pos : 0 < stdPlaneOrientation.areaForm (Q 1 -ᵥ Q 0) (Q 2 -ᵥ Q 0) := by
      have hp := h.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hp
      simpa only [Fin.isValue, finRotate_apply, Fin.reduceAdd] using hp
    have harea_eq : stdPlaneOrientation.areaForm (Q 1 -ᵥ Q 0) (Q 2 -ᵥ Q 0) =
        -stdPlaneOrientation.areaForm u v := by
      rw [← huv, map_add, LinearMap.add_apply, stdPlaneOrientation.areaForm_apply_self, zero_add,
        stdPlaneOrientation.areaForm_swap]
    linarith
  have hsum : dist (Q 0) (Q 1) < dist (Q 1) (Q 2) + dist (Q 2) (Q 3) + dist (Q 3) (Q 0) := by
    rw [dist_comm (Q 1) (Q 2), dist_comm (Q 2) (Q 3), dist_comm (Q 3) (Q 0)]
    linarith
  have hper : 2 * (Q.semiperimeter - Q.edgeLength 0) =
      Q.edgeLength 1 + Q.edgeLength 2 + Q.edgeLength 3 - Q.edgeLength 0 := by
    rw [mul_sub, Polygon.two_mul_semiperimeter, Polygon.perimeter_def, Fin.sum_univ_four]
    ring
  have he0 : Q.edgeLength 0 = dist (Q 0) (Q 1) := Q.edgeLength_def 0
  have he1 : Q.edgeLength 1 = dist (Q 1) (Q 2) := Q.edgeLength_def 1
  have he2 : Q.edgeLength 2 = dist (Q 2) (Q 3) := Q.edgeLength_def 2
  have he3 : Q.edgeLength 3 = dist (Q 3) (Q 0) := Q.edgeLength_def 3
  linarith

/-- On every strictly positively convex quadrilateral, every semiperimeter excess `s - ℓ_i` is
strictly positive. -/
theorem semiperimeter_sub_edgeLength_pos {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : Q.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 4) :
    0 < Q.semiperimeter - Q.edgeLength i := by
  fin_cases i
  · exact zero_lt_semiperimeter_sub_edgeLength_zero h
  · have hr := zero_lt_semiperimeter_sub_edgeLength_zero
      ((Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q).mpr h)
    simpa [Polygon.semiperimeter_rotate, Polygon.edgeLength_rotate] using hr
  · have hr := zero_lt_semiperimeter_sub_edgeLength_zero
      ((Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q.rotate).mpr
        ((Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q).mpr h))
    simpa [Polygon.semiperimeter_rotate, Polygon.edgeLength_rotate] using hr
  · have hr := zero_lt_semiperimeter_sub_edgeLength_zero
      ((Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q.rotate.rotate).mpr
        ((Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q.rotate).mpr
          ((Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q).mpr h)))
    simpa [Polygon.semiperimeter_rotate, Polygon.edgeLength_rotate] using hr

/-- On every convex cyclic quadrilateral, `brahmaguptaB2 Q` is strictly positive (so `C = A^2 / B^2`
has nonzero denominator). -/
theorem IsConvexCyclicQuad.brahmaguptaB2_pos {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsConvexCyclicQuad Q) : 0 < brahmaguptaB2 Q := by
  rw [brahmaguptaB2_def]
  exact Finset.prod_pos fun i _ ↦ semiperimeter_sub_edgeLength_pos h.1 i

/-- `brahmaguptaRatio Q = 1` is equivalent to Brahmagupta's identity `A ^ 2 = B ^ 2` when
`brahmaguptaB2 Q ≠ 0`. -/
theorem brahmaguptaRatio_eq_one_iff {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hB : brahmaguptaB2 Q ≠ 0) :
    brahmaguptaRatio Q = 1 ↔ Q.signedArea stdPlaneOrientation ^ 2 = brahmaguptaB2 Q := by
  rw [brahmaguptaRatio_def, div_eq_one_iff_eq hB]

/-- Cyclic relabelling preserves `IsConvexCyclicQuad`. -/
theorem IsConvexCyclicQuad.rotate {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsConvexCyclicQuad Q) : IsConvexCyclicQuad Q.rotate :=
  ⟨(Polygon.isStrictlyPosConvex_rotate_iff stdPlaneOrientation Q).mpr h.1,
   (Polygon.isCospherical_rotate_iff Q).mpr h.2⟩

/-- Cyclic relabelling preserves `brahmaguptaB2`. -/
@[simp] theorem brahmaguptaB2_rotate (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 Q.rotate = brahmaguptaB2 Q := by
  simp only [brahmaguptaB2_def, Polygon.semiperimeter_rotate, Polygon.edgeLength_rotate]
  exact Equiv.prod_comp (finRotate 4) fun i ↦ Q.semiperimeter - Q.edgeLength i

/-- Cyclic relabelling preserves `brahmaguptaRatio`. -/
@[simp] theorem brahmaguptaRatio_rotate (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio Q.rotate = brahmaguptaRatio Q := by
  rw [brahmaguptaRatio_def, brahmaguptaRatio_def, Polygon.signedArea_rotate, brahmaguptaB2_rotate]

/-- Reversing vertex order preserves `brahmaguptaB2`. -/
@[simp] theorem brahmaguptaB2_reverse (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 Q.reverse = brahmaguptaB2 Q := by
  simp only [brahmaguptaB2_def, Polygon.semiperimeter_reverse, Polygon.edgeLength_reverse]
  exact Equiv.prod_comp ((finRotate 4).trans (Equiv.neg (Fin 4)))
    fun i ↦ Q.semiperimeter - Q.edgeLength i

/-- Reversing vertex order preserves `brahmaguptaRatio`. -/
@[simp] theorem brahmaguptaRatio_reverse (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio Q.reverse = brahmaguptaRatio Q := by
  rw [brahmaguptaRatio_def, brahmaguptaRatio_def, Polygon.signedArea_reverse, neg_sq,
    brahmaguptaB2_reverse]

/-- Any Euclidean affine isometry preserves `brahmaguptaB2`. -/
theorem brahmaguptaB2_map_affineIsometry
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 (Q.map f) = brahmaguptaB2 Q := by
  have hlen : ∀ i : Fin 4, (Q.map f).edgeLength i = Q.edgeLength i := fun i ↦ by
    simp [Polygon.edgeLength_def, f.isometry.dist_eq]
  have hperim : (Q.map f).semiperimeter = Q.semiperimeter :=
    Q.semiperimeter_map_isometry f.isometry
  simp only [brahmaguptaB2_def, hperim, hlen]

/-- Any Euclidean affine isometry (direct or orientation-reversing) preserves `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_map_affineIsometry
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio (Q.map f) = brahmaguptaRatio Q := by
  rw [brahmaguptaRatio_def, brahmaguptaRatio_def, brahmaguptaB2_map_affineIsometry]
  have ha := Q.abs_signedArea_map_affineIsometry stdPlaneOrientation f.toAffineIsometry
  have hsq : |(Q.map f).signedArea stdPlaneOrientation| ^ 2 =
      |Q.signedArea stdPlaneOrientation| ^ 2 := congrArg (· ^ 2) ha
  rw [sq_abs, sq_abs] at hsq
  rw [hsq]

/-- Positive homothety by `r > 0` scales `brahmaguptaB2` by `r ^ 4`. -/
theorem brahmaguptaB2_map_homothety (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 (Q.map (AffineMap.homothety c r)) = r ^ 4 * brahmaguptaB2 Q := by
  have hlen : ∀ i : Fin 4, (Q.map (AffineMap.homothety c r)).edgeLength i = r * Q.edgeLength i := by
    intro i
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def, Polygon.map_apply, Polygon.map_apply,
      AffineMap.homothety_apply, AffineMap.homothety_apply,
      dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
      vadd_vsub_vadd_cancel_right, ← smul_sub]
    simp only [vsub_eq_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (le_of_lt hr)]
  have hperim : (Q.map (AffineMap.homothety c r)).semiperimeter = r * Q.semiperimeter := by
    rw [Polygon.semiperimeter_def, Polygon.semiperimeter_def, Polygon.perimeter_def,
      Polygon.perimeter_def, Fin.sum_univ_four, Fin.sum_univ_four,
      hlen 0, hlen 1, hlen 2, hlen 3]
    ring
  simp only [brahmaguptaB2_def, Fin.prod_univ_four, hperim, hlen]
  ring

/-- Positive homothety by `r > 0` preserves `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_map_homothety (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio (Q.map (AffineMap.homothety c r)) = brahmaguptaRatio Q := by
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 (ne_of_gt hr)
  rw [brahmaguptaRatio_def, brahmaguptaRatio_def,
    Q.signedArea_map_homothety stdPlaneOrientation c r, brahmaguptaB2_map_homothety c hr]
  calc (r ^ 2 * Q.signedArea stdPlaneOrientation) ^ 2 / (r ^ 4 * brahmaguptaB2 Q)
      = (r ^ 4 * Q.signedArea stdPlaneOrientation ^ 2) / (r ^ 4 * brahmaguptaB2 Q) := by ring
    _ = Q.signedArea stdPlaneOrientation ^ 2 / brahmaguptaB2 Q :=
          mul_div_mul_left _ _ hr4

/-- `Polygon.unitSquarePolygon` is a convex cyclic quadrilateral (`brahma.tex` line 178). -/
theorem unitSquarePolygon_isConvexCyclicQuad :
    IsConvexCyclicQuad Polygon.unitSquarePolygon := by
  refine ⟨?_, ?_⟩
  · rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by norm_num, ?_⟩
    intro i k hki hki1
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, stdPlaneOrientation_areaForm_apply]
    fin_cases i <;> fin_cases k <;>
      first
      | exact absurd rfl hki
      | exact absurd rfl hki1
      | simp [Polygon.unitSquarePolygon_zero, Polygon.unitSquarePolygon_one,
          Polygon.unitSquarePolygon_two, Polygon.unitSquarePolygon_three]
  · rw [Polygon.isCospherical_iff, EuclideanGeometry.cospherical_iff_exists_sphere]
    refine ⟨⟨!₂[2⁻¹, 2⁻¹], Real.sqrt (2⁻¹)⟩, ?_⟩
    rintro p ⟨i, rfl⟩
    change dist (Polygon.unitSquarePolygon i) !₂[2⁻¹, 2⁻¹] = Real.sqrt (2⁻¹)
    rw [dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    fin_cases i <;> simp <;> norm_num

/-- On `Polygon.unitSquarePolygon`, `brahmaguptaRatio` equals `1` (`brahma.tex` line 178). -/
theorem brahmaguptaRatio_unitSquarePolygon :
    brahmaguptaRatio Polygon.unitSquarePolygon = 1 := by
  have hlen : ∀ i : Fin 4, Polygon.unitSquarePolygon.edgeLength i = 1 := by
    intro i
    refine (sq_eq_sq₀ (Polygon.unitSquarePolygon.edgeLength_nonneg i) zero_le_one).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> simp
  have hperim : Polygon.unitSquarePolygon.semiperimeter = 2 := by
    rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_four,
      hlen 0, hlen 1, hlen 2, hlen 3]
    norm_num
  have hB : brahmaguptaB2 Polygon.unitSquarePolygon = 1 := by
    simp only [brahmaguptaB2_def, Fin.prod_univ_four, hperim, hlen]
    norm_num
  rw [brahmaguptaRatio_def, Polygon.signedArea_unitSquarePolygon, hB]
  norm_num

end Papers.arxiv_2201_07743
