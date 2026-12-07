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

public import Papers.arxiv_2201_07743.ArrangementPolynomial
public import Papers.arxiv_2201_07743.CircleCoordinates
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.PerpBisector

import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Morphing, Recutting, Isometric Embedding into $L(\rho, \sigma)$, and Invariance of $C$

This module bridges the line-arrangement space `L(ρ, σ)` (`LineArrangement`,
`ArrangementPolynomial`) and the circle-arc coordinate space `CyclicQuadCoords`
(`CircleCoordinates`), proving invariance of `brahmaguptaRatio` under both morphing and recutting
from Richard Evan Schwartz's *Conway's Nightmare: Brahmagupta and Butterflies*
(`arXiv:2201.07743v4`, `brahma.tex` lines 169--173 and 204--207, `pic1.eps`):

* **Morphing (`AreMorphs`) and generic cyclic quads (`IsGenericCyclicQuad`)**: two convex cyclic
  quadrilaterals are morphs if they have the same interior angles; `Q` is generic when neither
  pair of adjacent angles sums to `π` (`α + β ≠ π` and `β + γ ≠ π`, i.e., no parallel opposite
  sides).
* **Geometric recutting (`recutDiag02`, `recutDiag13`)**: reflecting one vertex across the
  perpendicular bisector of the opposite diagonal preserves `IsConvexCyclicQuad`, swaps the two
  edge lengths of the reflected triangle while preserving `signedArea` (and hence `brahmaguptaB2`
  and `brahmaguptaRatio`), and matches `CyclicQuadCoords.recut02` and `CyclicQuadCoords.recut13`.
* **Isometric embedding into `L(ρ, σ)` (`brahma.tex` lines 205--206)**: via the 4-case dihedral
  normal form (`id`, `.rotate.rotate`, `(·.map reflX).reverse.rotate`,
  `(·.map reflX).reverse.rotate.rotate.rotate`), every generic convex cyclic quadrilateral and all
  of its morphs embed isometrically into the convex chamber of a common `L(ρ, σ)`.
* **Invariance of `C = A ^ 2 / B ^ 2` under morphing**: `brahmaguptaRatio_eq_of_areMorphs_generic`
  for generic pairs via `L(ρ, σ)` constancy, extended to all convex cyclic quadrilaterals
  (`brahmaguptaRatio_eq_of_areMorphs`) by continuity and density of generic perturbations.

## Main declarations

* `Papers.arxiv_2201_07743.AreMorphs`: morphing equivalence on convex cyclic quadrilaterals.
* `Papers.arxiv_2201_07743.IsGenericCyclicQuad`: non-parallel opposite sides condition.
* `Papers.arxiv_2201_07743.recutDiag02`, `Papers.arxiv_2201_07743.recutDiag13`: diagonal
  recutting on `Polygon (EuclideanSpace ℝ (Fin 2)) 4`.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_recutDiag02`,
  `Papers.arxiv_2201_07743.brahmaguptaRatio_recutDiag13`: recutting invariance of `C`.
* `Papers.arxiv_2201_07743.exists_chamber_isometry_of_normForm`: isometric embedding into
  `L(ρ, σ)`.
* `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_of_areMorphs_generic`,
  `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_of_areMorphs`: morphing invariance of `C`.

## Source correspondence

* `brahma.tex` lines 169--173 (`pic1.eps` panels 1--2):
  `AreMorphs`, `recutDiag02`, `recutDiag13`, `IsConvexCyclicQuad.recutDiag02`,
  `IsConvexCyclicQuad.recutDiag13`, `signedArea_recutDiag02`, `signedArea_recutDiag13`,
  `brahmaguptaRatio_recutDiag02`, `brahmaguptaRatio_recutDiag13`.
* `brahma.tex` lines 204--207 (`pic1.eps` panel 3):
  `IsGenericCyclicQuad`, `exists_chamber_isometry_of_normForm`,
  `brahmaguptaRatio_eq_of_areMorphs_generic`, `brahmaguptaRatio_eq_of_areMorphs`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real RealInnerProductSpace Topology

namespace Papers.arxiv_2201_07743

/-! ### Morphing Equivalence and Generic Cyclic Quadrilaterals -/

/-- Two convex cyclic quadrilaterals `Q` and `Q'` are **morphs** if they have identical interior
angles at every vertex (`brahma.tex` lines 169--170). -/
def AreMorphs (Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  IsConvexCyclicQuad Q ∧ IsConvexCyclicQuad Q' ∧
    ∀ i : Fin 4, interiorAngle Q i = interiorAngle Q' i

/-- Definitional unfolding of `AreMorphs`. -/
theorem areMorphs_def (Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    AreMorphs Q Q' ↔ IsConvexCyclicQuad Q ∧ IsConvexCyclicQuad Q' ∧
      ∀ i : Fin 4, interiorAngle Q i = interiorAngle Q' i :=
  Iff.rfl

/-- `AreMorphs` is reflexive on convex cyclic quadrilaterals. -/
theorem AreMorphs.refl {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsConvexCyclicQuad Q) :
    AreMorphs Q Q :=
  ⟨h, h, fun _ ↦ rfl⟩

/-- `AreMorphs` is symmetric. -/
theorem AreMorphs.symm {Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : AreMorphs Q Q') :
    AreMorphs Q' Q :=
  ⟨h.2.1, h.1, fun i ↦ (h.2.2 i).symm⟩

/-- `AreMorphs` is transitive. -/
theorem AreMorphs.trans {Q₁ Q₂ Q₃ : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h12 : AreMorphs Q₁ Q₂) (h23 : AreMorphs Q₂ Q₃) : AreMorphs Q₁ Q₃ :=
  ⟨h12.1, h23.2.1, fun i ↦ (h12.2.2 i).trans (h23.2.2 i)⟩

/-- A convex cyclic quadrilateral is **generic** if neither pair of opposite sides is parallel,
expressed equivalently via interior angles as `α + β ≠ π` and `β + γ ≠ π`
(`brahma.tex` line 205). -/
def IsGenericCyclicQuad (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  IsConvexCyclicQuad Q ∧
    interiorAngle Q 0 + interiorAngle Q 1 ≠ π ∧
    interiorAngle Q 1 + interiorAngle Q 2 ≠ π

/-- Definitional unfolding of `IsGenericCyclicQuad`. -/
theorem isGenericCyclicQuad_def (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsGenericCyclicQuad Q ↔ IsConvexCyclicQuad Q ∧
      interiorAngle Q 0 + interiorAngle Q 1 ≠ π ∧
      interiorAngle Q 1 + interiorAngle Q 2 ≠ π :=
  Iff.rfl

/-- `IsGenericCyclicQuad` depends only on the interior angles, hence is preserved by morphs. -/
theorem IsGenericCyclicQuad.of_areMorphs {Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hg : IsGenericCyclicQuad Q) (hm : AreMorphs Q Q') : IsGenericCyclicQuad Q' :=
  ⟨hm.2.1, by rw [← hm.2.2 0, ← hm.2.2 1]; exact hg.2.1,
    by rw [← hm.2.2 1, ← hm.2.2 2]; exact hg.2.2⟩

/-- Circle-coordinate characterization of genericity: `c.toPolygon` is generic iff opposite
central arcs are distinct (`c.arc 0 ≠ c.arc 2` and `c.arc 1 ≠ c.arc 3`). -/
theorem isGenericCyclicQuad_toPolygon_iff (c : CyclicQuadCoords) :
    IsGenericCyclicQuad c.toPolygon ↔ c.arc 0 ≠ c.arc 2 ∧ c.arc 1 ≠ c.arc 3 := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  obtain ⟨hi0, hi1, hi2, _⟩ := c.interiorAngle_toPolygon
  rw [isGenericCyclicQuad_def, hi0, hi1, hi2]
  refine ⟨fun ⟨_, h01, h12⟩ ↦ ⟨fun h ↦ h01 (by linarith), fun h ↦ h12 (by linarith)⟩,
    fun ⟨h02, h13⟩ ↦ ⟨c.isConvexCyclicQuad_toPolygon,
      fun h ↦ h02 (by linarith), fun h ↦ h13 (by linarith)⟩⟩

/-! ### Similarity Helpers and Dihedral Symmetries -/

private lemma areaForm_rotation_rotation (θ : Real.Angle) (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm
      (stdPlaneOrientation.rotation θ u) (stdPlaneOrientation.rotation θ v) =
      stdPlaneOrientation.areaForm u v := by
  rw [Orientation.areaForm_eq_norm_mul_norm_mul_sin_oangle,
    Orientation.areaForm_eq_norm_mul_norm_mul_sin_oangle,
    (stdPlaneOrientation.rotation θ).norm_map,
    (stdPlaneOrientation.rotation θ).norm_map,
    stdPlaneOrientation.oangle_rotation]

/-- Direct similarities preserve `IsConvexCyclicQuad`. -/
theorem isConvexCyclicQuad_of_similarity {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hP : IsConvexCyclicQuad P) (O : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ : Real.Angle)
    (hrepr : ∀ i : Fin 4, Q i = O +ᵥ r • stdPlaneOrientation.rotation θ (P i)) :
    IsConvexCyclicQuad Q := by
  refine IsConvexCyclicQuad.mk ?_ ?_
  · rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by norm_num, fun i k hki hki1 ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
    have hdiff : ∀ a b : Fin 4,
        Q a -ᵥ Q b = r • stdPlaneOrientation.rotation θ (P a -ᵥ P b) := fun a b ↦ by
      rw [hrepr a, hrepr b, vsub_eq_sub, vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub,
        ← smul_sub, ← map_sub, vsub_eq_sub]
    rw [hdiff (finRotate 4 i) i, hdiff k i]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, areaForm_rotation_rotation]
    have hp := hP.isStrictlyPosConvex.vertex_mem_openEdgeHalfPlane i k hki hki1
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hp
    positivity
  · obtain ⟨⟨center, radius⟩, hs⟩ := EuclideanGeometry.cospherical_iff_exists_sphere.mp
      (Polygon.isCospherical_iff.mp hP.isCospherical)
    rw [Polygon.isCospherical_iff, EuclideanGeometry.cospherical_iff_exists_sphere]
    refine ⟨⟨O +ᵥ r • stdPlaneOrientation.rotation θ center, r * radius⟩, ?_⟩
    rintro p ⟨i, rfl⟩
    change dist (Q i) (O +ᵥ r • stdPlaneOrientation.rotation θ center) = r * radius
    rw [hrepr i, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vsub_eq_sub,
      vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
      norm_smul, Real.norm_of_nonneg (le_of_lt hr),
      (stdPlaneOrientation.rotation θ).norm_map, ← dist_eq_norm]
    exact congrArg (r * ·) (hs ⟨i, rfl⟩)

/-- Direct similarities preserve `interiorAngle`. -/
theorem interiorAngle_of_similarity {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hP : IsConvexCyclicQuad P) (hQ : IsConvexCyclicQuad Q) (O : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ : Real.Angle)
    (hrepr : ∀ i : Fin 4, Q i = O +ᵥ r • stdPlaneOrientation.rotation θ (P i)) (i : Fin 4) :
    interiorAngle Q i = interiorAngle P i := by
  rw [interiorAngle_eq_angle hQ.isStrictlyPosConvex i,
    interiorAngle_eq_angle hP.isStrictlyPosConvex i]
  have hdiff : ∀ a b : Fin 4,
      Q a -ᵥ Q b = r • stdPlaneOrientation.rotation θ (P a -ᵥ P b) := fun a b ↦ by
    rw [hrepr a, hrepr b, vsub_eq_sub, vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub,
      ← smul_sub, ← map_sub, vsub_eq_sub]
  rw [hdiff (finRotate 4 i) i, hdiff ((finRotate 4).symm i) i,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr]
  exact (stdPlaneOrientation.rotation θ).toLinearIsometry.angle_map _ _

private lemma edgeLength_of_similarity {P Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (O : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : Real.Angle)
    (hrepr : ∀ i : Fin 4, Q i = O +ᵥ r • stdPlaneOrientation.rotation θ (P i)) (i : Fin 4) :
    Q.edgeLength i = r * P.edgeLength i := by
  rw [Polygon.edgeLength_def, Polygon.edgeLength_def,
    dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
    hrepr i, hrepr (finRotate 4 i), vsub_eq_sub, vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub,
    ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
    (stdPlaneOrientation.rotation θ).norm_map, vsub_eq_sub]

private noncomputable def reflXLinear :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearEquiv :=
    { toFun := fun x ↦ !₂[x 0, -x 1]
      invFun := fun x ↦ !₂[x 0, -x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp }
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp

private noncomputable def reflX :
    EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  reflXLinear.toAffineIsometryEquiv

private lemma reflX_areaForm (u v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (reflX u) (reflX v) = -stdPlaneOrientation.areaForm u v := by
  rw [stdPlaneOrientation_areaForm_apply, stdPlaneOrientation_areaForm_apply]
  change (u 0 * -v 1 - (-u 1) * v 0) = -(u 0 * v 1 - u 1 * v 0)
  ring

private lemma isConvexCyclicQuad_map_reflX_reverse {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) : IsConvexCyclicQuad (Q.map reflX).reverse := by
  refine IsConvexCyclicQuad.mk ?_ ?_
  · have hneg : (Q.map reflX).IsStrictlyPosConvex (-stdPlaneOrientation) := by
      rw [Polygon.isStrictlyPosConvex_iff]
      refine ⟨by norm_num, fun i k hki hki1 ↦ ?_⟩
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
        stdPlaneOrientation.areaForm_neg_orientation]
      have hdiff : ∀ a b : Fin 4,
          (Q.map reflX) a -ᵥ (Q.map reflX) b = reflX (Q a -ᵥ Q b) := fun a b ↦ by
        simp only [Polygon.map_apply, vsub_eq_sub]
        change reflXLinear (Q a) - reflXLinear (Q b) = reflXLinear (Q a - Q b)
        rw [← map_sub]
      rw [hdiff (finRotate 4 i) i, hdiff k i]
      simp only [LinearMap.neg_apply, reflX_areaForm, neg_neg]
      have hp := hQ.isStrictlyPosConvex.vertex_mem_openEdgeHalfPlane i k hki hki1
      rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hp
      exact hp
    have hrev := (Polygon.isStrictlyPosConvex_reverse_neg_orientation_iff
      (-stdPlaneOrientation) (Q.map reflX)).mpr hneg
    rwa [neg_neg] at hrev
  · rw [Polygon.isCospherical_reverse_iff, Polygon.isCospherical_iff,
      EuclideanGeometry.cospherical_iff_exists_sphere]
    obtain ⟨⟨center, radius⟩, hs⟩ := EuclideanGeometry.cospherical_iff_exists_sphere.mp
      (Polygon.isCospherical_iff.mp hQ.isCospherical)
    refine ⟨⟨reflX center, radius⟩, ?_⟩
    rintro p ⟨i, rfl⟩
    simp only [Metric.mem_sphere, Polygon.map_apply]
    rw [reflX.isometry.dist_eq]
    exact hs ⟨i, rfl⟩

private lemma interiorAngle_map_reflX_reverse {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) (i : Fin 4) :
    interiorAngle (Q.map reflX).reverse i = interiorAngle Q (-i) := by
  have hR := isConvexCyclicQuad_map_reflX_reverse hQ
  rw [interiorAngle_eq_angle hR.isStrictlyPosConvex i,
    interiorAngle_eq_angle hQ.isStrictlyPosConvex (-i)]
  have h1 : (finRotate 4 (-i) : Fin 4) = -((finRotate 4).symm i) := by
    fin_cases i <;> decide
  have h2 : ((finRotate 4).symm (-i) : Fin 4) = -(finRotate 4 i) := by
    fin_cases i <;> decide
  rw [h1, h2]
  simp only [Polygon.reverse_apply, Polygon.map_apply]
  have hsub : ∀ a b : Fin 4,
      reflX (Q a) -ᵥ reflX (Q b) = reflXLinear.toLinearIsometry (Q a -ᵥ Q b) := fun a b ↦ by
    change reflXLinear (Q a) -ᵥ reflXLinear (Q b) = reflXLinear (Q a -ᵥ Q b)
    rw [vsub_eq_sub, vsub_eq_sub, ← map_sub]
  rw [hsub, hsub, reflXLinear.toLinearIsometry.angle_map, InnerProductGeometry.angle_comm]

/-! ### Geometric Recutting Along Diagonals -/

/-- Geometric recut along diagonal `0–2` (`brahma.tex` lines 170--172): reflect vertex `Q 3` across
the perpendicular bisector of `Q 0` and `Q 2`. -/
noncomputable def recutDiag02 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![Q 0, Q 1, Q 2, EuclideanGeometry.reflection (AffineSubspace.perpBisector (Q 0) (Q 2)) (Q 3)]⟩

@[simp] theorem recutDiag02_zero (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag02 Q 0 = Q 0 := by rfl

@[simp] theorem recutDiag02_one (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag02 Q 1 = Q 1 := by rfl

@[simp] theorem recutDiag02_two (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag02 Q 2 = Q 2 := by rfl

@[simp] theorem recutDiag02_three (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag02 Q 3 =
      EuclideanGeometry.reflection (AffineSubspace.perpBisector (Q 0) (Q 2)) (Q 3) := by rfl

/-- Geometric recut along diagonal `1–3` (`brahma.tex` lines 170--172): reflect vertex `Q 0` across
the perpendicular bisector of `Q 1` and `Q 3`. -/
noncomputable def recutDiag13 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  (recutDiag02 Q.rotate).rotate.rotate.rotate

@[simp] theorem recutDiag13_zero (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag13 Q 0 =
      EuclideanGeometry.reflection (AffineSubspace.perpBisector (Q 1) (Q 3)) (Q 0) := by
  rw [recutDiag13]
  simp only [Polygon.rotate_apply]
  rw [show finRotate 4 (finRotate 4 (finRotate 4 (0 : Fin 4))) = 3 by decide, recutDiag02_three]
  simp only [Polygon.rotate_apply, show finRotate 4 (0 : Fin 4) = 1 by decide,
    show finRotate 4 (2 : Fin 4) = 3 by decide, show finRotate 4 (3 : Fin 4) = 0 by decide]

@[simp] theorem recutDiag13_one (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag13 Q 1 = Q 1 := by
  simp only [recutDiag13, Polygon.rotate_apply,
    show finRotate 4 (finRotate 4 (finRotate 4 (1 : Fin 4))) = 0 by decide,
    recutDiag02_zero, show finRotate 4 (0 : Fin 4) = 1 by decide]

@[simp] theorem recutDiag13_two (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag13 Q 2 = Q 2 := by
  simp only [recutDiag13, Polygon.rotate_apply,
    show finRotate 4 (finRotate 4 (finRotate 4 (2 : Fin 4))) = 1 by decide,
    recutDiag02_one, show finRotate 4 (1 : Fin 4) = 2 by decide]

@[simp] theorem recutDiag13_three (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    recutDiag13 Q 3 = Q 3 := by
  simp only [recutDiag13, Polygon.rotate_apply,
    show finRotate 4 (finRotate 4 (finRotate 4 (3 : Fin 4))) = 2 by decide,
    recutDiag02_two, show finRotate 4 (2 : Fin 4) = 3 by decide]

/-- `recutDiag02` is an involution. -/
theorem recutDiag02_involutive : Function.Involutive recutDiag02 := by
  intro Q
  ext i j
  fin_cases i <;> simp [EuclideanGeometry.reflection_reflection]

/-- `recutDiag13` is an involution. -/
theorem recutDiag13_involutive : Function.Involutive recutDiag13 := by
  intro Q
  ext i j
  fin_cases i <;> simp [EuclideanGeometry.reflection_reflection]

private lemma reflection_perpBisector_sub_self_parallel (a b p : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (b - a)
      (EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) p - p) = 0 := by
  set s := AffineSubspace.perpBisector a b
  set q := EuclideanGeometry.reflection s p
  let m₀ := midpoint ℝ a b
  let Jb := stdPlaneOrientation.rightAngleRotation (b - a)
  have hm₀_s : m₀ ∈ s := AffineSubspace.midpoint_mem_perpBisector a b
  have hm₀_Jb_s : Jb +ᵥ m₀ ∈ s := by
    rw [AffineSubspace.mem_perpBisector_iff_inner_eq_zero, vadd_vsub, vsub_eq_sub]
    exact stdPlaneOrientation.inner_rightAngleRotation_self (b - a)
  have hle : s ≤ AffineSubspace.perpBisector p q :=
    EuclideanGeometry.le_perpBisector_self_reflection s p
  have h1 : ⟪m₀ -ᵥ midpoint ℝ p q, q -ᵥ p⟫ = 0 :=
    AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp (hle hm₀_s)
  have h2 : ⟪(Jb +ᵥ m₀) -ᵥ midpoint ℝ p q, q -ᵥ p⟫ = 0 :=
    AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp (hle hm₀_Jb_s)
  have hJb : ⟪Jb, q - p⟫ = 0 := by
    have hsub : (Jb +ᵥ m₀) -ᵥ midpoint ℝ p q - (m₀ -ᵥ midpoint ℝ p q) = Jb := by
      rw [vsub_eq_sub, vsub_eq_sub, vadd_eq_add]
      abel
    rw [← hsub, vsub_eq_sub, inner_sub_left, vsub_eq_sub]
    rw [vsub_eq_sub, vsub_eq_sub] at h1 h2
    linarith
  rw [stdPlaneOrientation.inner_rightAngleRotation_left] at hJb
  exact hJb

private lemma reflection_perpBisector_eq_of_midpoint_of_smul {a b p q : EuclideanSpace ℝ (Fin 2)}
    (hm : midpoint ℝ p q ∈ AffineSubspace.perpBisector a b)
    {t : ℝ} (ht : q - p = t • (b - a)) :
    EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) p = q := by
  set s := AffineSubspace.perpBisector a b
  set m := midpoint ℝ p q
  let v : EuclideanSpace ℝ (Fin 2) := (-(t * 2⁻¹)) • (b - a)
  have hv_orth : v ∈ s.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [AffineSubspace.direction_perpBisector] at hw
    have hw_inner : ⟪w, b -ᵥ a⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw
    dsimp only [v]
    rw [inner_smul_right, ← vsub_eq_sub b a, hw_inner, mul_zero]
  have hp_eq : p = v +ᵥ m := by
    rw [vadd_eq_add, show m = (2⁻¹ : ℝ) • (p + q) from by simp [m, midpoint_eq_smul_add ℝ]]
    dsimp only [v]
    calc p = (2⁻¹ : ℝ) • (p + q) - (2⁻¹ : ℝ) • (q - p) := by module
      _ = (2⁻¹ : ℝ) • (p + q) - (2⁻¹ : ℝ) • (t • (b - a)) := by rw [ht]
      _ = (-(t * 2⁻¹)) • (b - a) + (2⁻¹ : ℝ) • (p + q) := by module
  rw [hp_eq, EuclideanGeometry.reflection_orthogonal_vadd hm hv_orth, vadd_eq_add,
    show m = (2⁻¹ : ℝ) • (p + q) from by simp [m, midpoint_eq_smul_add ℝ]]
  dsimp only [v]
  calc -((-(t * 2⁻¹)) • (b - a)) + (2⁻¹ : ℝ) • (p + q)
      = (2⁻¹ : ℝ) • (t • (b - a)) + (2⁻¹ : ℝ) • (p + q) := by module
    _ = (2⁻¹ : ℝ) • (q - p) + (2⁻¹ : ℝ) • (p + q) := by rw [ht]
    _ = q := by module

private lemma c_recut02_three_eq_reflection (c : CyclicQuadCoords) :
    EuclideanGeometry.reflection
      (AffineSubspace.perpBisector (c.toPolygon 0) (c.toPolygon 2)) (c.toPolygon 3) =
      c.recut02.toPolygon 3 := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  set θ₂ := c.arc 0 + c.arc 1
  set θ₃ := c.arc 0 + c.arc 1 + c.arc 2
  set θ₃' := c.arc 0 + c.arc 1 + c.arc 3
  have ha : c.toPolygon 0 = !₂[1, 0] := by simp
  have hb : c.toPolygon 2 = !₂[Real.cos θ₂, Real.sin θ₂] := by simp [θ₂]
  have hp : c.toPolygon 3 = !₂[Real.cos θ₃, Real.sin θ₃] := by simp [θ₃]
  have hq : c.recut02.toPolygon 3 = !₂[Real.cos θ₃', Real.sin θ₃'] := by simp [θ₃']
  have hrel : θ₃' = (θ₂ - θ₃) + 2 * π := by dsimp only [θ₂, θ₃, θ₃']; linarith
  have hcos3' : Real.cos θ₃' = Real.cos (θ₂ - θ₃) := by rw [hrel, Real.cos_add_two_pi]
  have hsin3' : Real.sin θ₃' = Real.sin (θ₂ - θ₃) := by rw [hrel, Real.sin_add_two_pi]
  have hba_ne : c.toPolygon 2 ≠ c.toPolygon 0 := by
    have hnd := c.isConvexCyclicQuad_toPolygon.isStrictlyPosConvex.hasNondegenerateVertices 0
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    simpa using hnd.injective.ne h20
  have hmid : midpoint ℝ (c.toPolygon 3) (c.recut02.toPolygon 3) ∈
      AffineSubspace.perpBisector (c.toPolygon 0) (c.toPolygon 2) := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    set m := midpoint ℝ (c.toPolygon 3) (c.recut02.toPolygon 3)
    have hd : dist m (c.toPolygon 0) ^ 2 - dist m (c.toPolygon 2) ^ 2 =
        ‖m - c.toPolygon 0‖ ^ 2 - ‖m - c.toPolygon 2‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm]
    suffices hdiff0 : ‖m - c.toPolygon 0‖ ^ 2 - ‖m - c.toPolygon 2‖ ^ 2 = 0 by linarith
    rw [norm_sub_sq_real, norm_sub_sq_real]
    have hnorm0 : ‖c.toPolygon 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ha]; norm_num
    have hnorm2 : ‖c.toPolygon 2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hb]
      simp [Real.cos_sq_add_sin_sq]
    have hinn : ⟪m, c.toPolygon 2 - c.toPolygon 0⟫ = 0 := by
      rw [show m = (2⁻¹ : ℝ) • (c.toPolygon 3 + c.recut02.toPolygon 3) from by
          simp [m, midpoint_eq_smul_add ℝ], inner_smul_left]
      have hpq_ba : ⟪c.toPolygon 3 + c.recut02.toPolygon 3, c.toPolygon 2 - c.toPolygon 0⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two, ha, hb, hp, hq]
        simp only [Fin.isValue, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, hcos3', hsin3',
          Real.cos_sub, Real.sin_sub]
        have h2 := Real.cos_sq_add_sin_sq θ₂
        calc (Real.cos θ₂ - 1) *
                (Real.cos θ₃ + (Real.cos θ₂ * Real.cos θ₃ + Real.sin θ₂ * Real.sin θ₃)) +
              (Real.sin θ₂ - 0) *
                (Real.sin θ₃ + (Real.sin θ₂ * Real.cos θ₃ - Real.cos θ₂ * Real.sin θ₃))
            = Real.cos θ₃ * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2 - 1) := by ring
          _ = 0 := by rw [h2]; ring
      rw [hpq_ba, mul_zero]
    rw [inner_sub_right] at hinn
    rw [hnorm0, hnorm2]
    linarith
  have harea : stdPlaneOrientation.areaForm (c.toPolygon 2 - c.toPolygon 0)
      (c.recut02.toPolygon 3 - c.toPolygon 3) = 0 := by
    rw [stdPlaneOrientation_areaForm_apply, ha, hb, hp, hq]
    simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hcos3', hsin3', Real.cos_sub, Real.sin_sub]
    have h2 := Real.cos_sq_add_sin_sq θ₂
    calc (Real.cos θ₂ - 1) * (Real.sin θ₂ * Real.cos θ₃ - Real.cos θ₂ * Real.sin θ₃ - Real.sin θ₃) -
          (Real.sin θ₂ - 0) * (Real.cos θ₂ * Real.cos θ₃ + Real.sin θ₂ * Real.sin θ₃ - Real.cos θ₃)
        = Real.sin θ₃ * (1 - (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2)) := by ring
      _ = 0 := by rw [h2]; ring
  set u := c.toPolygon 2 - c.toPolygon 0
  set v := c.recut02.toPolygon 3 - c.toPolygon 3
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hba_ne
  have hnorm_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  set t : ℝ := ⟪u, v⟫ / ‖u‖ ^ 2
  have ht : v = t • u := by
    have hlag := stdPlaneOrientation.inner_sq_add_areaForm_sq u (v - t • u)
    have hinn : ⟪u, v - t • u⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp only [t]
      field_simp [hnorm_sq]
      ring
    have har : stdPlaneOrientation.areaForm u (v - t • u) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_apply_self, mul_zero,
        sub_zero]
      exact harea
    rw [hinn, har] at hlag
    have hn0 : ‖v - t • u‖ = 0 := by
      have : ‖u‖ ^ 2 * ‖v - t • u‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hnorm_sq
      · exact sq_eq_zero_iff.mp h0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  exact reflection_perpBisector_eq_of_midpoint_of_smul hmid ht

private lemma reflection_perpBisector_similarity {a b p q : EuclideanSpace ℝ (Fin 2)}
    (O : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ : Real.Angle)
    (h : EuclideanGeometry.reflection (AffineSubspace.perpBisector a b) p = q) :
    EuclideanGeometry.reflection
      (AffineSubspace.perpBisector
        (O +ᵥ r • stdPlaneOrientation.rotation θ a)
        (O +ᵥ r • stdPlaneOrientation.rotation θ b))
      (O +ᵥ r • stdPlaneOrientation.rotation θ p) =
      O +ᵥ r • stdPlaneOrientation.rotation θ q := by
  let g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ O).toAffineMap.comp
      ((AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) r).comp
        (stdPlaneOrientation.rotation θ).toAffineIsometryEquiv.toAffineMap)
  have hg : ∀ x : EuclideanSpace ℝ (Fin 2),
      g x = O +ᵥ r • stdPlaneOrientation.rotation θ x := fun x ↦ by
    simp [g, AffineMap.homothety_apply, vadd_eq_add, add_comm]
  rw [← hg a, ← hg b, ← hg p, ← hg q]
  have hm_orig : midpoint ℝ p q ∈ AffineSubspace.perpBisector a b := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    have h1 := EuclideanGeometry.dist_reflection (AffineSubspace.perpBisector a b) a p
    have h2 := EuclideanGeometry.dist_reflection (AffineSubspace.perpBisector a b) b p
    rw [EuclideanGeometry.reflection_perpBisector_left] at h1
    rw [EuclideanGeometry.reflection_perpBisector_right] at h2
    rw [h] at h1 h2
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    have hm_eq : ∀ u v w : EuclideanSpace ℝ (Fin 2),
        dist (midpoint ℝ u v) w ^ 2 =
          2⁻¹ * dist u w ^ 2 + 2⁻¹ * dist v w ^ 2 - 4⁻¹ * dist u v ^ 2 := fun u v w ↦ by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add ℝ,
        invOf_eq_inv]
      have hmid_sub : (2⁻¹ : ℝ) • (u + v) - w = (2⁻¹ : ℝ) • ((u - w) + (v - w)) := by module
      rw [hmid_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_comm v u, real_inner_comm w u,
        real_inner_comm w v]
      ring
    rw [hm_eq p q a, hm_eq p q b, dist_comm p a, dist_comm q a, dist_comm p b, dist_comm q b,
      ← h1, ← h2]
    ring
  have hm_g : midpoint ℝ (g p) (g q) ∈ AffineSubspace.perpBisector (g a) (g b) := by
    rw [← g.map_midpoint, AffineSubspace.mem_perpBisector_iff_dist_eq]
    have hdist : ∀ x y : EuclideanSpace ℝ (Fin 2), dist (g x) (g y) = r * dist x y := fun x y ↦ by
      rw [hg x, hg y, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)),
        dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), vsub_eq_sub, vadd_eq_add, vadd_eq_add,
        add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul,
        Real.norm_of_nonneg (le_of_lt hr), (stdPlaneOrientation.rotation θ).norm_map, vsub_eq_sub]
    rw [hdist, hdist, AffineSubspace.mem_perpBisector_iff_dist_eq.mp hm_orig]
  by_cases hab : b = a
  · rw [hab] at h ⊢
    have h1 : EuclideanGeometry.reflection (AffineSubspace.perpBisector a a) p = p :=
      (EuclideanGeometry.reflection_eq_self_iff p).mpr
        (by rw [AffineSubspace.perpBisector_self]; trivial)
    have h2 : EuclideanGeometry.reflection (AffineSubspace.perpBisector (g a) (g a)) (g p) =
        g p :=
      (EuclideanGeometry.reflection_eq_self_iff (g p)).mpr
        (by rw [AffineSubspace.perpBisector_self]; trivial)
    rw [h1] at h
    rw [h2, h]
  · have har0 : stdPlaneOrientation.areaForm (b - a) (q - p) = 0 := by
      rw [← h]
      exact reflection_perpBisector_sub_self_parallel a b p
    set u := b - a
    set v := q - p
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hab
    have hnorm_sq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
    set t : ℝ := ⟪u, v⟫ / ‖u‖ ^ 2
    have ht : v = t • u := by
      have hlag := stdPlaneOrientation.inner_sq_add_areaForm_sq u (v - t • u)
      have hinn : ⟪u, v - t • u⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        dsimp only [t]; field_simp [hnorm_sq]; ring
      have har' : stdPlaneOrientation.areaForm u (v - t • u) = 0 := by
        rw [map_sub, map_smul, smul_eq_mul, stdPlaneOrientation.areaForm_apply_self, mul_zero,
          sub_zero]
        exact har0
      rw [hinn, har'] at hlag
      have hn0 : ‖v - t • u‖ = 0 := by
        have : ‖u‖ ^ 2 * ‖v - t • u‖ ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 hnorm_sq
        · exact sq_eq_zero_iff.mp h0
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    have ht_g : g q - g p = t • (g b - g a) := by
      rw [hg q, hg p, hg b, hg a]
      simp only [vadd_eq_add, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]
      rw [show q - p = v from rfl, show b - a = u from rfl, ht, map_smul, smul_comm r t]
    exact reflection_perpBisector_eq_of_midpoint_of_smul hm_g ht_g

/-- Under a direct similarity `Q i = O +ᵥ r • rot θ₀ (c.toPolygon i)`, `recutDiag02 Q` corresponds
to `c.recut02.toPolygon` with the same similarity parameters `(O, r, θ₀)`. -/
theorem recutDiag02_repr {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {c : CyclicQuadCoords} {O : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (hr : 0 < r)
    (hrepr : ∀ i : Fin 4,
      Q i = O +ᵥ r • stdPlaneOrientation.rotation (θ₀ : Real.Angle) (c.toPolygon i)) (i : Fin 4) :
    recutDiag02 Q i =
      O +ᵥ r • stdPlaneOrientation.rotation (θ₀ : Real.Angle) (c.recut02.toPolygon i) := by
  fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · simp [recutDiag02_zero, hrepr 0]
  · simp [recutDiag02_one, hrepr 1]
  · simp [recutDiag02_two, hrepr 2]
  · rw [recutDiag02_three, hrepr 0, hrepr 2, hrepr 3]
    exact reflection_perpBisector_similarity O hr (θ₀ : Real.Angle)
      (c_recut02_three_eq_reflection c)

/-- Under a direct similarity `Q i = O +ᵥ r • rot θ₀ (c.toPolygon i)`, `recutDiag13 Q` corresponds
to `c.recut13.toPolygon` with rotated base angle `θ₀ + (c.arc 0 - c.arc 3)`. -/
theorem recutDiag13_repr {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {c : CyclicQuadCoords} {O : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (hr : 0 < r)
    (hrepr : ∀ i : Fin 4,
      Q i = O +ᵥ r • stdPlaneOrientation.rotation (θ₀ : Real.Angle) (c.toPolygon i)) (i : Fin 4) :
    recutDiag13 Q i =
      O +ᵥ r • stdPlaneOrientation.rotation ((θ₀ + (c.arc 0 - c.arc 3) : ℝ) : Real.Angle)
        (c.recut13.toPolygon i) := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  let cRot : CyclicQuadCoords :=
    { arc := ![c.arc 1, c.arc 2, c.arc 3, c.arc 0]
      arc_pos := fun j ↦ by fin_cases j <;> exact c.arc_pos _
      arc_sum := by
        rw [Fin.sum_univ_four]
        change c.arc 1 + c.arc 2 + c.arc 3 + c.arc 0 = 2 * π
        linarith }
  have hcRot_rot : ∀ θ : ℝ, ∀ α : ℝ,
      stdPlaneOrientation.rotation (θ : Real.Angle) !₂[Real.cos α, Real.sin α] =
        !₂[Real.cos (α + θ), Real.sin (α + θ)] := fun θ α ↦ by
    rw [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    have hj : stdPlaneOrientation.rightAngleRotation !₂[Real.cos α, Real.sin α] =
        !₂[-Real.sin α, Real.cos α] := by
      have hj0 : (stdPlaneOrientation.rightAngleRotation !₂[Real.cos α, Real.sin α]) 0 =
          -Real.sin α := by
        have h0 : ⟪stdPlaneOrientation.rightAngleRotation !₂[Real.cos α, Real.sin α], !₂[1, 0]⟫ =
            stdPlaneOrientation.areaForm !₂[Real.cos α, Real.sin α] !₂[1, 0] :=
          stdPlaneOrientation.inner_rightAngleRotation_left _ _
        rw [PiLp.inner_apply, Fin.sum_univ_two, stdPlaneOrientation_areaForm_apply] at h0
        simpa using h0
      have hj1 : (stdPlaneOrientation.rightAngleRotation !₂[Real.cos α, Real.sin α]) 1 =
          Real.cos α := by
        have h1 : ⟪stdPlaneOrientation.rightAngleRotation !₂[Real.cos α, Real.sin α], !₂[0, 1]⟫ =
            stdPlaneOrientation.areaForm !₂[Real.cos α, Real.sin α] !₂[0, 1] :=
          stdPlaneOrientation.inner_rightAngleRotation_left _ _
        rw [PiLp.inner_apply, Fin.sum_univ_two, stdPlaneOrientation_areaForm_apply] at h1
        simpa using h1
      ext k; fin_cases k <;> [exact hj0; exact hj1]
    rw [hj]
    ext k; fin_cases k <;> simp [Real.cos_add, Real.sin_add] <;> ring
  have hvec : ∀ {x y : ℝ}, x = y →
      (!₂[Real.cos x, Real.sin x] : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos y, Real.sin y] :=
    fun h ↦ by rw [h]
  have hvec2pi : ∀ x : ℝ,
      (!₂[Real.cos (x + 2 * π), Real.sin (x + 2 * π)] : EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos x, Real.sin x] := fun x ↦ by
    ext k; fin_cases k <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hcRot0 : cRot.arc 0 = c.arc 1 := rfl
  have hcRot1 : cRot.arc 1 = c.arc 2 := rfl
  have hcRot2 : cRot.arc 2 = c.arc 3 := rfl
  have hcRot3 : cRot.arc 3 = c.arc 0 := rfl
  have hQrot_repr : ∀ j : Fin 4,
      Q.rotate j =
        O +ᵥ r • stdPlaneOrientation.rotation ((θ₀ + c.arc 0 : ℝ) : Real.Angle)
          (cRot.toPolygon j) := by
    intro j
    rw [Polygon.rotate_apply, hrepr (finRotate 4 j), Real.Angle.coe_add,
      ← Orientation.rotation_rotation]
    refine congrArg (fun z ↦ O +ᵥ r • stdPlaneOrientation.rotation (θ₀ : Real.Angle) z) ?_
    fin_cases j <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · rw [show finRotate 4 (0 : Fin 4) = 1 by decide]
      simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_one,
        CyclicQuadCoords.vertexAngle_zero, hcRot_rot, zero_add]
    · rw [show finRotate 4 (1 : Fin 4) = 2 by decide]
      simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_two,
        CyclicQuadCoords.vertexAngle_one, hcRot_rot, hcRot0]
      exact hvec (by ring)
    · rw [show finRotate 4 (2 : Fin 4) = 3 by decide]
      simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_three,
        CyclicQuadCoords.vertexAngle_two, hcRot_rot, hcRot0, hcRot1]
      exact hvec (by ring)
    · rw [show finRotate 4 (3 : Fin 4) = 0 by decide]
      simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_zero,
        CyclicQuadCoords.vertexAngle_three, hcRot_rot, hcRot0, hcRot1, hcRot2]
      rw [show c.arc 1 + c.arc 2 + c.arc 3 + c.arc 0 = 0 + 2 * π by linarith, hvec2pi]
  have hrec := recutDiag02_repr hr hQrot_repr (finRotate 4 (finRotate 4 (finRotate 4 i)))
  change (recutDiag02 Q.rotate).rotate.rotate.rotate i = _
  simp only [Polygon.rotate_apply]
  rw [hrec, Real.Angle.coe_add, Real.Angle.coe_add, ← Orientation.rotation_rotation,
    ← Orientation.rotation_rotation]
  refine congrArg (fun z ↦ O +ᵥ r • stdPlaneOrientation.rotation (θ₀ : Real.Angle) z) ?_
  fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · rw [show finRotate 4 (finRotate 4 (finRotate 4 (0 : Fin 4))) = 3 by decide]
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_three,
      CyclicQuadCoords.vertexAngle_zero, CyclicQuadCoords.recut02_arc_zero,
      CyclicQuadCoords.recut02_arc_one, CyclicQuadCoords.recut02_arc_two, hcRot_rot, hcRot0,
      hcRot1, hcRot3, zero_add]
    rw [show c.arc 1 + c.arc 2 + c.arc 0 + c.arc 0 = (c.arc 0 - c.arc 3) + 2 * π by linarith,
      hvec2pi]
  · rw [show finRotate 4 (finRotate 4 (finRotate 4 (1 : Fin 4))) = 0 by decide]
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_zero,
      CyclicQuadCoords.vertexAngle_one, CyclicQuadCoords.recut13_arc_zero, hcRot_rot, zero_add]
    exact hvec (by ring)
  · rw [show finRotate 4 (finRotate 4 (finRotate 4 (2 : Fin 4))) = 1 by decide]
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_one,
      CyclicQuadCoords.vertexAngle_two, CyclicQuadCoords.recut02_arc_zero,
      CyclicQuadCoords.recut13_arc_zero, CyclicQuadCoords.recut13_arc_one, hcRot_rot, hcRot0]
    exact hvec (by ring)
  · rw [show finRotate 4 (finRotate 4 (finRotate 4 (3 : Fin 4))) = 2 by decide]
    simp only [CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_two,
      CyclicQuadCoords.vertexAngle_three, CyclicQuadCoords.recut02_arc_zero,
      CyclicQuadCoords.recut02_arc_one, CyclicQuadCoords.recut13_arc_zero,
      CyclicQuadCoords.recut13_arc_one, CyclicQuadCoords.recut13_arc_two, hcRot_rot, hcRot0,
      hcRot1]
    exact hvec (by ring)

/-- Diagonal recutting `recutDiag02` preserves `IsConvexCyclicQuad`. -/
theorem IsConvexCyclicQuad.recutDiag02 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) :
    IsConvexCyclicQuad (Papers.arxiv_2201_07743.recutDiag02 Q) := by
  obtain ⟨c, O, r, θ₀, hr, hrepr⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hQ
  exact isConvexCyclicQuad_of_similarity c.recut02.isConvexCyclicQuad_toPolygon O hr
    (θ₀ : Real.Angle) (recutDiag02_repr hr hrepr)

/-- Diagonal recutting `recutDiag13` preserves `IsConvexCyclicQuad`. -/
theorem IsConvexCyclicQuad.recutDiag13 {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) :
    IsConvexCyclicQuad (Papers.arxiv_2201_07743.recutDiag13 Q) := by
  obtain ⟨c, O, r, θ₀, hr, hrepr⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hQ
  exact isConvexCyclicQuad_of_similarity c.recut13.isConvexCyclicQuad_toPolygon O hr
    ((θ₀ + (c.arc 0 - c.arc 3) : ℝ) : Real.Angle) (recutDiag13_repr hr hrepr)

/-- `recutDiag02` preserves `signedArea`. -/
@[simp] theorem signedArea_recutDiag02 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    (recutDiag02 Q).signedArea stdPlaneOrientation = Q.signedArea stdPlaneOrientation := by
  rw [Polygon.signedArea_four_eq_diag, Polygon.signedArea_four_eq_diag]
  simp only [recutDiag02_zero, recutDiag02_one, recutDiag02_two, recutDiag02_three, vsub_eq_sub]
  set r3 := EuclideanGeometry.reflection (AffineSubspace.perpBisector (Q 0) (Q 2)) (Q 3)
  have h0 : stdPlaneOrientation.areaForm (Q 2 - Q 0) (r3 - Q 3) = 0 :=
    reflection_perpBisector_sub_self_parallel (Q 0) (Q 2) (Q 3)
  have hdiff : r3 - Q 1 = (Q 3 - Q 1) + (r3 - Q 3) := by abel
  rw [hdiff, map_add, h0, add_zero]

/-- `recutDiag13` preserves `signedArea`. -/
@[simp] theorem signedArea_recutDiag13 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    (recutDiag13 Q).signedArea stdPlaneOrientation = Q.signedArea stdPlaneOrientation := by
  rw [recutDiag13, Polygon.signedArea_rotate, Polygon.signedArea_rotate,
    Polygon.signedArea_rotate, signedArea_recutDiag02, Polygon.signedArea_rotate]

/-- `recutDiag02` swaps edge lengths `2` and `3` while fixing `0` and `1`, preserving
`brahmaguptaB2`. -/
@[simp] theorem brahmaguptaB2_recutDiag02 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 (recutDiag02 Q) = brahmaguptaB2 Q := by
  set s := AffineSubspace.perpBisector (Q 0) (Q 2)
  have hr0 : EuclideanGeometry.reflection s (Q 0) = Q 2 :=
    EuclideanGeometry.reflection_perpBisector_left (Q 0) (Q 2)
  have hr2 : EuclideanGeometry.reflection s (Q 2) = Q 0 :=
    EuclideanGeometry.reflection_perpBisector_right (Q 2) (Q 0)
  have he0 : (recutDiag02 Q).edgeLength 0 = Q.edgeLength 0 := by
    simp [Polygon.edgeLength_def, finRotate_apply]
  have he1 : (recutDiag02 Q).edgeLength 1 = Q.edgeLength 1 := by
    simp [Polygon.edgeLength_def, finRotate_apply]
  have he2 : (recutDiag02 Q).edgeLength 2 = Q.edgeLength 3 := by
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def, finRotate_apply, finRotate_apply,
      show (2 + 1 : Fin 4) = 3 by decide, show (3 + 1 : Fin 4) = 0 by decide,
      recutDiag02_two, recutDiag02_three]
    calc dist (Q 2) (EuclideanGeometry.reflection s (Q 3))
        = dist (EuclideanGeometry.reflection s (Q 0)) (EuclideanGeometry.reflection s (Q 3)) := by
            rw [hr0]
      _ = dist (Q 0) (Q 3) := (EuclideanGeometry.reflection s).isometry.dist_eq (Q 0) (Q 3)
      _ = dist (Q 3) (Q 0) := dist_comm _ _
  have he3 : (recutDiag02 Q).edgeLength 3 = Q.edgeLength 2 := by
    rw [Polygon.edgeLength_def, Polygon.edgeLength_def, finRotate_apply, finRotate_apply,
      show (3 + 1 : Fin 4) = 0 by decide, show (2 + 1 : Fin 4) = 3 by decide,
      recutDiag02_three, recutDiag02_zero]
    calc dist (EuclideanGeometry.reflection s (Q 3)) (Q 0)
        = dist (EuclideanGeometry.reflection s (Q 3)) (EuclideanGeometry.reflection s (Q 2)) := by
            rw [hr2]
      _ = dist (Q 3) (Q 2) := (EuclideanGeometry.reflection s).isometry.dist_eq (Q 3) (Q 2)
      _ = dist (Q 2) (Q 3) := dist_comm _ _
  have hper : (recutDiag02 Q).semiperimeter = Q.semiperimeter := by
    rw [Polygon.semiperimeter_def, Polygon.semiperimeter_def, Polygon.perimeter_def,
      Polygon.perimeter_def, Fin.sum_univ_four, Fin.sum_univ_four, he0, he1, he2, he3]
    ring
  simp only [brahmaguptaB2_def, Fin.prod_univ_four, hper, he0, he1, he2, he3]
  ring

/-- `recutDiag13` preserves `brahmaguptaB2`. -/
@[simp] theorem brahmaguptaB2_recutDiag13 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaB2 (recutDiag13 Q) = brahmaguptaB2 Q := by
  rw [recutDiag13, brahmaguptaB2_rotate, brahmaguptaB2_rotate, brahmaguptaB2_rotate,
    brahmaguptaB2_recutDiag02, brahmaguptaB2_rotate]

/-- **Recutting preserves `C = A ^ 2 / B ^ 2` (`brahma.tex` line 172)**: `recutDiag02` preserves
`brahmaguptaRatio`. -/
@[simp] theorem brahmaguptaRatio_recutDiag02 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio (recutDiag02 Q) = brahmaguptaRatio Q := by
  rw [brahmaguptaRatio_def, brahmaguptaRatio_def, signedArea_recutDiag02,
    brahmaguptaB2_recutDiag02]

/-- **Recutting preserves `C = A ^ 2 / B ^ 2` (`brahma.tex` line 172)**: `recutDiag13` preserves
`brahmaguptaRatio`. -/
@[simp] theorem brahmaguptaRatio_recutDiag13 (Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    brahmaguptaRatio (recutDiag13 Q) = brahmaguptaRatio Q := by
  rw [brahmaguptaRatio_def, brahmaguptaRatio_def, signedArea_recutDiag13,
    brahmaguptaB2_recutDiag13]

/-! ### Isometric Embedding into $L(\rho, \sigma)$ and Morphing Invariance of $C$ -/

private lemma sin_ratio_morph_zero {a0 a3 t : ℝ} (ha0 : 0 < a0) (ha3 : 0 < a3)
    (hsum : a0 + a3 < 2 * π) (ha0t : 0 < a0 + t) (ha3t : 0 < a3 - t)
    (hratio : Real.sin ((a0 + t) / 2) * Real.sin (a3 / 2) =
      Real.sin (a0 / 2) * Real.sin ((a3 - t) / 2)) : t = 0 := by
  set u1 := (a0 + t) / 2
  set v1 := (a3 - t) / 2
  set u2 := a0 / 2
  set v2 := a3 / 2
  set S := (a0 + a3) / 2
  have hv1_eq : v1 = S - u1 := by dsimp only [u1, v1, S]; ring
  have hv2_eq : v2 = S - u2 := by dsimp only [u2, v2, S]; ring
  have hid : Real.sin u1 * Real.sin v2 - Real.sin u2 * Real.sin v1 =
      Real.sin S * Real.sin (u1 - u2) := by
    rw [hv1_eq, hv2_eq, Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  have hzero : Real.sin S * Real.sin (u1 - u2) = 0 := by
    rw [← hid, hratio, sub_self]
  have hS_pos : 0 < Real.sin S :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp only [S]; linarith) (by dsimp only [S]; linarith)
  have hsin_diff : Real.sin (u1 - u2) = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hS_pos)
  have hdiff_eq : u1 - u2 = t / 2 := by dsimp only [u1, u2]; ring
  rw [hdiff_eq] at hsin_diff
  have hlo : -π < t / 2 := by linarith
  have hhi : t / 2 < π := by linarith
  by_contra ht0
  rcases lt_trichotomy (t / 2) 0 with hneg | hz | hpos
  · have : 0 < Real.sin (-(t / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_neg, hsin_diff, neg_zero] at this
    exact lt_irrefl 0 this
  · exact ht0 (by linarith)
  · have : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi hpos hhi
    linarith

private lemma arrangementQuad_smul (ρ σ k x y : ℝ) (j : Fin 4) :
    arrangementQuad ρ σ (k * x) (k * y) j = k • arrangementQuad ρ σ x y j := by
  fin_cases j <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · rw [arrangementQuad_zero, arrangementQuad_zero]
    ext c; fin_cases c <;> simp <;> ring
  · rw [arrangementQuad_one, arrangementQuad_one]
    ext c; fin_cases c <;> simp <;> ring
  · rw [arrangementQuad_two, arrangementQuad_two]
    ext c; fin_cases c <;> simp <;> ring
  · rw [arrangementQuad_three, arrangementQuad_three]
    ext c; fin_cases c <;> simp <;> ring

/-- **Chamber embedding into `L(ρ, σ)` (`brahma.tex` lines 205--206)**: every convex cyclic
quadrilateral in the normal-form sector `interiorAngle Q 2 < interiorAngle Q 1` and
`interiorAngle Q 1 + interiorAngle Q 2 < π` is directly isometric to
`(arrangementQuad ρ σ x y).reverse` for `ρ = tan ((β - γ) / 2)`, `σ = tan ((β + γ) / 2)`, and a
unique chamber point `(x, y)` with `0 < x`, `ρ * x < y < σ * x`. -/
theorem exists_chamber_isometry_of_normForm {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q)
    (h21 : interiorAngle Q 2 < interiorAngle Q 1)
    (h12 : interiorAngle Q 1 + interiorAngle Q 2 < π) :
    let ρ := Real.tan ((interiorAngle Q 1 - interiorAngle Q 2) / 2)
    let σ := Real.tan ((interiorAngle Q 1 + interiorAngle Q 2) / 2)
    0 < ρ ∧ ρ < σ ∧ ∃ (x y : ℝ), 0 < x ∧ ρ * x < y ∧ y < σ * x ∧
      ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        Q = (arrangementQuad ρ σ x y).reverse.map f := by
  intro ρ σ
  have hγ_pos : 0 < interiorAngle Q 2 := (interiorAngle_mem_Ioo hQ.isStrictlyPosConvex 2).1
  have hβ_lt : interiorAngle Q 1 < π := (interiorAngle_mem_Ioo hQ.isStrictlyPosConvex 1).2
  set θρ := (interiorAngle Q 1 - interiorAngle Q 2) / 2
  set θσ := (interiorAngle Q 1 + interiorAngle Q 2) / 2
  have hθρ_pos : 0 < θρ := by dsimp only [θρ]; linarith
  have hθρ_lt_θσ : θρ < θσ := by dsimp only [θρ, θσ]; linarith
  have hθσ_lt : θσ < π / 2 := by dsimp only [θσ]; linarith
  have hρ_pos : 0 < ρ := Real.tan_pos_of_pos_of_lt_pi_div_two hθρ_pos (by linarith)
  have hρ_lt_σ : ρ < σ :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hθσ_lt⟩ hθρ_lt_θσ
  have harctan_ρ : Real.arctan ρ = θρ :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)
  have harctan_σ : Real.arctan σ = θσ :=
    Real.arctan_tan (by linarith [Real.pi_pos]) hθσ_lt
  have hσ_pos : 0 < σ := lt_trans hρ_pos hρ_lt_σ
  have hden_pos : 0 < σ ^ 2 - ρ ^ 2 := by nlinarith
  have hne_sq : σ ^ 2 ≠ ρ ^ 2 := sub_ne_zero.mp (ne_of_gt hden_pos)
  set Ca := 2 * σ * Real.sqrt (1 + ρ ^ 2) / (σ ^ 2 - ρ ^ 2)
  set Cb := 2 * ρ * Real.sqrt (1 + σ ^ 2) / (σ ^ 2 - ρ ^ 2)
  have hCa_pos : 0 < Ca := by positivity
  have hCb_pos : 0 < Cb := by positivity
  have he0_pos : 0 < Q.edgeLength 0 :=
    (Polygon.edgeLength_pos_iff Q 0).mpr (hQ.hasNondegenerateEdges 0)
  have he3_pos : 0 < Q.edgeLength 3 :=
    (Polygon.edgeLength_pos_iff Q 3).mpr (hQ.hasNondegenerateEdges 3)
  set lam := (Q.edgeLength 3 / Q.edgeLength 0) * (Cb / Ca)
  have hlam_pos : 0 < lam := by positivity
  set y₀ := (ρ + lam * σ) / (1 + lam)
  have hy₀_lo : ρ * 1 < y₀ := by
    rw [mul_one]
    have hdiff : y₀ - ρ = lam * (σ - ρ) / (1 + lam) := by
      dsimp only [y₀]; field_simp [show (1 + lam : ℝ) ≠ 0 by positivity]; ring
    linarith [show 0 < lam * (σ - ρ) / (1 + lam) by positivity]
  have hy₀_hi : y₀ < σ * 1 := by
    rw [mul_one]
    have hdiff : σ - y₀ = (σ - ρ) / (1 + lam) := by
      dsimp only [y₀]; field_simp [show (1 + lam : ℝ) ≠ 0 by positivity]; ring
    linarith [show 0 < (σ - ρ) / (1 + lam) by positivity]
  set Q₁ := (arrangementQuad ρ σ 1 y₀).reverse
  have hQ₁ : IsConvexCyclicQuad Q₁ :=
    isConvexCyclicQuad_arrangementQuad_reverse hρ_pos hρ_lt_σ one_pos hy₀_lo hy₀_hi
  obtain ⟨c, O, r, θ₀, hr, hrepr⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hQ
  obtain ⟨c₁, O₁, r₁, θ₁, hr₁, hrepr₁⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hQ₁
  have hc_ang : ∀ i : Fin 4, interiorAngle c.toPolygon i = interiorAngle Q i := fun i ↦
    (interiorAngle_of_similarity c.isConvexCyclicQuad_toPolygon hQ O hr
      (θ₀ : Real.Angle) hrepr i).symm
  have hc₁_ang : ∀ i : Fin 4, interiorAngle c₁.toPolygon i = interiorAngle Q₁ i := fun i ↦
    (interiorAngle_of_similarity c₁.isConvexCyclicQuad_toPolygon hQ₁ O₁ hr₁
      (θ₁ : Real.Angle) hrepr₁ i).symm
  obtain ⟨ha0, ha1, ha2, ha3⟩ :=
    interiorAngle_arrangementQuad_reverse hρ_pos hρ_lt_σ one_pos hy₀_lo hy₀_hi
  have hQ₁_ang : ∀ i : Fin 4, interiorAngle Q₁ i = interiorAngle Q i := by
    intro i
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue, Q₁]
    · rw [ha0, harctan_ρ, harctan_σ]
      have h02 := hQ.interiorAngle_zero_add_two
      dsimp only [θρ, θσ]; linarith
    · rw [ha1, harctan_ρ, harctan_σ]
      dsimp only [θρ, θσ]; ring
    · rw [ha2, harctan_ρ, harctan_σ]
      dsimp only [θρ, θσ]; ring
    · rw [ha3, harctan_ρ, harctan_σ]
      have h13 := hQ.interiorAngle_one_add_three
      dsimp only [θρ, θσ]; linarith
  have hang_eq : ∀ i : Fin 4, interiorAngle c₁.toPolygon i = interiorAngle c.toPolygon i :=
    fun i ↦ (hc₁_ang i).trans ((hQ₁_ang i).trans (hc_ang i).symm)
  obtain ⟨t, ht0, ht1, ht2, ht3, hc₁_morph⟩ := CyclicQuadCoords.eq_morph_of_interiorAngle_eq hang_eq
  obtain ⟨_, ea, _, _, eb⟩ := signedSides_pos_of_chamber hρ_pos hρ_lt_σ one_pos hy₀_lo hy₀_hi
  have hQ₁_len0 : Q₁.edgeLength 0 = Cb * (σ - y₀) := by
    have hrev : Q₁.edgeLength 0 = (arrangementQuad ρ σ 1 y₀).edgeLength 3 := by
      simp only [Q₁, Polygon.edgeLength_reverse]
      rw [show (-(finRotate 4 (0 : Fin 4)) : Fin 4) = 3 by decide]
    rw [hrev, ← eb, signedSideB_eq hne_sq, mul_one]
  have hQ₁_len3 : Q₁.edgeLength 3 = Ca * (y₀ - ρ) := by
    have hrev : Q₁.edgeLength 3 = (arrangementQuad ρ σ 1 y₀).edgeLength 0 := by
      simp [Q₁, Polygon.edgeLength_reverse]
    rw [hrev, ← ea, signedSideA_eq hne_sq, mul_one]
  have hratio_Q₁ : Q₁.edgeLength 3 / Q₁.edgeLength 0 = Q.edgeLength 3 / Q.edgeLength 0 := by
    rw [hQ₁_len3, hQ₁_len0]
    have h1 : (1 + lam : ℝ) ≠ 0 := by positivity
    have h2 : σ - ρ ≠ 0 := ne_of_gt (sub_pos.mpr hρ_lt_σ)
    have hnum : y₀ - ρ = lam * (σ - ρ) / (1 + lam) := by
      dsimp only [y₀]; field_simp [h1]; ring
    have hden' : σ - y₀ = (σ - ρ) / (1 + lam) := by
      dsimp only [y₀]; field_simp [h1]; ring
    have hy_ratio : (y₀ - ρ) / (σ - y₀) = lam := by
      rw [hnum, hden']
      field_simp [h1, h2]
    calc (Ca * (y₀ - ρ)) / (Cb * (σ - y₀))
        = (Ca / Cb) * ((y₀ - ρ) / (σ - y₀)) := (div_mul_div_comm Ca Cb (y₀ - ρ) (σ - y₀)).symm
      _ = (Ca / Cb) * lam := by rw [hy_ratio]
      _ = Q.edgeLength 3 / Q.edgeLength 0 := by
            dsimp only [lam]
            field_simp [ne_of_gt hCa_pos, ne_of_gt hCb_pos, ne_of_gt he0_pos]
  have hc_len0 : Q.edgeLength 0 = r * (2 * Real.sin (c.arc 0 / 2)) := by
    rw [edgeLength_of_similarity O hr (θ₀ : Real.Angle) hrepr 0, c.edgeLength_toPolygon 0]
  have hc_len3 : Q.edgeLength 3 = r * (2 * Real.sin (c.arc 3 / 2)) := by
    rw [edgeLength_of_similarity O hr (θ₀ : Real.Angle) hrepr 3, c.edgeLength_toPolygon 3]
  have hc₁_len0 : Q₁.edgeLength 0 = r₁ * (2 * Real.sin ((c.arc 0 + t) / 2)) := by
    rw [edgeLength_of_similarity O₁ hr₁ (θ₁ : Real.Angle) hrepr₁ 0, c₁.edgeLength_toPolygon 0,
      hc₁_morph, CyclicQuadCoords.morph_arc_zero]
  have hc₁_len3 : Q₁.edgeLength 3 = r₁ * (2 * Real.sin ((c.arc 3 - t) / 2)) := by
    rw [edgeLength_of_similarity O₁ hr₁ (θ₁ : Real.Angle) hrepr₁ 3, c₁.edgeLength_toPolygon 3,
      hc₁_morph, CyclicQuadCoords.morph_arc_three]
  have hQ₁_l0_pos : 0 < Q₁.edgeLength 0 :=
    (Polygon.edgeLength_pos_iff Q₁ 0).mpr (hQ₁.hasNondegenerateEdges 0)
  have hratio_sin : Real.sin ((c.arc 0 + t) / 2) * Real.sin (c.arc 3 / 2) =
      Real.sin (c.arc 0 / 2) * Real.sin ((c.arc 3 - t) / 2) := by
    have hdiv : Q₁.edgeLength 3 * Q.edgeLength 0 = Q.edgeLength 3 * Q₁.edgeLength 0 :=
      (div_eq_div_iff (ne_of_gt hQ₁_l0_pos) (ne_of_gt he0_pos)).mp hratio_Q₁
    rw [hc₁_len3, hc_len0, hc_len3, hc₁_len0] at hdiv
    have hrr : 4 * r₁ * r ≠ 0 := by positivity
    apply mul_left_cancel₀ hrr
    linarith
  have hsum_c : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  have ht_zero : t = 0 :=
    sin_ratio_morph_zero (c.arc_pos 0) (c.arc_pos 3) (by linarith [c.arc_pos 1, c.arc_pos 2])
      ht0 ht3 hratio_sin
  have hc₁_eq_c : c₁ = c := by
    rw [hc₁_morph]
    ext i
    fin_cases i <;> simp [ht_zero]
  set k := r / r₁
  have hk_pos : 0 < k := div_pos hr hr₁
  refine ⟨hρ_pos, hρ_lt_σ, k, k * y₀, hk_pos, ?_, ?_, ?_⟩
  · calc ρ * k = k * (ρ * 1) := by ring
      _ < k * y₀ := mul_lt_mul_of_pos_left hy₀_lo hk_pos
  · calc k * y₀ < k * (σ * 1) := mul_lt_mul_of_pos_left hy₀_hi hk_pos
      _ = σ * k := by ring
  · let f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((AffineIsometryEquiv.vaddConst ℝ (-(k • O₁))).trans
        ((stdPlaneOrientation.rotation ((θ₀ - θ₁ : ℝ) : Real.Angle)).toAffineIsometryEquiv)).trans
        (AffineIsometryEquiv.vaddConst ℝ O)
    refine ⟨f, ?_⟩
    have hscale_pt : ∀ j : Fin 4,
        arrangementQuad ρ σ k (k * y₀) j = k • arrangementQuad ρ σ 1 y₀ j := fun j ↦ by
      simpa [mul_one] using arrangementQuad_smul ρ σ k 1 y₀ j
    have hscale : ∀ i : Fin 4, (arrangementQuad ρ σ k (k * y₀)).reverse i = k • Q₁ i := fun i ↦ by
      simp only [Q₁, Polygon.reverse_apply, hscale_pt]
    ext i : 1
    rw [Polygon.map_apply, hscale i, hrepr₁ i, hc₁_eq_c, hrepr i]
    have hf_app : ∀ x : EuclideanSpace ℝ (Fin 2),
        f x = O + stdPlaneOrientation.rotation ((θ₀ - θ₁ : ℝ) : Real.Angle) (x - k • O₁) := by
      intro x
      simp [f, vadd_eq_add, sub_eq_add_neg, add_comm]
    rw [hf_app, vadd_eq_add, vadd_eq_add, smul_add, add_sub_cancel_left, smul_smul,
      show k * r₁ = r by dsimp only [k]; field_simp [ne_of_gt hr₁],
      map_smul, Real.Angle.coe_sub, Orientation.rotation_rotation, sub_add_cancel]

private lemma brahmaguptaRatio_eq_of_normForm_morphs
    {Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hm : AreMorphs Q Q')
    (h21 : interiorAngle Q 2 < interiorAngle Q 1)
    (h12 : interiorAngle Q 1 + interiorAngle Q 2 < π) :
    brahmaguptaRatio Q = brahmaguptaRatio Q' := by
  have h21' : interiorAngle Q' 2 < interiorAngle Q' 1 := by
    rw [← hm.2.2 1, ← hm.2.2 2]; exact h21
  have h12' : interiorAngle Q' 1 + interiorAngle Q' 2 < π := by
    rw [← hm.2.2 1, ← hm.2.2 2]; exact h12
  obtain ⟨hρ, hρσ, x, y, hx, hlo, hhi, f, hf⟩ :=
    exists_chamber_isometry_of_normForm hm.1 h21 h12
  obtain ⟨_, _, x', y', hx', hlo', hhi', f', hf'⟩ :=
    exists_chamber_isometry_of_normForm hm.2.1 h21' h12'
  have hlo'' : Real.tan ((interiorAngle Q 1 - interiorAngle Q 2) / 2) * x' < y' := by
    rw [hm.2.2 1, hm.2.2 2]; exact hlo'
  have hhi'' : y' < Real.tan ((interiorAngle Q 1 + interiorAngle Q 2) / 2) * x' := by
    rw [hm.2.2 1, hm.2.2 2]; exact hhi'
  have hQ : brahmaguptaRatio Q =
      brahmaguptaRatio
        (arrangementQuad (Real.tan ((interiorAngle Q 1 - interiorAngle Q 2) / 2))
          (Real.tan ((interiorAngle Q 1 + interiorAngle Q 2) / 2)) x y).reverse := by
    conv_lhs => rw [hf]
    exact brahmaguptaRatio_map_affineIsometry f _
  have hQ' : brahmaguptaRatio Q' =
      brahmaguptaRatio
        (arrangementQuad (Real.tan ((interiorAngle Q 1 - interiorAngle Q 2) / 2))
          (Real.tan ((interiorAngle Q 1 + interiorAngle Q 2) / 2)) x' y').reverse := by
    conv_lhs => rw [hf', ← hm.2.2 1, ← hm.2.2 2]
    exact brahmaguptaRatio_map_affineIsometry f' _
  rw [hQ, hQ']
  exact brahmaguptaRatio_arrangementQuad_reverse_const hρ hρσ hx hlo hhi hx' hlo'' hhi''

/-- **Morphing invariance of `C = A ^ 2 / B ^ 2` for generic quads (`brahma.tex` lines 204--206)**:
via the 4-case dihedral normal form `(id, .rotate.rotate, (·.map reflX).reverse.rotate,
(·.map reflX).reverse.rotate.rotate.rotate)`, any generic convex cyclic quadrilateral and all of
its morphs lie in a common `L(ρ, σ)` and have the same `brahmaguptaRatio`. -/
theorem brahmaguptaRatio_eq_of_areMorphs_generic
    {Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hg : IsGenericCyclicQuad Q) (hm : AreMorphs Q Q') :
    brahmaguptaRatio Q = brahmaguptaRatio Q' := by
  have h02 : interiorAngle Q 0 + interiorAngle Q 2 = π := hm.1.interiorAngle_zero_add_two
  have h13 : interiorAngle Q 1 + interiorAngle Q 3 = π := hm.1.interiorAngle_one_add_three
  have hne_bc : interiorAngle Q 2 ≠ interiorAngle Q 1 := by
    intro h
    apply hg.2.1
    linarith
  have hne_pi : interiorAngle Q 1 + interiorAngle Q 2 ≠ π := hg.2.2
  rcases lt_or_gt_of_ne hne_bc with h21 | h12 <;> rcases lt_or_gt_of_ne hne_pi with hlt | hgt
  · exact brahmaguptaRatio_eq_of_normForm_morphs hm h21 hlt
  · set R := (Q.map reflX).reverse.rotate.rotate.rotate
    set R' := (Q'.map reflX).reverse.rotate.rotate.rotate
    have hR : IsConvexCyclicQuad R :=
      (isConvexCyclicQuad_map_reflX_reverse hm.1).rotate.rotate.rotate
    have hR' : IsConvexCyclicQuad R' :=
      (isConvexCyclicQuad_map_reflX_reverse hm.2.1).rotate.rotate.rotate
    have hRa : ∀ i : Fin 4, interiorAngle R i = interiorAngle Q (-(i + 3)) := fun i ↦ by
      simp only [R, interiorAngle_rotate, finRotate_apply]
      rw [interiorAngle_map_reflX_reverse hm.1]
      congr 1; fin_cases i <;> decide
    have hRa' : ∀ i : Fin 4, interiorAngle R' i = interiorAngle Q' (-(i + 3)) := fun i ↦ by
      simp only [R', interiorAngle_rotate, finRotate_apply]
      rw [interiorAngle_map_reflX_reverse hm.2.1]
      congr 1; fin_cases i <;> decide
    have hmR : AreMorphs R R' := ⟨hR, hR', fun i ↦ by rw [hRa i, hRa' i, hm.2.2]⟩
    have hR1 : interiorAngle R 1 = interiorAngle Q 0 := by rw [hRa 1]; congr 1
    have hR2 : interiorAngle R 2 = interiorAngle Q 3 := by rw [hRa 2]; congr 1
    have hRatio := brahmaguptaRatio_eq_of_normForm_morphs hmR
      (by rw [hR1, hR2]; linarith) (by rw [hR1, hR2]; linarith)
    simpa only [R, R', brahmaguptaRatio_rotate, brahmaguptaRatio_reverse,
      brahmaguptaRatio_map_affineIsometry] using hRatio
  · set R := (Q.map reflX).reverse.rotate
    set R' := (Q'.map reflX).reverse.rotate
    have hR : IsConvexCyclicQuad R := (isConvexCyclicQuad_map_reflX_reverse hm.1).rotate
    have hR' : IsConvexCyclicQuad R' := (isConvexCyclicQuad_map_reflX_reverse hm.2.1).rotate
    have hRa : ∀ i : Fin 4, interiorAngle R i = interiorAngle Q (-(i + 1)) := fun i ↦ by
      simp only [R, interiorAngle_rotate, finRotate_apply]
      rw [interiorAngle_map_reflX_reverse hm.1]
    have hRa' : ∀ i : Fin 4, interiorAngle R' i = interiorAngle Q' (-(i + 1)) := fun i ↦ by
      simp only [R', interiorAngle_rotate, finRotate_apply]
      rw [interiorAngle_map_reflX_reverse hm.2.1]
    have hmR : AreMorphs R R' := ⟨hR, hR', fun i ↦ by rw [hRa i, hRa' i, hm.2.2]⟩
    have hR1 : interiorAngle R 1 = interiorAngle Q 2 := by rw [hRa 1]; congr 1
    have hR2 : interiorAngle R 2 = interiorAngle Q 1 := by rw [hRa 2]; congr 1
    have hRatio := brahmaguptaRatio_eq_of_normForm_morphs hmR
      (by rw [hR1, hR2]; exact h12) (by rw [hR1, hR2]; linarith)
    simpa only [R, R', brahmaguptaRatio_rotate, brahmaguptaRatio_reverse,
      brahmaguptaRatio_map_affineIsometry] using hRatio
  · set R := Q.rotate.rotate
    set R' := Q'.rotate.rotate
    have hR : IsConvexCyclicQuad R := hm.1.rotate.rotate
    have hR' : IsConvexCyclicQuad R' := hm.2.1.rotate.rotate
    have hRa : ∀ i : Fin 4, interiorAngle R i = interiorAngle Q (i + 2) := fun i ↦ by
      simp only [R, interiorAngle_rotate, finRotate_apply]; congr 1; fin_cases i <;> decide
    have hRa' : ∀ i : Fin 4, interiorAngle R' i = interiorAngle Q' (i + 2) := fun i ↦ by
      simp only [R', interiorAngle_rotate, finRotate_apply]; congr 1; fin_cases i <;> decide
    have hmR : AreMorphs R R' := ⟨hR, hR', fun i ↦ by rw [hRa i, hRa' i, hm.2.2]⟩
    have hR1 : interiorAngle R 1 = interiorAngle Q 3 := by rw [hRa 1]; congr 1
    have hR2 : interiorAngle R 2 = interiorAngle Q 0 := by rw [hRa 2]; congr 1
    have hRatio := brahmaguptaRatio_eq_of_normForm_morphs hmR
      (by rw [hR1, hR2]; linarith) (by rw [hR1, hR2]; linarith)
    simpa only [R, R', brahmaguptaRatio_rotate] using hRatio

/-- **Full morphing invariance of `C = A ^ 2 / B ^ 2` (`brahma.tex` lines 173, 204--206)**:
any two morphs `Q` and `Q'` (generic or special, such as rectangles or trapezoids) have equal
`brahmaguptaRatio`, extended from the generic case by continuity and density. -/
theorem brahmaguptaRatio_eq_of_areMorphs {Q Q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hm : AreMorphs Q Q') : brahmaguptaRatio Q = brahmaguptaRatio Q' := by
  obtain ⟨c, O, r, θ₀, hr, hrepr⟩ := CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hm.1
  obtain ⟨c', O', r', θ₀', hr', hrepr'⟩ :=
    CyclicQuadCoords.exists_coords_of_isConvexCyclicQuad hm.2.1
  have hc_ang : ∀ i : Fin 4, interiorAngle c.toPolygon i = interiorAngle Q i := fun i ↦
    (interiorAngle_of_similarity c.isConvexCyclicQuad_toPolygon hm.1 O hr
      (θ₀ : Real.Angle) hrepr i).symm
  have hc'_ang : ∀ i : Fin 4, interiorAngle c'.toPolygon i = interiorAngle Q' i := fun i ↦
    (interiorAngle_of_similarity c'.isConvexCyclicQuad_toPolygon hm.2.1 O' hr'
      (θ₀' : Real.Angle) hrepr' i).symm
  have hang : ∀ i : Fin 4, interiorAngle c'.toPolygon i = interiorAngle c.toPolygon i :=
    fun i ↦ (hc'_ang i).trans ((hm.2.2 i).symm.trans (hc_ang i).symm)
  obtain ⟨t, ht0, ht1, ht2, ht3, hc'_eq⟩ := CyclicQuadCoords.eq_morph_of_interiorAngle_eq hang
  rw [CyclicQuadCoords.brahmaguptaRatio_eq_of_coords_repr hr hrepr,
    CyclicQuadCoords.brahmaguptaRatio_eq_of_coords_repr hr' hrepr', hc'_eq]
  set cm := c.morph ht0 ht1 ht2 ht3
  let b : Fin 4 → ℝ := ![1, -1, 0, 0]
  have hb_sum : ∑ i : Fin 4, b i = 0 := by simp [b, Fin.sum_univ_four]
  let Fc : ℝ → ℝ := fun δ ↦
    if h : ∀ i : Fin 4, 0 < c.arc i + δ * b i then
      brahmaguptaRatio (CyclicQuadCoords.mk (fun i ↦ c.arc i + δ * b i) h (by
        rw [Finset.sum_add_distrib, c.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero,
          add_zero])).toPolygon
    else 0
  let Fm : ℝ → ℝ := fun δ ↦
    if h : ∀ i : Fin 4, 0 < cm.arc i + δ * b i then
      brahmaguptaRatio (CyclicQuadCoords.mk (fun i ↦ cm.arc i + δ * b i) h (by
        rw [Finset.sum_add_distrib, cm.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero,
          add_zero])).toPolygon
    else 0
  have hFc_cont : ContinuousAt Fc 0 :=
    continuousAt_brahmaguptaRatio_arcPath c.arc b c.arc_pos c.arc_sum hb_sum
  have hFm_cont : ContinuousAt Fm 0 :=
    continuousAt_brahmaguptaRatio_arcPath cm.arc b cm.arc_pos cm.arc_sum hb_sum
  have hFc0 : Fc 0 = brahmaguptaRatio c.toPolygon := by
    have hp : ∀ i : Fin 4, 0 < c.arc i + 0 * b i := fun i ↦ by simpa using c.arc_pos i
    dsimp only [Fc]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    congr 2; ext i; simp
  have hFm0 : Fm 0 = brahmaguptaRatio cm.toPolygon := by
    have hp : ∀ i : Fin 4, 0 < cm.arc i + 0 * b i := fun i ↦ by simpa using cm.arc_pos i
    dsimp only [Fm]
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    congr 2; ext i; simp
  by_contra hne
  set η := |Fc 0 - Fm 0| / 2
  have hη : 0 < η := by
    rw [← hFc0, ← hFm0] at hne
    exact div_pos (abs_sub_pos.mpr hne) two_pos
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.continuousAt_iff.mp hFc_cont η hη
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.continuousAt_iff.mp hFm_cont η hη
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨δ, hδ0, hδε, hc_pos, hm_pos, h02, h13, _, _, h0', h1', h2', h3', hm_eq⟩ :=
    exists_generic_approx_morph c ht0 ht1 ht2 ht3 hε
  have hδ1 : dist δ 0 < ε₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_lt_of_le hδε (min_le_left _ _)
  have hδ2 : dist δ 0 < ε₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_lt_of_le hδε (min_le_right _ _)
  have hclose1 : |Fc δ - Fc 0| < η := by simpa [Real.dist_eq] using hball₁ hδ1
  have hclose2 : |Fm δ - Fm 0| < η := by simpa [Real.dist_eq] using hball₂ hδ2
  let c' : CyclicQuadCoords :=
    ⟨fun i ↦ c.arc i + δ * b i, hc_pos, by
      rw [Finset.sum_add_distrib, c.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero, add_zero]⟩
  let cm' : CyclicQuadCoords :=
    ⟨fun i ↦ cm.arc i + δ * b i, hm_pos, by
      rw [Finset.sum_add_distrib, cm.arc_sum, ← Finset.mul_sum, hb_sum, mul_zero, add_zero]⟩
  have hFcδ : Fc δ = brahmaguptaRatio c'.toPolygon := by
    dsimp only [Fc]
    rw [dite_eq_left_of_eq_true (eq_true hc_pos)]
  have hFmδ : Fm δ = brahmaguptaRatio cm'.toPolygon := by
    dsimp only [Fm]
    rw [dite_eq_left_of_eq_true (eq_true hm_pos)]
  have hgen : IsGenericCyclicQuad c'.toPolygon :=
    (isGenericCyclicQuad_toPolygon_iff c').mpr ⟨h02, h13⟩
  have hmorph : AreMorphs c'.toPolygon cm'.toPolygon := by
    refine ⟨c'.isConvexCyclicQuad_toPolygon, cm'.isConvexCyclicQuad_toPolygon, fun i ↦ ?_⟩
    have hm_eq' : cm' = c'.morph h0' h1' h2' h3' := hm_eq
    rw [hm_eq']
    exact (CyclicQuadCoords.interiorAngle_morph c' h0' h1' h2' h3' i).symm
  have hFcFm : Fc δ = Fm δ := by
    rw [hFcδ, hFmδ]
    exact brahmaguptaRatio_eq_of_areMorphs_generic hgen hmorph
  have htri : |Fc 0 - Fm 0| ≤ |Fc 0 - Fc δ| + |Fm δ - Fm 0| := by
    rw [hFcFm]
    exact abs_sub_le (Fc 0) (Fm δ) (Fm 0)
  rw [abs_sub_comm (Fc 0) (Fc δ)] at htri
  dsimp only [η] at hclose1 hclose2
  linarith

end Papers.arxiv_2201_07743
