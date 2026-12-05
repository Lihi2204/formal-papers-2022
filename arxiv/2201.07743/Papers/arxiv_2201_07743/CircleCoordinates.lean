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

public import Papers.arxiv_2201_07743.CyclicQuad

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Circle-Arc Coordinates, 7-Step Local Reachability, and Hopf Foliations

This module parametrizes convex cyclic quadrilaterals (up to Euclidean similarity) by their four
positive central circle-arc angles `(a₀, a₁, a₂, a₃)` summing to `2 * π`, formalizing the
global topological, foliated, and continuity arguments of Richard Evan Schwartz's *Conway's
Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v1`, `brahma.tex` lines 166--178,
205--206, 291--312, and 319--328):

* **Canonical circle-arc coordinates (`CyclicQuadCoords`)**: four strictly positive arc lengths
  `arc : Fin 4 → ℝ` summing to `2 * π`, realizing `c.toPolygon` on the unit circle with edge
  lengths `2 * sin (arc i / 2)` and interior angles `(arc 1 + arc 2) / 2`, etc. Every
  `IsConvexCyclicQuad Q` is positively homothetic and directly isometric to `c.toPolygon` for a
  `CyclicQuadCoords` `c`.
* **Morphing, recutting, and Hopf foliations**: morphing shifts `(a₀, a₁, a₂, a₃)` by
  `(t, -t, t, -t)` (fixing all interior angles), `recut02` swaps `(a₂, a₃)`, and `recut13` swaps
  `(a₀, a₃)`. The two codimension-`1` foliations (`brahma.tex` lines 306--312) consist of quads
  sharing opposite interior angles `(α, γ)` (closed under `recut13` and `morph`) and sharing
  `(β, δ)` (closed under `recut02` and `morph`).
* **7-step local reachability & global path to a square (`brahma.tex` lines 173--178, 319--328)**:
  any `c'` within `minᵢ (c.arc i) / 6` of `c` is reachable from `c` by the explicit 7-step chain
  `recut02 → morph → recut02 → recut13 → morph → recut13 → morph`, walking alternately along the
  two Hopf foliations. Subdividing the straight-line segment in the open simplex reaches
  `CyclicQuadCoords.square` (and any `c'`) in finitely many steps.
* **Continuity and density of generic quadrilaterals**: `c ↦ brahmaguptaRatio c.toPolygon` is
  continuous on the open simplex, and every pair `(c, c.morph t)` is approximated arbitrarily
  closely by generic pairs (`arc 0 ≠ arc 2 ∧ arc 1 ≠ arc 3`).

## Main declarations

* `Papers.arxiv_2201_07743.CyclicQuadCoords`: positive circle-arc parametrization
  `(a₀, a₁, a₂, a₃)`.
* `Papers.arxiv_2201_07743.CyclicQuadCoords.isConvexCyclicQuad_toPolygon`: every `c.toPolygon`
  is a convex cyclic quadrilateral.
* `Papers.arxiv_2201_07743.exists_coords_of_isConvexCyclicQuad`: every convex cyclic
  quadrilateral is similar to `c.toPolygon`.
* `Papers.arxiv_2201_07743.CoordsReachable`: finite reachability by morphs and recuts.
* `Papers.arxiv_2201_07743.coordsReachable_of_close`: 7-step local open-ball reachability.
* `Papers.arxiv_2201_07743.coordsReachable_all`,
  `Papers.arxiv_2201_07743.coordsReachable_square`: global connectedness by morphs and recuts.
* `Papers.arxiv_2201_07743.exists_generic_approx_morph`: density of generic morph pairs.

## Source correspondence

* `brahma.tex` lines 166--178, 205--206, 291--312, 319--328:
  `CyclicQuadCoords`, `CyclicQuadCoords.toPolygon`, `CyclicQuadCoords.isConvexCyclicQuad_toPolygon`,
  `CyclicQuadCoords.edgeLength_toPolygon`, `CyclicQuadCoords.interiorAngle_toPolygon`,
  `exists_coords_of_isConvexCyclicQuad`, `CyclicQuadCoords.morph`, `CyclicQuadCoords.recut02`,
  `CyclicQuadCoords.recut13`, `CoordsReachable`, `coordsReachable_of_close`,
  `coordsReachable_all`, `coordsReachable_square`, `exists_generic_approx_morph`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry
open scoped Real Topology

namespace Papers.arxiv_2201_07743

/-! ### Circle-Arc Coordinates and Unit-Circle Realization -/

/-- Positive central circle-arc coordinates `(a₀, a₁, a₂, a₃)` summing to `2 * π` for a convex
cyclic quadrilateral modulo similarity. -/
@[ext]
structure CyclicQuadCoords where
  /-- The four positive central arc angles subtended by consecutive edges. -/
  arc : Fin 4 → ℝ
  /-- Strict positivity of each central arc angle. -/
  arc_pos : ∀ i : Fin 4, 0 < arc i
  /-- The four central arc angles sum to `2 * π`. -/
  arc_sum : ∑ i : Fin 4, arc i = 2 * π

namespace CyclicQuadCoords

/-- The unit square in circle-arc coordinates `(π / 2, π / 2, π / 2, π / 2)`. -/
noncomputable def square : CyclicQuadCoords where
  arc := fun _ ↦ π / 2
  arc_pos _ := by positivity
  arc_sum := by simp; ring

/-- Cumulative circle angle of vertex `i : Fin 4`, starting at `0`. -/
noncomputable def vertexAngle (c : CyclicQuadCoords) (i : Fin 4) : ℝ :=
  ![0, c.arc 0, c.arc 0 + c.arc 1, c.arc 0 + c.arc 1 + c.arc 2] i

/-- Definitional unfolding of `CyclicQuadCoords.vertexAngle`. -/
theorem vertexAngle_def (c : CyclicQuadCoords) (i : Fin 4) :
    c.vertexAngle i = ![0, c.arc 0, c.arc 0 + c.arc 1, c.arc 0 + c.arc 1 + c.arc 2] i := by
  rfl

@[simp] theorem vertexAngle_zero (c : CyclicQuadCoords) : c.vertexAngle 0 = 0 := by rfl
@[simp] theorem vertexAngle_one (c : CyclicQuadCoords) : c.vertexAngle 1 = c.arc 0 := by rfl
@[simp] theorem vertexAngle_two (c : CyclicQuadCoords) :
    c.vertexAngle 2 = c.arc 0 + c.arc 1 := by rfl
@[simp] theorem vertexAngle_three (c : CyclicQuadCoords) :
    c.vertexAngle 3 = c.arc 0 + c.arc 1 + c.arc 2 := by rfl

/-- Unit-circle `4`-gon realizing `c : CyclicQuadCoords`. -/
noncomputable def toPolygon (c : CyclicQuadCoords) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨fun i ↦ !₂[Real.cos (c.vertexAngle i), Real.sin (c.vertexAngle i)]⟩

/-- Vertex evaluation of `c.toPolygon`. -/
@[simp, grind =] theorem toPolygon_apply (c : CyclicQuadCoords) (i : Fin 4) :
    c.toPolygon i = !₂[Real.cos (c.vertexAngle i), Real.sin (c.vertexAngle i)] := by
  rfl

/-- Explicit coordinates of `square.toPolygon`. -/
theorem toPolygon_square :
    square.toPolygon = ⟨![!₂[1, 0], !₂[0, 1], !₂[-1, 0], !₂[0, -1]]⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [square, Real.cos_add, Real.sin_add]

/-- `brahmaguptaRatio square.toPolygon = 1`. -/
theorem brahmaguptaRatio_square :
    brahmaguptaRatio square.toPolygon = 1 := by
  have hlen : ∀ i : Fin 4, square.toPolygon.edgeLength i = Real.sqrt 2 := by
    intro i
    refine (sq_eq_sq₀ (square.toPolygon.edgeLength_nonneg i) (Real.sqrt_nonneg 2)).mp ?_
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Real.sq_sqrt (by norm_num)]
    fin_cases i <;> simp [toPolygon_square, finRotate_apply] <;> norm_num
  have hper : square.toPolygon.semiperimeter = 2 * Real.sqrt 2 := by
    rw [Polygon.semiperimeter_def, Polygon.perimeter_def, Fin.sum_univ_four,
      hlen 0, hlen 1, hlen 2, hlen 3]
    ring
  have hB : brahmaguptaB2 square.toPolygon = 4 := by
    simp only [brahmaguptaB2_def, Fin.prod_univ_four, hper, hlen]
    calc (2 * Real.sqrt 2 - Real.sqrt 2) * (2 * Real.sqrt 2 - Real.sqrt 2) *
          (2 * Real.sqrt 2 - Real.sqrt 2) * (2 * Real.sqrt 2 - Real.sqrt 2)
        = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hA : square.toPolygon.signedArea stdPlaneOrientation = 2 := by
    rw [Polygon.signedArea_four_eq_diag, stdPlaneOrientation_areaForm_apply, toPolygon_square]
    simp
    norm_num
  rw [brahmaguptaRatio_def, hA, hB]
  norm_num

end CyclicQuadCoords

private lemma areaForm_unitVec_tri (θ α β : ℝ) :
    stdPlaneOrientation.areaForm
      (!₂[Real.cos (θ + α), Real.sin (θ + α)] - !₂[Real.cos θ, Real.sin θ])
      (!₂[Real.cos (θ + α + β), Real.sin (θ + α + β)] - !₂[Real.cos θ, Real.sin θ]) =
      4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.sin ((α + β) / 2) := by
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h01 : Real.cos (θ + α) - Real.cos θ =
      -2 * Real.sin ((2 * θ + α) / 2) * Real.sin (α / 2) := by
    simpa [show (θ + α + θ) / 2 = (2 * θ + α) / 2 by ring,
      show (θ + α - θ) / 2 = α / 2 by ring] using Real.cos_sub_cos (θ + α) θ
  have h02 : Real.sin (θ + α) - Real.sin θ =
      2 * Real.sin (α / 2) * Real.cos ((2 * θ + α) / 2) := by
    simpa [show (θ + α - θ) / 2 = α / 2 by ring,
      show (θ + α + θ) / 2 = (2 * θ + α) / 2 by ring] using Real.sin_sub_sin (θ + α) θ
  have h03 : Real.cos (θ + α + β) - Real.cos θ =
      -2 * Real.sin ((2 * θ + α + β) / 2) * Real.sin ((α + β) / 2) := by
    simpa [show (θ + α + β + θ) / 2 = (2 * θ + α + β) / 2 by ring,
      show (θ + α + β - θ) / 2 = (α + β) / 2 by ring] using
      Real.cos_sub_cos (θ + α + β) θ
  have h04 : Real.sin (θ + α + β) - Real.sin θ =
      2 * Real.sin ((α + β) / 2) * Real.cos ((2 * θ + α + β) / 2) := by
    simpa [show (θ + α + β - θ) / 2 = (α + β) / 2 by ring,
      show (θ + α + β + θ) / 2 = (2 * θ + α + β) / 2 by ring] using
      Real.sin_sub_sin (θ + α + β) θ
  rw [h01, h02, h03, h04]
  have hsb : Real.sin (β / 2) =
      Real.sin ((2 * θ + α + β) / 2 - (2 * θ + α) / 2) := by
    congr 1; ring
  rw [hsb, Real.sin_sub]
  ring

private lemma pos_areaForm_unitVec_tri {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β < 2 * π) :
    0 < 4 * Real.sin (α / 2) * Real.sin (β / 2) * Real.sin ((α + β) / 2) := by
  have hs1 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin ((α + β) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

private lemma unitVec_add_two_pi (θ : ℝ) :
    (!₂[Real.cos (θ + 2 * π), Real.sin (θ + 2 * π)] : EuclideanSpace ℝ (Fin 2)) =
      !₂[Real.cos θ, Real.sin θ] := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma unitVec_sub_unitVec_eq_smul (θ α : ℝ) :
    (!₂[Real.cos (θ + α), Real.sin (θ + α)] : EuclideanSpace ℝ (Fin 2)) -
        !₂[Real.cos θ, Real.sin θ] =
      (2 * Real.sin (α / 2)) •
        !₂[Real.cos (θ + α / 2 + π / 2), Real.sin (θ + α / 2 + π / 2)] := by
  have hcos : Real.cos (θ + α) - Real.cos θ =
      -2 * Real.sin ((2 * θ + α) / 2) * Real.sin (α / 2) := by
    simpa [show (θ + α + θ) / 2 = (2 * θ + α) / 2 by ring,
      show (θ + α - θ) / 2 = α / 2 by ring] using Real.cos_sub_cos (θ + α) θ
  have hsin : Real.sin (θ + α) - Real.sin θ =
      2 * Real.sin (α / 2) * Real.cos ((2 * θ + α) / 2) := by
    simpa [show (θ + α - θ) / 2 = α / 2 by ring,
      show (θ + α + θ) / 2 = (2 * θ + α) / 2 by ring] using Real.sin_sub_sin (θ + α) θ
  have h0 : (!₂[Real.cos (θ + α), Real.sin (θ + α)] - !₂[Real.cos θ, Real.sin θ] :
      EuclideanSpace ℝ (Fin 2)) 0 =
      ((2 * Real.sin (α / 2)) •
        !₂[Real.cos (θ + α / 2 + π / 2), Real.sin (θ + α / 2 + π / 2)]) 0 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Real.cos_add_pi_div_two]
    rw [hcos, show (2 * θ + α) / 2 = θ + α / 2 by ring]
    ring
  have h1 : (!₂[Real.cos (θ + α), Real.sin (θ + α)] - !₂[Real.cos θ, Real.sin θ] :
      EuclideanSpace ℝ (Fin 2)) 1 =
      ((2 * Real.sin (α / 2)) •
        !₂[Real.cos (θ + α / 2 + π / 2), Real.sin (θ + α / 2 + π / 2)]) 1 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, Real.sin_add_pi_div_two]
    rw [hsin, show (2 * θ + α) / 2 = θ + α / 2 by ring]
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma rightAngleRotation_stdPlane' (v : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.rightAngleRotation v = !₂[-v 1, v 0] := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb : b.toBasis.orientation = stdPlaneOrientation := stdPlaneOrientation_def.symm
  have hv : v = v 0 • b 0 + v 1 • b 1 := by
    ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb0 : stdPlaneOrientation.rightAngleRotation (b 0) = b 1 :=
    Orientation.rightAngleRotation_basis_zero (o := stdPlaneOrientation) hb
  have hb1 : stdPlaneOrientation.rightAngleRotation (b 1) = -b 0 :=
    Orientation.rightAngleRotation_basis_one (o := stdPlaneOrientation) hb
  calc stdPlaneOrientation.rightAngleRotation v
      = v 0 • stdPlaneOrientation.rightAngleRotation (b 0) +
          v 1 • stdPlaneOrientation.rightAngleRotation (b 1) := by
          conv_lhs => rw [hv]
          simp only [map_add, map_smul]
    _ = v 0 • b 1 + v 1 • (-b 0) := by rw [hb0, hb1]
    _ = !₂[-v 1, v 0] := by
          ext i; fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]

private lemma rotation_unitVec' (θ α : ℝ) :
    stdPlaneOrientation.rotation (θ : Real.Angle) !₂[Real.cos α, Real.sin α] =
      !₂[Real.cos (α + θ), Real.sin (α + θ)] := by
  rw [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe,
    rightAngleRotation_stdPlane']
  have h0 : (Real.cos θ • !₂[Real.cos α, Real.sin α] +
      Real.sin θ • !₂[-Real.sin α, Real.cos α]) 0 = Real.cos (α + θ) := by
    simp [Real.cos_add]; ring
  have h1 : (Real.cos θ • !₂[Real.cos α, Real.sin α] +
      Real.sin θ • !₂[-Real.sin α, Real.cos α]) 1 = Real.sin (α + θ) := by
    simp [Real.sin_add]; ring
  ext i; fin_cases i <;> [exact h0; exact h1]

private lemma oangle_unitVec_toReal' {α β : ℝ} (hlo : -π < β - α) (hhi : β - α ≤ π) :
    (stdPlaneOrientation.oangle (!₂[Real.cos α, Real.sin α])
      (!₂[Real.cos β, Real.sin β])).toReal = β - α := by
  have hna : (!₂[Real.cos α, Real.sin α] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have hsq := Real.cos_sq_add_sin_sq α
    have hc : Real.cos α = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    have hs : Real.sin α = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    rw [hc, hs] at hsq; norm_num at hsq
  have hnb : (!₂[Real.cos β, Real.sin β] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have hsq := Real.cos_sq_add_sin_sq β
    have hc : Real.cos β = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    have hs : Real.sin β = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    rw [hc, hs] at hsq; norm_num at hsq
  have ho : stdPlaneOrientation.oangle (!₂[Real.cos α, Real.sin α])
      (!₂[Real.cos β, Real.sin β]) = ((β - α : ℝ) : Real.Angle) := by
    rw [Orientation.oangle_eq_iff_eq_pos_smul_rotation_of_ne_zero
      (o := stdPlaneOrientation) hna hnb]
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, rotation_unitVec', add_sub_cancel]
  rw [ho, Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hlo, hhi⟩]

namespace CyclicQuadCoords

/-- Every `c : CyclicQuadCoords` realizes a convex cyclic quadrilateral `c.toPolygon`. -/
theorem isConvexCyclicQuad_toPolygon (c : CyclicQuadCoords) :
    IsConvexCyclicQuad c.toPolygon := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  have ha0 := c.arc_pos 0
  have ha1 := c.arc_pos 1
  have ha2 := c.arc_pos 2
  have ha3 := c.arc_pos 3
  have v0 : c.toPolygon 0 = !₂[Real.cos 0, Real.sin 0] := by simp
  have v1 : c.toPolygon 1 = !₂[Real.cos (c.arc 0), Real.sin (c.arc 0)] := by simp
  have v2 : c.toPolygon 2 = !₂[Real.cos (c.arc 0 + c.arc 1), Real.sin (c.arc 0 + c.arc 1)] := by
    simp
  have v3 : c.toPolygon 3 =
      !₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2), Real.sin (c.arc 0 + c.arc 1 + c.arc 2)] := by
    simp
  have v1_0 : c.toPolygon 1 = !₂[Real.cos (0 + c.arc 0), Real.sin (0 + c.arc 0)] := by
    rw [v1, zero_add]
  have v2_0 : c.toPolygon 2 =
      !₂[Real.cos (0 + c.arc 0 + c.arc 1), Real.sin (0 + c.arc 0 + c.arc 1)] := by
    rw [v2, zero_add]
  have v3_0 : c.toPolygon 3 =
      !₂[Real.cos (0 + c.arc 0 + (c.arc 1 + c.arc 2)),
        Real.sin (0 + c.arc 0 + (c.arc 1 + c.arc 2))] := by
    rw [v3, zero_add, add_assoc]
  have v0' : c.toPolygon 0 =
      !₂[Real.cos (c.arc 0 + c.arc 1 + (c.arc 2 + c.arc 3)),
        Real.sin (c.arc 0 + c.arc 1 + (c.arc 2 + c.arc 3))] := by
    rw [v0, show c.arc 0 + c.arc 1 + (c.arc 2 + c.arc 3) = 0 + 2 * π by linarith,
      unitVec_add_two_pi]
  have v0'' : c.toPolygon 0 =
      !₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3),
        Real.sin (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3)] := by
    rw [v0, show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 0 + 2 * π by linarith,
      unitVec_add_two_pi]
  have v1' : c.toPolygon 1 =
      !₂[Real.cos ((c.arc 0 + c.arc 1) + c.arc 2 + (c.arc 3 + c.arc 0)),
        Real.sin ((c.arc 0 + c.arc 1) + c.arc 2 + (c.arc 3 + c.arc 0))] := by
    rw [v1, show (c.arc 0 + c.arc 1) + c.arc 2 + (c.arc 3 + c.arc 0) = c.arc 0 + 2 * π by linarith,
      unitVec_add_two_pi]
  have v1'' : c.toPolygon 1 =
      !₂[Real.cos ((c.arc 0 + c.arc 1 + c.arc 2) + c.arc 3 + c.arc 0),
        Real.sin ((c.arc 0 + c.arc 1 + c.arc 2) + c.arc 3 + c.arc 0)] := by
    rw [v1, show (c.arc 0 + c.arc 1 + c.arc 2) + c.arc 3 + c.arc 0 = c.arc 0 + 2 * π by linarith,
      unitVec_add_two_pi]
  have v2'' : c.toPolygon 2 =
      !₂[Real.cos ((c.arc 0 + c.arc 1 + c.arc 2) + c.arc 3 + (c.arc 0 + c.arc 1)),
        Real.sin ((c.arc 0 + c.arc 1 + c.arc 2) + c.arc 3 + (c.arc 0 + c.arc 1))] := by
    rw [v2, show (c.arc 0 + c.arc 1 + c.arc 2) + c.arc 3 + (c.arc 0 + c.arc 1) =
      (c.arc 0 + c.arc 1) + 2 * π by linarith, unitVec_add_two_pi]
  rw [isConvexCyclicQuad_def]
  refine ⟨?_, ?_⟩
  · rw [Polygon.isStrictlyPosConvex_iff]
    refine ⟨by norm_num, fun i k hki hki1 ↦ ?_⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
    simp only [vsub_eq_sub, finRotate_apply]
    fin_cases i <;> fin_cases k <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · exact absurd rfl hki
    · exact absurd rfl hki1
    · rw [show (0 + 1 : Fin 4) = 1 by decide, v0, v1_0, v2_0, areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha0 ha1 (by linarith)
    · rw [show (0 + 1 : Fin 4) = 1 by decide, v0, v1_0, v3_0, areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha0 (by linarith) (by linarith)
    · rw [show (1 + 1 : Fin 4) = 2 by decide, v1, v2, v0', areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha1 (by linarith) (by linarith)
    · exact absurd rfl hki
    · exact absurd rfl hki1
    · rw [show (1 + 1 : Fin 4) = 2 by decide, v1, v2, v3, areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha1 ha2 (by linarith)
    · rw [show (2 + 1 : Fin 4) = 3 by decide, v2, v3, v0'', areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha2 ha3 (by linarith)
    · rw [show (2 + 1 : Fin 4) = 3 by decide, v2, v3, v1', areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha2 (by linarith) (by linarith)
    · exact absurd rfl hki
    · exact absurd rfl hki1
    · exact absurd rfl hki1
    · rw [show (3 + 1 : Fin 4) = 0 by decide, v3, v0'', v1'', areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha3 ha0 (by linarith)
    · rw [show (3 + 1 : Fin 4) = 0 by decide, v3, v0'', v2'', areaForm_unitVec_tri]
      exact pos_areaForm_unitVec_tri ha3 (by linarith) (by linarith)
    · exact absurd rfl hki
  · rw [Polygon.isCospherical_iff, EuclideanGeometry.cospherical_iff_exists_sphere]
    refine ⟨⟨0, 1⟩, ?_⟩
    rintro p ⟨i, rfl⟩
    change dist (c.toPolygon i) 0 = 1
    rw [dist_zero_right]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, toPolygon_apply]
    simp [Real.cos_sq_add_sin_sq]

private lemma edgeVec_toPolygon_fin4 (c : CyclicQuadCoords) :
    (c.toPolygon 1 - c.toPolygon 0 = (2 * Real.sin (c.arc 0 / 2)) •
      !₂[Real.cos (c.arc 0 / 2 + π / 2), Real.sin (c.arc 0 / 2 + π / 2)]) ∧
    (c.toPolygon 2 - c.toPolygon 1 = (2 * Real.sin (c.arc 1 / 2)) •
      !₂[Real.cos (c.arc 0 + c.arc 1 / 2 + π / 2),
        Real.sin (c.arc 0 + c.arc 1 / 2 + π / 2)]) ∧
    (c.toPolygon 3 - c.toPolygon 2 = (2 * Real.sin (c.arc 2 / 2)) •
      !₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2 / 2 + π / 2),
        Real.sin (c.arc 0 + c.arc 1 + c.arc 2 / 2 + π / 2)]) ∧
    (c.toPolygon 0 - c.toPolygon 3 = (2 * Real.sin (c.arc 3 / 2)) •
      !₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2),
        Real.sin (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2)]) := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using unitVec_sub_unitVec_eq_smul 0 (c.arc 0)
  · simpa using unitVec_sub_unitVec_eq_smul (c.arc 0) (c.arc 1)
  · simpa [add_assoc] using unitVec_sub_unitVec_eq_smul (c.arc 0 + c.arc 1) (c.arc 2)
  · have h := unitVec_sub_unitVec_eq_smul (c.arc 0 + c.arc 1 + c.arc 2) (c.arc 3)
    have hp : (!₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3),
        Real.sin (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3)] : EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos 0, Real.sin 0] := by
      rw [show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 0 + 2 * π by linarith, unitVec_add_two_pi]
    rw [hp] at h
    simpa using h

/-- Each edge length of `c.toPolygon` equals `2 * Real.sin (c.arc i / 2)`. -/
theorem edgeLength_toPolygon (c : CyclicQuadCoords) (i : Fin 4) :
    c.toPolygon.edgeLength i = 2 * Real.sin (c.arc i / 2) := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  have ha0 := c.arc_pos 0; have ha1 := c.arc_pos 1
  have ha2 := c.arc_pos 2; have ha3 := c.arc_pos 3
  have hs : 0 < Real.sin (c.arc i / 2) := by
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue] <;>
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨e0, e1, e2, e3⟩ := edgeVec_toPolygon_fin4 c
  refine (sq_eq_sq₀ (c.toPolygon.edgeLength_nonneg i) (by positivity)).mp ?_
  rw [Polygon.edgeLength_def, dist_comm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · rw [finRotate_apply, show (0 + 1 : Fin 4) = 1 by decide, e0]
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (2 * Real.sin (c.arc 0 / 2)) ^ 2 *
      Real.cos_sq_add_sin_sq (c.arc 0 / 2 + π / 2)
  · rw [finRotate_apply, show (1 + 1 : Fin 4) = 2 by decide, e1]
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (2 * Real.sin (c.arc 1 / 2)) ^ 2 *
      Real.cos_sq_add_sin_sq (c.arc 0 + c.arc 1 / 2 + π / 2)
  · rw [finRotate_apply, show (2 + 1 : Fin 4) = 3 by decide, e2]
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (2 * Real.sin (c.arc 2 / 2)) ^ 2 *
      Real.cos_sq_add_sin_sq (c.arc 0 + c.arc 1 + c.arc 2 / 2 + π / 2)
  · rw [finRotate_apply, show (3 + 1 : Fin 4) = 0 by decide, e3]
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (2 * Real.sin (c.arc 3 / 2)) ^ 2 *
      Real.cos_sq_add_sin_sq (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2)

/-- Interior angles of `c.toPolygon` in terms of `c.arc`. -/
theorem interiorAngle_toPolygon (c : CyclicQuadCoords) :
    interiorAngle c.toPolygon 0 = (c.arc 1 + c.arc 2) / 2 ∧
      interiorAngle c.toPolygon 1 = (c.arc 2 + c.arc 3) / 2 ∧
      interiorAngle c.toPolygon 2 = (c.arc 3 + c.arc 0) / 2 ∧
      interiorAngle c.toPolygon 3 = (c.arc 0 + c.arc 1) / 2 := by
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  have ha0 := c.arc_pos 0; have ha1 := c.arc_pos 1
  have ha2 := c.arc_pos 2; have ha3 := c.arc_pos 3
  have hs0 : 0 < 2 * Real.sin (c.arc 0 / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hs1 : 0 < 2 * Real.sin (c.arc 1 / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hs2 : 0 < 2 * Real.sin (c.arc 2 / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hs3 : 0 < 2 * Real.sin (c.arc 3 / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  obtain ⟨e0, e1, e2, e3⟩ := edgeVec_toPolygon_fin4 c
  have neg_unit : ∀ θ : ℝ,
      (-!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos (θ + π), Real.sin (θ + π)] := fun θ ↦ by
    ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  have e3' : c.toPolygon 3 - c.toPolygon 0 = (2 * Real.sin (c.arc 3 / 2)) •
      !₂[Real.cos (π - c.arc 3 / 2 + π / 2),
        Real.sin (π - c.arc 3 / 2 + π / 2)] := by
    have hp := neg_unit (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2)
    have hmod : (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2 + π) =
        (π - c.arc 3 / 2 + π / 2) + 2 * π := by linarith
    rw [show c.toPolygon 3 - c.toPolygon 0 = -(c.toPolygon 0 - c.toPolygon 3) by abel, e3,
      ← smul_neg, hp, show (!₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2 + π),
        Real.sin (c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2 + π)] :
        EuclideanSpace ℝ (Fin 2)) =
        !₂[Real.cos (π - c.arc 3 / 2 + π / 2), Real.sin (π - c.arc 3 / 2 + π / 2)] by
        rw [hmod, unitVec_add_two_pi]]
  have e0' : c.toPolygon 0 - c.toPolygon 1 = (2 * Real.sin (c.arc 0 / 2)) •
      !₂[Real.cos (c.arc 0 / 2 + 3 * (π / 2)), Real.sin (c.arc 0 / 2 + 3 * (π / 2))] := by
    rw [show c.toPolygon 0 - c.toPolygon 1 = -(c.toPolygon 1 - c.toPolygon 0) by abel, e0,
      ← smul_neg, neg_unit, show c.arc 0 / 2 + π / 2 + π = c.arc 0 / 2 + 3 * (π / 2) by ring]
  have e1' : c.toPolygon 1 - c.toPolygon 2 = (2 * Real.sin (c.arc 1 / 2)) •
      !₂[Real.cos (c.arc 0 + c.arc 1 / 2 + 3 * (π / 2)),
        Real.sin (c.arc 0 + c.arc 1 / 2 + 3 * (π / 2))] := by
    rw [show c.toPolygon 1 - c.toPolygon 2 = -(c.toPolygon 2 - c.toPolygon 1) by abel, e1,
      ← smul_neg, neg_unit,
      show c.arc 0 + c.arc 1 / 2 + π / 2 + π = c.arc 0 + c.arc 1 / 2 + 3 * (π / 2) by ring]
  have e2' : c.toPolygon 2 - c.toPolygon 3 = (2 * Real.sin (c.arc 2 / 2)) •
      !₂[Real.cos (c.arc 0 + c.arc 1 + c.arc 2 / 2 + 3 * (π / 2)),
        Real.sin (c.arc 0 + c.arc 1 + c.arc 2 / 2 + 3 * (π / 2))] := by
    rw [show c.toPolygon 2 - c.toPolygon 3 = -(c.toPolygon 3 - c.toPolygon 2) by abel, e2,
      ← smul_neg, neg_unit,
      show c.arc 0 + c.arc 1 + c.arc 2 / 2 + π / 2 + π =
        c.arc 0 + c.arc 1 + c.arc 2 / 2 + 3 * (π / 2) by ring]
  have e3_mod : c.toPolygon 0 - c.toPolygon 3 = (2 * Real.sin (c.arc 3 / 2)) •
      !₂[Real.cos (2 * π - c.arc 3 / 2 + π / 2),
        Real.sin (2 * π - c.arc 3 / 2 + π / 2)] := by
    rw [e3, show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 / 2 + π / 2 =
      2 * π - c.arc 3 / 2 + π / 2 by linarith]
  obtain ⟨hi0, hi1, hi2, hi3⟩ := interiorAngle_apply_fin4 c.toPolygon
  simp only [vsub_eq_sub] at hi0 hi1 hi2 hi3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hi0, e0, e3', stdPlaneOrientation.oangle_smul_left_of_pos _ _ hs0,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hs3,
      oangle_unitVec_toReal' (by linarith) (by linarith)]
    linarith
  · rw [hi1, e1, e0', stdPlaneOrientation.oangle_smul_left_of_pos _ _ hs1,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hs0,
      oangle_unitVec_toReal' (by linarith) (by linarith)]
    linarith
  · rw [hi2, e2, e1', stdPlaneOrientation.oangle_smul_left_of_pos _ _ hs2,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hs1,
      oangle_unitVec_toReal' (by linarith) (by linarith)]
    linarith
  · rw [hi3, e3_mod, e2', stdPlaneOrientation.oangle_smul_left_of_pos _ _ hs3,
      stdPlaneOrientation.oangle_smul_right_of_pos _ _ hs2,
      oangle_unitVec_toReal' (by linarith) (by linarith)]
    linarith

/-- Any convex cyclic quadrilateral `Q` is positively homothetic and directly isometric to
`c.toPolygon` for a unique `c : CyclicQuadCoords`. -/
theorem exists_coords_of_isConvexCyclicQuad {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hQ : IsConvexCyclicQuad Q) :
    ∃ (c : CyclicQuadCoords) (O : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
      0 < r ∧ ∀ i : Fin 4,
        Q i = O +ᵥ r • Orientation.rotation stdPlaneOrientation
          (θ₀ : Real.Angle) (c.toPolygon i) := by
  obtain ⟨⟨center, radius⟩, hs⟩ := EuclideanGeometry.cospherical_iff_exists_sphere.mp
    (Polygon.isCospherical_iff.mp hQ.isCospherical)
  have hmem : ∀ i : Fin 4, dist (Q i) center = radius := fun i ↦ hs ⟨i, rfl⟩
  have hne01 : Q 0 ≠ Q 1 := hQ.hasNondegenerateEdges 0
  have hr_pos : 0 < radius := by
    by_contra hle
    push Not at hle
    have h0 : dist (Q 0) center ≤ 0 := (hmem 0).symm ▸ hle
    have h1 : dist (Q 1) center ≤ 0 := (hmem 1).symm ▸ hle
    exact hne01 ((dist_le_zero.mp h0).trans (dist_le_zero.mp h1).symm)
  let v : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ radius⁻¹ • (Q i -ᵥ center)
  have hv_norm : ∀ i : Fin 4, ‖v i‖ = 1 := fun i ↦ by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
      ← dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), hmem i, inv_mul_cancel₀ (ne_of_gt hr_pos)]
  have hv_ne : ∀ i : Fin 4, v i ≠ 0 := fun i h0 ↦ by
    have := hv_norm i; rw [h0, norm_zero] at this; norm_num at this
  have he₀ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    norm_num at this
  let θ₀ : ℝ := (stdPlaneOrientation.oangle !₂[1, 0] (v 0)).toReal
  have he0_eq : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos 0, Real.sin 0] := by
    ext i; fin_cases i <;> simp
  have hv0 : v 0 = !₂[Real.cos θ₀, Real.sin θ₀] := by
    have hrot : v 0 = (‖v 0‖ / ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖) •
        Orientation.rotation stdPlaneOrientation
          (stdPlaneOrientation.oangle !₂[1, 0] (v 0)) !₂[1, 0] :=
      (Orientation.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
        (o := stdPlaneOrientation) he₀ (hv_ne 0) _).mp rfl
    have hn1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hv_norm 0, hn1, div_one, one_smul,
      ← Real.Angle.coe_toReal (stdPlaneOrientation.oangle !₂[1, 0] (v 0))] at hrot
    change v 0 = stdPlaneOrientation.rotation (θ₀ : Real.Angle) !₂[1, 0] at hrot
    rw [he0_eq, rotation_unitVec', zero_add] at hrot
    exact hrot
  let angPos : Real.Angle → ℝ := fun ψ ↦
    if 0 ≤ ψ.toReal then ψ.toReal else ψ.toReal + 2 * π
  have hang_coe : ∀ ψ : Real.Angle, ((angPos ψ : ℝ) : Real.Angle) = ψ := fun ψ ↦ by
    dsimp only [angPos]
    split_ifs <;> simp [Real.Angle.coe_add, Real.Angle.coe_toReal]
  let a : Fin 4 → ℝ := fun i ↦ angPos (stdPlaneOrientation.oangle (v i) (v (finRotate 4 i)))
  have ha_pos : ∀ i : Fin 4, 0 < a i := fun i ↦ by
    have hne : v i ≠ v (finRotate 4 i) := by
      intro heq
      apply hQ.hasNondegenerateEdges i
      have hsc := congrArg (fun x ↦ center +ᵥ radius • x) heq
      simp only [v, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul, vsub_eq_sub,
        vadd_eq_add, add_sub_cancel] at hsc
      exact hsc
    have ho0 : stdPlaneOrientation.oangle (v i) (v (finRotate 4 i)) ≠ 0 := by
      intro h0
      have hr1 := (Orientation.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
        (o := stdPlaneOrientation) (hv_ne i) (hv_ne (finRotate 4 i)) 0).mp h0
      rw [hv_norm, hv_norm, div_one, one_smul, Orientation.rotation_zero] at hr1
      exact hne hr1.symm
    have ht0 : (stdPlaneOrientation.oangle (v i) (v (finRotate 4 i))).toReal ≠ 0 := by
      simpa [Real.Angle.toReal_eq_zero_iff] using ho0
    dsimp only [a, angPos]
    have hlo := Real.Angle.neg_pi_lt_toReal (stdPlaneOrientation.oangle (v i) (v (finRotate 4 i)))
    split_ifs with hle
    · exact lt_of_le_of_ne hle ht0.symm
    · linarith
  have ha_lt : ∀ i : Fin 4, a i < 2 * π := fun i ↦ by
    dsimp only [a, angPos]
    have hle := Real.Angle.toReal_le_pi (stdPlaneOrientation.oangle (v i) (v (finRotate 4 i)))
    split_ifs with h0
    · linarith [Real.pi_pos]
    · linarith
  have hv_step : ∀ i : Fin 4, ∀ θ : ℝ, v i = !₂[Real.cos θ, Real.sin θ] →
      v (finRotate 4 i) = !₂[Real.cos (θ + a i), Real.sin (θ + a i)] := by
    intro i θ hvi
    have hr1 := (Orientation.oangle_eq_iff_eq_norm_div_norm_smul_rotation_of_ne_zero
      (o := stdPlaneOrientation) (hv_ne i) (hv_ne (finRotate 4 i)) _).mp rfl
    rw [hv_norm, hv_norm, div_one, one_smul,
      ← hang_coe (stdPlaneOrientation.oangle (v i) (v (finRotate 4 i)))] at hr1
    change v (finRotate 4 i) =
      Orientation.rotation stdPlaneOrientation (a i : Real.Angle) (v i) at hr1
    rw [hvi, rotation_unitVec'] at hr1
    exact hr1
  have hv1 : v 1 = !₂[Real.cos (θ₀ + a 0), Real.sin (θ₀ + a 0)] := hv_step 0 θ₀ hv0
  have hv2 : v 2 = !₂[Real.cos (θ₀ + a 0 + a 1), Real.sin (θ₀ + a 0 + a 1)] := by
    simpa [add_assoc] using hv_step 1 (θ₀ + a 0) hv1
  have hv3 : v 3 = !₂[Real.cos (θ₀ + a 0 + a 1 + a 2), Real.sin (θ₀ + a 0 + a 1 + a 2)] := by
    simpa [add_assoc] using hv_step 2 (θ₀ + a 0 + a 1) hv2
  have hv0' : v 0 = !₂[Real.cos (θ₀ + a 0 + a 1 + a 2 + a 3),
      Real.sin (θ₀ + a 0 + a 1 + a 2 + a 3)] := by
    simpa [add_assoc] using hv_step 3 (θ₀ + a 0 + a 1 + a 2) hv3
  have hv_sub : ∀ i j : Fin 4, Q i - Q j = radius • (v i - v j) := fun i j ↦ by
    simp only [v, ← smul_sub, vsub_eq_sub, sub_sub_sub_cancel_right, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
  have ha01_lt : a 0 + a 1 < 2 * π := by
    have hp := hQ.isStrictlyPosConvex.vertex_mem_openEdgeHalfPlane 0 2 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hp
    simp only [finRotate_apply, Fin.isValue, vsub_eq_sub] at hp
    rw [show (0 + 1 : Fin 4) = 1 by decide] at hp
    have hp' : 0 < stdPlaneOrientation.areaForm (v 1 - v 0) (v 2 - v 0) := by
      rw [hv_sub 1 0, hv_sub 2 0] at hp
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
      have : radius * (radius * stdPlaneOrientation.areaForm (v 1 - v 0) (v 2 - v 0)) =
          radius ^ 2 * stdPlaneOrientation.areaForm (v 1 - v 0) (v 2 - v 0) := by ring
      rw [this] at hp
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hp
    rw [hv0, hv1, hv2, show θ₀ + a 0 + a 1 = θ₀ + a 0 + a 1 by rfl, areaForm_unitVec_tri] at hp'
    have hs0 : 0 < Real.sin (a 0 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha_pos 0]) (by linarith [ha_lt 0])
    have hs1 : 0 < Real.sin (a 1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha_pos 1]) (by linarith [ha_lt 1])
    have hs01 : 0 < Real.sin ((a 0 + a 1) / 2) := by nlinarith [mul_pos hs0 hs1]
    by_contra hge
    push Not at hge
    have hsin_le := Real.sin_nonneg_of_nonneg_of_le_pi (x := (a 0 + a 1) / 2 - π)
      (by linarith) (by linarith [ha_lt 0, ha_lt 1])
    rw [Real.sin_sub_pi] at hsin_le
    linarith
  have ha23_lt : a 2 + a 3 < 2 * π := by
    have hp := hQ.isStrictlyPosConvex.vertex_mem_openEdgeHalfPlane 2 0 (by decide) (by decide)
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def] at hp
    simp only [finRotate_apply, Fin.isValue, vsub_eq_sub] at hp
    rw [show (2 + 1 : Fin 4) = 3 by decide] at hp
    have hp' : 0 < stdPlaneOrientation.areaForm (v 3 - v 2) (v 0 - v 2) := by
      rw [hv_sub 3 2, hv_sub 0 2] at hp
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hp
      have : radius * (radius * stdPlaneOrientation.areaForm (v 3 - v 2) (v 0 - v 2)) =
          radius ^ 2 * stdPlaneOrientation.areaForm (v 3 - v 2) (v 0 - v 2) := by ring
      rw [this] at hp
      exact (mul_pos_iff_of_pos_left (by positivity)).mp hp
    rw [hv2, hv3, hv0', show θ₀ + a 0 + a 1 + a 2 = (θ₀ + a 0 + a 1) + a 2 by ring,
      show θ₀ + a 0 + a 1 + a 2 + a 3 = (θ₀ + a 0 + a 1) + a 2 + a 3 by ring,
      areaForm_unitVec_tri] at hp'
    have hs2 : 0 < Real.sin (a 2 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha_pos 2]) (by linarith [ha_lt 2])
    have hs3 : 0 < Real.sin (a 3 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ha_pos 3]) (by linarith [ha_lt 3])
    have hs23 : 0 < Real.sin ((a 2 + a 3) / 2) := by nlinarith [mul_pos hs2 hs3]
    by_contra hge
    push Not at hge
    have hsin_le := Real.sin_nonneg_of_nonneg_of_le_pi (x := (a 2 + a 3) / 2 - π)
      (by linarith) (by linarith [ha_lt 2, ha_lt 3])
    rw [Real.sin_sub_pi] at hsin_le
    linarith
  have hang_sum : ((a 0 + a 1 + a 2 + a 3 : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_add,
      hang_coe, hang_coe, hang_coe, hang_coe]
    simp only [finRotate_apply, Fin.reduceAdd]
    rw [stdPlaneOrientation.oangle_add (hv_ne 0) (hv_ne 1) (hv_ne 2),
      stdPlaneOrientation.oangle_add (hv_ne 0) (hv_ne 2) (hv_ne 3),
      stdPlaneOrientation.oangle_add (hv_ne 0) (hv_ne 3) (hv_ne 0),
      stdPlaneOrientation.oangle_self (v 0)]
  rw [Real.Angle.coe_eq_zero_iff] at hang_sum
  obtain ⟨k, hk⟩ := hang_sum
  rw [zsmul_eq_mul] at hk
  have hk_pos : (0 : ℝ) < k := by
    have : 0 < (k : ℝ) * (2 * π) := by linarith [ha_pos 0, ha_pos 1, ha_pos 2, ha_pos 3]
    exact (mul_pos_iff_of_pos_right (by positivity)).mp this
  have hk_lt2 : (k : ℝ) < 2 := by
    have : (k : ℝ) * (2 * π) < 2 * (2 * π) := by linarith
    exact (mul_lt_mul_iff_left₀ (by positivity)).mp this
  have hk1 : k = 1 := by
    have : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
    have : k < 2 := Int.cast_lt.mp hk_lt2
    omega
  subst hk1
  simp only [Int.cast_one, one_mul] at hk
  let c : CyclicQuadCoords := ⟨a, ha_pos, by simpa [Fin.sum_univ_four] using hk.symm⟩
  refine ⟨c, center, radius, θ₀, hr_pos, fun i ↦ ?_⟩
  have hvi : v i = Orientation.rotation stdPlaneOrientation (θ₀ : Real.Angle) (c.toPolygon i) := by
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · rw [hv0, CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_zero,
        rotation_unitVec', zero_add]
    · rw [hv1, CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_one,
        rotation_unitVec', show θ₀ + a 0 = a 0 + θ₀ by ring]
    · rw [hv2, CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_two,
        rotation_unitVec', show θ₀ + a 0 + a 1 = (a 0 + a 1) + θ₀ by ring]
    · rw [hv3, CyclicQuadCoords.toPolygon_apply, CyclicQuadCoords.vertexAngle_three,
        rotation_unitVec', show θ₀ + a 0 + a 1 + a 2 = (a 0 + a 1 + a 2) + θ₀ by ring]
  rw [← hvi]
  change Q i = center + radius • (radius⁻¹ • (Q i - center))
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul, add_sub_cancel]

/-- Any convex cyclic quadrilateral `Q` has the same `brahmaguptaRatio` as its unit-circle
coordinate representative `c.toPolygon`. -/
theorem brahmaguptaRatio_eq_of_coords_repr {Q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {c : CyclicQuadCoords} {O : EuclideanSpace ℝ (Fin 2)} {r θ₀ : ℝ} (hr : 0 < r)
    (hrepr : ∀ i : Fin 4,
      Q i = O +ᵥ r • Orientation.rotation stdPlaneOrientation (θ₀ : Real.Angle) (c.toPolygon i)) :
    brahmaguptaRatio Q = brahmaguptaRatio c.toPolygon := by
  let fRot : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Orientation.rotation stdPlaneOrientation (θ₀ : Real.Angle)).toAffineIsometryEquiv
  let fHom : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineMap.homothety (0 : EuclideanSpace ℝ (Fin 2)) r
  let fTrans : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    AffineIsometryEquiv.vaddConst ℝ O
  have hQ : Q = ((c.toPolygon.map fRot).map fHom).map fTrans := by
    ext i j
    rw [hrepr i]
    simp [fRot, fHom, fTrans, AffineMap.homothety_apply, add_comm]
  rw [hQ, brahmaguptaRatio_map_affineIsometry, brahmaguptaRatio_map_homothety _ hr,
    brahmaguptaRatio_map_affineIsometry]

/-! ### Morphing, Recutting, 7-Step Local Reachability, and Hopf Foliations -/

/-- Morph a `CyclicQuadCoords` by shifting `(a₀, a₁, a₂, a₃)` to
`(a₀ + t, a₁ - t, a₂ + t, a₃ - t)` while keeping all interior angles fixed. -/
noncomputable def morph (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) :
    CyclicQuadCoords where
  arc := ![c.arc 0 + t, c.arc 1 - t, c.arc 2 + t, c.arc 3 - t]
  arc_pos i := by fin_cases i <;> assumption
  arc_sum := by
    rw [Fin.sum_univ_four]
    change (c.arc 0 + t) + (c.arc 1 - t) + (c.arc 2 + t) + (c.arc 3 - t) = 2 * π
    linarith [show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π by
      simpa [Fin.sum_univ_four] using c.arc_sum]

@[simp] theorem morph_arc_zero (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) :
    (c.morph h0 h1 h2 h3).arc 0 = c.arc 0 + t := by rfl

@[simp] theorem morph_arc_one (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) :
    (c.morph h0 h1 h2 h3).arc 1 = c.arc 1 - t := by rfl

@[simp] theorem morph_arc_two (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) :
    (c.morph h0 h1 h2 h3).arc 2 = c.arc 2 + t := by rfl

@[simp] theorem morph_arc_three (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) :
    (c.morph h0 h1 h2 h3).arc 3 = c.arc 3 - t := by rfl

/-- Recut `c : CyclicQuadCoords` along diagonal `0–2` by swapping `(a₂, a₃)`. -/
noncomputable def recut02 (c : CyclicQuadCoords) : CyclicQuadCoords where
  arc := ![c.arc 0, c.arc 1, c.arc 3, c.arc 2]
  arc_pos i := by fin_cases i <;> exact c.arc_pos _
  arc_sum := by
    rw [Fin.sum_univ_four]
    change c.arc 0 + c.arc 1 + c.arc 3 + c.arc 2 = 2 * π
    linarith [show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π by
      simpa [Fin.sum_univ_four] using c.arc_sum]

@[simp] theorem recut02_arc_zero (c : CyclicQuadCoords) : c.recut02.arc 0 = c.arc 0 := by rfl
@[simp] theorem recut02_arc_one (c : CyclicQuadCoords) : c.recut02.arc 1 = c.arc 1 := by rfl
@[simp] theorem recut02_arc_two (c : CyclicQuadCoords) : c.recut02.arc 2 = c.arc 3 := by rfl
@[simp] theorem recut02_arc_three (c : CyclicQuadCoords) : c.recut02.arc 3 = c.arc 2 := by rfl

/-- Recut `c : CyclicQuadCoords` along diagonal `1–3` by swapping `(a₀, a₃)`. -/
noncomputable def recut13 (c : CyclicQuadCoords) : CyclicQuadCoords where
  arc := ![c.arc 3, c.arc 1, c.arc 2, c.arc 0]
  arc_pos i := by fin_cases i <;> exact c.arc_pos _
  arc_sum := by
    rw [Fin.sum_univ_four]
    change c.arc 3 + c.arc 1 + c.arc 2 + c.arc 0 = 2 * π
    linarith [show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π by
      simpa [Fin.sum_univ_four] using c.arc_sum]

@[simp] theorem recut13_arc_zero (c : CyclicQuadCoords) : c.recut13.arc 0 = c.arc 3 := by rfl
@[simp] theorem recut13_arc_one (c : CyclicQuadCoords) : c.recut13.arc 1 = c.arc 1 := by rfl
@[simp] theorem recut13_arc_two (c : CyclicQuadCoords) : c.recut13.arc 2 = c.arc 2 := by rfl
@[simp] theorem recut13_arc_three (c : CyclicQuadCoords) : c.recut13.arc 3 = c.arc 0 := by rfl

/-- Morphing preserves all four interior angles of `c.toPolygon`. -/
theorem interiorAngle_morph (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) (i : Fin 4) :
    interiorAngle (c.morph h0 h1 h2 h3).toPolygon i = interiorAngle c.toPolygon i := by
  obtain ⟨m0, m1, m2, m3⟩ := (c.morph h0 h1 h2 h3).interiorAngle_toPolygon
  obtain ⟨c0, c1, c2, c3⟩ := c.interiorAngle_toPolygon
  fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · rw [m0, c0, morph_arc_one, morph_arc_two]; ring
  · rw [m1, c1, morph_arc_two, morph_arc_three]; ring
  · rw [m2, c2, morph_arc_three, morph_arc_zero]; ring
  · rw [m3, c3, morph_arc_zero, morph_arc_one]; ring

/-- Any two `CyclicQuadCoords` with identical interior angles are morphs of one another. -/
theorem eq_morph_of_interiorAngle_eq {c c' : CyclicQuadCoords}
    (h : ∀ i : Fin 4, interiorAngle c'.toPolygon i = interiorAngle c.toPolygon i) :
    ∃ (t : ℝ) (h0 : 0 < c.arc 0 + t) (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t)
      (h3 : 0 < c.arc 3 - t), c' = c.morph h0 h1 h2 h3 := by
  obtain ⟨c0, c1, c2, c3⟩ := c.interiorAngle_toPolygon
  obtain ⟨d0, d1, d2, d3⟩ := c'.interiorAngle_toPolygon
  have hi0 := (h 0).trans c0 |>.symm.trans d0
  have hi1 := (h 1).trans c1 |>.symm.trans d1
  have hi2 := (h 2).trans c2 |>.symm.trans d2
  have hi3 := (h 3).trans c3 |>.symm.trans d3
  let t : ℝ := c'.arc 0 - c.arc 0
  have ha0 : c'.arc 0 = c.arc 0 + t := by ring
  have ha1 : c'.arc 1 = c.arc 1 - t := by linarith
  have ha2 : c'.arc 2 = c.arc 2 + t := by linarith
  have ha3 : c'.arc 3 = c.arc 3 - t := by linarith
  refine ⟨t, ha0 ▸ c'.arc_pos 0, ha1 ▸ c'.arc_pos 1, ha2 ▸ c'.arc_pos 2, ha3 ▸ c'.arc_pos 3, ?_⟩
  ext i
  fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · simpa using ha0
  · simpa using ha1
  · simpa using ha2
  · simpa using ha3

end CyclicQuadCoords

/-- Reachability relation on `CyclicQuadCoords` generated by morphs and diagonal recuts. -/
inductive CoordsReachable : CyclicQuadCoords → CyclicQuadCoords → Prop
  | refl (c : CyclicQuadCoords) : CoordsReachable c c
  | morph {c : CyclicQuadCoords} {t : ℝ} (h0 : 0 < c.arc 0 + t) (h1 : 0 < c.arc 1 - t)
      (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t) :
      CoordsReachable c (c.morph h0 h1 h2 h3)
  | recut02 (c : CyclicQuadCoords) : CoordsReachable c c.recut02
  | recut13 (c : CyclicQuadCoords) : CoordsReachable c c.recut13
  | trans {a b c : CyclicQuadCoords} : CoordsReachable a b → CoordsReachable b c →
      CoordsReachable a c

/-- Minimum central arc length of `c : CyclicQuadCoords`. -/
noncomputable def minArc (c : CyclicQuadCoords) : ℝ :=
  min (min (c.arc 0) (c.arc 1)) (min (c.arc 2) (c.arc 3))

theorem minArc_pos (c : CyclicQuadCoords) : 0 < minArc c := by
  simp only [minArc, lt_min_iff]
  exact ⟨⟨c.arc_pos 0, c.arc_pos 1⟩, ⟨c.arc_pos 2, c.arc_pos 3⟩⟩

theorem minArc_le (c : CyclicQuadCoords) (i : Fin 4) : minArc c ≤ c.arc i := by
  fin_cases i
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- **7-step local reachability (`brahma.tex` lines 173--177)**: any `c'` within `minArc c / 6`
in each coordinate is reachable from `c` by the alternating chain
`recut02 → morph(t₁) → recut02 → recut13 → morph(t₂) → recut13 → morph(t₃)`. -/
theorem coordsReachable_of_close {c c' : CyclicQuadCoords}
    (hclose : ∀ i : Fin 4, |c'.arc i - c.arc i| < minArc c / 6) :
    CoordsReachable c c' := by
  have hm := minArc_pos c
  have hsum : c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c.arc_sum
  have hsum' : c'.arc 0 + c'.arc 1 + c'.arc 2 + c'.arc 3 = 2 * π := by
    simpa [Fin.sum_univ_four] using c'.arc_sum
  let d0 := c'.arc 0 - c.arc 0
  let d1 := c'.arc 1 - c.arc 1
  let d2 := c'.arc 2 - c.arc 2
  let d3 := c'.arc 3 - c.arc 3
  have hd0 : |d0| < minArc c / 6 := hclose 0
  have hd1 : |d1| < minArc c / 6 := hclose 1
  have hd2 : |d2| < minArc c / 6 := hclose 2
  have hd3 : |d3| < minArc c / 6 := hclose 3
  let t1 : ℝ := (c.arc 1 + c.arc 2 - (c'.arc 1 + c'.arc 2)) / 2
  let t2 : ℝ := (c'.arc 2 + c'.arc 3 - (c.arc 2 + c.arc 3)) / 2
  let t3 : ℝ := c'.arc 0 - c.arc 0 - t1 + t2
  have ht1 : |t1| < minArc c / 6 := by
    have ht1_eq : t1 = -(d1 + d2) / 2 := by dsimp only [t1, d1, d2]; ring
    rw [ht1_eq, abs_div, abs_neg, abs_of_pos (a := (2 : ℝ)) two_pos]
    have := abs_add_le d1 d2
    linarith
  have ht2 : |t2| < minArc c / 6 := by
    have ht2_eq : t2 = (d2 + d3) / 2 := by dsimp only [t2, d2, d3]; ring
    rw [ht2_eq, abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
    have := abs_add_le d2 d3
    linarith
  have ht3 : |t3| < 3 * (minArc c / 6) := by
    have ht3_eq : t3 = d0 - t1 + t2 := rfl
    rw [ht3_eq]
    have hle1 := abs_sub d0 t1
    have hle2 := abs_add_le (d0 - t1) t2
    linarith
  have hm0 := minArc_le c 0; have hm1 := minArc_le c 1
  have hm2 := minArc_le c 2; have hm3 := minArc_le c 3
  have h1a : 0 < c.recut02.arc 0 + t1 := by
    rw [CyclicQuadCoords.recut02_arc_zero]; linarith [(abs_lt.mp ht1).1]
  have h1b : 0 < c.recut02.arc 1 - t1 := by
    rw [CyclicQuadCoords.recut02_arc_one]; linarith [(abs_lt.mp ht1).2]
  have h1c : 0 < c.recut02.arc 2 + t1 := by
    rw [CyclicQuadCoords.recut02_arc_two]; linarith [(abs_lt.mp ht1).1]
  have h1d : 0 < c.recut02.arc 3 - t1 := by
    rw [CyclicQuadCoords.recut02_arc_three]; linarith [(abs_lt.mp ht1).2]
  let c1 := c.recut02.morph h1a h1b h1c h1d
  let c2 := c1.recut02
  let c3 := c2.recut13
  have h4a : 0 < c3.arc 0 + t2 := by
    dsimp only [c3, c2, c1]
    simp only [CyclicQuadCoords.recut13_arc_zero, CyclicQuadCoords.recut02_arc_three,
      CyclicQuadCoords.morph_arc_two, CyclicQuadCoords.recut02_arc_two]
    linarith [(abs_lt.mp ht1).1, (abs_lt.mp ht2).1]
  have h4b : 0 < c3.arc 1 - t2 := by
    dsimp only [c3, c2, c1]
    simp only [CyclicQuadCoords.recut13_arc_one, CyclicQuadCoords.recut02_arc_one,
      CyclicQuadCoords.morph_arc_one]
    linarith [(abs_lt.mp ht1).2, (abs_lt.mp ht2).2]
  have h4c : 0 < c3.arc 2 + t2 := by
    dsimp only [c3, c2, c1]
    simp only [CyclicQuadCoords.recut13_arc_two, CyclicQuadCoords.recut02_arc_two,
      CyclicQuadCoords.morph_arc_three, CyclicQuadCoords.recut02_arc_three]
    linarith [(abs_lt.mp ht1).2, (abs_lt.mp ht2).1]
  have h4d : 0 < c3.arc 3 - t2 := by
    dsimp only [c3, c2, c1]
    simp only [CyclicQuadCoords.recut13_arc_three, CyclicQuadCoords.recut02_arc_zero,
      CyclicQuadCoords.morph_arc_zero]
    linarith [(abs_lt.mp ht1).1, (abs_lt.mp ht2).2]
  let c4 := c3.morph h4a h4b h4c h4d
  let c5 := c4.recut13
  have hc5_eq : c5.arc 0 + t3 = c'.arc 0 ∧ c5.arc 1 - t3 = c'.arc 1 ∧
      c5.arc 2 + t3 = c'.arc 2 ∧ c5.arc 3 - t3 = c'.arc 3 := by
    dsimp only [c5, c4, c3, c2, c1]
    simp only [CyclicQuadCoords.recut13_arc_zero, CyclicQuadCoords.recut13_arc_one,
      CyclicQuadCoords.recut13_arc_two, CyclicQuadCoords.recut13_arc_three,
      CyclicQuadCoords.morph_arc_zero, CyclicQuadCoords.morph_arc_one,
      CyclicQuadCoords.morph_arc_two, CyclicQuadCoords.morph_arc_three,
      CyclicQuadCoords.recut02_arc_zero, CyclicQuadCoords.recut02_arc_one,
      CyclicQuadCoords.recut02_arc_two, CyclicQuadCoords.recut02_arc_three]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [t1, t2, t3] <;> linarith
  let c6 := c5.morph (hc5_eq.1 ▸ c'.arc_pos 0) (hc5_eq.2.1 ▸ c'.arc_pos 1)
    (hc5_eq.2.2.1 ▸ c'.arc_pos 2) (hc5_eq.2.2.2 ▸ c'.arc_pos 3)
  have hc6 : c6 = c' := by
    ext i
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · exact hc5_eq.1
    · exact hc5_eq.2.1
    · exact hc5_eq.2.2.1
    · exact hc5_eq.2.2.2
  rw [← hc6]
  refine CoordsReachable.trans (CoordsReachable.recut02 c) ?_
  refine CoordsReachable.trans (CoordsReachable.morph h1a h1b h1c h1d) ?_
  refine CoordsReachable.trans (CoordsReachable.recut02 c1) ?_
  refine CoordsReachable.trans (CoordsReachable.recut13 c2) ?_
  refine CoordsReachable.trans (CoordsReachable.morph h4a h4b h4c h4d) ?_
  refine CoordsReachable.trans (CoordsReachable.recut13 c4) ?_
  exact CoordsReachable.morph _ _ _ _

/-- **Hopf foliations (`brahma.tex` lines 306--312)**: the two codimension-`1` foliations
`AlphaGammaLeaf` (fixed opposite angles `(α, γ)`, closed under `recut13` and `morph`) and
`BetaDeltaLeaf` (fixed opposite angles `(β, δ)`, closed under `recut02` and `morph`). -/
def SameAlphaGammaLeaf (c c' : CyclicQuadCoords) : Prop :=
  interiorAngle c.toPolygon 0 = interiorAngle c'.toPolygon 0

/-- Second codimension-`1` Hopf foliation: fixed opposite angles `(β, δ)`. -/
def SameBetaDeltaLeaf (c c' : CyclicQuadCoords) : Prop :=
  interiorAngle c.toPolygon 1 = interiorAngle c'.toPolygon 1

theorem sameAlphaGammaLeaf_recut13 (c : CyclicQuadCoords) : SameAlphaGammaLeaf c c.recut13 := by
  rw [SameAlphaGammaLeaf, c.interiorAngle_toPolygon.1, c.recut13.interiorAngle_toPolygon.1,
    CyclicQuadCoords.recut13_arc_one, CyclicQuadCoords.recut13_arc_two]

theorem sameBetaDeltaLeaf_recut02 (c : CyclicQuadCoords) : SameBetaDeltaLeaf c c.recut02 := by
  rw [SameBetaDeltaLeaf, c.interiorAngle_toPolygon.2.1, c.recut02.interiorAngle_toPolygon.2.1,
    CyclicQuadCoords.recut02_arc_two, CyclicQuadCoords.recut02_arc_three]
  ring

/-- **Global reachability (`brahma.tex` lines 173--178)**: any two `CyclicQuadCoords` `c` and `c'`
can be joined by a finite sequence of morphs and recuts along the straight-line path in the
convex arc simplex. -/
theorem coordsReachable_all (c c' : CyclicQuadCoords) : CoordsReachable c c' := by
  let m : ℝ := min (minArc c) (minArc c')
  have hm : 0 < m := lt_min (minArc_pos c) (minArc_pos c')
  let dmax : ℝ := max (max |c'.arc 0 - c.arc 0| |c'.arc 1 - c.arc 1|)
    (max |c'.arc 2 - c.arc 2| |c'.arc 3 - c.arc 3|)
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * dmax / m)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hnn : 0 ≤ 6 * dmax / m := by
      have hd0 : 0 ≤ dmax := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
      exact div_nonneg (mul_nonneg (by norm_num) hd0) (le_of_lt hm)
    simp at hN
    linarith
  let pt : ℕ → CyclicQuadCoords := fun k ↦
    let s : ℝ := min ((k : ℝ) / (N : ℝ)) 1
    { arc := fun i ↦ (1 - s) * c.arc i + s * c'.arc i
      arc_pos := fun i ↦ by
        have hs0 : 0 ≤ s := le_min (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) zero_le_one
        have hs1 : s ≤ 1 := min_le_right _ _
        have hpos : m ≤ (1 - s) * c.arc i + s * c'.arc i := by
          have hc : m ≤ c.arc i := le_trans (min_le_left _ _) (minArc_le c i)
          have hc' : m ≤ c'.arc i := le_trans (min_le_right _ _) (minArc_le c' i)
          nlinarith
        exact lt_of_lt_of_le hm hpos
      arc_sum := by
        simp only [Fin.sum_univ_four]
        have hc := show c.arc 0 + c.arc 1 + c.arc 2 + c.arc 3 = 2 * π by
          simpa [Fin.sum_univ_four] using c.arc_sum
        have hc' := show c'.arc 0 + c'.arc 1 + c'.arc 2 + c'.arc 3 = 2 * π by
          simpa [Fin.sum_univ_four] using c'.arc_sum
        linear_combination (1 - min ((k : ℝ) / (N : ℝ)) 1) * hc +
          min ((k : ℝ) / (N : ℝ)) 1 * hc' }
  have hpt0 : pt 0 = c := by ext i; simp [pt]
  have hptN : pt N = c' := by
    ext i
    have hNN : (N : ℝ) / (N : ℝ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos))
    simp [pt, hNN]
  have hstep : ∀ k : ℕ, k < N → CoordsReachable (pt k) (pt (k + 1)) := by
    intro k hk
    refine coordsReachable_of_close fun i ↦ ?_
    have hk0 : (k : ℝ) / (N : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (le_of_lt hk)) (Nat.cast_nonneg N)
    have hk1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg N)
    have hs1 : min ((k : ℝ) / (N : ℝ)) 1 = (k : ℝ) / (N : ℝ) := min_eq_left hk0
    have hs2 : min (((k + 1 : ℕ) : ℝ) / (N : ℝ)) 1 = ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      min_eq_left hk1
    have hdiff : (pt (k + 1)).arc i - (pt k).arc i = (c'.arc i - c.arc i) / (N : ℝ) := by
      dsimp only [pt]
      rw [hs1, hs2]
      push_cast
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      field_simp [hNne]
      ring
    have hdi : |c'.arc i - c.arc i| ≤ dmax := by
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hm_pt : m ≤ minArc (pt k) := by
      simp only [minArc, le_min_iff]
      have hge : ∀ j : Fin 4, m ≤ (pt k).arc j := fun j ↦ by
        dsimp only [pt]; rw [hs1]
        have hs0 : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)
        have hc : m ≤ c.arc j := le_trans (min_le_left _ _) (minArc_le c j)
        have hc' : m ≤ c'.arc j := le_trans (min_le_right _ _) (minArc_le c' j)
        nlinarith
      exact ⟨⟨hge 0, hge 1⟩, ⟨hge 2, hge 3⟩⟩
    rw [hdiff, abs_div, abs_of_pos (a := (N : ℝ)) (Nat.cast_pos.mpr hN_pos)]
    have hNgt : 6 * dmax / m < (N : ℝ) := hN
    have hlt : |c'.arc i - c.arc i| / (N : ℝ) < m / 6 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hN_pos) (by norm_num : (0 : ℝ) < 6)]
      have h6 : 6 * dmax < (N : ℝ) * m := (div_lt_iff₀ hm).mp hNgt
      linarith
    exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right hm_pt (by norm_num))
  have hchain : ∀ k : ℕ, k ≤ N → CoordsReachable (pt 0) (pt k) := by
    intro k hk
    induction k with
    | zero => exact CoordsReachable.refl (pt 0)
    | succ k ih =>
      exact CoordsReachable.trans (ih (Nat.le_of_succ_le hk)) (hstep k hk)
  rw [← hpt0, ← hptN]
  exact hchain N le_rfl

/-- Every `c : CyclicQuadCoords` reaches `CyclicQuadCoords.square` by finite morphs and recuts. -/
theorem coordsReachable_square (c : CyclicQuadCoords) :
    CoordsReachable c CyclicQuadCoords.square :=
  coordsReachable_all c CyclicQuadCoords.square

/-! ### Continuity and Density of Generic Morph Pairs -/

/-- The coordinate-to-`brahmaguptaRatio` map `(a₀, a₁, a₂) ↦ brahmaguptaRatio c.toPolygon` is
continuous at every `c : CyclicQuadCoords` with respect to parameter perturbations `δ → 0`
keeping positivity. -/
theorem continuousAt_brahmaguptaRatio_arcPath (a b : Fin 4 → ℝ)
    (ha : ∀ i : Fin 4, 0 < a i) (hsa : ∑ i : Fin 4, a i = 2 * π)
    (hsum_b : ∑ i : Fin 4, b i = 0) :
    let mkC : ∀ (t : ℝ), (∀ i, 0 < a i + t * b i) → CyclicQuadCoords :=
      fun t hp ↦ ⟨fun i ↦ a i + t * b i, hp, by
        rw [Finset.sum_add_distrib, hsa, ← Finset.mul_sum, hsum_b, mul_zero, add_zero]⟩
    ContinuousAt (fun t : ℝ ↦
      if h : ∀ i : Fin 4, 0 < a i + t * b i then
        brahmaguptaRatio (mkC t h).toPolygon
      else 0) 0 := by
  intro mkC
  let θ₁ : ℝ → ℝ := fun t ↦ a 0 + t * b 0
  let θ₂ : ℝ → ℝ := fun t ↦ (a 0 + t * b 0) + (a 1 + t * b 1)
  let θ₃ : ℝ → ℝ := fun t ↦ (a 0 + t * b 0) + (a 1 + t * b 1) + (a 2 + t * b 2)
  let fA : ℝ → ℝ := fun t ↦
    (2⁻¹ * ((Real.cos (θ₂ t) - Real.cos 0) * (Real.sin (θ₃ t) - Real.sin (θ₁ t)) -
      (Real.sin (θ₂ t) - Real.sin 0) * (Real.cos (θ₃ t) - Real.cos (θ₁ t)))) ^ 2
  let fB : ℝ → ℝ := fun t ↦
    let e := fun i : Fin 4 ↦ 2 * Real.sin ((a i + t * b i) / 2)
    let s := (e 0 + e 1 + e 2 + e 3) / 2
    (s - e 0) * (s - e 1) * (s - e 2) * (s - e 3)
  let c0 : CyclicQuadCoords := ⟨a, ha, hsa⟩
  have hB0 : fB 0 ≠ 0 := by
    have hpos := c0.isConvexCyclicQuad_toPolygon.brahmaguptaB2_pos
    have hBeq : brahmaguptaB2 c0.toPolygon = fB 0 := by
      rw [brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def,
        Polygon.perimeter_def, Fin.sum_univ_four]
      simp only [c0.edgeLength_toPolygon, c0, fB, zero_mul, add_zero]
      ring
    exact ne_of_gt (hBeq ▸ hpos)
  have hfA_cont : Continuous fA := by
    dsimp only [fA, θ₁, θ₂, θ₃]
    fun_prop
  have hfB_cont : Continuous fB := by
    dsimp only [fB]
    fun_prop
  have hdiv : ContinuousAt (fun t ↦ fA t / fB t) 0 :=
    hfA_cont.continuousAt.div hfB_cont.continuousAt hB0
  have hopen : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin 4, 0 < a i + t * b i := by
    rw [Filter.eventually_all]
    intro i
    exact (Continuous.continuousAt (by fun_prop : Continuous fun t : ℝ ↦ a i + t * b i)).eventually
      (isOpen_Ioi.mem_nhds (by dsimp only; rw [zero_mul, add_zero]; exact ha i))
  refine hdiv.congr ?_
  filter_upwards [hopen] with t ht
  rw [dite_eq_left_of_eq_true (eq_true ht)]
  let ct := mkC t ht
  have hA_eq : ct.toPolygon.signedArea stdPlaneOrientation ^ 2 = fA t := by
    rw [Polygon.signedArea_four_eq_diag, stdPlaneOrientation_areaForm_apply]
    simp only [ct, mkC, CyclicQuadCoords.toPolygon_apply, vsub_eq_sub, PiLp.sub_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, CyclicQuadCoords.vertexAngle_zero,
      CyclicQuadCoords.vertexAngle_one, CyclicQuadCoords.vertexAngle_two,
      CyclicQuadCoords.vertexAngle_three, fA, θ₁, θ₂, θ₃]
  have hB_eq : brahmaguptaB2 ct.toPolygon = fB t := by
    rw [brahmaguptaB2_def, Fin.prod_univ_four, Polygon.semiperimeter_def,
      Polygon.perimeter_def, Fin.sum_univ_four]
    simp only [ct.edgeLength_toPolygon, fB, ct, mkC]
    ring
  rw [brahmaguptaRatio_def, hA_eq, hB_eq]

/-- For any `c : CyclicQuadCoords`, valid morph parameter `t`, and `ε > 0`, there exists an
arbitrarily small perturbation `δ ∈ (0, ε)` along `b = (1, -1, 0, 0)` yielding generic
`CyclicQuadCoords` `c'` and `cm' = c'.morph t` (`arc 0 ≠ arc 2 ∧ arc 1 ≠ arc 3`). -/
theorem exists_generic_approx_morph (c : CyclicQuadCoords) {t : ℝ} (h0 : 0 < c.arc 0 + t)
    (h1 : 0 < c.arc 1 - t) (h2 : 0 < c.arc 2 + t) (h3 : 0 < c.arc 3 - t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ), 0 < δ ∧ δ < ε ∧
      ∃ (hc : ∀ i : Fin 4, 0 < c.arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i)
        (hm : ∀ i : Fin 4,
          0 < (c.morph h0 h1 h2 h3).arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i),
        let c' : CyclicQuadCoords := ⟨fun i ↦ c.arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i, hc,
          by
            rw [Finset.sum_add_distrib, c.arc_sum, ← Finset.mul_sum]
            simp [Fin.sum_univ_four]⟩
        let cm' : CyclicQuadCoords :=
          ⟨fun i ↦ (c.morph h0 h1 h2 h3).arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i, hm, by
            rw [Finset.sum_add_distrib, (c.morph h0 h1 h2 h3).arc_sum, ← Finset.mul_sum]
            simp [Fin.sum_univ_four]⟩
        c'.arc 0 ≠ c'.arc 2 ∧ c'.arc 1 ≠ c'.arc 3 ∧
          cm'.arc 0 ≠ cm'.arc 2 ∧ cm'.arc 1 ≠ cm'.arc 3 ∧
          ∃ (h0' : 0 < c'.arc 0 + t) (h1' : 0 < c'.arc 1 - t)
            (h2' : 0 < c'.arc 2 + t) (h3' : 0 < c'.arc 3 - t),
            cm' = c'.morph h0' h1' h2' h3' := by
  let u : ℝ := min ε (min (c.arc 1) (c.arc 1 - t))
  have hu : 0 < u := lt_min hε (lt_min (c.arc_pos 1) h1)
  let r1 : ℝ := c.arc 2 - c.arc 0
  let r2 : ℝ := c.arc 1 - c.arc 3
  have hpick : ∃ δ : ℝ, 0 < δ ∧ δ < u ∧ δ ≠ r1 ∧ δ ≠ r2 := by
    by_cases h21 : u / 2 = r1
    · by_cases h32 : u / 3 = r2
      · refine ⟨u / 4, by linarith, by linarith, ?_, ?_⟩ <;> linarith
      · refine ⟨u / 3, by linarith, by linarith, ?_, h32⟩; linarith
    · by_cases h22 : u / 2 = r2
      · by_cases h31 : u / 3 = r1
        · refine ⟨u / 4, by linarith, by linarith, ?_, ?_⟩ <;> linarith
        · refine ⟨u / 3, by linarith, by linarith, h31, ?_⟩; linarith
      · exact ⟨u / 2, by linarith, by linarith, h21, h22⟩
  obtain ⟨δ, hδ0, hδu, hδr1, hδr2⟩ := hpick
  have hδε : δ < ε := lt_of_lt_of_le hδu (min_le_left _ _)
  have hδc1 : δ < c.arc 1 := lt_of_lt_of_le hδu (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδm1 : δ < c.arc 1 - t :=
    lt_of_lt_of_le hδu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hd0 : (![1, -1, 0, 0] : Fin 4 → ℝ) 0 = 1 := rfl
  have hd1 : (![1, -1, 0, 0] : Fin 4 → ℝ) 1 = -1 := rfl
  have hd2 : (![1, -1, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have hd3 : (![1, -1, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  have hc : ∀ i : Fin 4, 0 < c.arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · rw [hd0]; linarith [c.arc_pos 0]
    · rw [hd1]; linarith
    · rw [hd2]; linarith [c.arc_pos 2]
    · rw [hd3]; linarith [c.arc_pos 3]
  have hm : ∀ i : Fin 4,
      0 < (c.morph h0 h1 h2 h3).arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
    · rw [hd0, CyclicQuadCoords.morph_arc_zero]; linarith
    · rw [hd1, CyclicQuadCoords.morph_arc_one]; linarith
    · rw [hd2, CyclicQuadCoords.morph_arc_two]; linarith
    · rw [hd3, CyclicQuadCoords.morph_arc_three]; linarith
  let c' : CyclicQuadCoords :=
    ⟨fun i ↦ c.arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i, hc,
      by
        rw [Finset.sum_add_distrib, c.arc_sum, ← Finset.mul_sum]
        simp [Fin.sum_univ_four]⟩
  let cm' : CyclicQuadCoords :=
    ⟨fun i ↦ (c.morph h0 h1 h2 h3).arc i + δ * (![1, -1, 0, 0] : Fin 4 → ℝ) i, hm, by
      rw [Finset.sum_add_distrib, (c.morph h0 h1 h2 h3).arc_sum, ← Finset.mul_sum]
      simp [Fin.sum_univ_four]⟩
  have h02 : c'.arc 0 ≠ c'.arc 2 := fun h ↦ hδr1 (by
    change c.arc 0 + δ * 1 = c.arc 2 + δ * 0 at h; dsimp only [r1]; linarith)
  have h13 : c'.arc 1 ≠ c'.arc 3 := fun h ↦ hδr2 (by
    change c.arc 1 + δ * -1 = c.arc 3 + δ * 0 at h; dsimp only [r2]; linarith)
  have hm02 : cm'.arc 0 ≠ cm'.arc 2 := by
    change (c.morph h0 h1 h2 h3).arc 0 + δ * 1 ≠ (c.morph h0 h1 h2 h3).arc 2 + δ * 0
    rw [CyclicQuadCoords.morph_arc_zero, CyclicQuadCoords.morph_arc_two]
    intro h; exact hδr1 (by dsimp only [r1]; linarith)
  have hm13 : cm'.arc 1 ≠ cm'.arc 3 := by
    change (c.morph h0 h1 h2 h3).arc 1 + δ * -1 ≠ (c.morph h0 h1 h2 h3).arc 3 + δ * 0
    rw [CyclicQuadCoords.morph_arc_one, CyclicQuadCoords.morph_arc_three]
    intro h; exact hδr2 (by dsimp only [r2]; linarith)
  have h0' : 0 < c'.arc 0 + t := by change 0 < c.arc 0 + δ * 1 + t; linarith
  have h1' : 0 < c'.arc 1 - t := by change 0 < c.arc 1 + δ * -1 - t; linarith
  have h2' : 0 < c'.arc 2 + t := by change 0 < c.arc 2 + δ * 0 + t; linarith
  have h3' : 0 < c'.arc 3 - t := by change 0 < c.arc 3 + δ * 0 - t; linarith
  refine ⟨δ, hδ0, hδε, hc, hm, h02, h13, hm02, hm13, h0', h1', h2', h3', ?_⟩
  ext i
  fin_cases i <;> dsimp only [Fin.reduceFinMk, Fin.isValue]
  · change (c.morph h0 h1 h2 h3).arc 0 + δ * 1 = (c'.morph h0' h1' h2' h3').arc 0
    rw [CyclicQuadCoords.morph_arc_zero, CyclicQuadCoords.morph_arc_zero]
    change c.arc 0 + t + δ * 1 = c.arc 0 + δ * 1 + t
    ring
  · change (c.morph h0 h1 h2 h3).arc 1 + δ * -1 = (c'.morph h0' h1' h2' h3').arc 1
    rw [CyclicQuadCoords.morph_arc_one, CyclicQuadCoords.morph_arc_one]
    change c.arc 1 - t + δ * -1 = c.arc 1 + δ * -1 - t
    ring
  · change (c.morph h0 h1 h2 h3).arc 2 + δ * 0 = (c'.morph h0' h1' h2' h3').arc 2
    rw [CyclicQuadCoords.morph_arc_two, CyclicQuadCoords.morph_arc_two]
    change c.arc 2 + t + δ * 0 = c.arc 2 + δ * 0 + t
    ring
  · change (c.morph h0 h1 h2 h3).arc 3 + δ * 0 = (c'.morph h0' h1' h2' h3').arc 3
    rw [CyclicQuadCoords.morph_arc_three, CyclicQuadCoords.morph_arc_three]
    change c.arc 3 - t + δ * 0 = c.arc 3 + δ * 0 - t
    ring

end Papers.arxiv_2201_07743
