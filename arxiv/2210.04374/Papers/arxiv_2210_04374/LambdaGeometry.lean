module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. A. Ilyukhin, "The Fermat-Torricelli
   problem in the case of three-point sets in normed planes", arXiv:2210.04374,
   https://arxiv.org/abs/2210.04374. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.Polygon.Regular.Inradius
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regular $2\lambda$-Gon Normed Planes and Support-Functional Geometry

This module constructs the canonical regular $2\lambda$-gon normed plane ($\lambda \ge 2$) as a
Minkowski normed space over `EuclideanSpace ℝ (Fin 2)` and establishes the unit-sphere,
extreme-point, edge-support functional, and trigonometric identities needed to analyze the
Fermat--Torricelli uniqueness problem on $\lambda$-planes:

* **Regular $2\lambda$-gon unit ball (`regular2LamPolygon`, `lambdaNormBall`)**:
  inradius-parameterized regular $2\lambda$-gon centered at the origin with central negation
  symmetry, interiority of the origin, centered symmetric convex body structure
  (`isCenteredSymmetricConvexBody_lambdaNormBall`), and two-dimensional Minkowski space carrier
  `LambdaNormedPlane`.
* **Unit sphere, extreme points, and edge support functionals**: identification of the unit
  sphere with the polygonal boundary (`sphere_lambdaNormedPlane_eq`), identification of the extreme
  points of the closed unit ball with the polygon vertices
  (`extremePoints_ball_lambdaNormedPlane_eq`), unit-norm edge support functionals
  `edgeSupportDual`, active-face characterization (`edgeSupportDual_apply_eq_one_iff`), uniqueness
  of norming functionals at open-edge points (`eq_edgeSupportDual_of_mem_openSegment`), and
  vertex/open-edge dichotomy on the unit sphere (`mem_openSegment_or_vertex_of_mem_sphere`,
  `not_mem_openSegment_of_mem_vertexSet`).
* **Trigonometric and planar vector bounds**: $120^\circ$ angle characterization for three
  equal-norm zero-sum planar vectors (`angle_eq_two_pi_div_three_of_equal_norm_sum_eq_zero`),
  sharp $\arctan$ bounds (`arctan_sqrt_four_tan_sq_add_three_lt_and_gt`) ruling out rational
  multiples $k\pi / n$ when $3 \nmid n$ (`not_exists_int_mul_pi_div_eq_arctan`), and the sine
  bound `sin_pi_div_le_half_of_six_le`.

## Main declarations

* `Papers.arxiv_2210_04374.regular2LamPolygon`,
  `Papers.arxiv_2210_04374.regular2LamPolygon_add_half`,
  `Papers.arxiv_2210_04374.regular2LamPolygon_neg`,
  `Papers.arxiv_2210_04374.lambdaNormBall`,
  `Papers.arxiv_2210_04374.isCenteredSymmetricConvexBody_lambdaNormBall`,
  `Papers.arxiv_2210_04374.LambdaNormedPlane`,
  `Papers.arxiv_2210_04374.instFactFinrankLambdaNormedPlane`.
* `Papers.arxiv_2210_04374.sphere_lambdaNormedPlane_eq`,
  `Papers.arxiv_2210_04374.extremePoints_ball_lambdaNormedPlane_eq`,
  `Papers.arxiv_2210_04374.edgeOutwardNormal`,
  `Papers.arxiv_2210_04374.edgeSupportDual`,
  `Papers.arxiv_2210_04374.norm_edgeSupportDual`,
  `Papers.arxiv_2210_04374.edgeSupportDual_apply_le_one`,
  `Papers.arxiv_2210_04374.edgeSupportDual_apply_eq_one_iff`,
  `Papers.arxiv_2210_04374.eq_edgeSupportDual_of_mem_openSegment`,
  `Papers.arxiv_2210_04374.mem_openSegment_or_vertex_of_mem_sphere`,
  `Papers.arxiv_2210_04374.not_mem_openSegment_of_mem_vertexSet`.
* `Papers.arxiv_2210_04374.angle_eq_two_pi_div_three_of_equal_norm_sum_eq_zero`,
  `Papers.arxiv_2210_04374.arctan_sqrt_four_tan_sq_add_three_lt_and_gt`,
  `Papers.arxiv_2210_04374.not_exists_int_mul_pi_div_eq_arctan`,
  `Papers.arxiv_2210_04374.sin_pi_div_le_half_of_six_le`.

## Source correspondence

* D. A. Ilyukhin, "The Fermat--Torricelli problem in the case of three-point sets in normed
  planes", `arXiv:2210.04374`, Section 4 ($\lambda$-normed planes).

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Real RealInnerProductSpace EuclideanGeometry Topology

namespace Papers.arxiv_2210_04374

/-! ### Regular $2\lambda$-gon unit ball and Minkowski normed plane -/

/-- Canonical regular $2\lambda$-gon in `EuclideanSpace ℝ (Fin 2)` centered at the origin with
inradius `r` and initial vertex angle `θ₀`. -/
noncomputable def regular2LamPolygon (lam : ℕ) (r θ₀ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (2 * lam) :=
  Polygon.regularOfInradius (2 * lam) 0 r θ₀

/-- Definitional expansion of `regular2LamPolygon`. -/
theorem regular2LamPolygon_def (lam : ℕ) (r θ₀ : ℝ) :
    regular2LamPolygon lam r θ₀ = Polygon.regularOfInradius (2 * lam) 0 r θ₀ := rfl

/-- Coordinate evaluation of vertex `k` of `regular2LamPolygon`. -/
@[simp, grind =]
theorem regular2LamPolygon_apply (lam : ℕ) (r θ₀ : ℝ) (k : Fin (2 * lam)) (i : Fin 2) :
    regular2LamPolygon lam r θ₀ k i =
      if i = 0 then
        r / Real.cos (Real.pi / (2 * lam)) *
          Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * lam))
      else
        r / Real.cos (Real.pi / (2 * lam)) *
          Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * lam)) := by
  rw [regular2LamPolygon_def, Polygon.regularOfInradius_apply]
  simp

/-- Half-turn index shift `k + lam` negates the vertex of `regular2LamPolygon`. -/
theorem regular2LamPolygon_add_half (lam : ℕ) (r θ₀ : ℝ) {k : ℕ} (hk : k + lam < 2 * lam) :
    regular2LamPolygon lam r θ₀ ⟨k + lam, hk⟩ =
      -regular2LamPolygon lam r θ₀ ⟨k, by omega⟩ := by
  have hlam : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : θ₀ + 2 * Real.pi * ((k : ℝ) + (lam : ℝ)) / (2 * (lam : ℝ)) =
      (θ₀ + 2 * Real.pi * (k : ℝ) / (2 * (lam : ℝ))) + Real.pi := by
    field_simp [hlam]
    ring
  ext i
  fin_cases i
  · simp [regular2LamPolygon_apply, hang, Real.cos_add_pi, mul_neg]
  · simp [regular2LamPolygon_apply, hang, Real.sin_add_pi, mul_neg]

/-- General central negation symmetry on `Fin (2 * lam)` for `regular2LamPolygon`: adding
`lam` modulo `2 * lam` negates the vertex. -/
theorem regular2LamPolygon_neg (lam : ℕ) (r θ₀ : ℝ) (k : Fin (2 * lam)) :
    regular2LamPolygon lam r θ₀ (k + ⟨lam, by have := k.isLt; omega⟩) =
      -regular2LamPolygon lam r θ₀ k := by
  have hlt := k.isLt
  rcases lt_or_ge (k : ℕ) lam with hk | hk
  · have hval : k + ⟨lam, by omega⟩ = ⟨(k : ℕ) + lam, by omega⟩ := by
      ext
      simp only [Fin.val_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hval]
    exact regular2LamPolygon_add_half lam r θ₀ (by omega)
  · set m : ℕ := (k : ℕ) - lam
    have hkm : (k : ℕ) = m + lam := (Nat.sub_add_cancel hk).symm
    have hm_lt : m + lam < 2 * lam := hkm ▸ hlt
    have hk_eq : k = ⟨m + lam, hm_lt⟩ := Fin.ext hkm
    have hadd_eq : regular2LamPolygon lam r θ₀ (k + ⟨lam, by omega⟩) =
        regular2LamPolygon lam r θ₀ ⟨m, by omega⟩ := by
      congr 1
      ext
      simp only [Fin.val_add, hkm]
      rw [show m + lam + lam = m + 1 * (2 * lam) by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hadd_eq]
    conv_rhs => rw [hk_eq]
    rw [regular2LamPolygon_add_half lam r θ₀ hm_lt, neg_neg]

/-- The vertex set of `regular2LamPolygon` is invariant under negation. -/
theorem neg_mem_vertexSet_regular2LamPolygon (lam : ℕ) (r θ₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} :
    -x ∈ (regular2LamPolygon lam r θ₀).vertexSet ↔
      x ∈ (regular2LamPolygon lam r θ₀).vertexSet := by
  have haux : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ (regular2LamPolygon lam r θ₀).vertexSet →
        -y ∈ (regular2LamPolygon lam r θ₀).vertexSet := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k + ⟨lam, by have := k.isLt; omega⟩, regular2LamPolygon_neg lam r θ₀ k⟩
  exact ⟨fun hx ↦ by simpa using haux (-x) hx, haux x⟩

/-- Unit ball of the $\lambda$-normed plane: the convex hull of `regular2LamPolygon lam r θ₀`. -/
noncomputable def lambdaNormBall (lam : ℕ) (r θ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (regular2LamPolygon lam r θ₀).hull ℝ

/-- Definitional expansion of `lambdaNormBall`. -/
theorem lambdaNormBall_def (lam : ℕ) (r θ₀ : ℝ) :
    lambdaNormBall lam r θ₀ = (regular2LamPolygon lam r θ₀).hull ℝ := rfl

/-- Unit outward normal vector to edge `k` of `regular2LamPolygon lam r θ₀`, pointing in
direction `θ₀ + π / (2 * lam) + 2 * π * k / (2 * lam)`. -/
noncomputable def edgeOutwardNormal (lam : ℕ) (θ₀ : ℝ) (k : Fin (2 * lam)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (k : ℕ) / (2 * lam)),
     Real.sin (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (k : ℕ) / (2 * lam))]

/-- Definitional expansion of `edgeOutwardNormal`. -/
theorem edgeOutwardNormal_def (lam : ℕ) (θ₀ : ℝ) (k : Fin (2 * lam)) :
    edgeOutwardNormal lam θ₀ k =
      !₂[Real.cos (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (k : ℕ) / (2 * lam)),
         Real.sin (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (k : ℕ) / (2 * lam))] := rfl

/-- Coordinate evaluation of `edgeOutwardNormal`. -/
@[simp, grind =]
theorem edgeOutwardNormal_apply (lam : ℕ) (θ₀ : ℝ) (k : Fin (2 * lam)) (i : Fin 2) :
    edgeOutwardNormal lam θ₀ k i =
      if i = 0 then
        Real.cos (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (k : ℕ) / (2 * lam))
      else
        Real.sin (θ₀ + Real.pi / (2 * lam) + 2 * Real.pi * (k : ℕ) / (2 * lam)) := by
  fin_cases i <;> rfl

/-- Every `edgeOutwardNormal` has unit Euclidean norm. -/
theorem norm_edgeOutwardNormal (lam : ℕ) (θ₀ : ℝ) (k : Fin (2 * lam)) :
    ‖edgeOutwardNormal lam θ₀ k‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [edgeOutwardNormal_apply, Real.cos_sq_add_sin_sq]

private lemma pi_div_two_mul_mem_Ioo {lam : ℕ} (hlam : 2 ≤ lam) :
    Real.pi / (2 * (lam : ℝ)) ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have hn : (4 : ℝ) ≤ 2 * (lam : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * lam)
  exact ⟨div_pos Real.pi_pos (by linarith),
    (div_lt_div_iff₀ (by linarith) two_pos).mpr (by nlinarith [Real.pi_pos])⟩

private lemma cos_pi_div_two_mul_pos {lam : ℕ} (hlam : 2 ≤ lam) :
    0 < Real.cos (Real.pi / (2 * (lam : ℝ))) := by
  have hmem := pi_div_two_mul_mem_Ioo hlam
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩

private lemma tan_pi_div_two_mul_pos {lam : ℕ} (hlam : 2 ≤ lam) :
    0 < Real.tan (Real.pi / (2 * (lam : ℝ))) := by
  have hmem := pi_div_two_mul_mem_Ioo hlam
  exact Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hmem.2

private lemma isStrictlyPosConvex_regular2LamPolygon {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    (regular2LamPolygon lam r θ₀).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  rw [regular2LamPolygon_def]
  exact Polygon.isStrictlyPosConvex_regularOfInradius (by omega : 3 ≤ 2 * lam) 0 hr θ₀

private lemma inner_finTwo_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma regular2LamPolygon_finRotate_coord {lam : ℕ} (hlam : 2 ≤ lam) (r θ₀ : ℝ)
    (k : Fin (2 * lam)) :
    regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k) 0 =
      r / Real.cos (Real.pi / (2 * (lam : ℝ))) *
        Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) +
          2 * Real.pi / (2 * (lam : ℝ))) ∧
    regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k) 1 =
      r / Real.cos (Real.pi / (2 * (lam : ℝ))) *
        Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) +
          2 * Real.pi / (2 * (lam : ℝ))) := by
  have hn0 : 2 * (lam : ℝ) ≠ 0 := by positivity
  simp only [regular2LamPolygon_apply, ↓reduceIte, Fin.reduceEq]
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with hk
  · have hkn : 2 * (lam : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk.symm
    have hang : θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) +
        2 * Real.pi / (2 * (lam : ℝ)) = θ₀ + 2 * Real.pi := by
      rw [hkn]
      field_simp [hn0]
      ring
    rw [Nat.cast_zero, mul_zero, zero_div, add_zero, hang, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
    exact ⟨rfl, rfl⟩
  · have hang : θ₀ + 2 * Real.pi * (((k : ℕ) + 1 : ℕ) : ℝ) / (2 * (lam : ℝ)) =
        θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) + 2 * Real.pi / (2 * (lam : ℝ)) := by
      push_cast
      ring
    rw [hang]
    exact ⟨rfl, rfl⟩

/-- Exact signed-area formula for edge `k` of `regular2LamPolygon lam r θ₀` relative to
`edgeOutwardNormal lam θ₀ k`. -/
theorem areaForm_edgeVec_regular2LamPolygon_eq {lam : ℕ} (hlam : 2 ≤ lam) (r θ₀ : ℝ)
    (k : Fin (2 * lam)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.stdPlaneOrientation.areaForm
        ((regular2LamPolygon lam r θ₀).edgeVec k) (x -ᵥ regular2LamPolygon lam r θ₀ k) =
      2 * r * Real.tan (Real.pi / (2 * lam)) * (r - ⟪edgeOutwardNormal lam θ₀ k, x⟫) := by
  set δ : ℝ := Real.pi / (2 * (lam : ℝ))
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))
  set β : ℝ := α + δ
  set R : ℝ := r / Real.cos δ
  have hcos : Real.cos δ ≠ 0 := (cos_pi_div_two_mul_pos hlam).ne'
  obtain ⟨hx0, hx1⟩ := regular2LamPolygon_finRotate_coord hlam r θ₀ k
  have hβ_sub : β - δ = α := by dsimp [β]; ring
  have hβ_add : β + δ = α + 2 * Real.pi / (2 * (lam : ℝ)) := by dsimp [β, δ]; ring
  have hβ_def : θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) = β := by
    dsimp [β, α, δ]; ring
  have he0 : (regular2LamPolygon lam r θ₀).edgeVec k 0 =
      -(2 * r * Real.tan δ) * Real.sin β := by
    rw [Polygon.edgeVec_def, vsub_eq_sub, PiLp.sub_apply, hx0, regular2LamPolygon_apply]
    simp only [↓reduceIte]
    change R * Real.cos (α + 2 * Real.pi / (2 * (lam : ℝ))) - R * Real.cos α =
      -(2 * r * Real.tan δ) * Real.sin β
    rw [← hβ_add, ← hβ_sub, Real.cos_add, Real.cos_sub, Real.tan_eq_sin_div_cos]
    dsimp [R]
    field_simp [hcos]
    ring
  have he1 : (regular2LamPolygon lam r θ₀).edgeVec k 1 =
      (2 * r * Real.tan δ) * Real.cos β := by
    rw [Polygon.edgeVec_def, vsub_eq_sub, PiLp.sub_apply, hx1, regular2LamPolygon_apply]
    simp only [Fin.reduceEq, ↓reduceIte]
    change R * Real.sin (α + 2 * Real.pi / (2 * (lam : ℝ))) - R * Real.sin α =
      (2 * r * Real.tan δ) * Real.cos β
    rw [← hβ_add, ← hβ_sub, Real.sin_add, Real.sin_sub, Real.tan_eq_sin_div_cos]
    dsimp [R]
    field_simp [hcos]
    ring
  have hin : ⟪edgeOutwardNormal lam θ₀ k, x⟫ = Real.cos β * x 0 + Real.sin β * x 1 := by
    rw [inner_finTwo_eq]
    simp only [edgeOutwardNormal_apply, ↓reduceIte, Fin.reduceEq]
    rw [hβ_def]
  have hcos_sub : Real.cos β * Real.cos α + Real.sin β * Real.sin α = Real.cos δ := by
    rw [← Real.cos_sub, show β - α = δ by dsimp [β]; ring]
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply,
    PiLp.sub_apply, he0, he1, hin, regular2LamPolygon_apply, regular2LamPolygon_apply]
  simp only [↓reduceIte, Fin.reduceEq]
  change -(2 * r * Real.tan δ) * Real.sin β * (x 1 - R * Real.sin α) -
      2 * r * Real.tan δ * Real.cos β * (x 0 - R * Real.cos α) =
    2 * r * Real.tan δ * (r - (Real.cos β * x 0 + Real.sin β * x 1))
  rw [Real.tan_eq_sin_div_cos]
  dsimp [R]
  have hnum : r * Real.sin δ *
      (-(Real.sin β * (Real.cos δ * x 1 - r * Real.sin α)) -
        Real.cos β * (Real.cos δ * x 0 - r * Real.cos α)) =
      r * Real.sin δ * Real.cos δ * (r - (Real.cos β * x 0 + Real.sin β * x 1)) := by
    calc r * Real.sin δ *
          (-(Real.sin β * (Real.cos δ * x 1 - r * Real.sin α)) -
            Real.cos β * (Real.cos δ * x 0 - r * Real.cos α))
        = r * Real.sin δ *
            (r * (Real.cos β * Real.cos α + Real.sin β * Real.sin α) -
              Real.cos δ * (Real.cos β * x 0 + Real.sin β * x 1)) := by ring
      _ = r * Real.sin δ *
            (r * Real.cos δ - Real.cos δ * (Real.cos β * x 0 + Real.sin β * x 1)) := by
          rw [hcos_sub]
      _ = r * Real.sin δ * Real.cos δ * (r - (Real.cos β * x 0 + Real.sin β * x 1)) := by
          ring
  field_simp [hcos]
  exact hnum

/-- The regular $2\lambda$-gon unit ball `lambdaNormBall lam r θ₀` (`2 ≤ lam`, `0 < r`) is a
centered symmetric convex body in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCenteredSymmetricConvexBody_lambdaNormBall {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    Convex.IsCenteredSymmetricConvexBody (lambdaNormBall lam r θ₀) := by
  have hconv := isStrictlyPosConvex_regular2LamPolygon hlam hr θ₀
  refine ⟨(regular2LamPolygon lam r θ₀).convex_hull ℝ,
    (regular2LamPolygon lam r θ₀).isCompact_hull.isClosed,
    (regular2LamPolygon lam r θ₀).isBounded_hull, ?_, ?_⟩
  · have hint : interior (lambdaNormBall lam r θ₀) =
        ⋂ k : Fin (2 * lam),
          (regular2LamPolygon lam r θ₀).openEdgeHalfPlane
            EuclideanGeometry.stdPlaneOrientation k :=
      hconv.interior_hull_eq_iInter_openEdgeHalfPlane
    rw [hint]
    refine mem_iInter.mpr fun k ↦ Polygon.mem_openEdgeHalfPlane_iff.mpr ?_
    rw [areaForm_edgeVec_regular2LamPolygon_eq hlam r θ₀ k 0, inner_zero_right, sub_zero]
    exact mul_pos (mul_pos (mul_pos two_pos hr) (tan_pi_div_two_mul_pos hlam)) hr
  · intro x hx
    have hsub : (regular2LamPolygon lam r θ₀).hull ℝ ⊆
        {y : EuclideanSpace ℝ (Fin 2) | -y ∈ (regular2LamPolygon lam r θ₀).hull ℝ} := by
      rw [Polygon.hull_def]
      refine convexHull_min ?_ fun u hu v hv a b ha hb hab ↦ ?_
      · intro v hv
        exact subset_convexHull ℝ _
          ((neg_mem_vertexSet_regular2LamPolygon lam r θ₀).mpr hv)
      · change -(a • u + b • v) ∈ (regular2LamPolygon lam r θ₀).hull ℝ
        rw [neg_add, ← smul_neg, ← smul_neg]
        exact ((regular2LamPolygon lam r θ₀).convex_hull ℝ) hu hv ha hb hab
    exact hsub hx

/-- The $\lambda$-normed plane: `EuclideanSpace ℝ (Fin 2)` equipped with the Minkowski gauge norm
of the centered regular $2\lambda$-gon `lambdaNormBall lam r θ₀`. -/
abbrev LambdaNormedPlane (lam : ℕ) (hlam : 2 ≤ lam) (r : ℝ) (hr : 0 < r) (θ₀ : ℝ) :=
  Convex.MinkowskiNormedSpace (lambdaNormBall lam r θ₀)
    (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)

/-- `LambdaNormedPlane lam hlam r hr θ₀` is a two-dimensional real normed space. -/
instance instFactFinrankLambdaNormedPlane {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) : Fact (Module.finrank ℝ (LambdaNormedPlane lam hlam r hr θ₀) = 2) :=
  ⟨by rw [Convex.MinkowskiNormedSpace.finrank_eq, finrank_euclideanSpace_fin]⟩

/-! ### Unit sphere, extreme points, and edge support functionals -/

/-- The unit sphere of `LambdaNormedPlane lam hlam r hr θ₀` is the preimage of the polygonal
boundary `(regular2LamPolygon lam r θ₀).boundary ℝ`. -/
theorem sphere_lambdaNormedPlane_eq {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 =
      Convex.MinkowskiNormedSpace.ofMinkowski ⁻¹' (regular2LamPolygon lam r θ₀).boundary ℝ := by
  have hconv := isStrictlyPosConvex_regular2LamPolygon hlam hr θ₀
  have hfront : frontier (lambdaNormBall lam r θ₀) =
      (regular2LamPolygon lam r θ₀).boundary ℝ :=
    hconv.frontier_hull_eq_boundary
  rw [Convex.MinkowskiNormedSpace.sphere_zero_one_eq, hfront]

/-- The extreme points of the closed unit ball of `LambdaNormedPlane lam hlam r hr θ₀` are
precisely the preimage of the vertices `(regular2LamPolygon lam r θ₀).vertexSet`. -/
theorem extremePoints_ball_lambdaNormedPlane_eq {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) :
    extremePoints ℝ (Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1) =
      Convex.MinkowskiNormedSpace.ofMinkowski ⁻¹'
        (regular2LamPolygon lam r θ₀).vertexSet := by
  have hconv := isStrictlyPosConvex_regular2LamPolygon hlam hr θ₀
  have hext : extremePoints ℝ (lambdaNormBall lam r θ₀) =
      (regular2LamPolygon lam r θ₀).vertexSet :=
    hconv.extremePoints_hull
  rw [Convex.MinkowskiNormedSpace.extremePoints_closedBall_eq, hext]

/-- Supporting dual functional `x ↦ r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, x.ofMinkowski⟫` associated
to edge `k` of `regular2LamPolygon lam r θ₀`. -/
noncomputable def edgeSupportDual {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (r⁻¹ • edgeOutwardNormal lam θ₀ k)).comp
    (Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
      (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)).toContinuousLinearMap

/-- Definitional expansion of `edgeSupportDual`. -/
theorem edgeSupportDual_def {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) :
    edgeSupportDual hlam hr θ₀ k =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (r⁻¹ • edgeOutwardNormal lam θ₀ k)).comp
        (Convex.MinkowskiNormedSpace.continuousLinearEquiv (lambdaNormBall lam r θ₀)
          (isCenteredSymmetricConvexBody_lambdaNormBall hlam hr θ₀)).toContinuousLinearMap :=
  rfl

/-- Evaluation of `edgeSupportDual hlam hr θ₀ k` on `x : LambdaNormedPlane lam hlam r hr θ₀`. -/
@[simp, grind =]
theorem edgeSupportDual_apply {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) (x : LambdaNormedPlane lam hlam r hr θ₀) :
    edgeSupportDual hlam hr θ₀ k x = r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, x.ofMinkowski⟫ := by
  change ⟪r⁻¹ • edgeOutwardNormal lam θ₀ k, x.ofMinkowski⟫ = _
  rw [real_inner_smul_left]

private lemma inner_edgeOutwardNormal_regular2LamPolygon_self {lam : ℕ} (hlam : 2 ≤ lam)
    (r θ₀ : ℝ) (k : Fin (2 * lam)) :
    ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ k⟫ = r := by
  set δ : ℝ := Real.pi / (2 * (lam : ℝ))
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))
  set β : ℝ := α + δ
  have hcos : Real.cos δ ≠ 0 := (cos_pi_div_two_mul_pos hlam).ne'
  have hβ_def : θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) = β := by
    dsimp [β, α, δ]; ring
  rw [inner_finTwo_eq]
  simp only [edgeOutwardNormal_apply, regular2LamPolygon_apply, ↓reduceIte, Fin.reduceEq]
  rw [hβ_def]
  change Real.cos β * (r / Real.cos δ * Real.cos α) +
      Real.sin β * (r / Real.cos δ * Real.sin α) = r
  calc Real.cos β * (r / Real.cos δ * Real.cos α) +
        Real.sin β * (r / Real.cos δ * Real.sin α)
      = (r / Real.cos δ) * (Real.cos β * Real.cos α + Real.sin β * Real.sin α) := by ring
    _ = (r / Real.cos δ) * Real.cos δ := by
          rw [← Real.cos_sub, show β - α = δ by dsimp [β]; ring]
    _ = r := div_mul_cancel₀ r hcos

private lemma inner_edgeOutwardNormal_regular2LamPolygon_finRotate {lam : ℕ} (hlam : 2 ≤ lam)
    (r θ₀ : ℝ) (k : Fin (2 * lam)) :
    ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)⟫ = r := by
  set δ : ℝ := Real.pi / (2 * (lam : ℝ))
  set α : ℝ := θ₀ + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ))
  set β : ℝ := α + δ
  have hcos : Real.cos δ ≠ 0 := (cos_pi_div_two_mul_pos hlam).ne'
  have hβ_def : θ₀ + Real.pi / (2 * (lam : ℝ)) + 2 * Real.pi * (k : ℕ) / (2 * (lam : ℝ)) = β := by
    dsimp [β, α, δ]; ring
  obtain ⟨hx0, hx1⟩ := regular2LamPolygon_finRotate_coord hlam r θ₀ k
  rw [inner_finTwo_eq, hx0, hx1]
  simp only [edgeOutwardNormal_apply, ↓reduceIte, Fin.reduceEq]
  rw [hβ_def]
  change Real.cos β * (r / Real.cos δ * Real.cos (α + 2 * Real.pi / (2 * (lam : ℝ)))) +
      Real.sin β * (r / Real.cos δ * Real.sin (α + 2 * Real.pi / (2 * (lam : ℝ)))) = r
  have hα_eq : α + 2 * Real.pi / (2 * (lam : ℝ)) = β + δ := by dsimp [β, δ]; ring
  rw [hα_eq]
  calc Real.cos β * (r / Real.cos δ * Real.cos (β + δ)) +
        Real.sin β * (r / Real.cos δ * Real.sin (β + δ))
      = (r / Real.cos δ) *
          (Real.cos β * Real.cos (β + δ) + Real.sin β * Real.sin (β + δ)) := by ring
    _ = (r / Real.cos δ) * Real.cos (-δ) := by
          rw [← Real.cos_sub, show β - (β + δ) = -δ by ring]
    _ = r := by rw [Real.cos_neg]; exact div_mul_cancel₀ r hcos

/-- Every point `x` in the closed unit ball of `LambdaNormedPlane lam hlam r hr θ₀` satisfies
`edgeSupportDual hlam hr θ₀ k x ≤ 1`. -/
theorem edgeSupportDual_apply_le_one {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) (x : LambdaNormedPlane lam hlam r hr θ₀)
    (hx : x ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1) :
    edgeSupportDual hlam hr θ₀ k x ≤ 1 := by
  have hconv := isStrictlyPosConvex_regular2LamPolygon hlam hr θ₀
  rw [Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff] at hx
  have hmem := mem_iInter.mp
    (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex hx) k
  rw [Polygon.mem_closedEdgeHalfPlane_iff,
    areaForm_edgeVec_regular2LamPolygon_eq hlam r θ₀ k x.ofMinkowski] at hmem
  have hcoeff : 0 < 2 * r * Real.tan (Real.pi / (2 * lam)) :=
    mul_pos (mul_pos two_pos hr) (tan_pi_div_two_mul_pos hlam)
  have hle : ⟪edgeOutwardNormal lam θ₀ k, x.ofMinkowski⟫ ≤ r := by
    by_contra! hgt
    have hneg : 2 * r * Real.tan (Real.pi / (2 * lam)) *
        (r - ⟪edgeOutwardNormal lam θ₀ k, x.ofMinkowski⟫) < 0 :=
      mul_neg_of_pos_of_neg hcoeff (sub_neg.mpr hgt)
    linarith
  rw [edgeSupportDual_apply, inv_mul_le_one₀ hr]
  exact hle

/-- Every edge support functional `edgeSupportDual hlam hr θ₀ k` has dual operator norm `1`. -/
theorem norm_edgeSupportDual {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) :
    ‖edgeSupportDual hlam hr θ₀ k‖ = 1 := by
  let φ := edgeSupportDual hlam hr θ₀ k
  have hle : ‖φ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound φ zero_le_one fun x ↦ ?_
    rw [one_mul, Real.norm_eq_abs]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hunit : (‖x‖⁻¹ • x) ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hx_pos.ne']
      have hnunit : (-(‖x‖⁻¹ • x)) ∈
          Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
        rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
      have h1 : ‖x‖⁻¹ * φ x ≤ 1 := by
        simpa [φ, map_smul, smul_eq_mul] using edgeSupportDual_apply_le_one hlam hr θ₀ k _ hunit
      have h2 : -(‖x‖⁻¹ * φ x) ≤ 1 := by
        simpa [φ, map_neg, map_smul, smul_eq_mul] using
          edgeSupportDual_apply_le_one hlam hr θ₀ k _ hnunit
      rw [abs_le]
      constructor
      · calc -‖x‖ = ‖x‖ * (-1) := by ring
          _ ≤ ‖x‖ * (‖x‖⁻¹ * φ x) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
          _ = φ x := by rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
      · calc φ x = ‖x‖ * (‖x‖⁻¹ * φ x) := by rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
          _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left h1 hx_pos.le
          _ = ‖x‖ := mul_one _
  let v : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ k)
  have hv_sphere : v ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    rw [sphere_lambdaNormedPlane_eq]
    exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ k
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_sphere
  have hφv : φ v = 1 := by
    dsimp [φ, v]
    rw [edgeSupportDual_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
      inner_edgeOutwardNormal_regular2LamPolygon_self hlam r θ₀ k, inv_mul_cancel₀ hr.ne']
  have hge : 1 ≤ ‖φ‖ := by
    calc (1 : ℝ) = ‖φ v‖ := by rw [hφv, norm_one]
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ = ‖φ‖ := by rw [hv_norm, mul_one]
  exact le_antisymm hle hge

private lemma edgeSupportDual_apply_vertex_lt_one_of_ne {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) {k m : Fin (2 * lam)} (hmk : m ≠ k)
    (hmrot : m ≠ finRotate (2 * lam) k) :
    edgeSupportDual hlam hr θ₀ k
      (Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ m)) < 1 := by
  have hconv := isStrictlyPosConvex_regular2LamPolygon hlam hr θ₀
  have hopen := hconv.vertex_mem_openEdgeHalfPlane k m hmk hmrot
  rw [Polygon.mem_openEdgeHalfPlane_iff,
    areaForm_edgeVec_regular2LamPolygon_eq hlam r θ₀ k (regular2LamPolygon lam r θ₀ m)] at hopen
  have hcoeff : 0 < 2 * r * Real.tan (Real.pi / (2 * lam)) :=
    mul_pos (mul_pos two_pos hr) (tan_pi_div_two_mul_pos hlam)
  have hlt : ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫ < r := by
    by_contra! hge
    have hnonpos : 2 * r * Real.tan (Real.pi / (2 * lam)) *
        (r - ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff.le (sub_nonpos.mpr hge)
    linarith
  rw [edgeSupportDual_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
    inv_mul_lt_one₀ hr]
  exact hlt

/-- Characterization of the active boundary face of `edgeSupportDual hlam hr θ₀ k` on the unit
sphere: `edgeSupportDual hlam hr θ₀ k x = 1` iff `x.ofMinkowski` lies on edge `k` of
`regular2LamPolygon lam r θ₀`. -/
theorem edgeSupportDual_apply_eq_one_iff {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ)
    (k : Fin (2 * lam)) {x : LambdaNormedPlane lam hlam r hr θ₀}
    (hx : x ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1) :
    edgeSupportDual hlam hr θ₀ k x = 1 ↔
      x.ofMinkowski ∈ segment ℝ (regular2LamPolygon lam r θ₀ k)
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) := by
  classical
  constructor
  · intro hφx
    have hx_hull : x.ofMinkowski ∈ (regular2LamPolygon lam r θ₀).hull ℝ := by
      rw [← lambdaNormBall_def, ← Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
      exact Metric.sphere_subset_closedBall hx
    rw [Polygon.hull_def, Polygon.vertexSet_def,
      convexHull_range_eq_exists_affineCombination] at hx_hull
    obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hx_hull
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] at hcomb
    have hver_le : ∀ m : Fin (2 * lam),
        r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫ ≤ 1 := fun m ↦ by
      have hm_ball : Convex.MinkowskiNormedSpace.toMinkowski _ _
          (regular2LamPolygon lam r θ₀ m) ∈
          Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
        rw [Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
        exact (regular2LamPolygon lam r θ₀).apply_mem_hull ℝ m
      simpa using edgeSupportDual_apply_le_one hlam hr θ₀ k _ hm_ball
    have hinner_sum : ∑ m ∈ s,
        w m * (r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫) = 1 := by
      calc ∑ m ∈ s, w m * (r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫)
          = r⁻¹ * ∑ m ∈ s, w m *
              ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              ring
        _ = r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k,
              ∑ m ∈ s, w m • regular2LamPolygon lam r θ₀ m⟫ := by
              rw [inner_sum]
              simp_rw [real_inner_smul_right]
        _ = edgeSupportDual hlam hr θ₀ k x := by
              rw [hcomb, edgeSupportDual_apply]
        _ = 1 := hφx
    have hdiff_zero :
        ∑ m ∈ s, w m *
          (1 - r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫) = 0 := by
      have hsub : ∀ m ∈ s,
          w m * (1 - r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫) =
            w m - w m * (r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫) :=
        fun m _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, hw_sum, hinner_sum, sub_self]
    have hterm_zero : ∀ m ∈ s,
        w m * (1 - r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦
        mul_nonneg (hw_nn m hm) (sub_nonneg.mpr (hver_le m))).mp hdiff_zero
    have hsupp : ∀ m ∈ s, m ≠ k → m ≠ finRotate (2 * lam) k → w m = 0 :=
      fun m hm hmk hmrot ↦ by
        have hlt : r⁻¹ * ⟪edgeOutwardNormal lam θ₀ k, regular2LamPolygon lam r θ₀ m⟫ < 1 := by
          simpa using edgeSupportDual_apply_vertex_lt_one_of_ne hlam hr θ₀ hmk hmrot
        exact (mul_eq_zero.mp (hterm_zero m hm)).resolve_right (sub_pos.mpr hlt).ne'
    let k' : Fin (2 * lam) := finRotate (2 * lam) k
    have hkk' : k ≠ k' := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [Fin.coe_finRotate_eq_ite] at hval
      split_ifs at hval <;> omega
    let w₀ : ℝ := if k ∈ s then w k else 0
    let w₁ : ℝ := if k' ∈ s then w k' else 0
    have hw₀_nn : 0 ≤ w₀ := by
      dsimp [w₀]
      split_ifs with hk
      · exact hw_nn k hk
      · exact le_rfl
    have hw₁_nn : 0 ≤ w₁ := by
      dsimp [w₁]
      split_ifs with hk'
      · exact hw_nn k' hk'
      · exact le_rfl
    have hw_pair_sum : w₀ + w₁ = 1 := by
      have hsum_inter : ∑ m ∈ s, w m = ∑ m ∈ s ∩ {k, k'}, w m := by
        refine (Finset.sum_subset Finset.inter_subset_left fun m hm hnot ↦ ?_).symm
        simp only [Finset.mem_inter, hm, Finset.mem_insert, Finset.mem_singleton, true_and,
          not_or] at hnot
        exact hsupp m hm hnot.1 hnot.2
      have hsum_congr : ∑ m ∈ s ∩ {k, k'}, w m =
          ∑ m ∈ s ∩ {k, k'}, (if m ∈ s then w m else 0) :=
        Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_inter.mp hm).1]
      have hsum_two : (∑ m ∈ s ∩ {k, k'}, if m ∈ s then w m else 0) =
          ∑ m ∈ ({k, k'} : Finset (Fin (2 * lam))), if m ∈ s then w m else 0 := by
        refine Finset.sum_subset Finset.inter_subset_right fun m hm hnot ↦ ?_
        have hnot_s : m ∉ s := fun hms ↦ hnot (Finset.mem_inter.mpr ⟨hms, hm⟩)
        simp [hnot_s]
      have hpair : (∑ m ∈ ({k, k'} : Finset (Fin (2 * lam))), if m ∈ s then w m else 0) =
          w₀ + w₁ := Finset.sum_pair hkk'
      rw [hsum_inter, hsum_congr, hsum_two, hpair] at hw_sum
      exact hw_sum
    have hcomb_pair : w₀ • regular2LamPolygon lam r θ₀ k +
        w₁ • regular2LamPolygon lam r θ₀ k' = x.ofMinkowski := by
      have hsum_inter : ∑ m ∈ s, w m • regular2LamPolygon lam r θ₀ m =
          ∑ m ∈ s ∩ {k, k'}, w m • regular2LamPolygon lam r θ₀ m := by
        refine (Finset.sum_subset Finset.inter_subset_left fun m hm hnot ↦ ?_).symm
        simp only [Finset.mem_inter, hm, Finset.mem_insert, Finset.mem_singleton, true_and,
          not_or] at hnot
        rw [hsupp m hm hnot.1 hnot.2, zero_smul]
      have hsum_congr : ∑ m ∈ s ∩ {k, k'}, w m • regular2LamPolygon lam r θ₀ m =
          ∑ m ∈ s ∩ {k, k'}, (if m ∈ s then w m else 0) • regular2LamPolygon lam r θ₀ m :=
        Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_inter.mp hm).1]
      have hsum_two : (∑ m ∈ s ∩ {k, k'},
            (if m ∈ s then w m else 0) • regular2LamPolygon lam r θ₀ m) =
          ∑ m ∈ ({k, k'} : Finset (Fin (2 * lam))),
            (if m ∈ s then w m else 0) • regular2LamPolygon lam r θ₀ m := by
        refine Finset.sum_subset Finset.inter_subset_right fun m hm hnot ↦ ?_
        have hnot_s : m ∉ s := fun hms ↦ hnot (Finset.mem_inter.mpr ⟨hms, hm⟩)
        simp [hnot_s]
      have hpair : (∑ m ∈ ({k, k'} : Finset (Fin (2 * lam))),
            (if m ∈ s then w m else 0) • regular2LamPolygon lam r θ₀ m) =
          w₀ • regular2LamPolygon lam r θ₀ k + w₁ • regular2LamPolygon lam r θ₀ k' :=
        Finset.sum_pair hkk'
      rw [← hcomb, hsum_inter, hsum_congr, hsum_two, hpair]
    exact ⟨w₀, w₁, hw₀_nn, hw₁_nn, hw_pair_sum, hcomb_pair⟩
  · rintro ⟨a, b, _, _, hab, hcomb⟩
    rw [edgeSupportDual_apply, ← hcomb, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_edgeOutwardNormal_regular2LamPolygon_self hlam r θ₀ k,
      inner_edgeOutwardNormal_regular2LamPolygon_finRotate hlam r θ₀ k]
    calc r⁻¹ * (a * r + b * r) = (a + b) * (r⁻¹ * r) := by ring
      _ = 1 := by rw [hab, inv_mul_cancel₀ hr.ne', mul_one]

/-- Uniqueness of norming functionals on open edge segments: if `u` lies on the unit sphere and
`u.ofMinkowski` lies in the open edge segment of edge `k`, then `edgeSupportDual hlam hr θ₀ k` is
the unique norm-1 dual functional attaining `1` at `u`. -/
theorem eq_edgeSupportDual_of_mem_openSegment {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {k : Fin (2 * lam)} {u : LambdaNormedPlane lam hlam r hr θ₀}
    (hu_sphere : u ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1)
    (hu_seg : u.ofMinkowski ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ k)
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)))
    {φ : StrongDual ℝ (LambdaNormedPlane lam hlam r hr θ₀)}
    (hφ_norm : ‖φ‖ = 1) (hφ_u : φ u = 1) :
    φ = edgeSupportDual hlam hr θ₀ k := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sphere
  rcases hu_seg with ⟨a, b, ha, hb, hab, hcomb⟩
  let v₀ : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ k)
  let v₁ : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))
  have huv : u = a • v₀ + b • v₁ :=
    Convex.MinkowskiNormedSpace.ext hcomb.symm
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm, sphere_lambdaNormedPlane_eq]
    exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ k
  have hv₁_norm : ‖v₁‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm, sphere_lambdaNormedPlane_eq]
    exact (regular2LamPolygon lam r θ₀).apply_mem_boundary ℝ (finRotate (2 * lam) k)
  have hφ_v₀_le : φ v₀ ≤ 1 := by
    calc φ v₀ ≤ ‖φ v₀‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖v₀‖ := φ.le_opNorm v₀
      _ = 1 := by rw [hφ_norm, hv₀_norm, mul_one]
  have hφ_v₁_le : φ v₁ ≤ 1 := by
    calc φ v₁ ≤ ‖φ v₁‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖v₁‖ := φ.le_opNorm v₁
      _ = 1 := by rw [hφ_norm, hv₁_norm, mul_one]
  have hcombo_val : a * φ v₀ + b * φ v₁ = ‖u‖ := by
    calc a * φ v₀ + b * φ v₁ = φ (a • v₀ + b • v₁) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = φ u := by rw [huv]
      _ = ‖u‖ := hφ_u.trans hu_norm.symm
  have hdiff_sum : a * (1 - φ v₀) + b * (1 - φ v₁) = 0 := by
    calc a * (1 - φ v₀) + b * (1 - φ v₁) = (a + b) - (a * φ v₀ + b * φ v₁) := by ring
      _ = 0 := by rw [hab, hcombo_val, hu_norm, sub_self]
  have hφ_v₀ : φ v₀ = 1 := by nlinarith [sub_nonneg.mpr hφ_v₀_le, sub_nonneg.mpr hφ_v₁_le]
  have hφ_v₁ : φ v₁ = 1 := by nlinarith [sub_nonneg.mpr hφ_v₀_le, sub_nonneg.mpr hφ_v₁_le]
  let ψ := edgeSupportDual hlam hr θ₀ k
  have hψ_v₀ : ψ v₀ = 1 := by
    dsimp [ψ, v₀]
    rw [edgeSupportDual_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
      inner_edgeOutwardNormal_regular2LamPolygon_self hlam r θ₀ k, inv_mul_cancel₀ hr.ne']
  have hψ_v₁ : ψ v₁ = 1 := by
    dsimp [ψ, v₁]
    rw [edgeSupportDual_apply, Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski,
      inner_edgeOutwardNormal_regular2LamPolygon_finRotate hlam r θ₀ k, inv_mul_cancel₀ hr.ne']
  have harea : EuclideanGeometry.stdPlaneOrientation.areaForm
      ((regular2LamPolygon lam r θ₀).edgeVec k) (regular2LamPolygon lam r θ₀ k) ≠ 0 := by
    have h0 : EuclideanGeometry.stdPlaneOrientation.areaForm
        ((regular2LamPolygon lam r θ₀).edgeVec k) (0 -ᵥ regular2LamPolygon lam r θ₀ k) =
        2 * r ^ 2 * Real.tan (Real.pi / (2 * lam)) := by
      rw [areaForm_edgeVec_regular2LamPolygon_eq hlam r θ₀ k 0, inner_zero_right, sub_zero]
      ring
    have hpos : 0 < 2 * r ^ 2 * Real.tan (Real.pi / (2 * lam)) :=
      mul_pos (mul_pos two_pos (sq_pos_of_pos hr)) (tan_pi_div_two_mul_pos hlam)
    have hneg : EuclideanGeometry.stdPlaneOrientation.areaForm
        ((regular2LamPolygon lam r θ₀).edgeVec k) (regular2LamPolygon lam r θ₀ k) =
        -(2 * r ^ 2 * Real.tan (Real.pi / (2 * lam))) := by
      rw [vsub_eq_sub, zero_sub, map_neg] at h0
      linarith
    linarith
  have hlin : LinearIndependent ℝ
      ![(regular2LamPolygon lam r θ₀).edgeVec k, regular2LamPolygon lam r θ₀ k] :=
    (EuclideanGeometry.stdPlaneOrientation.areaForm_ne_zero_iff_linearIndependent).mp harea
  have hspan : Submodule.span ℝ
      (Set.range ![(regular2LamPolygon lam r θ₀).edgeVec k, regular2LamPolygon lam r θ₀ k]) =
      ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hlin).trans (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
  let bVec : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Module.Basis.mk hlin (by rw [hspan])
  have hb0 : bVec 0 = (regular2LamPolygon lam r θ₀).edgeVec k := by simp [bVec]
  have hb1 : bVec 1 = regular2LamPolygon lam r θ₀ k := by simp [bVec]
  ext x
  have hx_decomp : x =
      bVec.repr x.ofMinkowski 0 • (v₁ - v₀) + bVec.repr x.ofMinkowski 1 • v₀ := by
    apply Convex.MinkowskiNormedSpace.ext
    have hsum : ∑ i : Fin 2, bVec.repr x.ofMinkowski i • bVec i = x.ofMinkowski :=
      bVec.sum_repr x.ofMinkowski
    rw [Fin.sum_univ_two, hb0, hb1] at hsum
    have hdiff : (v₁ - v₀).ofMinkowski = (regular2LamPolygon lam r θ₀).edgeVec k := rfl
    have hv0_eq : v₀.ofMinkowski = regular2LamPolygon lam r θ₀ k := rfl
    rw [Convex.MinkowskiNormedSpace.ofMinkowski_add, Convex.MinkowskiNormedSpace.ofMinkowski_smul,
      Convex.MinkowskiNormedSpace.ofMinkowski_smul, hdiff, hv0_eq, hsum]
  have hφx : φ x = bVec.repr x.ofMinkowski 1 := by
    conv_lhs => rw [hx_decomp]
    rw [map_add, map_smul, map_smul, map_sub, hφ_v₁, hφ_v₀, sub_self, smul_zero, zero_add,
      smul_eq_mul, mul_one]
  have hψx : ψ x = bVec.repr x.ofMinkowski 1 := by
    conv_lhs => rw [hx_decomp]
    rw [map_add, map_smul, map_smul, map_sub, hψ_v₁, hψ_v₀, sub_self, smul_zero, zero_add,
      smul_eq_mul, mul_one]
  exact hφx.trans hψx.symm

/-- Every point on the unit sphere of `LambdaNormedPlane lam hlam r hr θ₀` is either a vertex of
`regular2LamPolygon lam r θ₀` or an interior point of one of its edges. -/
theorem mem_openSegment_or_vertex_of_mem_sphere {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {u : LambdaNormedPlane lam hlam r hr θ₀}
    (hu : u ∈ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1) :
    (∃ k : Fin (2 * lam), u.ofMinkowski = regular2LamPolygon lam r θ₀ k) ∨
      (∃ k : Fin (2 * lam), u.ofMinkowski ∈ openSegment ℝ (regular2LamPolygon lam r θ₀ k)
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))) := by
  rw [sphere_lambdaNormedPlane_eq, mem_preimage, Polygon.mem_boundary_iff] at hu
  obtain ⟨k, t, ht, hline⟩ := hu
  change AffineMap.lineMap (regular2LamPolygon lam r θ₀ k)
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) t = u.ofMinkowski at hline
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [AffineMap.lineMap_apply_zero] at hline
    exact Or.inl ⟨k, hline.symm⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [AffineMap.lineMap_apply_one] at hline
      exact Or.inl ⟨finRotate (2 * lam) k, hline.symm⟩
    · rw [AffineMap.lineMap_apply_module] at hline
      exact Or.inr ⟨k, 1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, hline⟩

/-- No vertex of `regular2LamPolygon lam r θ₀` lies in an open segment contained in the closed
unit ball of `LambdaNormedPlane lam hlam r hr θ₀` with distinct endpoints. -/
theorem not_mem_openSegment_closedBall_of_mem_vertexSet {lam : ℕ} (hlam : 2 ≤ lam)
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {u p q : LambdaNormedPlane lam hlam r hr θ₀}
    (hu : u.ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet)
    (hp : p ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1)
    (hq : q ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1)
    (hpq : p ≠ q) : u ∉ openSegment ℝ p q := by
  intro hseg
  have hu_ext :
      u ∈ extremePoints ℝ (Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1) := by
    rw [extremePoints_ball_lambdaNormedPlane_eq]
    exact hu
  have hpair := (mem_extremePoints.mp hu_ext).2 p hp q hq hseg
  exact hpq (hpair.1.trans hpair.2.symm)

/-- No vertex of `regular2LamPolygon lam r θ₀` lies in an open segment contained in the unit
sphere of `LambdaNormedPlane lam hlam r hr θ₀` with distinct endpoints. -/
theorem not_mem_openSegment_of_mem_vertexSet {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {u p q : LambdaNormedPlane lam hlam r hr θ₀}
    (hu : u.ofMinkowski ∈ (regular2LamPolygon lam r θ₀).vertexSet)
    (hseg : openSegment ℝ p q ⊆ Metric.sphere (0 : LambdaNormedPlane lam hlam r hr θ₀) 1)
    (hpq : p ≠ q) : u ∉ openSegment ℝ p q := by
  have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hp : p ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    let seq : ℕ → LambdaNormedPlane lam hlam r hr θ₀ :=
      fun n ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) • p + ((1 : ℝ) / ((n : ℝ) + 2)) • q
    have hmem : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn_gt : (1 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 1 < n + 2)
      refine Metric.sphere_subset_closedBall (hseg ⟨1 - (1 : ℝ) / ((n : ℝ) + 2),
        (1 : ℝ) / ((n : ℝ) + 2), sub_pos.mpr ((div_lt_one hn_pos).mpr hn_gt),
        div_pos zero_lt_one hn_pos, sub_add_cancel 1 _, rfl⟩)
    have htend_raw : Tendsto seq atTop (𝓝 (((1 : ℝ) - 0) • p + (0 : ℝ) • q)) :=
      ((tendsto_const_nhds.sub htend0).smul tendsto_const_nhds).add
        (htend0.smul tendsto_const_nhds)
    have hlim : ((1 : ℝ) - 0) • p + (0 : ℝ) • q = p := by
      simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact Metric.isClosed_closedBall.mem_of_tendsto (hlim ▸ htend_raw) (Eventually.of_forall hmem)
  have hq : q ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    let seq : ℕ → LambdaNormedPlane lam hlam r hr θ₀ :=
      fun n ↦ ((1 : ℝ) / ((n : ℝ) + 2)) • p + (1 - (1 : ℝ) / ((n : ℝ) + 2)) • q
    have hmem : ∀ n : ℕ, seq n ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
      intro n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn_gt : (1 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 1 < n + 2)
      refine Metric.sphere_subset_closedBall (hseg ⟨(1 : ℝ) / ((n : ℝ) + 2),
        1 - (1 : ℝ) / ((n : ℝ) + 2), div_pos zero_lt_one hn_pos,
        sub_pos.mpr ((div_lt_one hn_pos).mpr hn_gt), add_sub_cancel _ 1, rfl⟩)
    have htend_raw : Tendsto seq atTop (𝓝 ((0 : ℝ) • p + ((1 : ℝ) - 0) • q)) :=
      (htend0.smul tendsto_const_nhds).add
        ((tendsto_const_nhds.sub htend0).smul tendsto_const_nhds)
    have hlim : (0 : ℝ) • p + ((1 : ℝ) - 0) • q = q := by
      simp only [sub_zero, one_smul, zero_smul, zero_add]
    exact Metric.isClosed_closedBall.mem_of_tendsto (hlim ▸ htend_raw) (Eventually.of_forall hmem)
  exact not_mem_openSegment_closedBall_of_mem_vertexSet hlam hr θ₀ hu hp hq hpq

/-- No vertex of `regular2LamPolygon lam r θ₀` lies in the open segment of any edge `k`. -/
theorem vertex_not_mem_openSegment_edge {lam : ℕ} (hlam : 2 ≤ lam) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) (j k : Fin (2 * lam)) :
    regular2LamPolygon lam r θ₀ j ∉
      openSegment ℝ (regular2LamPolygon lam r θ₀ k)
        (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k)) := by
  intro hmem
  have hconv := isStrictlyPosConvex_regular2LamPolygon hlam hr θ₀
  let u : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ j)
  let p : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _ (regular2LamPolygon lam r θ₀ k)
  let q : LambdaNormedPlane lam hlam r hr θ₀ :=
    Convex.MinkowskiNormedSpace.toMinkowski _ _
      (regular2LamPolygon lam r θ₀ (finRotate (2 * lam) k))
  have hpq : p ≠ q := by
    intro heq
    exact hconv.isWeaklyPosConvex.hasNondegenerateEdges k
      (congrArg Convex.MinkowskiNormedSpace.ofMinkowski heq)
  have hp : p ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    rw [Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
    exact (regular2LamPolygon lam r θ₀).apply_mem_hull ℝ k
  have hq : q ∈ Metric.closedBall (0 : LambdaNormedPlane lam hlam r hr θ₀) 1 := by
    rw [Convex.MinkowskiNormedSpace.mem_closedBall_zero_one_iff]
    exact (regular2LamPolygon lam r θ₀).apply_mem_hull ℝ (finRotate (2 * lam) k)
  have hu_seg : u ∈ openSegment ℝ p q := by
    rcases hmem with ⟨a, b, ha, hb, hab, hcomb⟩
    exact ⟨a, b, ha, hb, hab, Convex.MinkowskiNormedSpace.ext hcomb⟩
  exact not_mem_openSegment_closedBall_of_mem_vertexSet hlam hr θ₀
    ((regular2LamPolygon lam r θ₀).apply_mem_vertexSet j) hp hq hpq hu_seg

/-! ### Trigonometric and planar vector lemmas -/

/-- If three vectors in `EuclideanSpace ℝ (Fin 2)` have equal norm `c` and sum to `0`, then the
inner product of any two of them equals `-(1 / 2) * c ^ 2`. -/
theorem inner_eq_neg_half_mul_sq_of_equal_norm_sum_eq_zero
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (h1 : ‖v₁‖ = c) (h2 : ‖v₂‖ = c) (h3 : ‖v₃‖ = c) (hsum : v₁ + v₂ + v₃ = 0) :
    ⟪v₁, v₂⟫ = -(1 / 2) * c ^ 2 := by
  have hv3 : v₁ + v₂ = -v₃ := eq_neg_of_add_eq_zero_left hsum
  have hsq : ‖v₁ + v₂‖ ^ 2 = c ^ 2 := by
    rw [hv3, norm_neg, h3]
  rw [norm_add_sq_real, h1, h2] at hsq
  linarith

/-- If three vectors in `EuclideanSpace ℝ (Fin 2)` have equal positive norm `c` and sum to `0`,
then the unoriented angle between `v₁` and `v₂` is `2 * π / 3`. -/
theorem angle_eq_two_pi_div_three_of_equal_norm_sum_eq_zero
    {v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (h1 : ‖v₁‖ = c) (h2 : ‖v₂‖ = c) (h3 : ‖v₃‖ = c) (hc : 0 < c)
    (hsum : v₁ + v₂ + v₃ = 0) :
    InnerProductGeometry.angle v₁ v₂ = 2 * Real.pi / 3 := by
  rw [InnerProductGeometry.angle,
    inner_eq_neg_half_mul_sq_of_equal_norm_sum_eq_zero h1 h2 h3 hsum, h1, h2]
  have hdiv : (-(1 / 2) * c ^ 2) / (c * c) = -(1 / 2) := by
    field_simp [hc.ne']
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  rw [hdiv, ← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma tan_pi_div_three_add {θ : ℝ} (hcosθ : Real.cos θ ≠ 0) :
    Real.tan (Real.pi / 3 + θ) =
      (Real.sqrt 3 + Real.tan θ) / (1 - Real.sqrt 3 * Real.tan θ) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_pi_div_three,
    Real.cos_pi_div_three, Real.tan_eq_sin_div_cos]
  field_simp [hcosθ]

private lemma tan_three_mul {θ : ℝ} (hcosθ : Real.cos θ ≠ 0)
    (hden : 1 - 3 * Real.tan θ ^ 2 ≠ 0) :
    Real.tan (3 * θ) =
      (3 * Real.tan θ - Real.tan θ ^ 3) / (1 - 3 * Real.tan θ ^ 2) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]
    linarith
  have hden' : Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2 ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos] at hden
    intro h0
    apply hden
    field_simp [hcosθ]
    linarith
  have hden_lhs : Real.cos (2 * θ) * Real.cos θ - Real.sin (2 * θ) * Real.sin θ ≠ 0 := by
    rw [hcos2, Real.sin_two_mul]
    have hfac : (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos θ -
        2 * Real.sin θ * Real.cos θ * Real.sin θ =
        Real.cos θ * (Real.cos θ ^ 2 - 3 * Real.sin θ ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero hcosθ hden'
  rw [show 3 * θ = 2 * θ + θ by ring, Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
    div_eq_div_iff hden_lhs hden, Real.sin_two_mul, hcos2, Real.tan_eq_sin_div_cos]
  field_simp [hcosθ]
  ring

/-- Double inequality `π / 3 - π / (3 * n) < arctan √(4 * tan²(π / n) + 3) < π / 3 + π / (3 * n)`
for all `n : ℕ` with `2 < n`. -/
theorem arctan_sqrt_four_tan_sq_add_three_lt_and_gt {n : ℕ} (hn : 2 < n) :
    Real.pi / 3 - Real.pi / (3 * n) <
        Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) ∧
      Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) <
        Real.pi / 3 + Real.pi / (3 * n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpi_n_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hpi_n_lt : Real.pi / n < Real.pi / 2 :=
    (div_lt_div_iff₀ hn_pos two_pos).mpr (by nlinarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan (Real.pi / n) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hpi_n_pos hpi_n_lt
  have hlt_sqrt : Real.sqrt 3 < Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith [sq_pos_of_pos htan_pos])
  have hpi3_lt : Real.pi / 3 < Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) := by
    calc Real.pi / 3 = Real.arctan (Real.sqrt 3) := by
          rw [← Real.tan_pi_div_three,
            Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      _ < Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) :=
          Real.arctan_strictMono hlt_sqrt
  have hlo : Real.pi / 3 - Real.pi / (3 * n) <
      Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) :=
    lt_trans (sub_lt_self _ (div_pos Real.pi_pos (by positivity))) hpi3_lt
  refine ⟨hlo, ?_⟩
  set θ : ℝ := Real.pi / (3 * n)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt_pi6 : θ < Real.pi / 6 :=
    (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * n) (by norm_num)).mpr
      (by nlinarith [Real.pi_pos])
  have hθ_lt_pi2 : θ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
  set x : ℝ := Real.tan θ
  have hx_pos : 0 < x := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt_pi2
  have hx_lt_inv_sqrt3 : x < 1 / Real.sqrt 3 := by
    have hlt := Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      hθ_lt_pi6
    rwa [Real.tan_pi_div_six] at hlt
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hx_mul_lt : Real.sqrt 3 * x < 1 := by
    calc Real.sqrt 3 * x < Real.sqrt 3 * (1 / Real.sqrt 3) :=
          mul_lt_mul_of_pos_left hx_lt_inv_sqrt3 hsqrt3_pos
      _ = 1 := mul_one_div_cancel hsqrt3_pos.ne'
  have hden1_pos : 0 < 1 - Real.sqrt 3 * x := sub_pos.mpr hx_mul_lt
  have h3x2_lt : 3 * x ^ 2 < 1 := by
    have hsq : (Real.sqrt 3 * x) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hx_mul_lt (mul_nonneg hsqrt3_pos.le hx_pos.le) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num), one_pow] at hsq
    exact hsq
  have hden3_pos : 0 < 1 - 3 * x ^ 2 := sub_pos.mpr h3x2_lt
  have h3θ : 3 * θ = Real.pi / n := by dsimp [θ]; ring
  have htan3 : Real.tan (Real.pi / n) = (3 * x - x ^ 3) / (1 - 3 * x ^ 2) := by
    rw [← h3θ]
    exact tan_three_mul hcosθ_pos.ne' hden3_pos.ne'
  have htan_sum : Real.tan (Real.pi / 3 + θ) = (Real.sqrt 3 + x) / (1 - Real.sqrt 3 * x) :=
    tan_pi_div_three_add hcosθ_pos.ne'
  have htan_sum_pos : 0 < Real.tan (Real.pi / 3 + θ) := by
    rw [htan_sum]
    exact div_pos (by positivity) hden1_pos
  have hpoly_pos : 0 < 4 * x * (2 * Real.sqrt 3 + x + 2 * Real.sqrt 3 * x ^ 2 - x ^ 5) := by
    have hx2_lt_one : x ^ 2 < 1 := by linarith
    have hx4_lt_one : x ^ 4 < 1 := by nlinarith [sq_nonneg x]
    have hx5_lt_x : x ^ 5 < x := by nlinarith
    exact mul_pos (mul_pos (by norm_num) hx_pos) (by nlinarith [sq_nonneg x])
  have hmul_eq : (Real.sqrt 3 + x) / (1 - Real.sqrt 3 * x) =
      (Real.sqrt 3 + 4 * x + Real.sqrt 3 * x ^ 2) / (1 - 3 * x ^ 2) := by
    rw [div_eq_div_iff hden1_pos.ne' hden3_pos.ne']
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hden3_sq_ne : (1 - 3 * x ^ 2) ^ 2 ≠ 0 := (sq_pos_of_pos hden3_pos).ne'
  have hdiff_eq : Real.tan (Real.pi / 3 + θ) ^ 2 - (4 * Real.tan (Real.pi / n) ^ 2 + 3) =
      4 * x * (2 * Real.sqrt 3 + x + 2 * Real.sqrt 3 * x ^ 2 - x ^ 5) /
        (1 - 3 * x ^ 2) ^ 2 := by
    rw [htan_sum, htan3, hmul_eq, div_pow, div_pow, eq_div_iff hden3_sq_ne]
    have h1 : (Real.sqrt 3 + 4 * x + Real.sqrt 3 * x ^ 2) ^ 2 / (1 - 3 * x ^ 2) ^ 2 *
        (1 - 3 * x ^ 2) ^ 2 =
        (Real.sqrt 3 + 4 * x + Real.sqrt 3 * x ^ 2) ^ 2 :=
      div_mul_cancel₀ _ hden3_sq_ne
    have h2 : (3 * x - x ^ 3) ^ 2 / (1 - 3 * x ^ 2) ^ 2 * (1 - 3 * x ^ 2) ^ 2 =
        (3 * x - x ^ 3) ^ 2 :=
      div_mul_cancel₀ _ hden3_sq_ne
    rw [sub_mul, add_mul, mul_assoc 4 _ ((1 - 3 * x ^ 2) ^ 2), h1, h2]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hsq_lt : (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) ^ 2 <
      Real.tan (Real.pi / 3 + θ) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hpos_div : 0 < Real.tan (Real.pi / 3 + θ) ^ 2 - (4 * Real.tan (Real.pi / n) ^ 2 + 3) := by
      rw [hdiff_eq]
      exact div_pos hpoly_pos (sq_pos_of_pos hden3_pos)
    linarith
  have hlt_tan : Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3) <
      Real.tan (Real.pi / 3 + θ) := by
    by_contra! hge
    have hsq_ge := pow_le_pow_left₀ htan_sum_pos.le hge 2
    linarith
  have hang_lo : -(Real.pi / 2) < Real.pi / 3 + θ := by linarith [Real.pi_pos]
  have hang_hi : Real.pi / 3 + θ < Real.pi / 2 := by linarith [Real.pi_pos]
  calc Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3))
      < Real.arctan (Real.tan (Real.pi / 3 + θ)) := Real.arctan_strictMono hlt_tan
    _ = Real.pi / 3 + Real.pi / (3 * n) := Real.arctan_tan hang_lo hang_hi

/-- When `2 < n` and `¬ (3 ∣ n)`, no integer multiple `(k : ℝ) * π / n` equals
`arctan √(4 * tan²(π / n) + 3)`. -/
theorem not_exists_int_mul_pi_div_eq_arctan {n : ℕ} (hn : 2 < n) (hn3 : ¬ (3 ∣ n)) :
    ¬ ∃ k : ℤ, (k : ℝ) * Real.pi / n =
      Real.arctan (Real.sqrt (4 * Real.tan (Real.pi / n) ^ 2 + 3)) := by
  rintro ⟨k, hk⟩
  obtain ⟨hlo, hhi⟩ := arctan_sqrt_four_tan_sq_add_three_lt_and_gt hn
  rw [← hk] at hlo hhi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h3k_gt : (n : ℝ) - 1 < 3 * (k : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hlo (div_pos (by positivity : (0 : ℝ) < 3 * n) hpi_pos)
    have hL : (Real.pi / 3 - Real.pi / (3 * n)) * (3 * n / Real.pi) = (n : ℝ) - 1 := by
      field_simp [hn_pos.ne', hpi_pos.ne']
    have hR : ((k : ℝ) * Real.pi / n) * (3 * n / Real.pi) = 3 * (k : ℝ) := by
      field_simp [hn_pos.ne', hpi_pos.ne']
    linarith
  have h3k_lt : 3 * (k : ℝ) < (n : ℝ) + 1 := by
    have h1 := mul_lt_mul_of_pos_right hhi (div_pos (by positivity : (0 : ℝ) < 3 * n) hpi_pos)
    have hL : ((k : ℝ) * Real.pi / n) * (3 * n / Real.pi) = 3 * (k : ℝ) := by
      field_simp [hn_pos.ne', hpi_pos.ne']
    have hR : (Real.pi / 3 + Real.pi / (3 * n)) * (3 * n / Real.pi) = (n : ℝ) + 1 := by
      field_simp [hn_pos.ne', hpi_pos.ne']
    linarith
  have hz_gt : (n : ℤ) - 1 < 3 * k := by exact_mod_cast h3k_gt
  have hz_lt : 3 * k < (n : ℤ) + 1 := by exact_mod_cast h3k_lt
  have h3k_eq : 3 * k = (n : ℤ) := by omega
  exact hn3 (Int.ofNat_dvd.mp ⟨k, h3k_eq.symm⟩)

/-- For `6 ≤ n`, `Real.sin (Real.pi / n) ≤ 1 / 2`. -/
theorem sin_pi_div_le_half_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    Real.sin (Real.pi / n) ≤ 1 / 2 := by
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hnonneg : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le (by linarith)
  have hle : Real.pi / n ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn6
  have hmono := Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, hle]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    hle
  rwa [Real.sin_pi_div_six] at hmono

end Papers.arxiv_2210_04374
