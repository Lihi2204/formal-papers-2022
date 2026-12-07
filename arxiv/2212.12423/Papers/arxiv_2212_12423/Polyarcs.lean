module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Circular
   Figures in Elamite Mathematics", arXiv:2212.12423 (v2), https://arxiv.org/abs/2212.12423.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.Geometry.Polygon.Regular.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Regular Polyarcs in the Euclidean Plane

Formalization of Section 2 ("Circular Figures") of Nasser Heydari and Kazuo Muroi,
*Circular Figures in Elamite Mathematics* (`arXiv:2212.12423v2`), on canonical planar carriers
in `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

* **Section 2.1 (Regular concave polyarcs $\Psi^c_n$)**:
  - `concaveCenterRadius`: radius $R = r / \sin(\pi / n)$ of the circle passing through the centers
    of $n$ pairwise tangent constructive circles of radius $r$ (Footnote 2), with consecutive
    distance `2 * r`, pairwise disk separation `2 * r ≤ dist`, and `r < R` (`3 ≤ n`, `0 < r`).
  - `regularConcavePolyarc`: planar region obtained from the regular $n$-gon $\Gamma_n(2r)$
    (`(Polygon.regular n c R θ₀).hull ℝ`) by removing the $n$ open disks of radius $r$ centered at
    its vertices (Figure 1c), together with center membership `center_mem_regularConcavePolyarc`
    and non-emptiness `regularConcavePolyarc_nonempty`.
  - `concaveCircumference`, `concaveRadius`,
    `concaveSectorArea`, `concaveNGonArea`, and
    `concavePolyarcArea`, algebraic positivity for `3 ≤ n` and `0 < a`, and
    the planar Lebesgue measure formula `measureReal_hull_concaveNGon` for the enclosing regular
    $n$-gon.
* **Section 2.2 (Regular convex polyarcs $\Psi^v_{2m}$)**:
  - `quarterLens`: quarter-circle convex lens obtained as the intersection of two closed disks of
    radius $r$ with center separation $\sqrt{2} r$ (Figure 1e), with convexity and center
    membership.
  - `regularConvexPolyarc`: intersection of $n$ closed disks of radius $r$ whose centers lie on
    `Polygon.regular n c (r / Real.sqrt 2) θ₀` (Figures 1d–1e), with convexity
    `regularConvexPolyarc_convex`, center membership `center_mem_regularConvexPolyarc`,
    non-emptiness, and compactness (`1 ≤ n`).
  - `regularConvexPolyarc_two_mul_eq_iInter_quarterLens`: equivalence with the intersection of $m$
    rotated copies of `quarterLens` for $n = 2m$ (Figure 1e).
  - `convexPolyarcArea`, domain soundness `convexPolyarcArea_arg_mem_Icc`
    (`2 ≤ n`), and area positivity `convexPolyarcArea_pos`.

## Main declarations

* `Papers.arxiv_2212_12423.concaveCenterRadius`,
  `Papers.arxiv_2212_12423.dist_consecutive_concaveCenter_eq_two_mul`,
  `Papers.arxiv_2212_12423.dist_consecutive_concaveCenter_eq_two_mul_iff`,
  `Papers.arxiv_2212_12423.dist_concaveCenter_ge_two_mul`,
  `Papers.arxiv_2212_12423.regularConcavePolyarc`,
  `Papers.arxiv_2212_12423.center_mem_regularConcavePolyarc`,
  `Papers.arxiv_2212_12423.regularConcavePolyarc_nonempty`,
  `Papers.arxiv_2212_12423.concaveInteriorAngle`,
  `Papers.arxiv_2212_12423.concaveCircumference`,
  `Papers.arxiv_2212_12423.concaveRadius`,
  `Papers.arxiv_2212_12423.concaveInteriorAngle_mul_concaveRadius`,
  `Papers.arxiv_2212_12423.concaveSectorArea`,
  `Papers.arxiv_2212_12423.concaveSectorArea_pos`,
  `Papers.arxiv_2212_12423.concaveNGonArea`,
  `Papers.arxiv_2212_12423.concavePolyarcArea`,
  `Papers.arxiv_2212_12423.concavePolyarcArea_pos`,
  `Papers.arxiv_2212_12423.concavePolyarcArea_eq_sub`,
  `Papers.arxiv_2212_12423.measureReal_hull_concaveNGon`,
  `Papers.arxiv_2212_12423.concavePolyarcArea_of_radius`.
* `Papers.arxiv_2212_12423.quarterLens`,
  `Papers.arxiv_2212_12423.quarterLens_convex`,
  `Papers.arxiv_2212_12423.regularConvexPolyarc`,
  `Papers.arxiv_2212_12423.regularConvexPolyarc_convex`,
  `Papers.arxiv_2212_12423.center_mem_regularConvexPolyarc`,
  `Papers.arxiv_2212_12423.regularConvexPolyarc_two_mul_eq_iInter_quarterLens`,
  `Papers.arxiv_2212_12423.convexPolyarcArea`,
  `Papers.arxiv_2212_12423.convexPolyarcArea_arg_mem_Icc`,
  `Papers.arxiv_2212_12423.convexPolyarcArea_pos`.

## Source correspondence

* `CircularFigures.tex` (`arXiv:2212.12423v2`, `\S 2`):
  - Footnote 2 (line 244): `concaveCenterRadius`, `dist_consecutive_concaveCenter_eq_two_mul`,
    `dist_consecutive_concaveCenter_eq_two_mul_iff`, `dist_concaveCenter_ge_two_mul`,
    `center_mem_regularConcavePolyarc`, `regularConcavePolyarc_nonempty`.
  - : `concaveCircumference`, `concaveCircumference_and_radius_of_arc`.
  - : `concaveRadius`, `concaveCircumference_and_radius_of_arc`,
    `concaveInteriorAngle_mul_concaveRadius`.
  - : `concaveSectorArea`, `concaveSectorArea_eq`, `concaveSectorArea_pos`.
  - : `concaveNGonArea`, `concaveNGonArea_eq`, `measureReal_hull_concaveNGon`.
  - : `concavePolyarcArea`, `concavePolyarcArea_eq_sub`,
    `concavePolyarcArea_of_radius`, `concavePolyarcArea_pos`.
  - : `quarterLens`, `quarterLens_convex`, `regularConvexPolyarc`,
    `regularConvexPolyarc_convex`, `center_mem_regularConvexPolyarc`,
    `regularConvexPolyarc_two_mul_eq_iInter_quarterLens`, `convexPolyarcArea`,
    `convexPolyarcArea_arg_mem_Icc`, `convexPolyarcArea_pos`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12423

open EuclideanGeometry MeasureTheory Metric Polygon Set
open scoped Real RealInnerProductSpace

/-! ### Section 1: Planar Coordinate and Null-Set Helpers -/

section PlanarHelpers

/-- Inner product expansion in `EuclideanSpace ℝ (Fin 2)`. -/
lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Squared Euclidean norm in `EuclideanSpace ℝ (Fin 2)`. -/
lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

/-- Squared Euclidean distance in `EuclideanSpace ℝ (Fin 2)`. -/
lemma dist_sq_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_fin2]
  simp [sub_eq_add_neg]

/-- Translating and rotating `planarPoint x y` around `c` by angle `θ`. -/
lemma center_add_planarRot_planarPoint (c : EuclideanSpace ℝ (Fin 2)) (θ x y : ℝ) :
    c + planarRot θ (planarPoint x y) = c + x • unitDir θ + y • unitDir (θ + Real.pi / 2) := by
  ext i
  fin_cases i <;>
    simp [planarRot_apply_zero, planarRot_apply_one, unitDir_apply_zero, unitDir_apply_one,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring

/-- Every line segment in `EuclideanSpace ℝ (Fin 2)` has zero planar Lebesgue measure. -/
lemma volume_segment_fin2_eq_zero (p q : EuclideanSpace ℝ (Fin 2)) :
    volume (segment ℝ p q) = 0 := by
  have hsub : segment ℝ p q ⊆
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [segment_eq_image']
    rintro _ ⟨t, _, rfl⟩
    have hm := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction
        (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)))
      (left_mem_affineSpan_pair ℝ p q)
    change t • (q -ᵥ p) +ᵥ p ∈
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) at hm
    simpa only [vadd_eq_add, vsub_eq_sub, add_comm] using hm
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_)
  have hdir : Module.finrank ℝ (affineSpan ℝ ({p, q} :
        Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    by_cases hpq : p -ᵥ q = 0
    · rw [hpq, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hpq).le
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
  omega

/-- Planar Lebesgue area of the right triangle with vertices `0`, `planarPoint x 0`, and
`planarPoint x y` (`0 < x`, `0 < y`). -/
lemma measureReal_convexHull_right_triangle {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    volume.real (convexHull ℝ ({0, planarPoint x 0, planarPoint x y} :
      Set (EuclideanSpace ℝ (Fin 2)))) = 2⁻¹ * x * y := by
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, planarPoint x 0, planarPoint x y]
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨pts⟩
  have hpoly_area : poly.signedArea stdPlaneOrientation = 2⁻¹ * (x * y) := by
    rw [← Polygon.orientedArea_map_ofLp_eq_signedArea, Polygon.orientedArea_eq_sum]
    simp [poly, pts, Fin.sum_univ_three]
  have hform : stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) = x * y := by
    have hs := Polygon.signedArea_three stdPlaneOrientation poly
    change poly.signedArea stdPlaneOrientation =
      2⁻¹ * stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) at hs
    linarith
  have hind : AffineIndependent ℝ pts := by
    rw [← stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent]
    change stdPlaneOrientation.areaForm (pts 1 -ᵥ pts 0) (pts 2 -ᵥ pts 0) ≠ 0
    rw [hform]
    exact mul_ne_zero hx.ne' hy.ne'
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  have hrange : Set.range t.points = {0, planarPoint x 0, planarPoint x y} := by
    ext z
    simp only [t, pts, Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff, IsEmpty.exists_iff, or_false]
    tauto
  rw [← hrange, t.measureReal_convexHull_eq_abs_signedArea]
  change |poly.signedArea stdPlaneOrientation| = 2⁻¹ * x * y
  rw [hpoly_area, abs_of_pos (by positivity)]
  ring

end PlanarHelpers

/-! ### Section 2.1: Regular Concave Polyarcs -/

section RegularConcavePolyarc

/-- Radius $R = r / \sin(\pi / n)$ of the circle passing through the centers of $n$ pairwise
tangent constructive circles of radius $r$ (`\S 2.1`, Footnote 2). -/
noncomputable def concaveCenterRadius (n : ℕ) (r : ℝ) : ℝ :=
  r / Real.sin (Real.pi / n)

/-- Definitional unfolding of `concaveCenterRadius`. -/
theorem concaveCenterRadius_def (n : ℕ) (r : ℝ) :
    concaveCenterRadius n r = r / Real.sin (Real.pi / n) := rfl

/-- Positivity of `Real.sin (Real.pi / n)` for `3 ≤ n`. -/
lemma sin_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < Real.sin (Real.pi / n) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hn_pos)
    ((div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos]))

/-- Positivity of `concaveCenterRadius n r` for `3 ≤ n` and `0 < r`. -/
lemma concaveCenterRadius_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < concaveCenterRadius n r :=
  div_pos hr (sin_pi_div_pos hn)

/-- For `3 ≤ n`, `Real.sin (Real.pi / n) < 1`. -/
lemma sin_pi_div_lt_one {n : ℕ} (hn : 3 ≤ n) : Real.sin (Real.pi / n) < 1 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos]) le_rfl
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith))

/-- For `3 ≤ n` and `0 < r`, the center-circle radius `concaveCenterRadius n r` strictly exceeds
the constructive disk radius `r`. -/
theorem lt_concaveCenterRadius {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    r < concaveCenterRadius n r := by
  rw [concaveCenterRadius_def, lt_div_iff₀ (sin_pi_div_pos hn)]
  exact mul_lt_of_lt_one_right hr (sin_pi_div_lt_one hn)

/-- Consecutive centers in `Polygon.regular n c (concaveCenterRadius n r) θ₀` have Euclidean
distance `2 * r`, forming a closed chain of pairwise tangent circles of radius `r` (Footnote 2). -/
theorem dist_consecutive_concaveCenter_eq_two_mul {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (k : Fin n) :
    dist (Polygon.regular n c (concaveCenterRadius n r) θ₀ (finRotate n k))
      (Polygon.regular n c (concaveCenterRadius n r) θ₀ k) = 2 * r := by
  have hR : 0 < concaveCenterRadius n r := concaveCenterRadius_pos hn hr
  have hedge := Polygon.edgeLength_regular (by omega : 2 ≤ n) c hR.le θ₀ k
  rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, ← dist_eq_norm_vsub] at hedge
  rw [hedge, concaveCenterRadius_def]
  have hsin : Real.sin (Real.pi / n) ≠ 0 := (sin_pi_div_pos hn).ne'
  field_simp [hsin]

/-- Converse/characterization of Footnote 2: for `3 ≤ n` and `0 ≤ R`, consecutive centers
in `Polygon.regular n c R θ₀` lie at distance `2 * r` if and only if
`R = concaveCenterRadius n r` ($R = r / \sin(\pi / n)$). -/
theorem dist_consecutive_concaveCenter_eq_two_mul_iff {n : ℕ} (hn : 3 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {R r : ℝ} (hR : 0 ≤ R) (θ₀ : ℝ) (k : Fin n) :
    dist (Polygon.regular n c R θ₀ (finRotate n k))
      (Polygon.regular n c R θ₀ k) = 2 * r ↔ R = concaveCenterRadius n r := by
  have hedge := Polygon.edgeLength_regular (by omega : 2 ≤ n) c hR θ₀ k
  rw [Polygon.edgeLength_eq_norm_edgeVec, Polygon.edgeVec_def, ← dist_eq_norm_vsub] at hedge
  have hsin_pos : 0 < Real.sin (Real.pi / n) := sin_pi_div_pos hn
  have hsin_ne : Real.sin (Real.pi / n) ≠ 0 := hsin_pos.ne'
  rw [hedge, concaveCenterRadius_def]
  constructor
  · intro h
    rw [eq_div_iff hsin_ne]
    linarith
  · intro h
    rw [h]
    field_simp [hsin_ne]

private lemma sin_pi_div_le_abs_sin_chord {n : ℕ} (hn : 3 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    Real.sin (Real.pi / n) ≤ |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n)| := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcase : ∀ a b : Fin n, a.1 < b.1 →
      Real.sin (Real.pi / n) ≤ |Real.sin (Real.pi * ((b : ℝ) - (a : ℝ)) / n)| := by
    intro a b hab
    set x := Real.pi * ((b : ℝ) - (a : ℝ)) / n
    have hba1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have : ((a.1 + 1 : ℕ) : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab
      push_cast at this; linarith
    have hban : (b : ℝ) - (a : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((b.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast b.2
      push_cast at this; linarith [show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg _]
    have hx_lo : Real.pi / n ≤ x := by
      rw [show x = Real.pi * ((b : ℝ) - (a : ℝ)) / n from rfl, div_le_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hx_hi : x ≤ Real.pi - Real.pi / n := by
      have : Real.pi - Real.pi / n = Real.pi * ((n : ℝ) - 1) / n := by field_simp [hn_pos.ne']
      rw [this, show x = Real.pi * ((b : ℝ) - (a : ℝ)) / n from rfl,
        div_le_div_iff_of_pos_right hn_pos]
      nlinarith [Real.pi_pos]
    have hsin_le : Real.sin (Real.pi / n) ≤ Real.sin x := by
      by_cases hx2 : x ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos]) hx2 hx_lo
      · push Not at hx2
        rw [← Real.sin_pi_sub x]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos]) (by linarith) (by linarith)
    exact hsin_le.trans (le_abs_self _)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · rw [show Real.pi * ((j : ℝ) - (k : ℝ)) / n = -(Real.pi * ((k : ℝ) - (j : ℝ)) / n) by ring,
      Real.sin_neg, abs_neg]
    exact hcase j k hlt
  · exact hcase k j hgt

private lemma dist_regular_vertices (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : 0 ≤ R) (θ₀ : ℝ) (j k : Fin n) :
    dist (Polygon.regular n c R θ₀ j) (Polygon.regular n c R θ₀ k) =
      2 * R * |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n)| := by
  set α := θ₀ + 2 * Real.pi * (j : ℕ) / n
  set β := θ₀ + 2 * Real.pi * (k : ℕ) / n
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [dist_sq_fin2]
  have h0 : Polygon.regular n c R θ₀ j 0 - Polygon.regular n c R θ₀ k 0 =
      R * Real.cos α - R * Real.cos β := by
    simp [Polygon.regular_apply, α, β]
  have h1c : Polygon.regular n c R θ₀ j 1 - Polygon.regular n c R θ₀ k 1 =
      R * Real.sin α - R * Real.sin β := by
    simp [Polygon.regular_apply, α, β]
  rw [h0, h1c]
  have hcos_sub : Real.cos α * Real.cos β + Real.sin α * Real.sin β = Real.cos (α - β) :=
    (Real.cos_sub α β).symm
  have hcos_two : Real.cos (α - β) = 1 - 2 * Real.sin ((α - β) / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((α - β) / 2)
    rw [show 2 * ((α - β) / 2) = α - β by ring] at h
    linarith [Real.sin_sq_add_cos_sq ((α - β) / 2)]
  have hang : (α - β) / 2 = Real.pi * ((j : ℝ) - (k : ℝ)) / n := by
    dsimp only [α, β]; ring
  have h1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  have h2 : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  calc (R * Real.cos α - R * Real.cos β) ^ 2 + (R * Real.sin α - R * Real.sin β) ^ 2
      = R ^ 2 * ((Real.cos α ^ 2 + Real.sin α ^ 2) + (Real.cos β ^ 2 + Real.sin β ^ 2) -
          2 * (Real.cos α * Real.cos β + Real.sin α * Real.sin β)) := by ring
    _ = R ^ 2 * (2 - 2 * (1 - 2 * Real.sin ((α - β) / 2) ^ 2)) := by
        rw [h1, h2, hcos_sub, hcos_two]; ring
    _ = (2 * R * |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n)|) ^ 2 := by
        rw [← hang, mul_pow, mul_pow, sq_abs]; ring

/-- Any two distinct centers in `Polygon.regular n c (concaveCenterRadius n r) θ₀` lie at
distance at least `2 * r`, so the `n` constructive disks of radius `r` are pairwise
interior-disjoint (`\S 2.1`, Figure 1c). -/
theorem dist_concaveCenter_ge_two_mul {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {j k : Fin n} (hjk : j ≠ k) :
    2 * r ≤ dist (Polygon.regular n c (concaveCenterRadius n r) θ₀ j)
      (Polygon.regular n c (concaveCenterRadius n r) θ₀ k) := by
  have hR : 0 < concaveCenterRadius n r := concaveCenterRadius_pos hn hr
  rw [dist_regular_vertices n c hR.le θ₀ j k]
  have hsin := sin_pi_div_le_abs_sin_chord hn hjk
  have hRmul : concaveCenterRadius n r * Real.sin (Real.pi / n) = r :=
    div_mul_cancel₀ r (sin_pi_div_pos hn).ne'
  calc 2 * r
      = 2 * (concaveCenterRadius n r * Real.sin (Real.pi / n)) := by rw [hRmul]
    _ ≤ 2 * (concaveCenterRadius n r * |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n)|) := by
        gcongr
    _ = 2 * concaveCenterRadius n r * |Real.sin (Real.pi * ((j : ℝ) - (k : ℝ)) / n)| := by ring

/-- Regular concave polyarc $\Psi^c_n$ with $n$ constructive circles of radius $r$ centered at
`Polygon.regular n c (concaveCenterRadius n r) θ₀`: the regular $n$-gon $\Gamma_n(2r)$ minus the
$n$ open disks of radius $r$ centered at its vertices (`\S 2.1`, Figure 1c). -/
noncomputable def regularConcavePolyarc (n : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Polygon.regular n c (concaveCenterRadius n r) θ₀).hull ℝ \
    ⋃ k : Fin n, Metric.ball (Polygon.regular n c (concaveCenterRadius n r) θ₀ k) r

/-- Definitional unfolding of `regularConcavePolyarc`. -/
theorem regularConcavePolyarc_def (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regularConcavePolyarc n c r θ₀ =
      (Polygon.regular n c (concaveCenterRadius n r) θ₀).hull ℝ \
        ⋃ k : Fin n, Metric.ball (Polygon.regular n c (concaveCenterRadius n r) θ₀ k) r := rfl

/-- The center `c` lies in the convex hull `(Polygon.regular n c R θ₀).hull ℝ` for `2 ≤ n`. -/
theorem center_mem_hull_regular {n : ℕ} (hn : 2 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (R θ₀ : ℝ) : c ∈ (Polygon.regular n c R θ₀).hull ℝ := by
  set P := Polygon.regular n c R θ₀
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let ζ : ℂ := Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hre : 2 * Real.pi / n = (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    have hmn : (m : ℝ) * n = 1 := by
      have h1 : (2 * Real.pi) * (1 - (m : ℝ) * n) = 0 := by
        have : 2 * Real.pi = (m : ℝ) * (2 * Real.pi) * n := (div_eq_iff hn_pos.ne').mp hre
        linarith
      linarith [(mul_eq_zero.mp h1).resolve_left (by positivity)]
    have hmint : m * (n : ℤ) = 1 := by exact_mod_cast hmn
    have hle : (n : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
    omega
  have hζn : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((2 * Real.pi / n : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hnC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hsum_exp :
      ∑ j : Fin n, Complex.exp (((θ₀ + 2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) = 0 := by
    have hterm : ∀ j : Fin n,
        Complex.exp (((θ₀ + 2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ₀ : ℂ) * Complex.I) * ζ ^ (j : ℕ) := by
      intro j
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) n,
      geom_sum_eq hζ_ne, hζn, sub_self, zero_div, mul_zero]
  have hcos : ∑ j : Fin n, Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / n) = 0 := by
    have hre : (∑ j : Fin n,
        Complex.exp (((θ₀ + 2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I)).re = 0 := by
      rw [hsum_exp, Complex.zero_re]
    simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re] using hre
  have hsin : ∑ j : Fin n, Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / n) = 0 := by
    have him : (∑ j : Fin n,
        Complex.exp (((θ₀ + 2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I)).im = 0 := by
      rw [hsum_exp, Complex.zero_im]
    simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im] using him
  have hunit_decomp : ∀ φ : ℝ,
      unitDir φ = Real.cos φ • unitDir 0 + Real.sin φ • unitDir (Real.pi / 2) := fun φ ↦ by
    ext i; fin_cases i <;>
      simp [unitDir_apply_zero, unitDir_apply_one, Real.cos_zero, Real.sin_zero,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsum_u : ∑ j : Fin n, unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n) = 0 := by
    calc ∑ j : Fin n, unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n)
        = ∑ j : Fin n, (Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / n) • unitDir 0 +
            Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / n) • unitDir (Real.pi / 2)) :=
          Finset.sum_congr rfl fun j _ ↦ hunit_decomp _
      _ = (∑ j : Fin n, Real.cos (θ₀ + 2 * Real.pi * (j : ℕ) / n)) • unitDir 0 +
            (∑ j : Fin n, Real.sin (θ₀ + 2 * Real.pi * (j : ℕ) / n)) • unitDir (Real.pi / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
      _ = 0 := by rw [hcos, hsin, zero_smul, zero_smul, add_zero]
  have hP_vert : ∀ j : Fin n,
      P.vertices j = c + R • unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n) := fun j ↦ by
    ext i
    change P j i = (c + R • unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n)) i
    fin_cases i <;>
      simp [P, Polygon.regular_apply, unitDir_apply_zero, unitDir_apply_one]
  have hsum_w : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hcm : (Finset.univ : Finset (Fin n)).centerMass (fun _ ↦ (n : ℝ)⁻¹) P.vertices = c := by
    rw [(Finset.univ : Finset (Fin n)).centerMass_eq_of_sum_1 P.vertices hsum_w]
    calc ∑ j : Fin n, (n : ℝ)⁻¹ • P.vertices j
        = ∑ j : Fin n, ((n : ℝ)⁻¹ • c +
            ((n : ℝ)⁻¹ * R) • unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hP_vert j, smul_add, smul_smul]
      _ = (∑ _j : Fin n, (n : ℝ)⁻¹ • c) +
            ∑ j : Fin n, ((n : ℝ)⁻¹ * R) • unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n) :=
          Finset.sum_add_distrib
      _ = (∑ _j : Fin n, (n : ℝ)⁻¹) • c +
            ((n : ℝ)⁻¹ * R) • ∑ j : Fin n, unitDir (θ₀ + 2 * Real.pi * (j : ℕ) / n) := by
          rw [← Finset.sum_smul, ← Finset.smul_sum]
      _ = c := by rw [hsum_w, hsum_u, one_smul, smul_zero, add_zero]
  rw [← hcm, Polygon.hull_def]
  exact (Finset.univ : Finset (Fin n)).centerMass_mem_convexHull
    (fun _ _ ↦ by positivity) (by rw [hsum_w]; exact zero_lt_one) (fun j _ ↦ ⟨j, rfl⟩)

/-- Non-degeneracy witness for Section 2.1: for `3 ≤ n` and `0 < r`, the center `c` lies in
`regularConcavePolyarc n c r θ₀` (since `c` lies in the enclosing regular `n`-gon and at
distance `R = r / sin (π / n) > r` from every constructive circle center). -/
theorem center_mem_regularConcavePolyarc {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    c ∈ regularConcavePolyarc n c r θ₀ := by
  rw [regularConcavePolyarc_def, Set.mem_sdiff, Set.mem_iUnion]
  refine ⟨center_mem_hull_regular (by omega) c (concaveCenterRadius n r) θ₀, ?_⟩
  rintro ⟨k, hk⟩
  rw [Metric.mem_ball, dist_comm,
    Polygon.dist_regular_center n c (concaveCenterRadius_pos hn hr).le θ₀ k] at hk
  exact (lt_concaveCenterRadius hn hr).not_ge hk.le

/-- Every regular concave polyarc `regularConcavePolyarc n c r θ₀` (`3 ≤ n`, `0 < r`) is
non-empty. -/
theorem regularConcavePolyarc_nonempty {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    (regularConcavePolyarc n c r θ₀).Nonempty :=
  ⟨c, center_mem_regularConcavePolyarc hn c hr θ₀⟩

/-- Internal sector angle $\alpha_n = \frac{(n - 2)\pi}{n}$ of a regular $n$-gon (`\S 2.1`). -/
noncomputable def concaveInteriorAngle (n : ℕ) : ℝ :=
  (n - 2 : ℝ) * Real.pi / n

/-- Definitional unfolding of `concaveInteriorAngle`. -/
theorem concaveInteriorAngle_def (n : ℕ) :
    concaveInteriorAngle n = (n - 2 : ℝ) * Real.pi / n := rfl

/-- Positivity of `concaveInteriorAngle n` for `3 ≤ n`. -/
theorem concaveInteriorAngle_pos {n : ℕ} (hn : 3 ≤ n) : 0 < concaveInteriorAngle n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [concaveInteriorAngle_def]
  exact div_pos (mul_pos (by linarith) Real.pi_pos) (by linarith)

/-- Circumference $c = \frac{2na}{n - 2}$ of the constructive circle for a regular concave $n$-arc
with common arc length $a$ (`\S 2.1`, ). -/
noncomputable def concaveCircumference (n : ℕ) (a : ℝ) : ℝ :=
  2 * n * a / (n - 2 : ℝ)

/-- Definitional unfolding of `concaveCircumference`. -/
theorem concaveCircumference_def (n : ℕ) (a : ℝ) :
    concaveCircumference n a = 2 * n * a / (n - 2 : ℝ) := rfl

/-- Positivity of `concaveCircumference n a` for `3 ≤ n` and `0 < a`. -/
theorem concaveCircumference_pos {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < concaveCircumference n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [concaveCircumference_def]
  exact div_pos (by positivity) (by linarith)

/-- Radius $r = \frac{na}{(n - 2)\pi}$ of the constructive circle for a regular concave $n$-arc
with common arc length $a$ (`\S 2.1`, ). -/
noncomputable def concaveRadius (n : ℕ) (a : ℝ) : ℝ :=
  n * a / ((n - 2 : ℝ) * Real.pi)

/-- Definitional unfolding of `concaveRadius`. -/
theorem concaveRadius_def (n : ℕ) (a : ℝ) :
    concaveRadius n a = n * a / ((n - 2 : ℝ) * Real.pi) := rfl

/-- Positivity of `concaveRadius n a` for `3 ≤ n` and `0 < a`. -/
theorem concaveRadius_pos {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < concaveRadius n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [concaveRadius_def]
  exact div_pos (by positivity) (mul_pos (by linarith) Real.pi_pos)

/-- Area $S_{\Lambda_n} = \frac{na^2}{2\pi(n - 2)}$ of each circular sector $\Lambda_n$ of radius
$r$ and internal angle $\alpha_n$ (`\S 2.1`, ). -/
noncomputable def concaveSectorArea (n : ℕ) (a : ℝ) : ℝ :=
  n * a ^ 2 / (2 * Real.pi * (n - 2 : ℝ))

/-- Definitional unfolding of `concaveSectorArea`. -/
theorem concaveSectorArea_def (n : ℕ) (a : ℝ) :
    concaveSectorArea n a = n * a ^ 2 / (2 * Real.pi * (n - 2 : ℝ)) := rfl

/-- Positivity of `concaveSectorArea n a` for `3 ≤ n` and `0 < a` (`\S 2.1`, ). -/
theorem concaveSectorArea_pos {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < concaveSectorArea n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [concaveSectorArea_def]
  exact div_pos (by positivity) (mul_pos (by positivity) (by linarith))

/-- Area $S_{\Gamma_n(2r)} = \frac{n^3 a^2}{\pi^2(n - 2)^2}\cot(\pi/n)$ of the regular $n$-gon
$\Gamma_n(2r)$ with side length $2r$ (`\S 2.1`, ). -/
noncomputable def concaveNGonArea (n : ℕ) (a : ℝ) : ℝ :=
  n ^ 3 * a ^ 2 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) * Real.cot (Real.pi / n)

/-- Definitional unfolding of `concaveNGonArea`. -/
theorem concaveNGonArea_def (n : ℕ) (a : ℝ) :
    concaveNGonArea n a =
      n ^ 3 * a ^ 2 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) * Real.cot (Real.pi / n) := rfl

/-- Positivity of `concaveNGonArea n a` for `3 ≤ n` and `0 < a` (`\S 2.1`, ). -/
theorem concaveNGonArea_pos {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < concaveNGonArea n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hcos : 0 < Real.cos (Real.pi / n) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)⟩
  have hcot : 0 < Real.cot (Real.pi / n) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos hcos (sin_pi_div_pos hn)
  rw [concaveNGonArea_def]
  have hnm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  positivity

/-- Area $S_{\Psi^c_n(a)} = \left(\frac{n^3}{\pi^2(n - 2)^2}\cot(\pi/n) -
\frac{n^2}{2\pi(n - 2)}\right) a^2$ of a regular concave $n$-arc with common arc length $a$
(`\S 2.1`, ). -/
noncomputable def concavePolyarcArea (n : ℕ) (a : ℝ) : ℝ :=
  (n ^ 3 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) * Real.cot (Real.pi / n) -
    n ^ 2 / (2 * Real.pi * (n - 2 : ℝ))) * a ^ 2

/-- Definitional unfolding of `concavePolyarcArea`. -/
theorem concavePolyarcArea_def (n : ℕ) (a : ℝ) :
    concavePolyarcArea n a =
      (n ^ 3 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) * Real.cot (Real.pi / n) -
        n ^ 2 / (2 * Real.pi * (n - 2 : ℝ))) * a ^ 2 := rfl

/-- Positivity of `concavePolyarcArea n a` for all `3 ≤ n` and `0 < a` (`\S 2.1`,
). -/
theorem concavePolyarcArea_pos {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 < a) :
    0 < concavePolyarcArea n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnm2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hpi_n_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hpi_n_le : Real.pi / n ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn3
  have hu_pos : 0 < Real.pi / 2 - Real.pi / n := by linarith [Real.pi_pos]
  have hu_lt : Real.pi / 2 - Real.pi / n < Real.pi / 2 := by linarith
  have htan := Real.lt_tan hu_pos hu_lt
  have hcot_eq : Real.cot (Real.pi / n) = Real.tan (Real.pi / 2 - Real.pi / n) := by
    rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hcot_gt : (n - 2 : ℝ) * Real.pi / (2 * n) < Real.cot (Real.pi / n) := by
    rw [hcot_eq]
    have hlin : (n - 2 : ℝ) * Real.pi / (2 * n) = Real.pi / 2 - Real.pi / n := by
      field_simp [hn_pos.ne']
    linarith
  have hdiff_pos :
      0 < (n : ℝ) ^ 3 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) * Real.cot (Real.pi / n) -
        (n : ℝ) ^ 2 / (2 * Real.pi * (n - 2 : ℝ)) := by
    have hfac :
        (n : ℝ) ^ 3 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) * Real.cot (Real.pi / n) -
          (n : ℝ) ^ 2 / (2 * Real.pi * (n - 2 : ℝ)) =
        (n : ℝ) ^ 3 / (Real.pi ^ 2 * (n - 2 : ℝ) ^ 2) *
          (Real.cot (Real.pi / n) - (n - 2 : ℝ) * Real.pi / (2 * n)) := by
      field_simp [hn_pos.ne', hnm2_pos.ne', Real.pi_ne_zero]
    rw [hfac]
    exact mul_pos (by positivity) (sub_pos.mpr hcot_gt)
  rw [concavePolyarcArea_def]
  exact mul_pos hdiff_pos (sq_pos_of_pos ha)

/-- Verification of  and : when $a = \alpha_n r$, we have
$c = 2\pi r = \frac{2na}{n - 2}$ and $r = \frac{na}{(n - 2)\pi}$. -/
theorem concaveCircumference_and_radius_of_arc {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    let a := concaveInteriorAngle n * r
    concaveCircumference n a = 2 * Real.pi * r ∧ concaveRadius n a = r := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only
  rw [concaveInteriorAngle_def, concaveCircumference_def, concaveRadius_def]
  constructor <;> field_simp [hn0, hnm2, hpi]

/-- Inverse arc-radius identity for : when the constructive radius is
$r = \frac{na}{(n - 2)\pi}$, the arc subtended by internal angle
$\alpha_n = \frac{(n - 2)\pi}{n}$ equals $a$. -/
theorem concaveInteriorAngle_mul_concaveRadius {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    concaveInteriorAngle n * concaveRadius n a = a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [concaveInteriorAngle_def, concaveRadius_def]
  field_simp [hn0, hnm2, hpi]

/-- Verification of : $\frac{1}{2}\alpha_n r^2 = \frac{na^2}{2\pi(n - 2)}$. -/
theorem concaveSectorArea_eq {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    2⁻¹ * concaveInteriorAngle n * concaveRadius n a ^ 2 = concaveSectorArea n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [concaveInteriorAngle_def, concaveRadius_def, concaveSectorArea_def]
  field_simp [hn0, hnm2, hpi]

/-- Verification of :
$n r^2 \cot(\pi/n) = \frac{n^3 a^2}{\pi^2(n - 2)^2}\cot(\pi/n)$. -/
theorem concaveNGonArea_eq {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    n * concaveRadius n a ^ 2 * Real.cot (Real.pi / n) = concaveNGonArea n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [concaveRadius_def, concaveNGonArea_def]
  field_simp [hnm2, hpi]

/-- Verification of : $S_{\Psi^c_n(a)} = S_{\Gamma_n(2r)} - n S_{\Lambda_n}$. -/
theorem concavePolyarcArea_eq_sub {n : ℕ} (hn : 3 ≤ n) (a : ℝ) :
    concavePolyarcArea n a = concaveNGonArea n a - n * concaveSectorArea n a := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [concavePolyarcArea_def, concaveNGonArea_def, concaveSectorArea_def]
  field_simp [hnm2, hpi]

/-- The area of `(Polygon.regular n c (concaveCenterRadius n r) θ₀).hull ℝ` equals
$n r^2 \cot(\pi/n)$ (`\S 2.1`, ). -/
theorem measureReal_hull_concaveNGon {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    volume.real ((Polygon.regular n c (concaveCenterRadius n r) θ₀).hull ℝ) =
      n * r ^ 2 * Real.cot (Real.pi / n) := by
  have hR : 0 < concaveCenterRadius n r := concaveCenterRadius_pos hn hr
  rw [Polygon.measureReal_hull_regular hn c hR θ₀, Polygon.signedArea_regular,
    concaveCenterRadius_def, Real.cot_eq_cos_div_sin,
    show 2 * Real.pi / (n : ℝ) = 2 * (Real.pi / n) by ring, Real.sin_two_mul]
  have hsin : Real.sin (Real.pi / n) ≠ 0 := (sin_pi_div_pos hn).ne'
  field_simp [hsin]

/-- In terms of radius $r > 0$, `concavePolyarcArea n (concaveInteriorAngle n * r)` simplifies to
$n r^2 \cot(\pi / n) - \frac{(n - 2)\pi}{2} r^2$. -/
theorem concavePolyarcArea_of_radius {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    concavePolyarcArea n (concaveInteriorAngle n * r) =
      n * r ^ 2 * Real.cot (Real.pi / n) - (n - 2 : ℝ) * Real.pi / 2 * r ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnm2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [concavePolyarcArea_eq_sub hn, ← concaveNGonArea_eq hn, ← concaveSectorArea_eq hn,
    (concaveCircumference_and_radius_of_arc hn r).2, concaveInteriorAngle_def]
  field_simp [hn0, hnm2, hpi]

end RegularConcavePolyarc

/-! ### Section 2.2: Quarter-Circle Convex Lenses and Regular Convex Polyarcs -/

section RegularConvexPolyarc

/-- Quarter-circle convex lens ("barley-field") of constructive radius $r$, center $c$, and axis
angle $\theta_0$: the intersection of two closed disks of radius $r$ centered at
$c \pm \frac{r}{\sqrt{2}} \mathrm{unitDir}(\theta_0)$ (`\S 2.2`, Figure 1e). -/
noncomputable def quarterLens (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (c + (r / Real.sqrt 2) • unitDir θ₀) r ∩
    Metric.closedBall (c - (r / Real.sqrt 2) • unitDir θ₀) r

/-- Definitional unfolding of `quarterLens`. -/
theorem quarterLens_def (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    quarterLens c r θ₀ =
      Metric.closedBall (c + (r / Real.sqrt 2) • unitDir θ₀) r ∩
        Metric.closedBall (c - (r / Real.sqrt 2) • unitDir θ₀) r := rfl

/-- The quarter-circle convex lens `quarterLens c r θ₀` is convex. -/
theorem quarterLens_convex (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Convex ℝ (quarterLens c r θ₀) := by
  rw [quarterLens_def]
  exact (convex_closedBall _ r).inter (convex_closedBall _ r)

/-- For `0 ≤ r`, the center `c` belongs to `quarterLens c r θ₀`. -/
theorem center_mem_quarterLens (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    c ∈ quarterLens c r θ₀ := by
  have hd_nonneg : 0 ≤ r / Real.sqrt 2 := div_nonneg hr (Real.sqrt_nonneg 2)
  have hd_le : r / Real.sqrt 2 ≤ r := div_le_self hr (Real.one_le_sqrt.mpr (by norm_num))
  rw [quarterLens_def, Set.mem_inter_iff, Metric.mem_closedBall, Metric.mem_closedBall]
  constructor
  · rwa [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitDir, mul_one,
      Real.norm_of_nonneg hd_nonneg]
  · rwa [dist_eq_norm, sub_sub_cancel, norm_smul, norm_unitDir, mul_one,
      Real.norm_of_nonneg hd_nonneg]

/-- For `0 ≤ r`, `quarterLens c r θ₀` is non-empty. -/
theorem quarterLens_nonempty (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₀ : ℝ) :
    (quarterLens c r θ₀).Nonempty :=
  ⟨c, center_mem_quarterLens c hr θ₀⟩

/-- Regular convex polyarc $\Psi^v_n$ of constructive radius $r$: the intersection of $n$ closed
disks of radius $r$ whose centers form `Polygon.regular n c (r / Real.sqrt 2) θ₀`
(`\S 2.2`, Figures 1d–1e). -/
noncomputable def regularConvexPolyarc (n : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ k : Fin n, Metric.closedBall (Polygon.regular n c (r / Real.sqrt 2) θ₀ k) r

/-- Definitional unfolding of `regularConvexPolyarc`. -/
theorem regularConvexPolyarc_def (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regularConvexPolyarc n c r θ₀ =
      ⋂ k : Fin n, Metric.closedBall (Polygon.regular n c (r / Real.sqrt 2) θ₀ k) r := rfl

/-- Every regular convex polyarc `regularConvexPolyarc n c r θ₀` is convex. -/
theorem regularConvexPolyarc_convex (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    Convex ℝ (regularConvexPolyarc n c r θ₀) := by
  rw [regularConvexPolyarc_def]
  exact convex_iInter fun _ ↦ convex_closedBall _ r

/-- For `0 ≤ r` (in particular for every `n ≥ 1`), the center `c` lies in
`regularConvexPolyarc n c r θ₀`, since `dist c (Polygon.regular n c (r / Real.sqrt 2) θ₀ k) =
r / Real.sqrt 2 ≤ r` (`\S 2.2`). -/
theorem center_mem_regularConvexPolyarc (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) :
    c ∈ regularConvexPolyarc n c r θ₀ := by
  rw [regularConvexPolyarc_def, Set.mem_iInter]
  intro k
  rw [Metric.mem_closedBall, dist_comm,
    Polygon.dist_regular_center n c (div_nonneg hr (Real.sqrt_nonneg 2)) θ₀ k]
  exact div_le_self hr (Real.one_le_sqrt.mpr (by norm_num))

/-- For `0 ≤ r`, `regularConvexPolyarc n c r θ₀` is non-empty. -/
theorem regularConvexPolyarc_nonempty (n : ℕ) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) (θ₀ : ℝ) :
    (regularConvexPolyarc n c r θ₀).Nonempty :=
  ⟨c, center_mem_regularConvexPolyarc n c hr θ₀⟩

/-- For `1 ≤ n`, `regularConvexPolyarc n c r θ₀` is compact. -/
theorem isCompact_regularConvexPolyarc {n : ℕ} (hn : 1 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    (r θ₀ : ℝ) : IsCompact (regularConvexPolyarc n c r θ₀) := by
  rw [regularConvexPolyarc_def]
  exact (isCompact_closedBall _ r).of_isClosed_subset
    (isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
    (Set.iInter_subset _ ⟨0, hn⟩)

private lemma regular_two_mul_center_eq (m : ℕ) (c : EuclideanSpace ℝ (Fin 2))
    (d θ₀ : ℝ) (k : Fin (2 * m)) :
    Polygon.regular (2 * m) c d θ₀ k =
      c + d • unitDir (θ₀ + 2 * Real.pi * (k : ℕ) / (2 * m : ℕ)) := by
  ext i
  fin_cases i <;>
    simp [Polygon.regular_apply, unitDir_apply_zero, unitDir_apply_one, add_comm]

private lemma regular_two_mul_opposite_center {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) (d θ₀ : ℝ) (j : Fin m) :
    Polygon.regular (2 * m) c d θ₀ ⟨j.1 + m, by omega⟩ =
      c - d • unitDir (θ₀ + Real.pi * (j : ℕ) / m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hang : θ₀ + 2 * Real.pi * ((j.1 + m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) =
      (θ₀ + Real.pi * (j : ℝ) / m) + Real.pi := by
    push_cast
    field_simp [hm0, h2m0]
    ring
  ext i
  fin_cases i
  · rw [Polygon.regular_apply, hang]
    simp [unitDir_apply_zero, Real.cos_add_pi, sub_eq_add_neg]
  · rw [Polygon.regular_apply, hang]
    simp [unitDir_apply_one, Real.sin_add_pi, sub_eq_add_neg]

/-- For even $n = 2m$ ($m \ge 1$), the regular convex polyarc `regularConvexPolyarc (2 * m) c r θ₀`
equals the intersection of $m$ rotated copies of `quarterLens` at angles $\theta_0 + j\pi / m$
(`\S 2.2`, Figure 1e). -/
theorem regularConvexPolyarc_two_mul_eq_iInter_quarterLens {m : ℕ} (hm : 1 ≤ m)
    (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    regularConvexPolyarc (2 * m) c r θ₀ =
      ⋂ j : Fin m, quarterLens c r (θ₀ + Real.pi * (j : ℕ) / m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext p
  simp only [regularConvexPolyarc_def, quarterLens_def, Set.mem_iInter, Set.mem_inter_iff,
    Metric.mem_closedBall]
  constructor
  · intro hp j
    have h1 := hp ⟨j.1, by omega⟩
    have h2 := hp ⟨j.1 + m, by omega⟩
    have hang1 : θ₀ + 2 * Real.pi * (j.1 : ℝ) / ((2 * m : ℕ) : ℝ) =
        θ₀ + Real.pi * (j.1 : ℝ) / m := by
      push_cast; field_simp [hm0, h2m0]
    rw [regular_two_mul_center_eq, hang1] at h1
    rw [regular_two_mul_opposite_center hm] at h2
    exact ⟨h1, h2⟩
  · intro hp k
    by_cases hk : k.1 < m
    · have hj := (hp ⟨k.1, hk⟩).1
      have hang1 : θ₀ + 2 * Real.pi * (k.1 : ℝ) / ((2 * m : ℕ) : ℝ) =
          θ₀ + Real.pi * (k.1 : ℝ) / m := by
        push_cast; field_simp [hm0, h2m0]
      rwa [regular_two_mul_center_eq, hang1]
    · have hk2 : k.1 - m < m := by omega
      have hj := (hp ⟨k.1 - m, hk2⟩).2
      have hkeq : (⟨(k.1 - m) + m, by omega⟩ : Fin (2 * m)) = k := by
        ext; dsimp only; omega
      rw [← hkeq, regular_two_mul_opposite_center hm (j := ⟨k.1 - m, hk2⟩)]
      exact hj

/-- Area $S_{\Psi^v_n}$ of a regular convex $n$-arc with quadrant radius $r$ (`\S 2.2`,
). -/
noncomputable def convexPolyarcArea (n : ℕ) (r : ℝ) : ℝ :=
  n * Real.arcsin (1 / Real.sqrt 2 * Real.sin (Real.pi / n) *
      Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
      1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n)) * r ^ 2 -
    n * (1 / 2 * Real.sin (Real.pi / n) * Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
      1 / 4 * Real.sin (2 * Real.pi / n)) * r ^ 2

/-- Definitional unfolding of `convexPolyarcArea`. -/
theorem convexPolyarcArea_def (n : ℕ) (r : ℝ) :
    convexPolyarcArea n r =
      n * Real.arcsin (1 / Real.sqrt 2 * Real.sin (Real.pi / n) *
          Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
          1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n)) * r ^ 2 -
        n * (1 / 2 * Real.sin (Real.pi / n) * Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
          1 / 4 * Real.sin (2 * Real.pi / n)) * r ^ 2 := rfl

/-- For `2 ≤ n`, the `Real.arcsin` argument in `convexPolyarcArea` lies
strictly in `(0, 1)`. -/
theorem convexPolyarcArea_arg_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.sqrt 2 * Real.sin (Real.pi / n) * Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
      1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n) ∈ Set.Ioo 0 1 := by
  set φ := Real.pi / n
  set s := Real.sin φ
  set c := Real.cos φ
  set S := Real.sqrt (1 + c ^ 2)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hφ_pos : 0 < φ := div_pos Real.pi_pos hn_pos
  have hφ_le : φ ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn2
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos])
  have hs_le : s ≤ 1 := Real.sin_le_one φ
  have hc_nonneg : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hφ_le⟩
  have hS_sq : S ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hS_gt : c < S := by
    rw [← abs_of_nonneg hc_nonneg, ← abs_of_nonneg hS_nonneg]
    exact sq_lt_sq.mp (by rw [hS_sq]; linarith)
  have hS_le : S ≤ 1 + c := by
    rw [← abs_of_nonneg hS_nonneg, ← abs_of_nonneg (by linarith : 0 ≤ 1 + c)]
    exact sq_le_sq.mp (by rw [hS_sq]; linarith [show (1 + c) ^ 2 = 1 + 2 * c + c ^ 2 by ring])
  have hsin2 : Real.sin (2 * Real.pi / n) = 2 * s * c := by
    rw [show 2 * Real.pi / (n : ℝ) = 2 * φ by dsimp only [φ]; ring, Real.sin_two_mul]
  have harg_eq :
      1 / Real.sqrt 2 * s * S - 1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n) =
        s * (S - c) / Real.sqrt 2 := by
    rw [hsin2]
    ring
  rw [harg_eq, Set.mem_Ioo]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨div_pos (mul_pos hs_pos (sub_pos.mpr hS_gt)) hsqrt2_pos, ?_⟩
  rw [div_lt_one hsqrt2_pos]
  have hprod_le : s * (S - c) ≤ 1 := by
    calc s * (S - c) ≤ 1 * 1 := mul_le_mul hs_le (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  linarith

/-- For `2 ≤ n`, the `Real.arcsin` argument in `convexPolyarcArea` lies in the
unit interval `[0, 1]` (`\S 2.2`). -/
theorem convexPolyarcArea_arg_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.sqrt 2 * Real.sin (Real.pi / n) * Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
      1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n) ∈ Set.Icc 0 1 :=
  Set.Ioo_subset_Icc_self (convexPolyarcArea_arg_mem_Ioo hn)

/-- Positivity of `convexPolyarcArea n r` for all `2 ≤ n` and `0 < r` (`\S 2.2`, ).
-/
theorem convexPolyarcArea_pos {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < convexPolyarcArea n r := by
  set A := 1 / Real.sqrt 2 * Real.sin (Real.pi / n) * Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
    1 / (2 * Real.sqrt 2) * Real.sin (2 * Real.pi / n)
  set B := 1 / 2 * Real.sin (Real.pi / n) * Real.sqrt (1 + Real.cos (Real.pi / n) ^ 2) -
    1 / 4 * Real.sin (2 * Real.pi / n)
  have hIoo := convexPolyarcArea_arg_mem_Ioo hn
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hB_eq : B = A / Real.sqrt 2 := by
    dsimp only [A, B]
    field_simp [hsqrt2_pos.ne']
    rw [h2]
    ring
  have hB_lt_A : B < A := by
    rw [hB_eq]
    exact div_lt_self hIoo.1 hsqrt2_gt
  have hA_lt_arcsin : A < Real.arcsin A := by
    have harc_pos : 0 < Real.arcsin A := Real.arcsin_pos.mpr hIoo.1
    have hsin_lt := Real.sin_lt harc_pos
    rwa [Real.sin_arcsin (by linarith [hIoo.1]) hIoo.2.le] at hsin_lt
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac : convexPolyarcArea n r = (n : ℝ) * (Real.arcsin A - B) * r ^ 2 := by
    rw [convexPolyarcArea_def]
    dsimp only [A, B]
    ring
  rw [hfac]
  exact mul_pos (mul_pos hn_pos (sub_pos.mpr (hB_lt_A.trans hA_lt_arcsin))) (sq_pos_of_pos hr)

end RegularConvexPolyarc

end Papers.arxiv_2212_12423
