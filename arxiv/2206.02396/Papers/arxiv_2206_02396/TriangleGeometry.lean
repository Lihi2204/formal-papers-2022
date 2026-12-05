module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Structural Geometry Lemmas for Triangles in a 1.5D Terrain

This module proves Lemmas 1 and 2 and the algebraic excircle strict-quasiconvexity identity
underlying Lemma 3 of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).
The remaining structural lemmas are formalized in `TriangleStructure` (Lemma 3) and
`TerrainLemmas` (Lemmas 5, 7, and 8).

## Main results

* `Papers.arxiv_2206_02396.exists_largestPerimeterTriangle_touching_base` (`lem:base`,
  `main.tex:184-189`) and the strictly stronger
  `Papers.arxiv_2206_02396.exists_largestPerimeterTriangle_base_on_base`: every 1.5D terrain
  contains a largest-perimeter triangle whose entire base lies on `ℬ`.
* `Papers.arxiv_2206_02396.base_angles_le_pi_div_two` (`lem:angpstar`, `main.tex:198-209`):
  both base internal angles `α, β` of a largest-perimeter triangle with base on `ℬ` satisfy
  `0 < α ≤ π / 2` and `0 < β ≤ π / 2`.
* `Papers.arxiv_2206_02396.wedge_rotation_strict_quasiconvex`: algebraic excircle
  strict-quasiconvexity identity used in Lemma 3 (`lem:alg`, `main.tex:215-299`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set EuclideanGeometry

/-! ## Elementary Distance, Convexity, and Downward-Shadow Helpers -/

/-- Strict triangle inequality on orthogonal legs: `√(x² + y²) < |x| + |y|` when `x ≠ 0` and
`y ≠ 0`. -/
private theorem sqrt_add_sq_lt_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x ^ 2 + y ^ 2) < x + y := by
  have hsq : x ^ 2 + y ^ 2 < (x + y) ^ 2 := by nlinarith
  have h1 : Real.sqrt (x ^ 2 + y ^ 2) < Real.sqrt ((x + y) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsq
  rwa [Real.sqrt_sq (by linarith)] at h1

/-- Non-strict version: `√(x² + y²) ≤ x + y` for `x, y ≥ 0`. -/
private theorem sqrt_add_sq_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ x + y := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith

/-- Convexity of Euclidean distance to a fixed point along a line segment. -/
theorem dist_segment_le_conv (p a b : Point) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist p ((1 - t) • a + t • b) ≤ (1 - t) * dist p a + t * dist p b := by
  have hsplit : p - ((1 - t) • a + t • b) = (1 - t) • (p - a) + t • (p - b) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsplit]
  calc ‖(1 - t) • (p - a) + t • (p - b)‖
      ≤ ‖(1 - t) • (p - a)‖ + ‖t • (p - b)‖ := norm_add_le _ _
    _ = |1 - t| * ‖p - a‖ + |t| * ‖p - b‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
    _ = (1 - t) * ‖p - a‖ + t * ‖p - b‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]

/-- Strict convexity of Euclidean distance to a fixed point `p` along `(a, b)` whenever `p, a, b`
are not collinear (`cross2 p a b ≠ 0`). -/
theorem dist_segment_lt_conv_of_noncollinear {p a b : Point} (hnc : cross2 p a b ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    dist p ((1 - t) • a + t • b) < (1 - t) * dist p a + t * dist p b := by
  let u := (1 - t) • (p - a)
  let v := t • (p - b)
  have hsplit : p - ((1 - t) • a + t • b) = u + v := by
    ext i
    simp only [u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsplit]
  have hnu : ‖u‖ = (1 - t) * ‖p - a‖ := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
  have hnv : ‖v‖ = t * ‖p - b‖ := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  rw [← hnu, ← hnv]
  have hsq : ‖u + v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
    have hnorm2 : ∀ z : Point, ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      intro z
      have := dist_sq_eq z 0
      simpa [dist_zero_right] using this
    have hu0 : u 0 = (1 - t) * (p 0 - a 0) := by simp [u]
    have hu1 : u 1 = (1 - t) * (p 1 - a 1) := by simp [u]
    have hv0 : v 0 = t * (p 0 - b 0) := by simp [v]
    have hv1 : v 1 = t * (p 1 - b 1) := by simp [v]
    have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
      rw [hu0, hu1, hv0, hv1]
      have hEq :
          (1 - t) * (p 0 - a 0) * (t * (p 1 - b 1)) -
            (1 - t) * (p 1 - a 1) * (t * (p 0 - b 0)) =
            (1 - t) * t * cross2 p a b := by
        simp only [cross2_eq_det]; ring
      rw [hEq]
      exact mul_ne_zero (mul_ne_zero (sub_pos.mpr ht1).ne' ht0.ne') hnc
    have hcs : u 0 * v 0 + u 1 * v 1 < ‖u‖ * ‖v‖ := by
      have hlag : (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      have hpos : 0 < (u 0 * v 1 - u 1 * v 0) ^ 2 := sq_pos_of_ne_zero hdet
      have hprod : (u 0 * v 0 + u 1 * v 1) ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, hnorm2 u, hnorm2 v]; linarith
      have hnn : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
      nlinarith
    have huv_sq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u 0 * v 0 + u 1 * v 1) + ‖v‖ ^ 2 := by
      rw [hnorm2 (u + v), hnorm2 u, hnorm2 v]
      simp only [PiLp.add_apply]
      ring
    nlinarith
  have h1 := Real.sqrt_lt_sqrt (sq_nonneg ‖u + v‖) hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1

/-- Any two points on the horizontal base `T.base` are mutually visible in `T`. -/
theorem Terrain.visible_of_mem_base {T : Terrain} {p q : Point}
    (hp : p ∈ T.base) (hq : q ∈ T.base) : T.Visible p q := by
  intro r hr
  obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
  have hx1 : T.leftX ≤ r 0 := by
    calc T.leftX = (1 - t) * T.leftX + t * T.leftX := by ring
      _ ≤ (1 - t) * p 0 + t * q 0 := by
          linarith [mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.mpr ht1),
            mul_le_mul_of_nonneg_left hq.1 ht0]
      _ = r 0 := hrx.symm
  have hx2 : r 0 ≤ T.rightX := by
    calc r 0 = (1 - t) * p 0 + t * q 0 := hrx
      _ ≤ (1 - t) * T.rightX + t * T.rightX := by
          linarith [mul_le_mul_of_nonneg_left hp.2.1 (sub_nonneg.mpr ht1),
            mul_le_mul_of_nonneg_left hq.2.1 ht0]
      _ = T.rightX := by ring
  have hy : r 1 = 0 := by rw [hp.2.2, hq.2.2] at hry; linarith
  exact T.base_subset_region ⟨hx1, hx2, hy⟩

/-- Distance between two horizontal points `(x₁, 0)` and `(x₂, 0)` with `x₁ ≤ x₂` is `x₂ - x₁`. -/
theorem dist_of_y_zero {p q : Point} (hp : p 1 = 0) (hq : q 1 = 0) (hle : p 0 ≤ q 0) :
    dist p q = q 0 - p 0 := by
  rw [dist_eq_sqrt, hp, hq]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Downward translation of a triangle in `T` by `δ ∈ [0, min y]` remains in `T`. -/
theorem triangleInTerrain_shiftY_neg {T : Terrain} {a b c : Point}
    (ht : TriangleInTerrain T a b c) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (ha : δ ≤ a 1) (hb : δ ≤ b 1) (hc : δ ≤ c 1) :
    TriangleInTerrain T (shiftY a (-δ)) (shiftY b (-δ)) (shiftY c (-δ)) := by
  have hvis : ∀ p q : Point, T.Visible p q → δ ≤ p 1 → δ ≤ q 1 →
      T.Visible (shiftY p (-δ)) (shiftY q (-δ)) := by
    intro p q hpq hp hq r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    let r' := shiftY r δ
    have hr'_seg : r' ∈ segment ℝ p q := by
      rw [mem_segment_iff_exists_t]
      refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
      · simpa [r'] using hrx
      · simp only [r', shiftY_one, hry, shiftY_one]; ring
    have hr'_reg := hpq hr'_seg
    have hr_y0 : 0 ≤ r 1 := by simp only [shiftY_one] at hry; nlinarith
    have hdown := T.downward_closed hr'_reg hr_y0 (by simp [r']; linarith)
    simpa [r', mkPt_eta] using hdown
  rw [triangleInTerrain_iff_visible] at ht ⊢
  exact ⟨hvis a b ht.1 ha hb, hvis b c ht.2.1 hb hc, hvis c a ht.2.2 hc ha⟩

/-- If `[p, q] ⊆ T.region`, then lowering either endpoint vertically keeps the segment in `T`. -/
private theorem visible_lower_right {T : Terrain} {p q : Point} (hpq : T.Visible p q)
    {y : ℝ} (hy0 : 0 ≤ y) (hyle : y ≤ q 1) :
    T.Visible p (mkPt (q 0) y) := by
  intro r hr
  obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
  let r' := (1 - t) • p + t • q
  have hr'_seg : r' ∈ segment ℝ p q := by
    rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hr'_reg := hpq hr'_seg
  have hrx' : r' 0 = r 0 := by simp [r', hrx]
  have hry_nonneg : 0 ≤ r 1 := by
    have hp1 : 0 ≤ p 1 := (hpq (left_mem_segment ℝ p q)).2.2.1
    simp only [mkPt_one] at hry
    nlinarith
  have hry_le : r 1 ≤ r' 1 := by
    simp only [r', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [mkPt_one] at hry
    nlinarith
  have hdown := T.downward_closed hr'_reg hry_nonneg hry_le
  rwa [hrx', mkPt_eta] at hdown

/-- If `a` and `b` are visible in `T`, then the downward trapezoid `conv {(a 0, 0), (b 0, 0), a, b}`
contains both base-on-`ℬ` triangles `(a0, b0, a)` and `(a0, b0, b)`. -/
private theorem base_triangle_of_visible {T : Terrain} {a b : Point} (hab : T.Visible a b) :
    TriangleInTerrain T (mkPt (a 0) 0) (mkPt (b 0) 0) a := by
  have ha := hab (left_mem_segment ℝ a b)
  have hb := hab (right_mem_segment ℝ a b)
  have ha0_base : mkPt (a 0) 0 ∈ T.base := ⟨ha.1, ha.2.1, rfl⟩
  have hb0_base : mkPt (b 0) 0 ∈ T.base := ⟨hb.1, hb.2.1, rfl⟩
  rw [triangleInTerrain_iff_visible]
  refine ⟨T.visible_of_mem_base ha0_base hb0_base, ?_, ?_⟩
  · exact (visible_lower_right hab (le_refl 0) hb.2.2.1).symm
  · exact T.visible_of_same_x ha (T.base_subset_region ha0_base) rfl

/-! ## Lemma 1 (`lem:base`, `main.tex:184-189`) and Stronger Base-on-`ℬ` Theorem -/

/-- Pure Euclidean inequality: for `W ≥ 0` and `0 ≤ y ≤ Y`,
`√(W² + (Y - y)²) + √(W² + y²) ≤ W + √(W² + Y²)`. -/
private theorem trapezoid_diag_ineq {W Y y : ℝ} (hW : 0 ≤ W) (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    Real.sqrt (W ^ 2 + (Y - y) ^ 2) + Real.sqrt (W ^ 2 + y ^ 2) ≤
      W + Real.sqrt (W ^ 2 + Y ^ 2) := by
  by_cases hY : Y = 0
  · have hy : y = 0 := le_antisymm (hyY.trans_eq hY) hy0
    subst hY; subst hy
    simp [Real.sqrt_sq hW]
  · have hYpos : 0 < Y := lt_of_le_of_ne (hy0.trans hyY) (Ne.symm hY)
    let t := y / Y
    have ht0 : 0 ≤ t := div_nonneg hy0 hYpos.le
    have ht1 : t ≤ 1 := (div_le_one hYpos).mpr hyY
    have h1 : mkPt W (Y - y) = (1 - t) • mkPt W Y + t • mkPt W 0 := by
      apply point_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero,
        mkPt_one, t] <;> field_simp [hYpos.ne'] <;> ring
    have h2 : mkPt W y = (1 - t) • mkPt W 0 + t • mkPt W Y := by
      apply point_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero,
        mkPt_one, t] <;> field_simp [hYpos.ne'] <;> ring
    have hd1 : dist (mkPt 0 0) (mkPt W (Y - y)) ≤
        (1 - t) * dist (mkPt 0 0) (mkPt W Y) + t * dist (mkPt 0 0) (mkPt W 0) := by
      rw [h1]; exact dist_segment_le_conv (mkPt 0 0) (mkPt W Y) (mkPt W 0) ht0 ht1
    have hd2 : dist (mkPt 0 0) (mkPt W y) ≤
        (1 - t) * dist (mkPt 0 0) (mkPt W 0) + t * dist (mkPt 0 0) (mkPt W Y) := by
      rw [h2]; exact dist_segment_le_conv (mkPt 0 0) (mkPt W 0) (mkPt W Y) ht0 ht1
    have hsimp : ∀ a b : ℝ, dist (mkPt 0 0) (mkPt a b) = Real.sqrt (a ^ 2 + b ^ 2) := by
      intro a b; rw [dist_mkPt]; simp
    rw [hsimp, hsimp, hsimp] at hd1 hd2
    have hW0 : Real.sqrt (W ^ 2 + 0 ^ 2) = W := by simp [Real.sqrt_sq hW]
    rw [hW0] at hd1 hd2
    linarith

/-- For a convex quadrilateral with vertical right side (`c 1 = 0`, `c 0 ≤ a 0 ≤ b 0`,
`0 ≤ b 1 ≤ a 1`), dropping `b` to `(b 0, 0)` does not decrease perimeter. -/
private theorem drop_lower_right_increases_perim {xa ya xb yb xc : ℝ}
    (hca : xc ≤ xa) (hab : xa ≤ xb) (hyb0 : 0 ≤ yb) (hyba : yb ≤ ya) :
    trianglePerimeter (mkPt xa ya) (mkPt xb yb) (mkPt xc 0) ≤
      trianglePerimeter (mkPt xa ya) (mkPt xb 0) (mkPt xc 0) := by
  simp only [trianglePerimeter_eq_sum, dist_mkPt]
  have h1 : Real.sqrt ((xa - xb) ^ 2 + (ya - yb) ^ 2) +
      Real.sqrt ((xb - xc) ^ 2 + (yb - 0) ^ 2) ≤
      Real.sqrt ((xa - xb) ^ 2 + (ya - 0) ^ 2) +
      Real.sqrt ((xb - xc) ^ 2 + (0 - 0) ^ 2) := by
    by_cases hya : ya = 0
    · have hyb : yb = 0 := le_antisymm (hyba.trans_eq hya) hyb0
      subst hya; subst hyb; exact le_refl _
    · have hya_pos : 0 < ya := lt_of_le_of_ne (hyb0.trans hyba) (Ne.symm hya)
      let t := yb / ya
      have ht0 : 0 ≤ t := div_nonneg hyb0 hya_pos.le
      have ht1 : t ≤ 1 := (div_le_one hya_pos).mpr hyba
      have hseg : mkPt xb yb = (1 - t) • mkPt xb 0 + t • mkPt xb ya := by
        apply point_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero,
          mkPt_one, t] <;> field_simp [hya_pos.ne'] <;> ring
      have hc1 := dist_segment_le_conv (mkPt xa ya) (mkPt xb 0) (mkPt xb ya) ht0 ht1
      have hc2 := dist_segment_le_conv (mkPt xc 0) (mkPt xb 0) (mkPt xb ya) ht0 ht1
      rw [← hseg] at hc1 hc2
      simp only [dist_mkPt] at hc1 hc2
      have hcomm : dist (mkPt xb yb) (mkPt xc 0) = dist (mkPt xc 0) (mkPt xb yb) := dist_comm _ _
      simp only [dist_mkPt] at hcomm
      rw [hcomm]
      have htri_top :
          Real.sqrt ((xa - xb) ^ 2 + (ya - ya) ^ 2) + Real.sqrt ((xc - xb) ^ 2 + (0 - ya) ^ 2) ≤
            Real.sqrt ((xa - xb) ^ 2 + (ya - 0) ^ 2) + Real.sqrt ((xc - xb) ^ 2 + (0 - 0) ^ 2) := by
        have hba : Real.sqrt ((xa - xb) ^ 2 + (ya - ya) ^ 2) = xb - xa := by
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            Real.sqrt_sq_eq_abs]
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hab)
        have hbc : Real.sqrt ((xc - xb) ^ 2 + (0 - 0) ^ 2) = xb - xc := by
          simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
            Real.sqrt_sq_eq_abs]
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr (hca.trans hab))
        rw [hba, hbc]
        have hnorm :
            Real.sqrt ((xc - xb) ^ 2 + (0 - ya) ^ 2) ≤
              (xa - xc) + Real.sqrt ((xa - xb) ^ 2 + (ya - 0) ^ 2) := by
          have htri := dist_triangle (mkPt xc 0) (mkPt xa 0) (mkPt xb ya)
          simp only [dist_mkPt] at htri
          have hca_d : Real.sqrt ((xc - xa) ^ 2 + (0 - 0) ^ 2) = xa - xc := by
            simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
              Real.sqrt_sq_eq_abs]
            rw [abs_sub_comm]
            exact abs_of_nonneg (sub_nonneg.mpr hca)
          have heq : (xa - xb) ^ 2 + (0 - ya) ^ 2 = (xa - xb) ^ 2 + (ya - 0) ^ 2 := by ring
          rw [hca_d, heq] at htri
          exact htri
        linarith
      have hsum :
          Real.sqrt ((xa - xb) ^ 2 + (ya - yb) ^ 2) + Real.sqrt ((xc - xb) ^ 2 + (0 - yb) ^ 2) ≤
            (1 - t) * (Real.sqrt ((xa - xb) ^ 2 + (ya - 0) ^ 2) +
              Real.sqrt ((xc - xb) ^ 2 + (0 - 0) ^ 2)) +
            t * (Real.sqrt ((xa - xb) ^ 2 + (ya - ya) ^ 2) +
              Real.sqrt ((xc - xb) ^ 2 + (0 - ya) ^ 2)) := by linarith
      have hcomm2 : (xc - xb) ^ 2 + (0 - 0) ^ 2 = (xb - xc) ^ 2 + (0 - 0) ^ 2 := by ring
      rw [← hcomm2]
      nlinarith
  linarith

/-- For every triangle in a 1.5D terrain `T`, there exists a triangle in `T` with its **base on
`ℬ`** having perimeter at least as large. -/
theorem exists_base_on_base_ge_perimeter {T : Terrain} {a b c : Point}
    (ht : TriangleInTerrain T a b c) :
    ∃ u v w : Point, TriangleInTerrain T u v w ∧ u ∈ T.base ∧ v ∈ T.base ∧
      trianglePerimeter a b c ≤ trianglePerimeter u v w := by
  have hvis := (triangleInTerrain_iff_visible T a b c).mp ht
  have ha := hvis.1 (left_mem_segment ℝ a b)
  have hb := hvis.1 (right_mem_segment ℝ a b)
  have hc := hvis.2.1 (right_mem_segment ℝ b c)
  -- Step 1: Translate downward so the lowest vertex lies on `ℬ`.
  let δ := min (a 1) (min (b 1) (c 1))
  have hδ0 : 0 ≤ δ := le_min ha.2.2.1 (le_min hb.2.2.1 hc.2.2.1)
  have hshift := triangleInTerrain_shiftY_neg ht hδ0 (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  -- Reduce to the case where the third vertex `c'` satisfies `c' 1 = 0`.
  suffices hmain : ∀ p q r : Point, TriangleInTerrain T p q r → r 1 = 0 →
      ∃ u v w : Point, TriangleInTerrain T u v w ∧ u ∈ T.base ∧ v ∈ T.base ∧
        trianglePerimeter p q r ≤ trianglePerimeter u v w by
    have hcase : a 1 = δ ∨ b 1 = δ ∨ c 1 = δ := by
      rcases le_total (a 1) (min (b 1) (c 1)) with h1 | h1
      · left; exact (min_eq_left h1).symm
      · right
        have hmin : δ = min (b 1) (c 1) := min_eq_right h1
        rcases le_total (b 1) (c 1) with h2 | h2
        · left; rw [hmin, min_eq_left h2]
        · right; rw [hmin, min_eq_right h2]
    rcases hcase with haδ | hbδ | hcδ
    · have hrot : TriangleInTerrain T (shiftY b (-δ)) (shiftY c (-δ)) (shiftY a (-δ)) := by
        rw [triangleInTerrain_iff_visible] at hshift ⊢
        exact ⟨hshift.2.1, hshift.2.2, hshift.1⟩
      obtain ⟨u, v, w, huvw, hu, hv, hle⟩ := hmain _ _ _ hrot (by simp [haδ])
      refine ⟨u, v, w, huvw, hu, hv, ?_⟩
      rwa [trianglePerimeter_cycle, trianglePerimeter_shiftY] at hle
    · have hrot : TriangleInTerrain T (shiftY c (-δ)) (shiftY a (-δ)) (shiftY b (-δ)) := by
        rw [triangleInTerrain_iff_visible] at hshift ⊢
        exact ⟨hshift.2.2, hshift.1, hshift.2.1⟩
      obtain ⟨u, v, w, huvw, hu, hv, hle⟩ := hmain _ _ _ hrot (by simp [hbδ])
      refine ⟨u, v, w, huvw, hu, hv, ?_⟩
      rwa [trianglePerimeter_cycle, trianglePerimeter_cycle, trianglePerimeter_shiftY] at hle
    · obtain ⟨u, v, w, huvw, hu, hv, hle⟩ := hmain _ _ _ hshift (by simp [hcδ])
      refine ⟨u, v, w, huvw, hu, hv, ?_⟩
      rwa [trianglePerimeter_shiftY] at hle
  -- Step 2: Prove `hmain` for any `p, q, r` with `r 1 = 0`.
  intro p q r hpqr hr0
  -- Helper handling `p 0 ≤ q 0`
  have hordered : ∀ u v z : Point, TriangleInTerrain T u v z → z 1 = 0 → u 0 ≤ v 0 →
      ∃ a' b' c' : Point, TriangleInTerrain T a' b' c' ∧ a' ∈ T.base ∧ b' ∈ T.base ∧
        trianglePerimeter u v z ≤ trianglePerimeter a' b' c' := by
    intro u v z huvz hz0 huvx
    have hvis' := (triangleInTerrain_iff_visible T u v z).mp huvz
    have hu := hvis'.1 (left_mem_segment ℝ u v)
    have hv := hvis'.1 (right_mem_segment ℝ u v)
    have hz := hvis'.2.1 (right_mem_segment ℝ v z)
    have hu0_base : mkPt (u 0) 0 ∈ T.base := ⟨hu.1, hu.2.1, rfl⟩
    have hv0_base : mkPt (v 0) 0 ∈ T.base := ⟨hv.1, hv.2.1, rfl⟩
    have hz_base : z ∈ T.base := ⟨hz.1, hz.2.1, hz0⟩
    by_cases hmid : u 0 ≤ z 0 ∧ z 0 ≤ v 0
    · -- Case 1: `z 0 ∈ [u 0, v 0]`. Convex trapezoid `conv {u0, v0, v, u} ⊆ T.region`.
      -- Maximize over the taller of `u` and `v`.
      let t1 := base_triangle_of_visible hvis'.1
      let t2 : TriangleInTerrain T (mkPt (v 0) 0) (mkPt (u 0) 0) v :=
        base_triangle_of_visible hvis'.1.symm
      -- Since `z` lies on `[u0, v0]`, `dist u z + dist v z` is convex in `z 0`, hence bounded by
      -- endpoints `u0` and `v0`.
      have hz_seg : z ∈ segment ℝ (mkPt (u 0) 0) (mkPt (v 0) 0) := by
        rw [mem_segment_iff_exists_t]
        by_cases hEq : u 0 = v 0
        · refine ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_, ?_⟩
          · simp only [sub_zero, one_mul, zero_mul, add_zero, mkPt_zero]
            linarith [hmid.1, hmid.2, hEq]
          · simp [hz0]
        · have hpos : 0 < v 0 - u 0 := sub_pos.mpr (lt_of_le_of_ne huvx hEq)
          refine ⟨(z 0 - u 0) / (v 0 - u 0), ⟨div_nonneg (sub_nonneg.mpr hmid.1) hpos.le,
            (div_le_one hpos).mpr (sub_le_sub_right hmid.2 _)⟩, ?_, ?_⟩
          · simp only [mkPt_zero]; field_simp [hpos.ne']; ring
          · simp [hz0]
      obtain ⟨s, ⟨hs0, hs1⟩, hzx, hzy⟩ := mem_segment_iff_exists_t.mp hz_seg
      have hz_eq : z = (1 - s) • mkPt (u 0) 0 + s • mkPt (v 0) 0 := by
        apply point_ext
        · simpa using hzx
        · simpa using hzy
      have hdz : dist u z + dist v z ≤
          max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
            (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) := by
        have h1 := dist_segment_le_conv u (mkPt (u 0) 0) (mkPt (v 0) 0) hs0 hs1
        have h2 := dist_segment_le_conv v (mkPt (u 0) 0) (mkPt (v 0) 0) hs0 hs1
        rw [← hz_eq] at h1 h2
        have hmax1 : dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0) ≤
            max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
              (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) := le_max_left _ _
        have hmax2 : dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0) ≤
            max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
              (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) := le_max_right _ _
        nlinarith
      -- Compare the two 1-base-vertex triangles `(u0, u, v)` and `(v0, u, v)` against the
      -- base-on-`ℬ` triangle with the taller top vertex.
      rcases le_total (v 1) (u 1) with hvu | huvy
      · refine ⟨mkPt (u 0) 0, mkPt (v 0) 0, u, t1, hu0_base, hv0_base, ?_⟩
        have hW : 0 ≤ v 0 - u 0 := sub_nonneg.mpr huvx
        have htri_u0 : dist u v + dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0) ≤
            trianglePerimeter (mkPt (u 0) 0) (mkPt (v 0) 0) u := by
          simp only [trianglePerimeter_eq_sum]
          have hd_uv : dist u v = Real.sqrt ((v 0 - u 0) ^ 2 + (u 1 - v 1) ^ 2) := by
            rw [dist_eq_sqrt]; congr 1; ring
          have hd_vu0 : dist v (mkPt (u 0) 0) = Real.sqrt ((v 0 - u 0) ^ 2 + v 1 ^ 2) := by
            rw [dist_eq_sqrt]; simp only [mkPt_zero, mkPt_one, sub_zero]
          have hd_u0v0 : dist (mkPt (u 0) 0) (mkPt (v 0) 0) = v 0 - u 0 :=
            dist_of_y_zero rfl rfl huvx
          have hd_v0u : dist (mkPt (v 0) 0) u = Real.sqrt ((v 0 - u 0) ^ 2 + u 1 ^ 2) := by
            rw [dist_eq_sqrt]; simp only [mkPt_zero, mkPt_one, zero_sub, neg_sq]
          rw [hd_uv, hd_vu0, hd_u0v0, hd_v0u]
          linarith [trapezoid_diag_ineq hW hv.2.2.1 hvu]
        have htri_v0 : dist u v + dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0) ≤
            trianglePerimeter (mkPt (u 0) 0) (mkPt (v 0) 0) u := by
          simp only [trianglePerimeter_eq_sum]
          have hd_uv : dist u v ≤ (v 0 - u 0) + (u 1 - v 1) := by
            rw [dist_eq_sqrt]
            have hEq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = (v 0 - u 0) ^ 2 + (u 1 - v 1) ^ 2 := by
              ring
            rw [hEq]
            exact sqrt_add_sq_le_add hW (sub_nonneg.mpr hvu)
          have hd_vv0 : dist v (mkPt (v 0) 0) = v 1 := by
            rw [dist_eq_sqrt]; simp [Real.sqrt_sq hv.2.2.1]
          have hd_u0v0 : dist (mkPt (u 0) 0) (mkPt (v 0) 0) = v 0 - u 0 :=
            dist_of_y_zero rfl rfl huvx
          have hd_uu0 : dist u (mkPt (u 0) 0) = u 1 := by
            rw [dist_eq_sqrt]; simp [Real.sqrt_sq hu.2.2.1]
          rw [hd_vv0, hd_u0v0, dist_comm (mkPt (v 0) 0) u] at *
          linarith [hd_uv, hd_uu0]
        have hmax_le : max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
            (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) + dist u v ≤
            trianglePerimeter (mkPt (u 0) 0) (mkPt (v 0) 0) u := by
          rw [← max_add_add_right]
          exact max_le (by linarith) (by linarith)
        calc trianglePerimeter u v z
            = dist u v + (dist u z + dist v z) := by
                simp only [trianglePerimeter_eq_sum]; rw [dist_comm z u]; ring
          _ ≤ dist u v + max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
                (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) := by linarith
          _ ≤ trianglePerimeter (mkPt (u 0) 0) (mkPt (v 0) 0) u := by linarith
      · refine ⟨mkPt (v 0) 0, mkPt (u 0) 0, v, t2, hv0_base, hu0_base, ?_⟩
        have hW : 0 ≤ v 0 - u 0 := sub_nonneg.mpr huvx
        have htri_v0 : dist u v + dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0) ≤
            trianglePerimeter (mkPt (v 0) 0) (mkPt (u 0) 0) v := by
          simp only [trianglePerimeter_eq_sum]
          have hd_uv : dist u v = Real.sqrt ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by
            rw [dist_eq_sqrt]; congr 1; ring
          have hd_uv0 : dist u (mkPt (v 0) 0) = Real.sqrt ((v 0 - u 0) ^ 2 + u 1 ^ 2) := by
            rw [dist_eq_sqrt]; simp only [mkPt_zero, mkPt_one, sub_zero]; congr 1; ring
          have hd_v0u0 : dist (mkPt (v 0) 0) (mkPt (u 0) 0) = v 0 - u 0 := by
            rw [dist_comm]; exact dist_of_y_zero rfl rfl huvx
          have hd_u0v : dist (mkPt (u 0) 0) v = Real.sqrt ((v 0 - u 0) ^ 2 + v 1 ^ 2) := by
            rw [dist_eq_sqrt]; simp only [mkPt_zero, mkPt_one, zero_sub, neg_sq]; congr 1; ring
          rw [hd_uv, hd_uv0, hd_v0u0, hd_u0v]
          linarith [trapezoid_diag_ineq hW hu.2.2.1 huvy]
        have htri_u0 : dist u v + dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0) ≤
            trianglePerimeter (mkPt (v 0) 0) (mkPt (u 0) 0) v := by
          simp only [trianglePerimeter_eq_sum]
          have hd_uv : dist u v ≤ (v 0 - u 0) + (v 1 - u 1) := by
            rw [dist_eq_sqrt]
            have hEq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
              ring
            rw [hEq]
            exact sqrt_add_sq_le_add hW (sub_nonneg.mpr huvy)
          have hd_uu0 : dist u (mkPt (u 0) 0) = u 1 := by
            rw [dist_eq_sqrt]; simp [Real.sqrt_sq hu.2.2.1]
          have hd_v0u0 : dist (mkPt (v 0) 0) (mkPt (u 0) 0) = v 0 - u 0 := by
            rw [dist_comm]; exact dist_of_y_zero rfl rfl huvx
          have hd_vv0 : dist v (mkPt (v 0) 0) = v 1 := by
            rw [dist_eq_sqrt]; simp [Real.sqrt_sq hv.2.2.1]
          rw [hd_uu0, hd_v0u0, dist_comm (mkPt (u 0) 0) v] at *
          linarith [hd_uv, hd_vv0]
        have hmax_le : max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
            (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) + dist u v ≤
            trianglePerimeter (mkPt (v 0) 0) (mkPt (u 0) 0) v := by
          rw [← max_add_add_right]
          exact max_le (by linarith) (by linarith)
        calc trianglePerimeter u v z
            = dist u v + (dist u z + dist v z) := by
                simp only [trianglePerimeter_eq_sum]; rw [dist_comm z u]; ring
          _ ≤ dist u v + max (dist u (mkPt (u 0) 0) + dist v (mkPt (u 0) 0))
                (dist u (mkPt (v 0) 0) + dist v (mkPt (v 0) 0)) := by linarith
          _ ≤ trianglePerimeter (mkPt (v 0) 0) (mkPt (u 0) 0) v := by linarith
    · -- Case 2: `z 0 < u 0 ≤ v 0` or `u 0 ≤ v 0 < z 0`.
      push Not at hmid
      rcases lt_or_ge (z 0) (u 0) with hzu | huz
      · -- Subcase `z 0 < u 0 ≤ v 0`.
        have htv : TriangleInTerrain T z (mkPt (v 0) 0) v := by
          have hz_eq : mkPt (z 0) 0 = z := by rw [← hz0, mkPt_eta]
          have h := base_triangle_of_visible hvis'.2.1
          rw [hz_eq] at h
          rw [triangleInTerrain_iff_visible] at h ⊢
          exact ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩
        have htu : TriangleInTerrain T z (mkPt (v 0) 0) u := by
          rw [triangleInTerrain_iff_visible]
          exact ⟨T.visible_of_mem_base hz_base hv0_base,
            (visible_lower_right hvis'.1 (le_refl 0) hv.2.2.1).symm, hvis'.2.2.symm⟩
        rcases le_total (u 1) (v 1) with huvy | hvu
        · refine ⟨z, mkPt (v 0) 0, v, htv, hz_base, hv0_base, ?_⟩
          have h1 : dist z u + dist u v ≤ dist z (mkPt (v 0) 0) + dist (mkPt (v 0) 0) v := by
            have hd_zu : dist z u ≤ (u 0 - z 0) + u 1 := by
              rw [dist_eq_sqrt, hz0]
              have hEq : (z 0 - u 0) ^ 2 + (0 - u 1) ^ 2 = (u 0 - z 0) ^ 2 + u 1 ^ 2 := by ring
              rw [hEq]; exact sqrt_add_sq_le_add (sub_nonneg.mpr hzu.le) hu.2.2.1
            have hd_uv : dist u v ≤ (v 0 - u 0) + (v 1 - u 1) := by
              rw [dist_eq_sqrt]
              have hEq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 =
                  (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by ring
              rw [hEq]; exact sqrt_add_sq_le_add (sub_nonneg.mpr huvx) (sub_nonneg.mpr huvy)
            have hd_zv0 : dist z (mkPt (v 0) 0) = v 0 - z 0 :=
              dist_of_y_zero hz0 rfl (hzu.le.trans huvx)
            have hd_v0v : dist (mkPt (v 0) 0) v = v 1 := by
              rw [dist_eq_sqrt]; simp [Real.sqrt_sq hv.2.2.1]
            linarith
          simp only [trianglePerimeter_eq_sum]
          rw [dist_comm v z]
          linarith
        · refine ⟨z, mkPt (v 0) 0, u, htu, hz_base, hv0_base, ?_⟩
          have hdrop := drop_lower_right_increases_perim hzu.le huvx hv.2.2.1 hvu
          have hu_eq : mkPt (u 0) (u 1) = u := mkPt_eta u
          have hv_eq : mkPt (v 0) (v 1) = v := mkPt_eta v
          have hz_eq : mkPt (z 0) 0 = z := by rw [← hz0, mkPt_eta]
          rw [hu_eq, hv_eq, hz_eq] at hdrop
          have hperm : trianglePerimeter u (mkPt (v 0) 0) z =
              trianglePerimeter z (mkPt (v 0) 0) u := by
            rw [trianglePerimeter_swap_ab, trianglePerimeter_cycle, trianglePerimeter_swap_ab]
          rwa [hperm] at hdrop
      · -- Subcase `u 0 ≤ v 0 < z 0` (exact mirror image of the previous subcase).
        have hvz : v 0 < z 0 := hmid huz
        have htu : TriangleInTerrain T (mkPt (u 0) 0) z u := by
          have hz_eq : mkPt (z 0) 0 = z := by rw [← hz0, mkPt_eta]
          simpa [hz_eq] using base_triangle_of_visible hvis'.2.2.symm
        have htv : TriangleInTerrain T (mkPt (u 0) 0) z v := by
          rw [triangleInTerrain_iff_visible]
          exact ⟨T.visible_of_mem_base hu0_base hz_base, hvis'.2.1.symm,
            visible_lower_right hvis'.1.symm (le_refl 0) hu.2.2.1⟩
        rcases le_total (v 1) (u 1) with hvu | huvy
        · refine ⟨mkPt (u 0) 0, z, u, htu, hu0_base, hz_base, ?_⟩
          have h1 : dist z v + dist u v ≤ dist (mkPt (u 0) 0) z + dist (mkPt (u 0) 0) u := by
            have hd_zv : dist z v ≤ (z 0 - v 0) + v 1 := by
              rw [dist_eq_sqrt, hz0]
              have hEq : (z 0 - v 0) ^ 2 + (0 - v 1) ^ 2 = (z 0 - v 0) ^ 2 + v 1 ^ 2 := by ring
              rw [hEq]; exact sqrt_add_sq_le_add (sub_nonneg.mpr hvz.le) hv.2.2.1
            have hd_uv : dist u v ≤ (v 0 - u 0) + (u 1 - v 1) := by
              rw [dist_eq_sqrt]
              have hEq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 =
                  (v 0 - u 0) ^ 2 + (u 1 - v 1) ^ 2 := by ring
              rw [hEq]; exact sqrt_add_sq_le_add (sub_nonneg.mpr huvx) (sub_nonneg.mpr hvu)
            have hd_u0z : dist (mkPt (u 0) 0) z = z 0 - u 0 :=
              dist_of_y_zero rfl hz0 (huvx.trans hvz.le)
            have hd_u0u : dist (mkPt (u 0) 0) u = u 1 := by
              rw [dist_eq_sqrt]; simp [Real.sqrt_sq hu.2.2.1]
            linarith
          simp only [trianglePerimeter_eq_sum]
          rw [dist_comm v z, dist_comm u (mkPt (u 0) 0)]
          linarith
        · refine ⟨mkPt (u 0) 0, z, v, htv, hu0_base, hz_base, ?_⟩
          have hdrop := drop_lower_right_increases_perim (xa := -v 0) (ya := v 1)
            (xb := -u 0) (yb := u 1) (xc := -z 0) (by linarith) (by linarith) hu.2.2.1 huvy
          have hrefl1 : trianglePerimeter (mkPt (-v 0) (v 1)) (mkPt (-u 0) (u 1)) (mkPt (-z 0) 0) =
              trianglePerimeter u v z := by
            have h := trianglePerimeter_reflectX v u z
            rw [trianglePerimeter_swap_ab u v z] at h
            have h1 : mkPt (-v 0) (v 1) = reflectX v := point_ext (by simp) (by simp)
            have h2 : mkPt (-u 0) (u 1) = reflectX u := point_ext (by simp) (by simp)
            have h3 : mkPt (-z 0) 0 = reflectX z := point_ext (by simp) (by simp [hz0])
            rw [h1, h2, h3]; exact h
          have hrefl2 : trianglePerimeter (mkPt (-v 0) (v 1)) (mkPt (-u 0) 0) (mkPt (-z 0) 0) =
              trianglePerimeter (mkPt (u 0) 0) z v := by
            have h := trianglePerimeter_reflectX v (mkPt (u 0) 0) z
            rw [trianglePerimeter_cycle z v (mkPt (u 0) 0),
              trianglePerimeter_cycle (mkPt (u 0) 0) z v] at h
            have h1 : mkPt (-v 0) (v 1) = reflectX v := point_ext (by simp) (by simp)
            have h2 : mkPt (-u 0) 0 = reflectX (mkPt (u 0) 0) := point_ext (by simp) (by simp)
            have h3 : mkPt (-z 0) 0 = reflectX z := point_ext (by simp) (by simp [hz0])
            rw [h1, h2, h3]; exact h
          rw [hrefl1, hrefl2] at hdrop
          exact hdrop
  rcases le_total (p 0) (q 0) with hpq | hqp
  · exact hordered p q r hpqr hr0 hpq
  · have hswap : TriangleInTerrain T q p r := by
      rw [triangleInTerrain_iff_visible] at hpqr ⊢
      exact ⟨hpqr.1.symm, hpqr.2.2.symm, hpqr.2.1.symm⟩
    obtain ⟨u, v, w, huvw, hu, hv, hle⟩ := hordered q p r hswap hr0 hqp
    exact ⟨u, v, w, huvw, hu, hv, by rwa [trianglePerimeter_swap_ab] at hle⟩

/-- **Stronger form of Lemma 1 (`lem:base`, `main.tex:184-189`)**: every 1.5D terrain contains a
largest-perimeter triangle whose entire base lies on `ℬ`. -/
theorem exists_largestPerimeterTriangle_base_on_base (T : Terrain) :
    ∃ a b c : Point, IsLargestPerimeterTriangle T a b c ∧ a ∈ T.base ∧ b ∈ T.base ∧
      a 0 ≤ b 0 := by
  obtain ⟨p, q, r, hpqr, hmax⟩ := exists_isLargestPerimeterTriangle T
  obtain ⟨u, v, w, huvw, hu, hv, hle⟩ := exists_base_on_base_ge_perimeter hpqr
  have hopt : trianglePerimeter u v w = maxTrianglePerimeter T :=
    le_antisymm (trianglePerimeter_le_max huvw) (hmax ▸ hle)
  rcases le_total (u 0) (v 0) with huv | hvu
  · exact ⟨u, v, w, ⟨huvw, hopt⟩, hu, hv, huv⟩
  · refine ⟨v, u, w, ⟨?_, by rw [trianglePerimeter_swap_ab, hopt]⟩, hv, hu, hvu⟩
    rw [triangleInTerrain_iff_visible] at huvw ⊢
    exact ⟨huvw.1.symm, huvw.2.2.symm, huvw.2.1.symm⟩

/-- **Lemma 1 (`lem:base`, `main.tex:184-189`)**: there is a largest-perimeter triangle inside the
terrain which has its base or one of its vertices coincident with the base `ℬ` of the terrain. -/
theorem exists_largestPerimeterTriangle_touching_base (T : Terrain) :
    ∃ a b c : Point, IsLargestPerimeterTriangle T a b c ∧
      ((a ∈ T.base ∧ b ∈ T.base) ∨ a ∈ T.base ∨ b ∈ T.base ∨ c ∈ T.base) := by
  obtain ⟨a, b, c, hopt, ha, hb, _⟩ := exists_largestPerimeterTriangle_base_on_base T
  exact ⟨a, b, c, hopt, Or.inl ⟨ha, hb⟩⟩

/-! ## Non-Degeneracy and Lemma 2 (`lem:angpstar`, `main.tex:198-209`) -/

/-- Any largest-perimeter triangle with base on `ℬ` is strictly non-degenerate: `a 0 < b 0` and
`0 < c 1`. -/
theorem largestPerimeterTriangle_base_nondegenerate {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab : a 0 ≤ b 0) :
    a 0 < b 0 ∧ 0 < c 1 := by
  have hvis := (triangleInTerrain_iff_visible T a b c).mp hopt.1
  have hc := hvis.2.1 (right_mem_segment ℝ b c)
  -- First show `maxTrianglePerimeter T > 2 * (T.rightX - T.leftX)`
  have hgt_base : 2 * (T.rightX - T.leftX) < maxTrianglePerimeter T := by
    let xm := (T.leftX + T.rightX) / 2
    have hxm1 : T.leftX < xm := by dsimp only [xm]; linarith [T.leftX_lt_rightX]
    have hxm2 : xm < T.rightX := by dsimp only [xm]; linarith [T.leftX_lt_rightX]
    -- Find a tiny positive height `ε` at `xm` visible from both `T.leftBase` and `T.rightBase`
    have hslopes_pos : ∃ s > 0, ∀ i : Fin (T.m + 1),
        (T.leftX < T.xs i → T.xs i < xm → s * (T.xs i - T.leftX) ≤ T.ys i) ∧
        (xm < T.xs i → T.xs i < T.rightX → s * (T.rightX - T.xs i) ≤ T.ys i) := by
      let f : Fin (T.m + 1) → ℝ := fun i ↦
        if h1 : 0 < i.val ∧ i.val < T.m then
          min (T.ys i / (T.xs i - T.leftX)) (T.ys i / (T.rightX - T.xs i))
        else 1
      have hf_pos : ∀ i, 0 < f i := by
        intro i
        dsimp only [f]
        split_ifs with h1
        · have hy := T.hys_interior_pos i h1.1 h1.2
          have hx1 : 0 < T.xs i - T.leftX :=
            sub_pos.mpr (T.hxs (Fin.mk_lt_mk.mpr h1.1))
          have hx2 : 0 < T.rightX - T.xs i :=
            sub_pos.mpr (T.hxs (Fin.mk_lt_mk.mpr h1.2))
          exact lt_min (div_pos hy hx1) (div_pos hy hx2)
        · exact zero_lt_one
      let s := Finset.univ.inf' Finset.univ_nonempty f
      have hs_pos : 0 < s := by
        rw [Finset.lt_inf'_iff]
        intro i _; exact hf_pos i
      refine ⟨s, hs_pos, fun i ↦ ⟨?_, ?_⟩⟩
      · intro h1 h2
        have h0i : 0 < i.val := by
          by_contra h0; push Not at h0
          have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
          subst hi0; exact lt_irrefl _ h1
        have him : i.val < T.m := by
          by_contra hm'; push Not at hm'
          have him' : i = Fin.last T.m := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) hm')
          subst him'; exact not_lt.mpr hxm2.le h2
        have hle : s ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
        have hfi : f i = min (T.ys i / (T.xs i - T.leftX)) (T.ys i / (T.rightX - T.xs i)) := by
          simp only [f, h0i, him, and_self, ↓reduceDIte]
        have hs1 : s ≤ T.ys i / (T.xs i - T.leftX) := hle.trans (hfi ▸ min_le_left _ _)
        exact (le_div_iff₀ (sub_pos.mpr h1)).mp hs1
      · intro h1 h2
        have h0i : 0 < i.val := by
          by_contra h0; push Not at h0
          have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
          subst hi0; exact not_lt.mpr hxm1.le h1
        have him : i.val < T.m := by
          by_contra hm'; push Not at hm'
          have him' : i = Fin.last T.m := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) hm')
          subst him'; exact lt_irrefl _ h2
        have hle : s ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
        have hfi : f i = min (T.ys i / (T.xs i - T.leftX)) (T.ys i / (T.rightX - T.xs i)) := by
          simp only [f, h0i, him, and_self, ↓reduceDIte]
        have hs2 : s ≤ T.ys i / (T.rightX - T.xs i) := hle.trans (hfi ▸ min_le_right _ _)
        exact (le_div_iff₀ (sub_pos.mpr h2)).mp hs2
    obtain ⟨s, hs_pos, hs⟩ := hslopes_pos
    let halfW := (T.rightX - T.leftX) / 2
    have hhalfW : 0 < halfW := half_pos (sub_pos.mpr T.leftX_lt_rightX)
    let ε := min (T.upperEnv xm) (s * halfW)
    have hε_pos : 0 < ε :=
      lt_min (T.upperEnv_pos_of_mem_Ioo hxm1 hxm2) (mul_pos hs_pos hhalfW)
    let top := mkPt xm ε
    have htop_reg : top ∈ T.region :=
      ⟨hxm1.le, hxm2.le, hε_pos.le, min_le_left _ _⟩
    have hL_reg : T.leftBase ∈ T.region :=
      T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
    have hR_reg : T.rightBase ∈ T.region :=
      T.base_subset_region ⟨T.leftX_lt_rightX.le, le_refl _, rfl⟩
    have hvisL : T.Visible T.leftBase top := by
      rw [T.visible_iff_knots hL_reg htop_reg hxm1]
      intro i hi1 hi2
      simp only [lineY_eq_formula, Terrain.leftBase_zero, Terrain.leftBase_one, top, mkPt_zero,
        mkPt_one, zero_add, sub_zero]
      have hdx : xm - T.leftX = halfW := by simp [xm, halfW]; ring
      rw [hdx]
      have h1 : ε / halfW ≤ s := (div_le_iff₀ hhalfW).mpr (min_le_right _ _)
      have h2 : ε * ((T.xs i - T.leftX) / halfW) = (ε / halfW) * (T.xs i - T.leftX) := by ring
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hi1.le)).trans ((hs i).1 hi1 hi2)
    have hvisR : T.Visible top T.rightBase := by
      rw [T.visible_iff_knots htop_reg hR_reg hxm2]
      intro i hi1 hi2
      simp only [lineY_eq_formula, Terrain.rightBase_zero, Terrain.rightBase_one, top, mkPt_zero,
        mkPt_one, zero_sub]
      have hdx : T.rightX - xm = halfW := by simp [xm, halfW]; ring
      rw [hdx]
      have h1 : ε / halfW ≤ s := (div_le_iff₀ hhalfW).mpr (min_le_right _ _)
      have h2 : ε + -ε * ((T.xs i - xm) / halfW) = (ε / halfW) * (T.rightX - T.xs i) := by
        have : halfW - (T.xs i - xm) = T.rightX - T.xs i := by simp [xm, halfW]; ring
        field_simp [hhalfW.ne']; linarith
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hi2.le)).trans ((hs i).2 hi1 hi2)
    have hbase_vis : T.Visible T.leftBase T.rightBase := by
      rw [Terrain.visible_iff_segment_subset, ← T.base_eq_segment]; exact T.base_subset_region
    have htri : TriangleInTerrain T T.leftBase T.rightBase top := by
      rw [triangleInTerrain_iff_visible]; exact ⟨hbase_vis, hvisR.symm, hvisL.symm⟩
    have hper_gt : 2 * (T.rightX - T.leftX) < trianglePerimeter T.leftBase T.rightBase top := by
      simp only [trianglePerimeter_eq_sum]
      have hd1 : dist T.leftBase T.rightBase = T.rightX - T.leftX :=
        dist_of_y_zero rfl rfl T.leftX_lt_rightX.le
      have hd2 : halfW < dist T.rightBase top := by
        rw [dist_eq_sqrt, Terrain.rightBase_zero, Terrain.rightBase_one, mkPt_zero, mkPt_one]
        have hEq : (T.rightX - xm) ^ 2 + (0 - ε) ^ 2 = halfW ^ 2 + ε ^ 2 := by
          simp only [xm, halfW]; ring
        rw [hEq]
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg halfW)
          (show halfW ^ 2 < halfW ^ 2 + ε ^ 2 by nlinarith [sq_pos_of_pos hε_pos])
        rwa [Real.sqrt_sq hhalfW.le] at hlt
      have hd3 : halfW < dist top T.leftBase := by
        rw [dist_eq_sqrt, Terrain.leftBase_zero, Terrain.leftBase_one, mkPt_zero, mkPt_one]
        have hEq : (xm - T.leftX) ^ 2 + (ε - 0) ^ 2 = halfW ^ 2 + ε ^ 2 := by
          simp only [xm, halfW]; ring
        rw [hEq]
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg halfW)
          (show halfW ^ 2 < halfW ^ 2 + ε ^ 2 by nlinarith [sq_pos_of_pos hε_pos])
        rwa [Real.sqrt_sq hhalfW.le] at hlt
      have : 2 * halfW = T.rightX - T.leftX := by simp only [halfW]; ring
      linarith
    exact hper_gt.trans_le (trianglePerimeter_le_max htri)
  -- Show `0 < c 1` (if `c 1 = 0`, perimeter `≤ 2 * (T.rightX - T.leftX)`).
  have hc_pos : 0 < c 1 := by
    by_contra h
    have hc0 : c 1 = 0 := le_antisymm (not_lt.mp h) hc.2.2.1
    have hper_le : trianglePerimeter a b c ≤ 2 * (T.rightX - T.leftX) := by
      simp only [trianglePerimeter_eq_sum]
      have hdist_x : ∀ p q : Point, p 1 = 0 → q 1 = 0 → dist p q = |p 0 - q 0| := by
        intro p q hp1 hq1
        rw [dist_eq_sqrt, hp1, hq1]
        simp [Real.sqrt_sq_eq_abs]
      rw [hdist_x a b ha.2.2 hb.2.2, hdist_x b c hb.2.2 hc0, hdist_x c a hc0 ha.2.2]
      have h1 : |a 0 - b 0| = b 0 - a 0 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
      have hsum : |a 0 - b 0| + |b 0 - c 0| + |c 0 - a 0| =
          2 * (max (max (a 0) (b 0)) (c 0) - min (min (a 0) (b 0)) (c 0)) := by
        rcases le_total (c 0) (a 0) with hca | hac
        · rw [h1, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith),
            max_eq_right hab, max_eq_left (by linarith), min_eq_left hab, min_eq_right hca]
          ring
        · rcases le_total (c 0) (b 0) with hcb | hbc
          · rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
              max_eq_right hab, max_eq_left hcb, min_eq_left hab, min_eq_left hac]
            ring
          · rw [h1, abs_sub_comm (b 0) (c 0), abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith), max_eq_right hab, max_eq_right hbc, min_eq_left hab,
              min_eq_left hac]
            ring
      rw [hsum]
      have hmax_le : max (max (a 0) (b 0)) (c 0) ≤ T.rightX :=
        max_le (max_le ha.2.1 hb.2.1) hc.2.1
      have hmin_ge : T.leftX ≤ min (min (a 0) (b 0)) (c 0) :=
        le_min (le_min ha.1 hb.1) hc.1
      linarith
    linarith [hopt.2]
  -- Show `a 0 < b 0` (if `a 0 = b 0`, wiggle one base vertex horizontally to increase perimeter).
  have hab_lt : a 0 < b 0 := by
    by_contra h
    have hab_eq : a 0 = b 0 := le_antisymm hab (not_lt.mp h)
    have ha_eq_b : a = b := point_ext hab_eq (ha.2.2.trans hb.2.2.symm)
    subst ha_eq_b
    -- If `c 0 ≠ a 0`, drop perpendicular to `(c 0, 0)` giving strictly larger perimeter;
    -- if `c 0 = a 0`, perturb base vertex by tiny `δ > 0` inside `[leftX, rightX]`.
    by_cases hca : c 0 = a 0
    · -- Vertical degenerate triangle: perturb `(a 0, 0)` left or right by tiny `δ > 0`.
      have hdir : a 0 < T.rightX ∨ T.leftX < a 0 := by
        rcases eq_or_lt_of_le ha.2.1 with hR | hR
        · right; linarith [T.leftX_lt_rightX]
        · left; exact hR
      -- Either way, moving horizontally by small `δ > 0` stays inside `T` and increases perimeter!
      have hmove : ∃ a' ∈ T.base, a' 0 ≠ a 0 ∧ T.Visible a' c := by
        rcases hdir with hR | hL
        · obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing ha.1 hR.le
          -- Ensure `a 0 < T.xs i.succ`: if `a 0 = T.xs i.succ`, pick the next edge `i + 1`.
          have hex_edge : ∃ j : Fin T.m, T.xs j.castSucc ≤ a 0 ∧ a 0 < T.xs j.succ := by
            by_cases hlt_i : a 0 < T.xs i.succ
            · exact ⟨i, hi1, hlt_i⟩
            · have heq_i : a 0 = T.xs i.succ := le_antisymm hi2 (not_lt.mp hlt_i)
              have hi_lt : i.val + 1 < T.m := by
                by_contra hge; push Not at hge
                have hlast : i.succ = Fin.last T.m :=
                  Fin.ext (le_antisymm (Nat.succ_le_of_lt i.isLt) hge)
                rw [hlast] at heq_i; exact hR.ne heq_i
              let j : Fin T.m := ⟨i.val + 1, hi_lt⟩
              exact ⟨j, by simpa [j, Fin.succ] using heq_i.ge,
                by rw [heq_i]; exact T.hxs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))⟩
          obtain ⟨j, hj1, hj2⟩ := hex_edge
          -- On `[a 0, T.xs j.succ]`, `upperEnv` is affine with slope `M`.
          let M := (T.ys j.succ - T.ys j.castSucc) / (T.xs j.succ - T.xs j.castSucc)
          let δ := min ((T.xs j.succ - a 0) / 2) (c 1 / (|M| + 1))
          have hδ_pos : 0 < δ :=
            lt_min (half_pos (sub_pos.mpr hj2)) (div_pos hc_pos (by positivity))
          let a' := mkPt (a 0 + δ) 0
          have ha'_le : a 0 + δ ≤ T.xs j.succ := by
            have : δ ≤ (T.xs j.succ - a 0) / 2 := min_le_left _ _
            linarith
          have ha'_base : a' ∈ T.base :=
            ⟨by simp only [a', mkPt_zero]; linarith [ha.1],
              ha'_le.trans (T.hxs.monotone (Fin.le_last _)), rfl⟩
          refine ⟨a', ha'_base, by simp [a', hδ_pos.ne'], ?_⟩
          rw [Terrain.visible_iff_segment_subset, segment_symm]
          change T.Visible c a'
          rw [T.visible_iff_knots hc (T.base_subset_region ha'_base) (by simp [a', hca, hδ_pos])]
          intro k hk1 hk2
          -- No terrain knot lies strictly inside `(a 0, a 0 + δ) ⊆ (xs j, xs (j+1))`!
          exfalso
          have hkj1 : T.xs j.castSucc < T.xs k := hj1.trans_lt (hca ▸ hk1)
          have hkj2 : T.xs k < T.xs j.succ := (by simpa [a'] using hk2 : T.xs k < a 0 + δ).trans_le
            ha'_le
          have h1 : j.castSucc < k := T.hxs.lt_iff_lt.mp hkj1
          have h2 : k < j.succ := T.hxs.lt_iff_lt.mp hkj2
          change j.val < k.val at h1
          change k.val < j.val + 1 at h2
          omega
        · obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing hL.le ha.2.1
          have hex_edge : ∃ j : Fin T.m, T.xs j.castSucc < a 0 ∧ a 0 ≤ T.xs j.succ := by
            by_cases hlt_i : T.xs i.castSucc < a 0
            · exact ⟨i, hlt_i, hi2⟩
            · have heq_i : a 0 = T.xs i.castSucc := le_antisymm (not_lt.mp hlt_i) hi1
              have hi_pos : 0 < i.val := by
                by_contra h0; push Not at h0
                have hzero : i.castSucc = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
                rw [hzero] at heq_i; exact hL.ne' heq_i
              let j : Fin T.m := ⟨i.val - 1, by omega⟩
              have hj_succ : j.succ = i.castSucc := Fin.ext (by simp [j, Fin.succ]; omega)
              exact ⟨j, by rw [heq_i, ← hj_succ]; exact T.hxs j.castSucc_lt_succ,
                by rw [hj_succ]; exact heq_i.le⟩
          obtain ⟨j, hj1, hj2⟩ := hex_edge
          let δ := (a 0 - T.xs j.castSucc) / 2
          have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hj1)
          let a' := mkPt (a 0 - δ) 0
          have ha'_ge : T.xs j.castSucc ≤ a 0 - δ := by simp only [δ]; linarith
          have ha'_base : a' ∈ T.base :=
            ⟨(T.hxs.monotone (Fin.zero_le _)).trans ha'_ge,
              by simp only [a', mkPt_zero]; linarith [ha.2.1], rfl⟩
          refine ⟨a', ha'_base, by simp [a', hδ_pos.ne'], ?_⟩
          rw [T.visible_iff_knots (T.base_subset_region ha'_base) hc (by simp [a', hca, hδ_pos])]
          intro k hk1 hk2
          exfalso
          have hkj1 : T.xs j.castSucc < T.xs k := ha'_ge.trans_lt (by simpa [a'] using hk1)
          have hkj2 : T.xs k < T.xs j.succ := (hca ▸ hk2).trans_le hj2
          have h1 : j.castSucc < k := T.hxs.lt_iff_lt.mp hkj1
          have h2 : k < j.succ := T.hxs.lt_iff_lt.mp hkj2
          change j.val < k.val at h1
          change k.val < j.val + 1 at h2
          omega
      obtain ⟨a', ha'_base, ha'_ne, ha'_vis⟩ := hmove
      have htri : TriangleInTerrain T a a' c := by
        rw [triangleInTerrain_iff_visible]
        exact ⟨T.visible_of_mem_base ha ha'_base, ha'_vis, hvis.2.2⟩
      have hper_gt : trianglePerimeter a a c < trianglePerimeter a a' c := by
        simp only [trianglePerimeter_eq_sum]
        have hd_aa : dist a a = 0 := dist_self a
        have hd_ac : dist a c = c 1 := by
          rw [dist_eq_sqrt, hca, ha.2.2]; simp [Real.sqrt_sq hc_pos.le]
        have hd_aa' : 0 < dist a a' := dist_pos.mpr fun heq ↦ ha'_ne (congrArg (· 0) heq.symm)
        have hd_a'c : c 1 < dist a' c := by
          rw [dist_eq_sqrt, ha'_base.2.2]
          have hne : a' 0 - c 0 ≠ 0 := sub_ne_zero.mpr (hca ▸ ha'_ne)
          have hsq : c 1 ^ 2 < (a' 0 - c 0) ^ 2 + (0 - c 1) ^ 2 := by
            have := sq_pos_of_ne_zero hne; nlinarith
          have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          rwa [Real.sqrt_sq hc_pos.le] at hlt
        rw [hd_aa, dist_comm c a, hd_ac]
        linarith
      linarith [trianglePerimeter_le_max htri, hopt.2]
    · -- `c 0 ≠ a 0`: replacing one copy of `a` by `(c 0, 0)` strictly increases perimeter!
      let a' := mkPt (c 0) 0
      have ha'_base : a' ∈ T.base := ⟨hc.1, hc.2.1, rfl⟩
      have htri : TriangleInTerrain T a a' c := by
        rw [triangleInTerrain_iff_visible]
        exact ⟨T.visible_of_mem_base ha ha'_base,
          T.visible_of_same_x (T.base_subset_region ha'_base) hc rfl, hvis.2.2⟩
      have hper_gt : trianglePerimeter a a c < trianglePerimeter a a' c := by
        simp only [trianglePerimeter_eq_sum]
        have hd_aa : dist a a = 0 := dist_self a
        have hd_aa' : dist a a' = |a 0 - c 0| := by
          rw [dist_eq_sqrt, ha.2.2]; simp [a', Real.sqrt_sq_eq_abs]
        have hd_a'c : dist a' c = c 1 := by
          rw [dist_eq_sqrt]; simp [a', Real.sqrt_sq hc_pos.le]
        have hd_ac : dist a c = Real.sqrt (|a 0 - c 0| ^ 2 + c 1 ^ 2) := by
          rw [dist_eq_sqrt, ha.2.2, sq_abs]; congr 1; ring
        have hlt := sqrt_add_sq_lt_add (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hca))) hc_pos
        rw [hd_aa, dist_comm c a, hd_aa', hd_a'c, hd_ac]
        linarith
      linarith [trianglePerimeter_le_max htri, hopt.2]
  exact ⟨hab_lt, hc_pos⟩

/-- **Lemma 2 (`lem:angpstar`, `main.tex:198-209`)**: if the base `segment ℝ a b` of a
largest-perimeter triangle `△abc` coincides with `ℬ` (`a, b ∈ T.base`, `a 0 ≤ b 0`), then its
top vertex projects onto `[a 0, b 0]` and both internal base angles satisfy
`0 < ∠ c a b ≤ π / 2` and `0 < ∠ c b a ≤ π / 2`. -/
theorem base_angles_le_pi_div_two {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab : a 0 ≤ b 0) :
    (a 0 ≤ c 0 ∧ c 0 ≤ b 0) ∧
      (0 < ∠ c a b ∧ ∠ c a b ≤ Real.pi / 2) ∧
      (0 < ∠ c b a ∧ ∠ c b a ≤ Real.pi / 2) := by
  obtain ⟨hab_lt, hc_pos⟩ := largestPerimeterTriangle_base_nondegenerate hopt ha hb hab
  have hvis := (triangleInTerrain_iff_visible T a b c).mp hopt.1
  have hc := hvis.2.1 (right_mem_segment ℝ b c)
  -- Proof of `a 0 ≤ c 0` following `main.tex:203-209` verbatim.
  have hac_le : a 0 ≤ c 0 := by
    by_contra hlt
    push Not at hlt
    let a' := mkPt (c 0) 0
    have ha'_base : a' ∈ T.base := ⟨hc.1, hc.2.1, rfl⟩
    have htri' : TriangleInTerrain T a' b c := by
      rw [triangleInTerrain_iff_visible]
      exact ⟨T.visible_of_mem_base ha'_base hb, hvis.2.1,
        (T.visible_of_same_x (T.base_subset_region ha'_base) hc rfl).symm⟩
    have hper_gt : trianglePerimeter a b c < trianglePerimeter a' b c := by
      simp only [trianglePerimeter_eq_sum]
      have hd_a'b : dist a' b = (a 0 - c 0) + dist a b := by
        rw [dist_of_y_zero rfl hb.2.2 (by simp [a']; linarith),
          dist_of_y_zero ha.2.2 hb.2.2 hab_lt.le]
        simp only [a', mkPt_zero]; ring
      have hd_ca' : dist c a' = c 1 := by
        rw [dist_eq_sqrt]; simp [a', Real.sqrt_sq hc_pos.le]
      have hd_ca : dist c a = Real.sqrt ((a 0 - c 0) ^ 2 + c 1 ^ 2) := by
        rw [dist_eq_sqrt, ha.2.2]; congr 1; ring
      have hstrict := sqrt_add_sq_lt_add (sub_pos.mpr hlt) hc_pos
      rw [hd_a'b, hd_ca', hd_ca]
      linarith
    linarith [trianglePerimeter_le_max htri', hopt.2]
  -- Symmetric proof of `c 0 ≤ b 0`.
  have hcb_le : c 0 ≤ b 0 := by
    by_contra hlt
    push Not at hlt
    let b' := mkPt (c 0) 0
    have hb'_base : b' ∈ T.base := ⟨hc.1, hc.2.1, rfl⟩
    have htri' : TriangleInTerrain T a b' c := by
      rw [triangleInTerrain_iff_visible]
      exact ⟨T.visible_of_mem_base ha hb'_base,
        T.visible_of_same_x (T.base_subset_region hb'_base) hc rfl, hvis.2.2⟩
    have hper_gt : trianglePerimeter a b c < trianglePerimeter a b' c := by
      simp only [trianglePerimeter_eq_sum]
      have hd_ab' : dist a b' = dist a b + (c 0 - b 0) := by
        rw [dist_of_y_zero ha.2.2 rfl (by simp [b']; linarith),
          dist_of_y_zero ha.2.2 hb.2.2 hab_lt.le]
        simp only [b', mkPt_zero]; ring
      have hd_b'c : dist b' c = c 1 := by
        rw [dist_eq_sqrt]; simp [b', Real.sqrt_sq hc_pos.le]
      have hd_bc : dist b c = Real.sqrt ((c 0 - b 0) ^ 2 + c 1 ^ 2) := by
        rw [dist_eq_sqrt, hb.2.2]; congr 1; ring
      have hstrict := sqrt_add_sq_lt_add (sub_pos.mpr hlt) hc_pos
      rw [hd_ab', hd_b'c, hd_bc]
      linarith
    linarith [trianglePerimeter_le_max htri', hopt.2]
  -- Convert `a 0 ≤ c 0 ≤ b 0`, `a 0 < b 0`, `0 < c 1` into `0 < ∠ c a b ≤ π / 2` and
  -- `0 < ∠ c b a ≤ π / 2`.
  have hinner_a : 0 ≤ @inner ℝ Point _ (c -ᵥ a) (b -ᵥ a) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [vsub_eq_sub, PiLp.sub_apply, star_trivial, ha.2.2, hb.2.2, sub_zero, zero_mul,
      add_zero]
    exact mul_nonneg (sub_nonneg.mpr hab_lt.le) (sub_nonneg.mpr hac_le)
  have hinner_b : 0 ≤ @inner ℝ Point _ (c -ᵥ b) (a -ᵥ b) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [vsub_eq_sub, PiLp.sub_apply, star_trivial, ha.2.2, hb.2.2, sub_zero, zero_mul,
      add_zero]
    have h1 : a 0 - b 0 ≤ 0 := sub_nonpos.mpr hab_lt.le
    have h2 : c 0 - b 0 ≤ 0 := sub_nonpos.mpr hcb_le
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hang_a_le : ∠ c a b ≤ Real.pi / 2 := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
    exact div_nonneg hinner_a (by positivity)
  have hang_b_le : ∠ c b a ≤ Real.pi / 2 := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.arccos_le_pi_div_two]
    exact div_nonneg hinner_b (by positivity)
  have hang_a_pos : 0 < ∠ c a b := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg c a b) (Ne.symm ?_)
    intro h0
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle_eq_zero_iff] at h0
    obtain ⟨_, r, hr_pos, hr⟩ := h0
    have hy := congrArg (· 1) hr
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha.2.2, hb.2.2,
      sub_zero] at hy
    linarith [mul_pos hr_pos hc_pos]
  have hang_b_pos : 0 < ∠ c b a := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg c b a) (Ne.symm ?_)
    intro h0
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle_eq_zero_iff] at h0
    obtain ⟨_, r, hr_pos, hr⟩ := h0
    have hy := congrArg (· 1) hr
    simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ha.2.2, hb.2.2,
      sub_zero] at hy
    linarith [mul_pos hr_pos hc_pos]
  exact ⟨⟨hac_le, hcb_le⟩, ⟨hang_a_pos, hang_a_le⟩, ⟨hang_b_pos, hang_b_le⟩⟩

/-! ## Purely Algebraic Excircle Strict-Quasiconvexity (Lemma 3) -/

/-- Purely algebraic core of excircle strict-quasiconvexity on three unit normal vectors
`(nx₁, ny₁), (nx₀, ny₀), (nx₂, ny₂)` in strict angular order. -/
private theorem excircle_unit_strict_lt
    {ux ox oy nx₁ ny₁ nx₀ ny₀ nx₂ ny₂ : ℝ}
    (hn₁ : nx₁ ^ 2 + ny₁ ^ 2 = 1) (hn₀ : nx₀ ^ 2 + ny₀ ^ 2 = 1) (hn₂ : nx₂ ^ 2 + ny₂ ^ 2 = 1)
    (hd₁ : 0 < ux * nx₁ + ny₁ - 1) (hd₀ : 0 < ux * nx₀ + ny₀ - 1) (hd₂ : 0 < ux * nx₂ + ny₂ - 1)
    (hpos₁ : 0 < ox * nx₁ + oy * ny₁)
    (h10 : 0 < nx₁ * ny₀ - ny₁ * nx₀) (h02 : 0 < nx₀ * ny₂ - ny₀ * nx₂)
    (h12 : 0 < nx₁ * ny₂ - ny₁ * nx₂) :
    (ox * nx₀ + oy * ny₀) / (ux * nx₀ + ny₀ - 1) <
      max ((ox * nx₁ + oy * ny₁) / (ux * nx₁ + ny₁ - 1))
        ((ox * nx₂ + oy * ny₂) / (ux * nx₂ + ny₂ - 1)) := by
  let D := nx₁ * ny₂ - ny₁ * nx₂
  have hD_ne : D ≠ 0 := h12.ne'
  let lam₁ := (nx₀ * ny₂ - ny₀ * nx₂) / D
  let lam₂ := (nx₁ * ny₀ - ny₁ * nx₀) / D
  have hlam₁ : 0 < lam₁ := div_pos h02 h12
  have hlam₂ : 0 < lam₂ := div_pos h10 h12
  have hlin_x : nx₀ = lam₁ * nx₁ + lam₂ * nx₂ := by
    have h1 : lam₁ * nx₁ + lam₂ * nx₂ =
        ((nx₀ * ny₂ - ny₀ * nx₂) * nx₁ + (nx₁ * ny₀ - ny₁ * nx₀) * nx₂) / D := by
      simp only [lam₁, lam₂]; ring
    rw [h1, eq_div_iff hD_ne]
    simp only [D]; ring
  have hlin_y : ny₀ = lam₁ * ny₁ + lam₂ * ny₂ := by
    have h1 : lam₁ * ny₁ + lam₂ * ny₂ =
        ((nx₀ * ny₂ - ny₀ * nx₂) * ny₁ + (nx₁ * ny₀ - ny₁ * nx₀) * ny₂) / D := by
      simp only [lam₁, lam₂]; ring
    rw [h1, eq_div_iff hD_ne]
    simp only [D]; ring
  have hdot : nx₁ * nx₂ + ny₁ * ny₂ < 1 := by
    have hlag : (nx₁ * nx₂ + ny₁ * ny₂) ^ 2 + D ^ 2 =
        (nx₁ ^ 2 + ny₁ ^ 2) * (nx₂ ^ 2 + ny₂ ^ 2) := by simp only [D]; ring
    rw [hn₁, hn₂, mul_one] at hlag
    nlinarith [sq_pos_of_pos h12]
  have hlam_sum : 1 < lam₁ + lam₂ := by
    have h1 : nx₀ ^ 2 + ny₀ ^ 2 =
        lam₁ ^ 2 * (nx₁ ^ 2 + ny₁ ^ 2) + 2 * lam₁ * lam₂ * (nx₁ * nx₂ + ny₁ * ny₂) +
          lam₂ ^ 2 * (nx₂ ^ 2 + ny₂ ^ 2) := by
      rw [hlin_x, hlin_y]; ring
    rw [hn₀, hn₁, hn₂, mul_one, mul_one] at h1
    have hsq : 1 < (lam₁ + lam₂) ^ 2 := by nlinarith [mul_pos hlam₁ hlam₂]
    nlinarith
  let r₁ := (ox * nx₁ + oy * ny₁) / (ux * nx₁ + ny₁ - 1)
  let r₂ := (ox * nx₂ + oy * ny₂) / (ux * nx₂ + ny₂ - 1)
  let M := max r₁ r₂
  have hM_pos : 0 < M := (div_pos hpos₁ hd₁).trans_le (le_max_left _ _)
  have hM1 : M ≤ (M * ux - ox) * nx₁ + (M - oy) * ny₁ := by
    have : r₁ ≤ M := le_max_left _ _
    rw [div_le_iff₀ hd₁] at this; linarith
  have hM2 : M ≤ (M * ux - ox) * nx₂ + (M - oy) * ny₂ := by
    have : r₂ ≤ M := le_max_right _ _
    rw [div_le_iff₀ hd₂] at this; linarith
  have hM0 : M < (M * ux - ox) * nx₀ + (M - oy) * ny₀ := by
    have hcomb : (M * ux - ox) * nx₀ + (M - oy) * ny₀ =
        lam₁ * ((M * ux - ox) * nx₁ + (M - oy) * ny₁) +
          lam₂ * ((M * ux - ox) * nx₂ + (M - oy) * ny₂) := by
      rw [hlin_x, hlin_y]; ring
    rw [hcomb]
    have h1 := mul_le_mul_of_nonneg_left hM1 hlam₁.le
    have h2 := mul_le_mul_of_nonneg_left hM2 hlam₂.le
    have h3 : M < (lam₁ + lam₂) * M := by nlinarith
    linarith
  change (ox * nx₀ + oy * ny₀) / (ux * nx₀ + ny₀ - 1) < M
  rw [div_lt_iff₀ hd₀]
  linarith

/-- **Purely algebraic excircle strict-quasiconvexity lemma**: fix a wedge at the origin bounded
by the positive `x`-axis and the ray along unit vector `(cx, sy)` (`sy > 0`, `cx² + sy² = 1`),
and a pivot point `O = (ox, oy)` strictly inside the wedge (`oy > 0`, `ox * sy - oy * cx > 0`).
If three lines through `O` cut the two rays at `(b₁, c₁)`, `(b₀, c₀)`, `(b₂, c₂)` with
`0 < c₁ < c₀ < c₂` and `0 < b₂ < b₀ < b₁`, then the middle triangle has strictly smaller
perimeter than the larger of the two outer triangles. -/
theorem wedge_rotation_strict_quasiconvex {cx sy ox oy b₁ c₁ b₀ c₀ b₂ c₂ : ℝ}
    (hunit : cx ^ 2 + sy ^ 2 = 1) (hsy : 0 < sy) (hoy : 0 < oy)
    (hb₁ : 0 < b₁) (hc₁ : 0 < c₁) (hb₀ : 0 < b₀) (hc₀ : 0 < c₀) (hb₂ : 0 < b₂) (hc₂ : 0 < c₂)
    (hc10 : c₁ < c₀) (hc02 : c₀ < c₂)
    (hO₁ : ox * (b₁ * sy) + oy * (c₁ - b₁ * cx) = b₁ * c₁ * sy)
    (hO₀ : ox * (b₀ * sy) + oy * (c₀ - b₀ * cx) = b₀ * c₀ * sy)
    (hO₂ : ox * (b₂ * sy) + oy * (c₂ - b₂ * cx) = b₂ * c₂ * sy) :
    trianglePerimeter (mkPt 0 0) (mkPt (b₀ * cx) (b₀ * sy)) (mkPt c₀ 0) <
      max (trianglePerimeter (mkPt 0 0) (mkPt (b₁ * cx) (b₁ * sy)) (mkPt c₁ 0))
        (trianglePerimeter (mkPt 0 0) (mkPt (b₂ * cx) (b₂ * sy)) (mkPt c₂ 0)) := by
  have hcx1 : 0 < 1 + cx := by nlinarith [sq_nonneg sy, sq_nonneg cx]
  let ux := (1 + cx) / sy
  have hux : 0 < ux := div_pos hcx1 hsy
  -- For any valid `(b, c)` with line through `O`, express perimeter via the excircle radius `r`.
  have hexcircle : ∀ b c : ℝ, 0 < b → 0 < c →
      ox * (b * sy) + oy * (c - b * cx) = b * c * sy →
      let L := Real.sqrt ((c - b * cx) ^ 2 + (b * sy) ^ 2)
      let nx := (b * sy) / L
      let ny := (c - b * cx) / L
      0 < L ∧ nx ^ 2 + ny ^ 2 = 1 ∧ 0 < ux * nx + ny - 1 ∧
        trianglePerimeter (mkPt 0 0) (mkPt (b * cx) (b * sy)) (mkPt c 0) =
          2 * ux * ((ox * nx + oy * ny) / (ux * nx + ny - 1)) := by
    intro b c hb hc hO
    let L := Real.sqrt ((c - b * cx) ^ 2 + (b * sy) ^ 2)
    have hLsq : L ^ 2 = (c - b * cx) ^ 2 + (b * sy) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hLpos : 0 < L := Real.sqrt_pos.mpr (by positivity)
    have hLlt : L < b + c := by
      have hsq : L ^ 2 < (b + c) ^ 2 := by
        rw [hLsq]
        have hEq : (b + c) ^ 2 - ((c - b * cx) ^ 2 + (b * sy) ^ 2) =
            2 * b * c * (1 + cx) + b ^ 2 * (1 - (cx ^ 2 + sy ^ 2)) := by ring
        rw [hunit, sub_self, mul_zero, add_zero] at hEq
        have hpos : 0 < 2 * b * c * (1 + cx) := by positivity
        linarith
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg L) hsq
      rwa [Real.sqrt_sq hLpos.le, Real.sqrt_sq (by linarith)] at h1
    let nx := (b * sy) / L
    let ny := (c - b * cx) / L
    have hn_unit : nx ^ 2 + ny ^ 2 = 1 := by
      simp only [nx, ny]
      field_simp [hLpos.ne']
      linarith [hLsq]
    have hden : ux * nx + ny - 1 = (b + c - L) / L := by
      simp only [ux, nx, ny]
      field_simp [hLpos.ne', hsy.ne']
      ring
    have hden_pos : 0 < ux * nx + ny - 1 := by
      rw [hden]; exact div_pos (sub_pos.mpr hLlt) hLpos
    have hnum : ox * nx + oy * ny = (b * c * sy) / L := by
      simp only [nx, ny]
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hO]
    have hper : trianglePerimeter (mkPt 0 0) (mkPt (b * cx) (b * sy)) (mkPt c 0) = b + c + L := by
      simp only [trianglePerimeter_eq_sum]
      simp only [dist_mkPt]
      have hd1 : Real.sqrt ((0 - b * cx) ^ 2 + (0 - b * sy) ^ 2) = b := by
        have hEq : (0 - b * cx) ^ 2 + (0 - b * sy) ^ 2 = b ^ 2 * (cx ^ 2 + sy ^ 2) := by ring
        rw [hEq, hunit, mul_one, Real.sqrt_sq hb.le]
      have hd2 : Real.sqrt ((b * cx - c) ^ 2 + (b * sy - 0) ^ 2) = L := by
        congr 1; ring
      have hd3 : Real.sqrt ((c - 0) ^ 2 + (0 - 0) ^ 2) = c := by
        simp [Real.sqrt_sq hc.le]
      rw [hd1, hd2, hd3]
      ring
    refine ⟨hLpos, hn_unit, hden_pos, ?_⟩
    rw [hper, hnum, hden]
    have hdiff : (b + c + L) * (b + c - L) = 2 * b * c * (1 + cx) := by
      have hEq : (b + c + L) * (b + c - L) = (b + c) ^ 2 - L ^ 2 := by ring
      rw [hEq, hLsq]
      have hEq2 : (b + c) ^ 2 - ((c - b * cx) ^ 2 + (b * sy) ^ 2) =
          2 * b * c * (1 + cx) + b ^ 2 * (1 - (cx ^ 2 + sy ^ 2)) := by ring
      rw [hEq2, hunit, sub_self, mul_zero, add_zero]
    have hbcL : b + c - L ≠ 0 := (sub_pos.mpr hLlt).ne'
    simp only [ux]
    field_simp [hLpos.ne', hsy.ne', hbcL]
    nlinarith [hdiff]
  obtain ⟨hL₁, hn₁, hd₁, hp₁⟩ := hexcircle b₁ c₁ hb₁ hc₁ hO₁
  obtain ⟨hL₀, hn₀, hd₀, hp₀⟩ := hexcircle b₀ c₀ hb₀ hc₀ hO₀
  obtain ⟨hL₂, hn₂, hd₂, hp₂⟩ := hexcircle b₂ c₂ hb₂ hc₂ hO₂
  let L₁ := Real.sqrt ((c₁ - b₁ * cx) ^ 2 + (b₁ * sy) ^ 2)
  let L₀ := Real.sqrt ((c₀ - b₀ * cx) ^ 2 + (b₀ * sy) ^ 2)
  let L₂ := Real.sqrt ((c₂ - b₂ * cx) ^ 2 + (b₂ * sy) ^ 2)
  let nx₁ := (b₁ * sy) / L₁; let ny₁ := (c₁ - b₁ * cx) / L₁
  let nx₀ := (b₀ * sy) / L₀; let ny₀ := (c₀ - b₀ * cx) / L₀
  let nx₂ := (b₂ * sy) / L₂; let ny₂ := (c₂ - b₂ * cx) / L₂
  let r₁ := (ox * nx₁ + oy * ny₁) / (ux * nx₁ + ny₁ - 1)
  let r₀ := (ox * nx₀ + oy * ny₀) / (ux * nx₀ + ny₀ - 1)
  let r₂ := (ox * nx₂ + oy * ny₂) / (ux * nx₂ + ny₂ - 1)
  rw [hp₀, hp₁, hp₂]
  have hmax_eq : max (2 * ux * r₁) (2 * ux * r₂) = 2 * ux * max r₁ r₂ :=
    (mul_max_of_nonneg r₁ r₂ (by linarith)).symm
  rw [hmax_eq]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  -- Express `n₀ = λ₁ n₁ + λ₂ n₂` with `λ₁ > 0`, `λ₂ > 0`, and `λ₁ + λ₂ > 1`!
  -- Notice `ny / nx = (c - b cx) / (b sy) = (c * oy) / (b * oy * sy) - cx/sy`, and from `hO`:
  -- `b = c * oy / (c * sy - (ox * sy - oy * cx))`, so `c / b = (c * sy - u) / oy` is strictly
  -- increasing in `c`!
  have hratio : ∀ b c : ℝ, 0 < b → 0 < c →
      ox * (b * sy) + oy * (c - b * cx) = b * c * sy →
      (c - b * cx) / (b * sy) = (c - ox) / oy := by
    intro b c hb hc hO
    have h1 : oy * (c - b * cx) = b * sy * (c - ox) := by linarith
    field_simp [hb.ne', hsy.ne', hoy.ne']
    linarith
  have h10 : 0 < nx₁ * ny₀ - ny₁ * nx₀ := by
    have hq₁ := hratio b₁ c₁ hb₁ hc₁ hO₁
    have hq₀ := hratio b₀ c₀ hb₀ hc₀ hO₀
    have hnx₁ : 0 < nx₁ := div_pos (mul_pos hb₁ hsy) hL₁
    have hnx₀ : 0 < nx₀ := div_pos (mul_pos hb₀ hsy) hL₀
    have h1 : ny₀ / nx₀ = (c₀ - ox) / oy := by
      dsimp only [nx₀, ny₀]; rw [div_div_div_cancel_right₀ hL₀.ne']; exact hq₀
    have h2 : ny₁ / nx₁ = (c₁ - ox) / oy := by
      dsimp only [nx₁, ny₁]; rw [div_div_div_cancel_right₀ hL₁.ne']; exact hq₁
    have hlt : ny₁ / nx₁ < ny₀ / nx₀ := by
      rw [h1, h2]; exact div_lt_div_of_pos_right (by linarith) hoy
    rw [div_lt_div_iff₀ hnx₁ hnx₀] at hlt
    linarith
  have h02 : 0 < nx₀ * ny₂ - ny₀ * nx₂ := by
    have hq₀ := hratio b₀ c₀ hb₀ hc₀ hO₀
    have hq₂ := hratio b₂ c₂ hb₂ hc₂ hO₂
    have hnx₀ : 0 < nx₀ := div_pos (mul_pos hb₀ hsy) hL₀
    have hnx₂ : 0 < nx₂ := div_pos (mul_pos hb₂ hsy) hL₂
    have h1 : ny₂ / nx₂ = (c₂ - ox) / oy := by
      dsimp only [nx₂, ny₂]; rw [div_div_div_cancel_right₀ hL₂.ne']; exact hq₂
    have h2 : ny₀ / nx₀ = (c₀ - ox) / oy := by
      dsimp only [nx₀, ny₀]; rw [div_div_div_cancel_right₀ hL₀.ne']; exact hq₀
    have hlt : ny₀ / nx₀ < ny₂ / nx₂ := by
      rw [h1, h2]; exact div_lt_div_of_pos_right (by linarith) hoy
    rw [div_lt_div_iff₀ hnx₀ hnx₂] at hlt
    linarith
  have h12 : 0 < nx₁ * ny₂ - ny₁ * nx₂ := by
    have hq₁ := hratio b₁ c₁ hb₁ hc₁ hO₁
    have hq₂ := hratio b₂ c₂ hb₂ hc₂ hO₂
    have hnx₁ : 0 < nx₁ := div_pos (mul_pos hb₁ hsy) hL₁
    have hnx₂ : 0 < nx₂ := div_pos (mul_pos hb₂ hsy) hL₂
    have h1 : ny₂ / nx₂ = (c₂ - ox) / oy := by
      dsimp only [nx₂, ny₂]; rw [div_div_div_cancel_right₀ hL₂.ne']; exact hq₂
    have h2 : ny₁ / nx₁ = (c₁ - ox) / oy := by
      dsimp only [nx₁, ny₁]; rw [div_div_div_cancel_right₀ hL₁.ne']; exact hq₁
    have hlt : ny₁ / nx₁ < ny₂ / nx₂ := by
      rw [h1, h2]; exact div_lt_div_of_pos_right (by linarith) hoy
    rw [div_lt_div_iff₀ hnx₁ hnx₂] at hlt
    linarith
  have hpos₁ : 0 < ox * nx₁ + oy * ny₁ := by
    have : ox * nx₁ + oy * ny₁ = (b₁ * c₁ * sy) / L₁ := by
      simp only [nx₁, ny₁]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hO₁]
    rw [this]; positivity
  exact excircle_unit_strict_lt hn₁ hn₀ hn₂ hd₁ hd₀ hd₂ hpos₁ h10 h02 h12

end Papers.arxiv_2206_02396
