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

import Papers.arxiv_2206_02396.TriangleGeometry
import Mathlib.Analysis.Real.Sqrt

/-!
# Auxiliary Geometric Lemmas for 1.5D Terrains

This module formalizes the grid-covering, segment-endpoint, and area-similarity lemmas of
Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`):

## Main definitions

* `Papers.arxiv_2206_02396.bigCell`: an axis-aligned square `[x0, x0 + s] × [y0, y0 + s]`.
* `Papers.arxiv_2206_02396.Terrain.bigCells`: the four overlapping `6P × 6P` grid cells
  anchored at `T.leftBase` (`main.tex:484-485`).
* `Papers.arxiv_2206_02396.Terrain.bigCellsK`: the `k`-gon generalization with four overlapping
  `2kP × 2kP` grid cells (`main.tex:684`).

## Main results

* `Papers.arxiv_2206_02396.terrain_subset_union_bigCells` and
  `Papers.arxiv_2206_02396.largestPerimeterTriangle_subset_bigCell`: **Lemma 5** (`lem:bigcell`,
  `main.tex:488-493`) and its `k`-gon extension (`main.tex:684`).
* `Papers.arxiv_2206_02396.exists_largestPerimeterTriangle_on_segments_at_endpoints` and
  `Papers.arxiv_2206_02396.largestPerimeterTriangle_on_segments_at_endpoints_of_noncollinear`:
  **Lemma 7** (`lem:ellipse`, `main.tex:580-591`).
* `Papers.arxiv_2206_02396.similar_triangles_area_ratio_eq_sq` and
  `Papers.arxiv_2206_02396.area_similarity_literal_counterexample`: sharp `(1 - ε)²` repair and
  counterexample to the literal `(1 - ε)` claim in the unnamed area-similarity lemma
  (`main.tex:711-716`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Lemma 5 (`lem:bigcell`, `main.tex:484-493`) -/

/-- Closed axis-aligned square `[x0, x0 + s] × [y0, y0 + s]`. -/
@[expose] def bigCell (x0 y0 s : ℝ) : Set Point :=
  {p : Point | x0 ≤ p 0 ∧ p 0 ≤ x0 + s ∧ y0 ≤ p 1 ∧ p 1 ≤ y0 + s}

/-- The four overlapping `6P × 6P` big cells anchored at `(T.leftX, 0)` with offsets
`(0, 0)`, `(3P, 0)`, `(0, 3P)`, `(3P, 3P)` (`main.tex:484-485`). -/
@[expose] def Terrain.bigCells (T : Terrain) (P : ℝ) : Fin 4 → Set Point
  | 0 => bigCell T.leftX 0 (6 * P)
  | 1 => bigCell (T.leftX + 3 * P) 0 (6 * P)
  | 2 => bigCell T.leftX (3 * P) (6 * P)
  | 3 => bigCell (T.leftX + 3 * P) (3 * P) (6 * P)

/-- The four overlapping `2kP × 2kP` big cells for the `k`-gon extension (`main.tex:684`). -/
@[expose] def Terrain.bigCellsK (T : Terrain) (k : ℕ) (P : ℝ) : Fin 4 → Set Point
  | 0 => bigCell T.leftX 0 (2 * (k : ℝ) * P)
  | 1 => bigCell (T.leftX + (k : ℝ) * P) 0 (2 * (k : ℝ) * P)
  | 2 => bigCell T.leftX ((k : ℝ) * P) (2 * (k : ℝ) * P)
  | 3 => bigCell (T.leftX + (k : ℝ) * P) ((k : ℝ) * P) (2 * (k : ℝ) * P)

/-- Every point of `T.region` lies within horizontal distance `terrainDiameter T` of `T.leftX`
and has height at most `terrainDiameter T`. -/
theorem region_subset_diameter_box (T : Terrain) :
    T.region ⊆ bigCell T.leftX 0 (terrainDiameter T) := by
  intro p hp
  have hp0_base : mkPt (p 0) 0 ∈ T.base := ⟨hp.1, hp.2.1, rfl⟩
  have hL_base : T.leftBase ∈ T.base := ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
  have hvis_x : T.Visible T.leftBase (mkPt (p 0) 0) := by
    intro r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    exact T.base_subset_region ⟨by nlinarith [hL_base.1, hp0_base.1],
      by nlinarith [hL_base.2.1, hp0_base.2.1],
      by simp only [Terrain.leftBase_one, mkPt_one, mul_zero, add_zero] at hry; exact hry⟩
  have hvis_y : T.Visible (mkPt (p 0) 0) p :=
    T.visible_of_same_x (T.base_subset_region hp0_base) hp rfl
  have hx_dist : p 0 - T.leftX = dist T.leftBase (mkPt (p 0) 0) := by
    rw [dist_eq_sqrt, Terrain.leftBase_zero, Terrain.leftBase_one, mkPt_zero, mkPt_one]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp.1)]
  have hy_dist : p 1 = dist (mkPt (p 0) 0) p := by
    rw [dist_eq_sqrt]
    simp only [mkPt_zero, mkPt_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, zero_sub, neg_sq, Real.sqrt_sq hp.2.2.1]
  have hx_le : p 0 - T.leftX ≤ terrainDiameter T := hx_dist ▸ dist_le_terrainDiameter hvis_x
  have hy_le : p 1 ≤ terrainDiameter T := hy_dist ▸ dist_le_terrainDiameter hvis_y
  exact ⟨hp.1, by linarith, hp.2.2.1, by linarith⟩

/-- Any axis-aligned square `bigCell x0 y0 s` is convex. -/
theorem convex_bigCell (x0 y0 s : ℝ) : Convex ℝ (bigCell x0 y0 s) := by
  intro p hp q hq u v hu hv huv
  simp only [bigCell, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc x0 = (u + v) * x0 := by rw [huv, one_mul]
      _ ≤ u * p 0 + v * q 0 := by
          linarith [mul_le_mul_of_nonneg_left hp.1 hu, mul_le_mul_of_nonneg_left hq.1 hv]
  · calc u * p 0 + v * q 0
        ≤ u * (x0 + s) + v * (x0 + s) := by
          linarith [mul_le_mul_of_nonneg_left hp.2.1 hu, mul_le_mul_of_nonneg_left hq.2.1 hv]
      _ = (u + v) * (x0 + s) := by ring
      _ = x0 + s := by rw [huv, one_mul]
  · calc y0 = (u + v) * y0 := by rw [huv, one_mul]
      _ ≤ u * p 1 + v * q 1 := by
          linarith [mul_le_mul_of_nonneg_left hp.2.2.1 hu, mul_le_mul_of_nonneg_left hq.2.2.1 hv]
  · calc u * p 1 + v * q 1
        ≤ u * (y0 + s) + v * (y0 + s) := by
          linarith [mul_le_mul_of_nonneg_left hp.2.2.2 hu, mul_le_mul_of_nonneg_left hq.2.2.2 hv]
      _ = (u + v) * (y0 + s) := by ring
      _ = y0 + s := by rw [huv, one_mul]

private theorem terrainDiameter_nonneg (T : Terrain) : 0 ≤ terrainDiameter T := by
  have h := dist_le_terrainDiameter (T := T)
    (T.visible_self (T.base_subset_region
      (show T.leftBase ∈ T.base from ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩)))
  simpa using h

/-- The union of the four `6P × 6P` big cells covers the entire terrain whenever `P` is a
`1/3`-approximation of `maxTrianglePerimeter T` (`main.tex:485`). -/
theorem terrain_subset_union_bigCells {T : Terrain} {P : ℝ}
    (happrox : maxTrianglePerimeter T ≤ 3 * P) :
    T.region ⊆ ⋃ i : Fin 4, T.bigCells P i := by
  intro p hp
  have hbox := region_subset_diameter_box T hp
  have hdiam : terrainDiameter T ≤ 6 * P := by
    have h2 := two_mul_terrainDiameter_le_maxTrianglePerimeter T
    have hD0 := terrainDiameter_nonneg T
    linarith
  exact Set.mem_iUnion.mpr ⟨0, ⟨hbox.1, by linarith [hbox.2.1], hbox.2.2.1,
    by linarith [hbox.2.2.2]⟩⟩

/-- **Lemma 5 (`lem:bigcell`, `main.tex:488-493`)**: if `P` is a `1/3`-approximation of
`maxTrianglePerimeter T`, then every largest-perimeter triangle `△abc` lies entirely inside one
of the four big cells of side length `6P`. -/
theorem largestPerimeterTriangle_subset_bigCell {T : Terrain} {P : ℝ} {a b c : Point}
    (happrox : maxTrianglePerimeter T ≤ 3 * P) (hopt : IsLargestPerimeterTriangle T a b c) :
    ∃ i : Fin 4, convexHull ℝ ({a, b, c} : Set Point) ⊆ T.bigCells P i := by
  have hdiam : terrainDiameter T ≤ 6 * P := by
    have h2 := two_mul_terrainDiameter_le_maxTrianglePerimeter T
    have hD0 := terrainDiameter_nonneg T
    linarith
  refine ⟨0, fun p hp ↦ ?_⟩
  have hbox := region_subset_diameter_box T (hopt.1 hp)
  exact ⟨hbox.1, by linarith [hbox.2.1], hbox.2.2.1, by linarith [hbox.2.2.2]⟩

/-- Any triangle of perimeter `≤ 3P` placed anywhere in the plane has diameter `≤ (3/2)P`, hence
lies entirely inside one of the shifted `6P × 6P` cells on a `3P`-grid. -/
theorem triangle_subset_shifted_bigCell {a b c : Point} {P : ℝ} (hP : 0 < P)
    (hper : trianglePerimeter a b c ≤ 3 * P) :
    ∃ ix iy : ℤ,
      convexHull ℝ ({a, b, c} : Set Point) ⊆
        bigCell ((ix : ℝ) * (3 * P)) ((iy : ℝ) * (3 * P)) (6 * P) := by
  have h3P : 0 < 3 * P := by linarith
  have hdist_le : ∀ u v : Point, u ∈ ({a, b, c} : Set Point) → v ∈ ({a, b, c} : Set Point) →
      dist u v ≤ 3 * P / 2 := by
    have hab : dist a b ≤ 3 * P / 2 := by
      have ht := dist_triangle a c b
      rw [dist_comm c b, dist_comm a c] at ht
      simp only [trianglePerimeter_eq_sum] at hper
      linarith
    have hbc : dist b c ≤ 3 * P / 2 := by
      have ht := dist_triangle b a c
      rw [dist_comm b a, dist_comm a c] at ht
      simp only [trianglePerimeter_eq_sum] at hper
      linarith
    have hca : dist c a ≤ 3 * P / 2 := by
      have ht := dist_triangle c b a
      rw [dist_comm c b, dist_comm b a] at ht
      simp only [trianglePerimeter_eq_sum] at hper
      linarith
    intro u v hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | (simp; linarith) | exact hab | exact hbc | exact hca |
        (rw [dist_comm]; exact hab) | (rw [dist_comm]; exact hbc) | (rw [dist_comm]; exact hca)
  let mx := min (min (a 0) (b 0)) (c 0)
  let my := min (min (a 1) (b 1)) (c 1)
  have hmx_mem : ∃ u ∈ ({a, b, c} : Set Point), u 0 = mx := by
    rcases le_total (a 0) (b 0) with hab0 | hba0
    · rcases le_total (a 0) (c 0) with hac0 | hca0
      · exact ⟨a, by simp, by simp [mx, min_eq_left hab0, min_eq_left hac0]⟩
      · exact ⟨c, by simp, by simp [mx, min_eq_left hab0, min_eq_right hca0]⟩
    · rcases le_total (b 0) (c 0) with hbc0 | hcb0
      · exact ⟨b, by simp, by simp [mx, min_eq_right hba0, min_eq_left hbc0]⟩
      · exact ⟨c, by simp, by simp [mx, min_eq_right hba0, min_eq_right hcb0]⟩
  have hmy_mem : ∃ u ∈ ({a, b, c} : Set Point), u 1 = my := by
    rcases le_total (a 1) (b 1) with hab1 | hba1
    · rcases le_total (a 1) (c 1) with hac1 | hca1
      · exact ⟨a, by simp, by simp [my, min_eq_left hab1, min_eq_left hac1]⟩
      · exact ⟨c, by simp, by simp [my, min_eq_left hab1, min_eq_right hca1]⟩
    · rcases le_total (b 1) (c 1) with hbc1 | hcb1
      · exact ⟨b, by simp, by simp [my, min_eq_right hba1, min_eq_left hbc1]⟩
      · exact ⟨c, by simp, by simp [my, min_eq_right hba1, min_eq_right hcb1]⟩
  obtain ⟨ux, hux_mem, hux_eq⟩ := hmx_mem
  obtain ⟨uy, huy_mem, huy_eq⟩ := hmy_mem
  let ix : ℤ := ⌊mx / (3 * P)⌋
  let iy : ℤ := ⌊my / (3 * P)⌋
  have hx_lo : (ix : ℝ) * (3 * P) ≤ mx := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (mx / (3 * P))) h3P.le
    rwa [div_mul_cancel₀ _ h3P.ne'] at this
  have hx_hi : mx < ((ix : ℝ) + 1) * (3 * P) := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (mx / (3 * P))) h3P
    rwa [div_mul_cancel₀ _ h3P.ne'] at this
  have hy_lo : (iy : ℝ) * (3 * P) ≤ my := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (my / (3 * P))) h3P.le
    rwa [div_mul_cancel₀ _ h3P.ne'] at this
  have hy_hi : my < ((iy : ℝ) + 1) * (3 * P) := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (my / (3 * P))) h3P
    rwa [div_mul_cancel₀ _ h3P.ne'] at this
  refine ⟨ix, iy, convexHull_min (fun p hp ↦ ?_) (convex_bigCell _ _ _)⟩
  have hmx_le : mx ≤ p 0 := by
    rcases hp with rfl | rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hmy_le : my ≤ p 1 := by
    rcases hp with rfl | rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hdx : p 0 - mx ≤ 3 * P / 2 := by
    have hd : dist p ux ≤ 3 * P / 2 := hdist_le p ux hp hux_mem
    have h1 : |p 0 - ux 0| ≤ dist p ux := by
      rw [dist_eq_sqrt]
      calc |p 0 - ux 0| = Real.sqrt ((p 0 - ux 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((p 0 - ux 0) ^ 2 + (p 1 - ux 1) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 1 - ux 1)])
    rw [hux_eq] at h1
    linarith [(abs_le.mp (h1.trans hd)).2]
  have hdy : p 1 - my ≤ 3 * P / 2 := by
    have hd : dist p uy ≤ 3 * P / 2 := hdist_le p uy hp huy_mem
    have h1 : |p 1 - uy 1| ≤ dist p uy := by
      rw [dist_eq_sqrt]
      calc |p 1 - uy 1| = Real.sqrt ((p 1 - uy 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((p 0 - uy 0) ^ 2 + (p 1 - uy 1) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (p 0 - uy 0)])
    rw [huy_eq] at h1
    linarith [(abs_le.mp (h1.trans hd)).2]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **`k`-gon extension of Lemma 5 (`main.tex:684`)**: if `P` is a `1/k`-approximation of the
largest perimeter of a convex `≤ k`-gon in `T` (`k ≥ 2`) and `P ≥ terrainDiameter T` (as when `Λ`
contains the terrain diameter as an edge), then the entire terrain and every convex polygon inside
`T` lie inside one of the four `2kP × 2kP` big cells. -/
theorem terrain_subset_bigCellK {T : Terrain} {k : ℕ} {P : ℝ} (hk : 1 ≤ k)
    (hdiam : terrainDiameter T ≤ (k : ℝ) * P) :
    T.region ⊆ T.bigCellsK k P 0 := by
  intro p hp
  have hbox := region_subset_diameter_box T hp
  have hD0 := terrainDiameter_nonneg T
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hP0 : 0 ≤ (k : ℝ) * P := hD0.trans hdiam
  exact ⟨hbox.1, by linarith [hbox.2.1], hbox.2.2.1, by linarith [hbox.2.2.2]⟩

/-! ## Lemma 7 (`lem:ellipse`, `main.tex:580-591`) -/

/-- Moving a single vertex `r` along `segment ℝ r₁ r₂` to one of the endpoints never decreases
the perimeter `trianglePerimeter p q r`. -/
theorem trianglePerimeter_le_max_endpoints (p q r₁ r₂ : Point) {r : Point}
    (hr : r ∈ segment ℝ r₁ r₂) :
    trianglePerimeter p q r ≤ max (trianglePerimeter p q r₁) (trianglePerimeter p q r₂) := by
  rw [segment_eq_image] at hr
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hr
  have h1 := dist_segment_le_conv p r₁ r₂ ht0 ht1
  have h2 := dist_segment_le_conv q r₁ r₂ ht0 ht1
  simp only [trianglePerimeter_eq_sum]
  rw [dist_comm ((1 - t) • r₁ + t • r₂) p, dist_comm r₁ p, dist_comm r₂ p]
  have hM1 : dist p q + dist q r₁ + dist p r₁ ≤
      max (dist p q + dist q r₁ + dist p r₁) (dist p q + dist q r₂ + dist p r₂) :=
    le_max_left _ _
  have hM2 : dist p q + dist q r₂ + dist p r₂ ≤
      max (dist p q + dist q r₁ + dist p r₁) (dist p q + dist q r₂ + dist p r₂) :=
    le_max_right _ _
  nlinarith

/-- If `△pqr` is non-collinear and `r` lies strictly in the interior of a non-degenerate segment
`segment ℝ r₁ r₂`, then moving `r` to one of the endpoints `r₁, r₂` strictly increases
`trianglePerimeter p q r`. -/
theorem trianglePerimeter_lt_max_endpoints_of_noncollinear {p q r₁ r₂ : Point} {t : ℝ}
    (hrne : r₁ ≠ r₂) (ht0 : 0 < t) (ht1 : t < 1)
    (hnc : cross2 p q ((1 - t) • r₁ + t • r₂) ≠ 0) :
    trianglePerimeter p q ((1 - t) • r₁ + t • r₂) <
      max (trianglePerimeter p q r₁) (trianglePerimeter p q r₂) := by
  have h1 := dist_segment_le_conv p r₁ r₂ ht0.le ht1.le
  have h2 := dist_segment_le_conv q r₁ r₂ ht0.le ht1.le
  have hor : cross2 p r₁ r₂ ≠ 0 ∨ cross2 q r₁ r₂ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hp0, hq0⟩
    have hdx_id : (r₂ 0 - r₁ 0) * cross2 p q ((1 - t) • r₁ + t • r₂) =
        (r₁ 0 - p 0 + t * (r₂ 0 - r₁ 0)) * (cross2 p r₁ r₂ - cross2 q r₁ r₂) -
          (q 0 - p 0) * cross2 p r₁ r₂ := by
      simp only [cross2_eq_det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdy_id : (r₂ 1 - r₁ 1) * cross2 p q ((1 - t) • r₁ + t • r₂) =
        (r₁ 1 - p 1 + t * (r₂ 1 - r₁ 1)) * (cross2 p r₁ r₂ - cross2 q r₁ r₂) -
          (q 1 - p 1) * cross2 p r₁ r₂ := by
      simp only [cross2_eq_det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hp0, hq0] at hdx_id hdy_id
    simp only [sub_self, mul_zero] at hdx_id hdy_id
    have hdx0 : r₂ 0 - r₁ 0 = 0 := (mul_eq_zero.mp hdx_id).resolve_right hnc
    have hdy0 : r₂ 1 - r₁ 1 = 0 := (mul_eq_zero.mp hdy_id).resolve_right hnc
    exact hrne (point_ext (by linarith) (by linarith))
  have hstrict : dist p ((1 - t) • r₁ + t • r₂) + dist q ((1 - t) • r₁ + t • r₂) <
      (1 - t) * (dist p r₁ + dist q r₁) + t * (dist p r₂ + dist q r₂) := by
    rcases hor with hp | hq
    · linarith [dist_segment_lt_conv_of_noncollinear hp ht0 ht1, h2]
    · linarith [h1, dist_segment_lt_conv_of_noncollinear hq ht0 ht1]
  simp only [trianglePerimeter_eq_sum]
  rw [dist_comm ((1 - t) • r₁ + t • r₂) p, dist_comm r₁ p, dist_comm r₂ p]
  have hM1 : dist p q + dist q r₁ + dist p r₁ ≤
      max (dist p q + dist q r₁ + dist p r₁) (dist p q + dist q r₂ + dist p r₂) :=
    le_max_left _ _
  have hM2 : dist p q + dist q r₂ + dist p r₂ ≤
      max (dist p q + dist q r₁ + dist p r₁) (dist p q + dist q r₂ + dist p r₂) :=
    le_max_right _ _
  nlinarith

/-- **Lemma 7 (`lem:ellipse`, `main.tex:580-591`, existence form)**: for any triple of segments,
the maximum perimeter of a triangle with one vertex on each segment is attained at a triple of
segment endpoints. -/
theorem exists_largestPerimeterTriangle_on_segments_at_endpoints
    (a₁ a₂ b₁ b₂ c₁ c₂ : Point) :
    ∃ a ∈ ({a₁, a₂} : Set Point), ∃ b ∈ ({b₁, b₂} : Set Point), ∃ c ∈ ({c₁, c₂} : Set Point),
      ∀ p ∈ segment ℝ a₁ a₂, ∀ q ∈ segment ℝ b₁ b₂, ∀ r ∈ segment ℝ c₁ c₂,
        trianglePerimeter p q r ≤ trianglePerimeter a b c := by
  let S : Finset (Point × Point × Point) :=
    ({a₁, a₂} : Finset Point) ×ˢ ({b₁, b₂} : Finset Point) ×ˢ ({c₁, c₂} : Finset Point)
  have hSne : S.Nonempty := ⟨(a₁, b₁, c₁), by simp [S]⟩
  obtain ⟨⟨a, b, c⟩, habcS, hmax⟩ := S.exists_max_image
    (fun t : Point × Point × Point ↦ trianglePerimeter t.1 t.2.1 t.2.2) hSne
  have haS : a ∈ ({a₁, a₂} : Set Point) := by simpa [S] using (Finset.mem_product.mp habcS).1
  have hbS : b ∈ ({b₁, b₂} : Set Point) := by
    simpa [S] using (Finset.mem_product.mp (Finset.mem_product.mp habcS).2).1
  have hcS : c ∈ ({c₁, c₂} : Set Point) := by
    simpa [S] using (Finset.mem_product.mp (Finset.mem_product.mp habcS).2).2
  refine ⟨a, haS, b, hbS, c, hcS, fun p hp q hq r hr ↦ ?_⟩
  have hle_end : ∀ u ∈ ({a₁, a₂} : Finset Point), ∀ v ∈ ({b₁, b₂} : Finset Point),
      ∀ w ∈ ({c₁, c₂} : Finset Point), trianglePerimeter u v w ≤ trianglePerimeter a b c := by
    intro u hu v hv w hw
    exact hmax (u, v, w) (Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩)
  have h1 := trianglePerimeter_le_max_endpoints p q c₁ c₂ hr
  have h2 : ∀ w ∈ ({c₁, c₂} : Finset Point),
      trianglePerimeter p q w ≤ max (trianglePerimeter p b₁ w) (trianglePerimeter p b₂ w) := by
    intro w _
    have h := trianglePerimeter_le_max_endpoints w p b₁ b₂ hq
    rw [trianglePerimeter_cycle q w p, trianglePerimeter_cycle p q w,
      trianglePerimeter_cycle b₁ w p, trianglePerimeter_cycle p b₁ w,
      trianglePerimeter_cycle b₂ w p, trianglePerimeter_cycle p b₂ w] at h
    exact h
  have h3 : ∀ v ∈ ({b₁, b₂} : Finset Point), ∀ w ∈ ({c₁, c₂} : Finset Point),
      trianglePerimeter p v w ≤ trianglePerimeter a b c := by
    intro v hv w hw
    have h := trianglePerimeter_le_max_endpoints v w a₁ a₂ hp
    rw [trianglePerimeter_cycle p v w, trianglePerimeter_cycle a₁ v w,
      trianglePerimeter_cycle a₂ v w] at h
    exact h.trans (max_le (hle_end a₁ (by simp) v hv w hw) (hle_end a₂ (by simp) v hv w hw))
  have h2' : ∀ w ∈ ({c₁, c₂} : Finset Point),
      trianglePerimeter p q w ≤ trianglePerimeter a b c := fun w hw ↦
    (h2 w hw).trans (max_le (h3 b₁ (by simp) w hw) (h3 b₂ (by simp) w hw))
  exact h1.trans (max_le (h2' c₁ (by simp)) (h2' c₂ (by simp)))

/-- **Lemma 7 (`lem:ellipse`, `main.tex:580-591`, strict necessity form)**: every non-collinear
largest-perimeter triangle with one vertex on each of three segments has all three vertices at
segment endpoints. -/
theorem largestPerimeterTriangle_on_segments_at_endpoints_of_noncollinear
    {a₁ a₂ b₁ b₂ c₁ c₂ p q r : Point}
    (hp : p ∈ segment ℝ a₁ a₂) (hq : q ∈ segment ℝ b₁ b₂) (hr : r ∈ segment ℝ c₁ c₂)
    (hnc : cross2 p q r ≠ 0)
    (hmax : ∀ p' ∈ segment ℝ a₁ a₂, ∀ q' ∈ segment ℝ b₁ b₂, ∀ r' ∈ segment ℝ c₁ c₂,
      trianglePerimeter p' q' r' ≤ trianglePerimeter p q r) :
    p ∈ ({a₁, a₂} : Set Point) ∧ q ∈ ({b₁, b₂} : Set Point) ∧ r ∈ ({c₁, c₂} : Set Point) := by
  have hstep : ∀ (u v w₁ w₂ w : Point), w ∈ segment ℝ w₁ w₂ → cross2 u v w ≠ 0 →
      (∀ w' ∈ segment ℝ w₁ w₂, trianglePerimeter u v w' ≤ trianglePerimeter u v w) →
      w ∈ ({w₁, w₂} : Set Point) := by
    intro u v w₁ w₂ w hw hnc' hopt
    by_cases heq : w₁ = w₂
    · subst heq; rw [segment_same] at hw; exact Or.inl hw
    · rw [segment_eq_image] at hw
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hw
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · left; simp
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · right; simp
        · exfalso
          have hlt := trianglePerimeter_lt_max_endpoints_of_noncollinear heq ht0' ht1' hnc'
          have hle := max_le (hopt w₁ (left_mem_segment ℝ w₁ w₂))
            (hopt w₂ (right_mem_segment ℝ w₁ w₂))
          linarith
  have hr_end : r ∈ ({c₁, c₂} : Set Point) :=
    hstep p q c₁ c₂ r hr hnc (fun r' hr' ↦ hmax p hp q hq r' hr')
  have hq_end : q ∈ ({b₁, b₂} : Set Point) := by
    have hnc_q : cross2 r p q ≠ 0 := by
      have hEq : cross2 r p q = cross2 p q r := by simp only [cross2_eq_det]; ring
      rwa [hEq]
    exact hstep r p b₁ b₂ q hq hnc_q (fun q' hq' ↦ by
      rw [trianglePerimeter_cycle q' r p, trianglePerimeter_cycle p q' r,
        trianglePerimeter_cycle q r p, trianglePerimeter_cycle p q r]
      exact hmax p hp q' hq' r hr)
  have hp_end : p ∈ ({a₁, a₂} : Set Point) := by
    have hnc_p : cross2 q r p ≠ 0 := by
      have hEq : cross2 q r p = cross2 p q r := by simp only [cross2_eq_det]; ring
      rwa [hEq]
    exact hstep q r a₁ a₂ p hp hnc_p (fun p' hp' ↦ by
      rw [trianglePerimeter_cycle p' q r, trianglePerimeter_cycle p q r]
      exact hmax p' hp' q hq r hr)
  exact ⟨hp_end, hq_end, hr_end⟩

/-! ## Area-Similarity Lemma (`main.tex:711-716`): Exact `(1 - ε)²` Repair & Counterexample -/

/-- Heron's identity relating `triangleArea a b c` to the three side lengths `dist a b`,
`dist b c`, `dist c a`. -/
theorem sixteen_mul_triangleArea_sq (a b c : Point) :
    16 * (triangleArea a b c) ^ 2 =
      (dist a b + dist b c + dist c a) * (dist a b + dist b c - dist c a) *
      (dist a b - dist b c + dist c a) * (-dist a b + dist b c + dist c a) := by
  have hab : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hbc : dist b c ^ 2 = (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 := by
    rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hca : dist c a ^ 2 = (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 := by
    rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  have hrhs :
      (dist a b + dist b c + dist c a) * (dist a b + dist b c - dist c a) *
      (dist a b - dist b c + dist c a) * (-dist a b + dist b c + dist c a) =
        4 * dist a b ^ 2 * dist c a ^ 2 - (dist a b ^ 2 + dist c a ^ 2 - dist b c ^ 2) ^ 2 := by
    ring
  rw [hrhs, hab, hbc, hca]
  simp only [triangleArea_eq_half_abs_cross2]
  rw [div_pow, sq_abs]
  simp only [cross2_eq_det]
  ring

/-- **Sharp repair of the unnamed area-similarity lemma (`main.tex:711-716`)**: if every side of
`△abc` has length `(1 - ε)` times the corresponding side of `△a'b'c'`, then
`triangleArea a b c = (1 - ε)² * triangleArea a' b' c' ≥ (1 - 2ε) * triangleArea a' b' c'`. -/
theorem similar_triangles_area_ratio_eq_sq {a b c a' b' c' : Point} {ε : ℝ}
    (hab : dist a b = (1 - ε) * dist a' b')
    (hbc : dist b c = (1 - ε) * dist b' c')
    (hca : dist c a = (1 - ε) * dist c' a') :
    triangleArea a b c = (1 - ε) ^ 2 * triangleArea a' b' c' ∧
      (1 - 2 * ε) * triangleArea a' b' c' ≤ triangleArea a b c := by
  have hsq : 16 * (triangleArea a b c) ^ 2 =
      16 * ((1 - ε) ^ 2 * triangleArea a' b' c') ^ 2 := by
    rw [sixteen_mul_triangleArea_sq a b c, hab, hbc, hca]
    have hfac :
        ((1 - ε) * dist a' b' + (1 - ε) * dist b' c' + (1 - ε) * dist c' a') *
        ((1 - ε) * dist a' b' + (1 - ε) * dist b' c' - (1 - ε) * dist c' a') *
        ((1 - ε) * dist a' b' - (1 - ε) * dist b' c' + (1 - ε) * dist c' a') *
        (-((1 - ε) * dist a' b') + (1 - ε) * dist b' c' + (1 - ε) * dist c' a') =
        (1 - ε) ^ 4 *
          ((dist a' b' + dist b' c' + dist c' a') * (dist a' b' + dist b' c' - dist c' a') *
           (dist a' b' - dist b' c' + dist c' a') * (-dist a' b' + dist b' c' + dist c' a')) := by
      ring
    rw [hfac, ← sixteen_mul_triangleArea_sq a' b' c']
    ring
  have hA1 : 0 ≤ triangleArea a b c := by simp only [triangleArea_eq_half_abs_cross2]; positivity
  have hA2 : 0 ≤ (1 - ε) ^ 2 * triangleArea a' b' c' := by
    simp only [triangleArea_eq_half_abs_cross2]; positivity
  have hEq : triangleArea a b c = (1 - ε) ^ 2 * triangleArea a' b' c' := by
    have hsq' : (triangleArea a b c) ^ 2 = ((1 - ε) ^ 2 * triangleArea a' b' c') ^ 2 := by
      linarith
    nlinarith [sq_eq_sq₀ hA1 hA2 |>.mp hsq']
  refine ⟨hEq, ?_⟩
  have hA' : 0 ≤ triangleArea a' b' c' := by simp only [triangleArea_eq_half_abs_cross2]; positivity
  have hbern : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by nlinarith [sq_nonneg ε]
  rw [hEq]
  exact mul_le_mul_of_nonneg_right hbern hA'

/-- **Counterexample to the literal `(1 - ε)` claim in `main.tex:711`**: for every `ε ∈ (0, 1)`,
there exist non-degenerate triangles `△abc` and `△a'b'c'` whose corresponding sides have exact
ratio `1 - ε`, yet `triangleArea a b c < (1 - ε) * triangleArea a' b' c'` (because the exact ratio
is `(1 - ε)² < 1 - ε`). -/
theorem area_similarity_literal_counterexample {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ a b c a' b' c' : Point,
      0 < triangleArea a' b' c' ∧
      dist a b = (1 - ε) * dist a' b' ∧
      dist b c = (1 - ε) * dist b' c' ∧
      dist c a = (1 - ε) * dist c' a' ∧
      triangleArea a b c < (1 - ε) * triangleArea a' b' c' := by
  let a' := mkPt 0 0
  let b' := mkPt 1 0
  let c' := mkPt 0 1
  let a := mkPt 0 0
  let b := mkPt (1 - ε) 0
  let c := mkPt 0 (1 - ε)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hab : dist a b = (1 - ε) * dist a' b' := by
    simp only [a, b, a', b', dist_mkPt]
    have hEq : (0 - (1 - ε)) ^ 2 + (0 - 0) ^ 2 = (1 - ε) ^ 2 := by ring
    rw [hEq, Real.sqrt_sq h1ε.le]
    norm_num
  have hbc : dist b c = (1 - ε) * dist b' c' := by
    simp only [b, c, b', c', dist_mkPt]
    have hEq : (1 - ε - 0) ^ 2 + (0 - (1 - ε)) ^ 2 = (1 - ε) ^ 2 * ((1 - 0) ^ 2 + (0 - 1) ^ 2) := by
      ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1ε.le]
  have hca : dist c a = (1 - ε) * dist c' a' := by
    simp only [c, a, c', a', dist_mkPt]
    have hEq : (0 - 0) ^ 2 + (1 - ε - 0) ^ 2 = (1 - ε) ^ 2 := by ring
    rw [hEq, Real.sqrt_sq h1ε.le]
    norm_num
  have hA' : triangleArea a' b' c' = 1 / 2 := by
    simp [triangleArea_eq_half_abs_cross2, cross2_eq_det, a', b', c']
  have hA : triangleArea a b c = (1 - ε) ^ 2 / 2 := by
    have := (similar_triangles_area_ratio_eq_sq hab hbc hca).1
    rw [hA'] at this
    linarith
  refine ⟨a, b, c, a', b', c', by linarith, hab, hbc, hca, ?_⟩
  rw [hA, hA']
  nlinarith

end Papers.arxiv_2206_02396
