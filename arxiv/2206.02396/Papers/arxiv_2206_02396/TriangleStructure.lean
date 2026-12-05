module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.TriangleGeometry

import Mathlib.Analysis.Real.Sqrt

/-!
# Structural Characterization of Largest-Perimeter Triangles (Lemma 3)

This module proves **Lemma 3** (`lem:alg`, `main.tex:215-299`) of Vahideh Keikha,
*"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`), together with the horizontal reflection
symmetry `Terrain.reflect` used to handle left and right terrain legs uniformly.

## Main definitions

* `Papers.arxiv_2206_02396.Terrain.boundary`: the full boundary `∂𝒯` of a 1.5D terrain (base,
  upper polygonal chain, and vertical end walls).
* `Papers.arxiv_2206_02396.Terrain.reflect`: horizontal mirror image `(x, y) ↦ (-x, y)` of a
  1.5D terrain.

## Main results

* `Papers.arxiv_2206_02396.largestPerimeterTriangle_leg_contains_vertex`: every leg of a
  largest-perimeter triangle with base on `ℬ` passes through at least one terrain vertex.
* `Papers.arxiv_2206_02396.largestPerimeterTriangle_on_base_characterization`: **Lemma 3**
  (`lem:alg`, `main.tex:215-217`) — a largest-perimeter triangle with base on `ℬ` either (i) has
  its top vertex on `∂𝒯` with each leg passing through at least one terrain vertex, or (ii) has
  every side supported by two distinct vertices of `𝒯` (each leg contains two distinct terrain
  vertices and the base line contains `leftBase ≠ rightBase`).
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Terrain Boundary and Horizontal Reflection Symmetry -/

/-- The boundary `∂𝒯` of a 1.5D terrain: its base `ℬ`, its upper polygonal chain, and its vertical
end walls (at `x = leftX` and `x = rightX`). -/
@[expose] def Terrain.boundary (T : Terrain) : Set Point :=
  T.base ∪ T.upperBoundary ∪ {p : Point | p ∈ T.region ∧ (p 0 = T.leftX ∨ p 0 = T.rightX)}

/-- Every vertex of `T` lies on `T.boundary`. -/
theorem Terrain.vertices_subset_boundary (T : Terrain) : T.vertices ⊆ T.boundary := by
  intro v hv
  rcases (T.mem_vertices_iff v).mp hv with rfl | rfl | ⟨i, rfl⟩
  · exact Or.inl (Or.inl ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩)
  · exact Or.inl (Or.inl ⟨T.leftX_lt_rightX.le, le_refl _, rfl⟩)
  · refine Or.inl (Or.inr ⟨T.hxs.monotone (Fin.zero_le i), T.hxs.monotone (Fin.le_last i), ?_⟩)
    simp [T.upperEnv_knot]

/-- Horizontal mirror image `(x, y) ↦ (-x, y)` of a 1.5D terrain `T`. -/
@[expose] def Terrain.reflect (T : Terrain) : Terrain where
  m := T.m
  hm := T.hm
  xs i := -T.xs i.rev
  ys i := T.ys i.rev
  hxs i j hij := neg_lt_neg (T.hxs (Fin.rev_lt_rev.mpr hij))
  hys_nonneg i := T.hys_nonneg i.rev
  hys_interior_pos i h0 hm := by
    apply T.hys_interior_pos i.rev
    · simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  hnondeg := by
    obtain ⟨i, hi⟩ := T.hnondeg
    exact ⟨i.rev, by simpa using hi⟩

@[simp] theorem Terrain.reflect_m (T : Terrain) : T.reflect.m = T.m := rfl
@[simp] theorem Terrain.reflect_xs (T : Terrain) (i : Fin (T.m + 1)) :
    T.reflect.xs i = -T.xs i.rev := rfl
@[simp] theorem Terrain.reflect_ys (T : Terrain) (i : Fin (T.m + 1)) :
    T.reflect.ys i = T.ys i.rev := rfl

@[simp] theorem Terrain.reflect_leftX (T : Terrain) : T.reflect.leftX = -T.rightX := by
  simp only [Terrain.reflect, Terrain.leftX_eq_xs_zero, Terrain.rightX_eq_xs_last]
  congr 2

@[simp] theorem Terrain.reflect_rightX (T : Terrain) : T.reflect.rightX = -T.leftX := by
  simp [Terrain.reflect, Terrain.leftX_eq_xs_zero, Terrain.rightX_eq_xs_last]

@[simp] theorem Terrain.reflect_leftBase (T : Terrain) :
    T.reflect.leftBase = reflectX T.rightBase := by
  apply point_ext <;> simp

@[simp] theorem Terrain.reflect_rightBase (T : Terrain) :
    T.reflect.rightBase = reflectX T.leftBase := by
  apply point_ext <;> simp

/-- Reflecting across the `y`-axis maps `T.upperEnv x` to `T.reflect.upperEnv (-x)`. -/
theorem Terrain.reflect_upperEnv (T : Terrain) {x : ℝ} (hx1 : T.leftX ≤ x) (hx2 : x ≤ T.rightX) :
    T.reflect.upperEnv (-x) = T.upperEnv x := by
  obtain ⟨i, hi1, hi2⟩ := T.exists_edge_containing hx1 hx2
  let j : Fin T.m := i.rev
  have hj_cast : j.castSucc.rev = i.succ := Fin.ext (by simp [j, Fin.val_rev]; omega)
  have hj_succ : j.succ.rev = i.castSucc := Fin.ext (by simp [j, Fin.val_rev]; omega)
  have h1 : T.reflect.xs j.castSucc ≤ -x := by
    simp only [Terrain.reflect, hj_cast]; linarith
  have h2 : -x ≤ T.reflect.xs j.succ := by
    simp only [Terrain.reflect, hj_succ]; linarith
  rw [T.reflect.upperEnv_eq_edgeLinear j h1 h2, T.upperEnv_eq_edgeLinear i hi1 hi2]
  simp only [Terrain.edgeLinear_eq_formula, Terrain.reflect, hj_cast, hj_succ]
  have hden : T.xs i.succ - T.xs i.castSucc ≠ 0 :=
    (sub_pos.mpr (T.hxs i.castSucc_lt_succ)).ne'
  have hden' : -T.xs i.castSucc - -T.xs i.succ ≠ 0 := fun h ↦ hden (by linarith)
  field_simp [hden, hden']
  ring

/-- `reflectX p ∈ T.reflect.region ↔ p ∈ T.region`. -/
theorem Terrain.mem_reflect_region (T : Terrain) (p : Point) :
    reflectX p ∈ T.reflect.region ↔ p ∈ T.region := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    simp only [reflectX_zero, reflectX_one, Terrain.reflect_leftX,
      Terrain.reflect_rightX] at h1 h2 h3 h4
    have hpx1 : T.leftX ≤ p 0 := by linarith
    have hpx2 : p 0 ≤ T.rightX := by linarith
    rw [T.reflect_upperEnv hpx1 hpx2] at h4
    exact ⟨hpx1, hpx2, h3, h4⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [reflectX_zero, Terrain.reflect_leftX]; linarith
    · simp only [reflectX_zero, Terrain.reflect_rightX]; linarith
    · simpa using h3
    · simp only [reflectX_zero, reflectX_one]
      rwa [T.reflect_upperEnv h1 h2]

/-- `reflectX` maps `T.base` onto `T.reflect.base`. -/
theorem Terrain.mem_reflect_base (T : Terrain) (p : Point) :
    reflectX p ∈ T.reflect.base ↔ p ∈ T.base := by
  simp only [Terrain.mem_base_iff, reflectX_zero, reflectX_one, Terrain.reflect_leftX,
    Terrain.reflect_rightX]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, h3⟩

/-- `reflectX` maps `T.boundary` onto `T.reflect.boundary`. -/
theorem Terrain.mem_reflect_boundary (T : Terrain) (p : Point) :
    reflectX p ∈ T.reflect.boundary ↔ p ∈ T.boundary := by
  simp only [Terrain.boundary, Set.mem_union, Set.mem_ofPred_eq, T.mem_reflect_base,
    T.mem_reflect_region]
  have hup : reflectX p ∈ T.reflect.upperBoundary ↔ p ∈ T.upperBoundary := by
    simp only [Terrain.mem_upperBoundary_iff, reflectX_zero, reflectX_one,
      Terrain.reflect_leftX, Terrain.reflect_rightX]
    constructor
    · intro ⟨h1, h2, h3⟩
      have hpx1 : T.leftX ≤ p 0 := by linarith
      have hpx2 : p 0 ≤ T.rightX := by linarith
      rw [T.reflect_upperEnv hpx1 hpx2] at h3
      exact ⟨hpx1, hpx2, h3⟩
    · intro ⟨h1, h2, h3⟩
      refine ⟨by linarith, by linarith, ?_⟩
      rwa [T.reflect_upperEnv h1 h2]
  have hwall : (reflectX p 0 = T.reflect.leftX ∨ reflectX p 0 = T.reflect.rightX) ↔
      (p 0 = T.leftX ∨ p 0 = T.rightX) := by
    simp only [reflectX_zero, Terrain.reflect_leftX, Terrain.reflect_rightX]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  rw [hup, hwall]

/-- `reflectX` maps `T.vertices` onto `T.reflect.vertices`. -/
theorem Terrain.mem_reflect_vertices (T : Terrain) (p : Point) :
    reflectX p ∈ T.reflect.vertices ↔ p ∈ T.vertices := by
  rw [T.reflect.mem_vertices_iff, T.mem_vertices_iff]
  have hinj : ∀ u v : Point, reflectX u = reflectX v ↔ u = v := fun u v ↦
    ⟨fun h ↦ point_ext
      (by have h0 := congrArg (· 0) h; simp only [reflectX_zero] at h0; linarith)
      (by have h1 := congrArg (· 1) h; simp only [reflectX_one] at h1; exact h1),
     fun h ↦ congrArg reflectX h⟩
  constructor
  · rintro (h | h | ⟨i, h⟩)
    · rw [T.reflect_leftBase, hinj] at h; exact Or.inr (Or.inl h)
    · rw [T.reflect_rightBase, hinj] at h; exact Or.inl h
    · refine Or.inr (Or.inr ⟨i.rev, ?_⟩)
      have hi : T.reflect.upperVertex i = reflectX (T.upperVertex i.rev) :=
        point_ext (by simp; rfl) (by simp; rfl)
      rw [hi, hinj] at h
      exact h
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · right; left; exact T.reflect_rightBase.symm
    · left; exact T.reflect_leftBase.symm
    · right; right; refine ⟨i.rev, point_ext (by simp [Terrain.reflect])
        (by simp [Terrain.reflect])⟩

/-- `reflectX` is an involution. -/
@[simp] theorem reflectX_reflectX (p : Point) : reflectX (reflectX p) = p :=
  point_ext (by simp) (by simp)

/-- `reflectX` preserves visibility in a terrain. -/
theorem Terrain.reflect_visible {T : Terrain} {p q : Point} :
    T.reflect.Visible (reflectX p) (reflectX q) ↔ T.Visible p q := by
  constructor
  · intro h r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    have hr' : reflectX r ∈ segment ℝ (reflectX p) (reflectX q) := by
      rw [mem_segment_iff_exists_t]
      exact ⟨t, ⟨ht0, ht1⟩, by simp [hrx]; ring, by simp [hry]⟩
    exact (T.mem_reflect_region r).mp (h hr')
  · intro h r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    have hr' : reflectX r ∈ segment ℝ p q := by
      rw [mem_segment_iff_exists_t]
      refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
      · simp only [reflectX_zero] at hrx ⊢; linarith
      · simpa using hry
    have hreg := h hr'
    rw [← reflectX_reflectX r]
    exact (T.mem_reflect_region (reflectX r)).mpr hreg

/-- `reflectX` preserves `TriangleInTerrain`. -/
theorem Terrain.reflect_triangleInTerrain {T : Terrain} {a b c : Point} :
    TriangleInTerrain T.reflect (reflectX b) (reflectX a) (reflectX c) ↔
      TriangleInTerrain T a b c := by
  rw [triangleInTerrain_iff_visible, triangleInTerrain_iff_visible]
  simp only [T.reflect_visible]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3.symm, h2.symm⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h3.symm, h2.symm⟩⟩

/-- `reflectX` preserves `maxTrianglePerimeter`. -/
theorem Terrain.reflect_maxTrianglePerimeter (T : Terrain) :
    maxTrianglePerimeter T.reflect = maxTrianglePerimeter T := by
  apply le_antisymm
  · obtain ⟨a, b, c, htri, hopt⟩ := exists_isLargestPerimeterTriangle T.reflect
    rw [← hopt]
    have htri' : TriangleInTerrain T (reflectX b) (reflectX a) (reflectX c) := by
      rw [← T.reflect_triangleInTerrain]
      simpa using htri
    have hper : trianglePerimeter a b c =
        trianglePerimeter (reflectX b) (reflectX a) (reflectX c) := by
      have h := trianglePerimeter_reflectX b a c
      rw [trianglePerimeter_swap_ab a b c] at h
      exact h.symm
    rw [hper]
    exact trianglePerimeter_le_max htri'
  · obtain ⟨a, b, c, htri, hopt⟩ := exists_isLargestPerimeterTriangle T
    rw [← hopt]
    have htri' : TriangleInTerrain T.reflect (reflectX b) (reflectX a) (reflectX c) :=
      T.reflect_triangleInTerrain.mpr htri
    have hper : trianglePerimeter a b c =
        trianglePerimeter (reflectX b) (reflectX a) (reflectX c) := by
      have h := trianglePerimeter_reflectX b a c
      rw [trianglePerimeter_swap_ab a b c] at h
      exact h.symm
    rw [hper]
    exact trianglePerimeter_le_max htri'

/-- `reflectX` preserves `IsLargestPerimeterTriangle`. -/
theorem Terrain.reflect_isLargestPerimeterTriangle {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) :
    IsLargestPerimeterTriangle T.reflect (reflectX b) (reflectX a) (reflectX c) := by
  refine ⟨T.reflect_triangleInTerrain.mpr hopt.1, ?_⟩
  rw [T.reflect_maxTrianglePerimeter, ← hopt.2]
  have h := trianglePerimeter_reflectX b a c
  rwa [trianglePerimeter_swap_ab a b c] at h

/-! ## Every Leg Passes Through at Least One Terrain Vertex -/

/-- The right leg `segment ℝ b c` of any largest-perimeter triangle with base `segment ℝ a b ⊆ ℬ`
contains at least one vertex of `T`. -/
theorem largestPerimeterTriangle_right_leg_contains_vertex {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab : a 0 ≤ b 0) :
    ∃ v ∈ T.vertices, v ∈ segment ℝ b c := by
  obtain ⟨hab_lt, hc_pos⟩ := largestPerimeterTriangle_base_nondegenerate hopt ha hb hab
  obtain ⟨⟨hac, hcb⟩, _, _⟩ := base_angles_le_pi_div_two hopt ha hb hab
  have hvis := (triangleInTerrain_iff_visible T a b c).mp hopt.1
  have hc_reg := hvis.2.1 (right_mem_segment ℝ b c)
  by_contra hno
  push Not at hno
  -- Since `T.rightBase ∈ T.vertices`, `b ≠ T.rightBase`, hence `b 0 < T.rightX`.
  have hb_lt_R : b 0 < T.rightX := by
    refine lt_of_le_of_ne hb.2.1 fun heq ↦ ?_
    have hb_eq : b = T.rightBase := point_ext heq hb.2.2
    exact hno T.rightBase T.rightBase_mem_vertices (hb_eq ▸ left_mem_segment ℝ b c)
  -- Find the minimum positive gap from `b 0` to all knots strictly to the right of `b 0`.
  have hex_gapR : ∃ dR > 0, b 0 + dR ≤ T.rightX ∧
      ∀ i : Fin (T.m + 1), b 0 < T.xs i → b 0 + dR ≤ T.xs i := by
    let f : Fin (T.m + 1) → ℝ := fun i ↦ if b 0 < T.xs i then T.xs i - b 0 else T.rightX - b 0
    have hf_pos : ∀ i, 0 < f i := fun i ↦ by
      dsimp only [f]; split_ifs with h
      · exact sub_pos.mpr h
      · exact sub_pos.mpr hb_lt_R
    let dR := Finset.univ.inf' Finset.univ_nonempty f
    have hdR_pos : 0 < dR := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hf_pos i
    have hdR_R : dR ≤ T.rightX - b 0 := by
      have hlast : dR ≤ f (Fin.last T.m) := Finset.inf'_le f (Finset.mem_univ (Fin.last T.m))
      have hflast : f (Fin.last T.m) = T.rightX - b 0 := by
        dsimp only [f]
        have hlt : b 0 < T.xs (Fin.last T.m) := hb_lt_R
        simp [hlt, Terrain.rightX_eq_xs_last]
      exact hlast.trans_eq hflast
    refine ⟨dR, hdR_pos, by linarith, fun i hi ↦ ?_⟩
    have hle := Finset.inf'_le f (Finset.mem_univ i)
    simp only [f, hi, ↓reduceIte] at hle
    linarith
  obtain ⟨dR, hdR_pos, hdR_le, hdR_knots⟩ := hex_gapR
  -- Split on `c 0 = b 0` vs `c 0 < b 0`.
  rcases eq_or_lt_of_le hcb with hcb_eq | hcb_lt
  · -- Vertical right leg `c 0 = b 0 < T.rightX`: move `b` right by `dR / 2`.
    let b' := mkPt (b 0 + dR / 2) 0
    have hb'_base : b' ∈ T.base :=
      ⟨by simp only [b', mkPt_zero]; linarith [hb.1], by simp only [b', mkPt_zero]; linarith, rfl⟩
    have hvis_cb' : T.Visible c b' := by
      rw [T.visible_iff_knots hc_reg (T.base_subset_region hb'_base)
        (by simp [b', hcb_eq, hdR_pos])]
      intro i hi1 hi2
      exfalso
      have h1 : b 0 < T.xs i := hcb_eq ▸ hi1
      have h2 := hdR_knots i h1
      simp only [b', mkPt_zero] at hi2
      linarith
    have htri' : TriangleInTerrain T a b' c := by
      rw [triangleInTerrain_iff_visible]
      exact ⟨T.visible_of_mem_base ha hb'_base, hvis_cb'.symm, hvis.2.2⟩
    have hper_gt : trianglePerimeter a b c < trianglePerimeter a b' c := by
      simp only [trianglePerimeter_eq_sum]
      have hd_ab : dist a b = b 0 - a 0 := dist_of_y_zero ha.2.2 hb.2.2 hab_lt.le
      have hd_ab' : dist a b' = b 0 + dR / 2 - a 0 :=
        dist_of_y_zero ha.2.2 rfl (by simp only [b', mkPt_zero]; linarith)
      have hd_bc : dist b c = c 1 := by
        rw [dist_eq_sqrt, hcb_eq, hb.2.2]; simp [Real.sqrt_sq hc_pos.le]
      have hd_b'c : c 1 < dist b' c := by
        rw [dist_eq_sqrt, hb'_base.2.2]
        have hsq : c 1 ^ 2 < (b' 0 - c 0) ^ 2 + (0 - c 1) ^ 2 := by
          have hpos : 0 < b' 0 - c 0 := by simp [b', hcb_eq]; linarith
          nlinarith [sq_pos_of_pos hpos]
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        rwa [Real.sqrt_sq hc_pos.le] at hlt
      linarith
    linarith [trianglePerimeter_le_max htri', hopt.2]
  · -- Non-vertical right leg `c 0 < b 0`: every knot in `(c 0, b 0]` is strictly above `lineY c b`.
    have hmargin : ∀ i : Fin (T.m + 1), c 0 < T.xs i → T.xs i ≤ b 0 →
        lineY c b (T.xs i) < T.ys i := by
      intro i hi1 hi2
      rcases eq_or_lt_of_le hi2 with hi_eq | hi_lt
      · have hline : lineY c b (T.xs i) = 0 := by
          simp only [lineY_eq_formula, hi_eq, hb.2.2]
          have hne : b 0 - c 0 ≠ 0 := (sub_pos.mpr hcb_lt).ne'
          field_simp [hne]; ring
        rw [hline]
        refine lt_of_le_of_ne (T.hys_nonneg i) (Ne.symm fun hy0 ↦ ?_)
        have hv_eq : T.upperVertex i = b := point_ext hi_eq (hy0.trans hb.2.2.symm)
        exact hno (T.upperVertex i) (T.upperVertex_mem_vertices i)
          (hv_eq ▸ left_mem_segment ℝ b c)
      · have hle : lineY c b (T.xs i) ≤ T.ys i :=
          (T.visible_iff_knots hc_reg (T.base_subset_region hb) hcb_lt).mp hvis.2.1.symm i hi1 hi_lt
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem : T.upperVertex i ∈ segment ℝ b c := by
          rw [segment_symm]
          have h := mkPt_lineY_mem_segment hcb_lt hi1.le hi_lt.le
          have hpt : mkPt (T.xs i) (lineY c b (T.xs i)) = T.upperVertex i :=
            point_ext (by simp) (by simp [heq])
          rwa [hpt] at h
        exact hno (T.upperVertex i) (T.upperVertex_mem_vertices i) hmem
    let g : Fin (T.m + 1) → ℝ := fun i ↦
      if h : c 0 < T.xs i ∧ T.xs i ≤ b 0 then
        (T.ys i - lineY c b (T.xs i)) * (b 0 - c 0) / c 1
      else dR / 2
    have hg_pos : ∀ i, 0 < g i := fun i ↦ by
      dsimp only [g]; split_ifs with h
      · exact div_pos (mul_pos (sub_pos.mpr (hmargin i h.1 h.2)) (sub_pos.mpr hcb_lt)) hc_pos
      · linarith
    let δ := min (dR / 2) (Finset.univ.inf' Finset.univ_nonempty g)
    have hδ_pos : 0 < δ := lt_min (by linarith) ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hg_pos i)
    let b' := mkPt (b 0 + δ) 0
    have hδ_le_dR : δ ≤ dR / 2 := min_le_left _ _
    have hb'_base : b' ∈ T.base :=
      ⟨by simp only [b', mkPt_zero]; linarith [hb.1], by simp only [b', mkPt_zero]; linarith, rfl⟩
    have hvis_cb' : T.Visible c b' := by
      rw [T.visible_iff_knots hc_reg (T.base_subset_region hb'_base) (by simp [b']; linarith)]
      intro i hi1 hi2
      have hix_le : T.xs i ≤ b 0 := by
        by_contra hgt; push Not at hgt
        have h2 := hdR_knots i hgt
        simp only [b', mkPt_zero] at hi2
        linarith
      have hδ_g : δ ≤ (T.ys i - lineY c b (T.xs i)) * (b 0 - c 0) / c 1 := by
        have h1 : δ ≤ Finset.univ.inf' Finset.univ_nonempty g := min_le_right _ _
        have h2 := Finset.inf'_le g (Finset.mem_univ i)
        simp only [g, hi1, hix_le, and_self, ↓reduceDIte] at h2
        exact h1.trans h2
      have hdiff : lineY c b' (T.xs i) - lineY c b (T.xs i) =
          δ * c 1 * (T.xs i - c 0) / ((b 0 - c 0) * (b 0 + δ - c 0)) := by
        simp only [lineY_eq_formula, b', mkPt_zero, mkPt_one, hb.2.2]
        have h1 : b 0 - c 0 ≠ 0 := (sub_pos.mpr hcb_lt).ne'
        have h2 : b 0 + δ - c 0 ≠ 0 := by linarith
        field_simp [h1, h2]; ring
      have hfrac : (T.xs i - c 0) / ((b 0 - c 0) * (b 0 + δ - c 0)) ≤ 1 / (b 0 - c 0) := by
        rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr hcb_lt) (by linarith)) (sub_pos.mpr hcb_lt)]
        nlinarith [sub_pos.mpr hcb_lt]
      have hstep : lineY c b' (T.xs i) - lineY c b (T.xs i) ≤ δ * c 1 / (b 0 - c 0) := by
        rw [hdiff]
        calc δ * c 1 * (T.xs i - c 0) / ((b 0 - c 0) * (b 0 + δ - c 0))
            = (δ * c 1) * ((T.xs i - c 0) / ((b 0 - c 0) * (b 0 + δ - c 0))) := by ring
          _ ≤ (δ * c 1) * (1 / (b 0 - c 0)) :=
              mul_le_mul_of_nonneg_left hfrac (mul_nonneg hδ_pos.le hc_pos.le)
          _ = δ * c 1 / (b 0 - c 0) := by ring
      have hbound : δ * c 1 / (b 0 - c 0) ≤ T.ys i - lineY c b (T.xs i) := by
        rw [div_le_iff₀ (sub_pos.mpr hcb_lt)]
        exact (le_div_iff₀ hc_pos).mp hδ_g
      linarith
    have htri' : TriangleInTerrain T a b' c := by
      rw [triangleInTerrain_iff_visible]
      exact ⟨T.visible_of_mem_base ha hb'_base, hvis_cb'.symm, hvis.2.2⟩
    have hper_gt : trianglePerimeter a b c < trianglePerimeter a b' c := by
      simp only [trianglePerimeter_eq_sum]
      have hd_ab : dist a b = b 0 - a 0 := dist_of_y_zero ha.2.2 hb.2.2 hab_lt.le
      have hd_ab' : dist a b' = b 0 + δ - a 0 :=
        dist_of_y_zero ha.2.2 rfl (by simp only [b', mkPt_zero]; linarith)
      have hd_bc_lt : dist b c < dist b' c := by
        rw [dist_eq_sqrt, dist_eq_sqrt, hb.2.2, hb'_base.2.2]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        simp only [b', mkPt_zero]
        nlinarith [sub_pos.mpr hcb_lt]
      linarith
    linarith [trianglePerimeter_le_max htri', hopt.2]

/-- Both legs of any largest-perimeter triangle with base on `ℬ` contain at least one terrain
vertex. -/
theorem largestPerimeterTriangle_leg_contains_vertex {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab : a 0 ≤ b 0) :
    (∃ v ∈ T.vertices, v ∈ segment ℝ a c) ∧ (∃ v ∈ T.vertices, v ∈ segment ℝ b c) := by
  refine ⟨?_, largestPerimeterTriangle_right_leg_contains_vertex hopt ha hb hab⟩
  have hopt' := T.reflect_isLargestPerimeterTriangle hopt
  have hb' : reflectX b ∈ T.reflect.base := (T.mem_reflect_base b).mpr hb
  have ha' : reflectX a ∈ T.reflect.base := (T.mem_reflect_base a).mpr ha
  have hba' : reflectX b 0 ≤ reflectX a 0 := by simp; linarith
  obtain ⟨v, hv_vert, hv_seg⟩ :=
    largestPerimeterTriangle_right_leg_contains_vertex hopt' hb' ha' hba'
  refine ⟨reflectX v, (T.mem_reflect_vertices (reflectX v)).mp (by simpa using hv_vert), ?_⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hv_seg
  rw [mem_segment_iff_exists_t]
  refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_⟩
  · simp only [reflectX_zero] at hx ⊢; linarith
  · simpa using hy

/-! ## Case (ii): Strictly Interior Top Vertex Forces Two Vertices on Each Leg -/

private theorem trianglePerimeter_translate_x (a : Point) (ha1 : a 1 = 0) (cx sy r cx_b : ℝ) :
    trianglePerimeter (mkPt 0 0) (mkPt (r * cx) (r * sy)) (mkPt cx_b 0) =
      trianglePerimeter a (mkPt (a 0 + cx_b) 0) (mkPt (a 0 + r * cx) (r * sy)) := by
  simp only [trianglePerimeter_eq_sum]
  simp only [dist_eq_sqrt, mkPt_zero, mkPt_one, ha1]
  have h1 : (0 - r * cx) ^ 2 + (0 - r * sy) ^ 2 =
      (a 0 + r * cx - a 0) ^ 2 + (r * sy - 0) ^ 2 := by ring
  have h2 : (r * cx - cx_b) ^ 2 + (r * sy - 0) ^ 2 =
      (a 0 + cx_b - (a 0 + r * cx)) ^ 2 + (0 - r * sy) ^ 2 := by ring
  have h3 : (cx_b - 0) ^ 2 + (0 - 0) ^ 2 =
      (a 0 - (a 0 + cx_b)) ^ 2 + (0 - 0) ^ 2 := by ring
  rw [h1, h2, h3]
  ring

/-- Subcase 1 of `largestPerimeterTriangle_right_leg_two_vertices`: if `b` is the unique vertex of
`T` on `segment ℝ b c` and `c ∉ T.boundary`, pushing `c` outward along ray `a → c` contradicts
maximality. -/
private theorem right_leg_two_vertices_of_base_vertex {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab_lt : a 0 < b 0) (hc_pos : 0 < c 1) (hac : a 0 ≤ c 0) (hcb : c 0 ≤ b 0)
    (hvis : T.Visible a b ∧ T.Visible b c ∧ T.Visible c a)
    (hc_reg : c ∈ T.region) (hc_xR : c 0 < T.rightX) (hc_yU : c 1 < T.upperEnv (c 0))
    (hcont_c : ContinuousAt T.upperEnv (c 0))
    {dC : ℝ} (hdC_pos : 0 < dC)
    (hdC_knots : ∀ i : Fin (T.m + 1), T.xs i ≠ c 0 → dC ≤ |T.xs i - c 0|)
    (hv_vert : b ∈ T.vertices) (hv_uniq : ∀ w ∈ T.vertices, w ∈ segment ℝ b c → w = b) :
    False := by
  have hcb_lt : c 0 < b 0 := lt_of_le_of_ne hcb fun heq ↦ by
    -- Since `b ∈ T.vertices` and `a 0 < b 0`, `b = T.rightBase`, impossible since `c 0 < rightX`!
    rw [T.mem_vertices_iff] at hv_vert
    rcases hv_vert with hL | hR | ⟨i, hi⟩
    · have : b 0 = T.leftX := congrArg (· 0) hL
      linarith [ha.1]
    · have : b 0 = T.rightX := congrArg (· 0) hR
      linarith
    · have hys : T.ys i = 0 := by
        have := congrArg (· 1) hi; simp [hb.2.2] at this; exact this.symm
      have hxs : T.xs i = c 0 := by
        have := congrArg (· 0) hi; simp at this; linarith
      have hup : T.upperEnv (c 0) = 0 := by rw [← hxs, T.upperEnv_knot, hys]
      linarith
  -- Every knot strictly in `(c 0, b 0)` lies strictly above `lineY c b`.
  have hmargin : ∀ i : Fin (T.m + 1), c 0 < T.xs i → T.xs i < b 0 →
      lineY c b (T.xs i) < T.ys i := by
    intro i hi1 hi2
    have hle : lineY c b (T.xs i) ≤ T.ys i :=
      (T.visible_iff_knots hc_reg (T.base_subset_region hb) hcb_lt).mp hvis.2.1.symm i hi1 hi2
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmem : T.upperVertex i ∈ segment ℝ b c := by
      rw [segment_symm]
      have h := mkPt_lineY_mem_segment hcb_lt hi1.le hi2.le
      have hpt : mkPt (T.xs i) (lineY c b (T.xs i)) = T.upperVertex i :=
        point_ext (by simp) (by simp [heq])
      rwa [hpt] at h
    have hvb' := hv_uniq (T.upperVertex i) (T.upperVertex_mem_vertices i) hmem
    have : T.xs i = b 0 := congrArg (· 0) hvb'
    linarith
  -- By continuity of `upperEnv` at `c 0`, find `η > 0` so `|x - c 0| ≤ η` implies
  -- `c 1 + (upperEnv (c 0) - c 1) / 2 ≤ upperEnv x`.
  let gapY := (T.upperEnv (c 0) - c 1) / 2
  have hgapY : 0 < gapY := half_pos (sub_pos.mpr hc_yU)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hcont_c gapY hgapY
  -- Choose tiny `ε > 0` to push `c' = c + ε • (c - a)` while staying strictly inside `T.region`
  -- and keeping `T.Visible c' b` and `T.Visible a c'`.
  let hM : Fin (T.m + 1) → ℝ := fun i ↦
    if h : c 0 < T.xs i ∧ T.xs i < b 0 then
      (T.ys i - lineY c b (T.xs i)) * (b 0 - c 0) /
        (2 * c 1 * (b 0 - a 0) + 1)
    else 1
  have hhM_pos : ∀ i, 0 < hM i := fun i ↦ by
    dsimp only [hM]; split_ifs with h
    · exact div_pos (mul_pos (sub_pos.mpr (hmargin i h.1 h.2)) (sub_pos.mpr hcb_lt))
        (by positivity)
    · exact zero_lt_one
  let ε := min (min (min (gapY / (2 * c 1)) (η / (2 * (b 0 - a 0))))
      (min (dC / (2 * (b 0 - a 0))) ((b 0 - c 0) / (2 * (b 0 - a 0)))))
    (Finset.univ.inf' Finset.univ_nonempty hM)
  have hε_pos : 0 < ε := by
    have hba : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
    have hbc : 0 < b 0 - c 0 := sub_pos.mpr hcb_lt
    exact lt_min (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity)))
      ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hhM_pos i)
  let c' := mkPt (c 0 + ε * (c 0 - a 0)) ((1 + ε) * c 1)
  have hdx_le : ε * (c 0 - a 0) ≤ ε * (b 0 - a 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
  have hε_eta : ε * (b 0 - a 0) < η := by
    have h1 : ε ≤ η / (2 * (b 0 - a 0)) :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hab_lt).le
    have hba : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
    have h3 : η / (2 * (b 0 - a 0)) * (b 0 - a 0) = η / 2 := by field_simp [hba.ne']
    linarith
  have hε_dC : ε * (b 0 - a 0) < dC := by
    have h1 : ε ≤ dC / (2 * (b 0 - a 0)) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hab_lt).le
    have hba : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
    have h3 : dC / (2 * (b 0 - a 0)) * (b 0 - a 0) = dC / 2 := by field_simp [hba.ne']
    linarith
  have hε_bc : ε * (b 0 - a 0) ≤ (b 0 - c 0) / 2 := by
    have h1 : ε ≤ (b 0 - c 0) / (2 * (b 0 - a 0)) :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hab_lt).le
    have hba : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
    have h3 : (b 0 - c 0) / (2 * (b 0 - a 0)) * (b 0 - a 0) = (b 0 - c 0) / 2 := by
      field_simp [hba.ne']
    linarith
  have hε_gapY : ε * c 1 ≤ gapY / 2 := by
    have h1 : ε ≤ gapY / (2 * c 1) :=
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_right h1 hc_pos.le
    have h3 : gapY / (2 * c 1) * c 1 = gapY / 2 := by field_simp [hc_pos.ne']
    linarith
  have hc'_lt_b : c' 0 < b 0 := by simp only [c', mkPt_zero]; linarith
  have hc'_reg : c' ∈ T.region := by
    have hdist_c : dist (c' 0) (c 0) < η := by
      rw [Real.dist_eq]
      simp only [c', mkPt_zero, add_sub_cancel_left]
      rw [abs_of_nonneg (mul_nonneg hε_pos.le (sub_nonneg.mpr hac))]
      linarith
    have hup_close := hη hdist_c
    rw [Real.dist_eq, abs_lt] at hup_close
    refine ⟨by simp [c']; linarith [hc_reg.1, mul_nonneg hε_pos.le (sub_nonneg.mpr hac)],
      by linarith [hb.2.1], by simp only [c', mkPt_one]; positivity, ?_⟩
    simp only [c', mkPt_one]
    simp only [gapY] at hε_gapY hup_close
    linarith [hup_close.1]
  -- `T.Visible a c'`: line `a–c'` coincides with line `a–c`!
  have hvis_ac' : T.Visible a c' := by
    rcases eq_or_lt_of_le hac with hac_eq | hac_lt
    · exact T.visible_of_same_x (T.base_subset_region ha) hc'_reg
        (by simp [c', hac_eq])
    · rw [T.visible_iff_knots (T.base_subset_region ha) hc'_reg
        (by simp [c']; nlinarith [sub_pos.mpr hac_lt])]
      intro i hi1 hi2
      have hxi_le : T.xs i ≤ c 0 := by
        by_contra hgt; push Not at hgt
        have h1 := hdC_knots i hgt.ne'
        rw [abs_of_pos (sub_pos.mpr hgt)] at h1
        simp only [c', mkPt_zero] at hi2
        linarith
      have hline_eq : lineY a c' (T.xs i) = lineY a c (T.xs i) := by
        simp only [lineY_eq_formula, c', mkPt_zero, mkPt_one, ha.2.2, sub_zero, zero_add]
        have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac_lt).ne'
        have h2 : c 0 + ε * (c 0 - a 0) - a 0 = (1 + ε) * (c 0 - a 0) := by ring
        have h3 : 1 + ε ≠ 0 := by linarith
        rw [h2]; field_simp [h1, h3]
      rw [hline_eq]
      rcases eq_or_lt_of_le hxi_le with hxi_eq | hxi_lt
      · have hlc : lineY a c (T.xs i) = c 1 := by
          simp only [lineY_eq_formula, hxi_eq, ha.2.2]
          have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac_lt).ne'
          field_simp [h1]; ring
        rw [hlc, ← T.upperEnv_knot i, hxi_eq]
        exact hc_yU.le
      · exact (T.visible_iff_knots (T.base_subset_region ha) hc_reg hac_lt).mp
          hvis.2.2.symm i hi1 hxi_lt
  -- `T.Visible c' b`: every knot strictly in `(c' 0, b 0)` is strictly in `(c 0, b 0)`.
  have hvis_c'b : T.Visible c' b := by
    rw [T.visible_iff_knots hc'_reg (T.base_subset_region hb) hc'_lt_b]
    intro i hi1 hi2
    have hxi_gt : c 0 < T.xs i := by
      simp only [c', mkPt_zero] at hi1
      linarith [mul_nonneg hε_pos.le (sub_nonneg.mpr hac)]
    have hε_i : ε ≤ (T.ys i - lineY c b (T.xs i)) * (b 0 - c 0) /
        (2 * c 1 * (b 0 - a 0) + 1) := by
      have h1 : ε ≤ Finset.univ.inf' Finset.univ_nonempty hM := min_le_right _ _
      have h2 := Finset.inf'_le hM (Finset.mem_univ i)
      simp only [hM, hxi_gt, hi2, and_self, ↓reduceDIte] at h2
      exact h1.trans h2
    have hnum_eq : lineY c' b (T.xs i) - lineY c b (T.xs i) =
        ε * c 1 * (b 0 - T.xs i) * (b 0 - a 0) / ((b 0 - c' 0) * (b 0 - c 0)) := by
      simp only [lineY_eq_formula, c', mkPt_zero, mkPt_one, hb.2.2]
      have h1 : b 0 - (c 0 + ε * (c 0 - a 0)) ≠ 0 := by
        have : c' 0 < b 0 := hc'_lt_b; simp only [c', mkPt_zero] at this; linarith
      have h2 : b 0 - c 0 ≠ 0 := (sub_pos.mpr hcb_lt).ne'
      field_simp [h1, h2]; ring
    have hden_ge : (b 0 - c 0) / 2 ≤ b 0 - c' 0 := by simp only [c', mkPt_zero]; linarith
    have hstep : lineY c' b (T.xs i) - lineY c b (T.xs i) ≤
        ε * (2 * c 1 * (b 0 - a 0) + 1) / (b 0 - c 0) := by
      rw [hnum_eq]
      have hpos1 : 0 < (b 0 - c' 0) * (b 0 - c 0) :=
        mul_pos (sub_pos.mpr hc'_lt_b) (sub_pos.mpr hcb_lt)
      rw [div_le_div_iff₀ hpos1 (sub_pos.mpr hcb_lt)]
      have hbx : b 0 - T.xs i ≤ b 0 - c 0 := by linarith
      have hprod1 : ε * c 1 * (b 0 - T.xs i) * (b 0 - a 0) ≤
          ε * c 1 * (b 0 - c 0) * (b 0 - a 0) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbx (by positivity)) (by linarith)
      have hprod2 : ε * c 1 * (b 0 - c 0) * (b 0 - a 0) ≤
          ε * (2 * c 1 * (b 0 - a 0) + 1) * (b 0 - c' 0) := by
        have h2c : b 0 - c 0 ≤ 2 * (b 0 - c' 0) := by linarith
        have hba : 0 ≤ b 0 - a 0 := (sub_pos.mpr hab_lt).le
        calc ε * c 1 * (b 0 - c 0) * (b 0 - a 0)
            = ε * c 1 * (b 0 - a 0) * (b 0 - c 0) := by ring
          _ ≤ ε * c 1 * (b 0 - a 0) * (2 * (b 0 - c' 0)) :=
              mul_le_mul_of_nonneg_left h2c (by positivity)
          _ = ε * (2 * c 1 * (b 0 - a 0)) * (b 0 - c' 0) := by ring
          _ ≤ ε * (2 * c 1 * (b 0 - a 0) + 1) * (b 0 - c' 0) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le)
                (sub_pos.mpr hc'_lt_b).le
      calc ε * c 1 * (b 0 - T.xs i) * (b 0 - a 0) * (b 0 - c 0)
          ≤ ε * (2 * c 1 * (b 0 - a 0) + 1) * (b 0 - c' 0) * (b 0 - c 0) :=
            mul_le_mul_of_nonneg_right (hprod1.trans hprod2) (sub_pos.mpr hcb_lt).le
        _ = ε * (2 * c 1 * (b 0 - a 0) + 1) * ((b 0 - c' 0) * (b 0 - c 0)) := by ring
    have hbound : ε * (2 * c 1 * (b 0 - a 0) + 1) / (b 0 - c 0) ≤
        T.ys i - lineY c b (T.xs i) := by
      rw [div_le_iff₀ (sub_pos.mpr hcb_lt)]
      exact (le_div_iff₀ (by positivity)).mp hε_i
    linarith
  have htri' : TriangleInTerrain T a b c' := by
    rw [triangleInTerrain_iff_visible]
    exact ⟨hvis.1, hvis_c'b.symm, hvis_ac'.symm⟩
  -- Strict perimeter increase: `dist a c' = dist a c + dist c c'`, and `dist c b < dist c c' +
  -- dist c' b`.
  have hper_gt : trianglePerimeter a b c < trianglePerimeter a b c' := by
    simp only [trianglePerimeter_eq_sum]
    have hd_ac' : dist c' a = dist c a + dist c c' := by
      rw [dist_comm c' a, dist_comm c a, dist_eq_sqrt, dist_eq_sqrt, dist_eq_sqrt, ha.2.2]
      have h1 : (a 0 - c' 0) ^ 2 + (0 - c' 1) ^ 2 =
          (1 + ε) ^ 2 * ((a 0 - c 0) ^ 2 + (0 - c 1) ^ 2) := by
        simp only [c', mkPt_zero, mkPt_one]; ring
      have h2 : (c 0 - c' 0) ^ 2 + (c 1 - c' 1) ^ 2 =
          ε ^ 2 * ((a 0 - c 0) ^ 2 + (0 - c 1) ^ 2) := by
        simp only [c', mkPt_zero, mkPt_one]; ring
      rw [h1, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith), Real.sqrt_sq hε_pos.le]
      ring
    have htri_strict : dist b c < dist b c' + dist c c' := by
      -- Strict triangle inequality since `c, c', b` are non-collinear (`c' 1 > c 1 > 0 = b 1`).
      have hsq : dist b c ^ 2 < (dist b c' + dist c c') ^ 2 := by
        have hnc : cross2 c' c b ≠ 0 := by
          simp only [cross2_eq_det, c', mkPt_zero, mkPt_one, hb.2.2]
          have hEq : (c 0 - (c 0 + ε * (c 0 - a 0))) * (0 - (1 + ε) * c 1) -
              (c 1 - (1 + ε) * c 1) * (b 0 - (c 0 + ε * (c 0 - a 0))) =
              ε * c 1 * (b 0 - a 0) := by ring
          rw [hEq]
          exact mul_ne_zero (mul_ne_zero hε_pos.ne' hc_pos.ne') (sub_pos.mpr hab_lt).ne'
        let ux := c 0 - c' 0; let uy := c 1 - c' 1
        let vx := b 0 - c' 0; let vy := b 1 - c' 1
        have hdu : dist c c' = Real.sqrt (ux ^ 2 + uy ^ 2) := by
          rw [dist_eq_sqrt]
        have hdv : dist b c' = Real.sqrt (vx ^ 2 + vy ^ 2) := by
          rw [dist_eq_sqrt]
        have hduv : dist b c ^ 2 = (vx - ux) ^ 2 + (vy - uy) ^ 2 := by
          rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]; simp only [ux, uy, vx, vy]; ring
        have hcross : ux * vy - uy * vx ≠ 0 := hnc
        have hlag : (ux * vx + uy * vy) ^ 2 + (ux * vy - uy * vx) ^ 2 =
            (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
        have hdot : -(ux * vx + uy * vy) <
            Real.sqrt (ux ^ 2 + uy ^ 2) * Real.sqrt (vx ^ 2 + vy ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hsq' : (-(ux * vx + uy * vy)) ^ 2 < (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by
            have hpos := sq_pos_of_ne_zero hcross
            have hneg_sq : (-(ux * vx + uy * vy)) ^ 2 = (ux * vx + uy * vy) ^ 2 := by ring
            linarith
          by_cases hneg : -(ux * vx + uy * vy) < 0
          · exact hneg.trans_le (Real.sqrt_nonneg _)
          · push Not at hneg
            have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq'
            rwa [Real.sqrt_sq hneg] at h1
        rw [hduv, add_sq, hdu, hdv, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hexp : (vx - ux) ^ 2 + (vy - uy) ^ 2 =
            (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) + 2 * (-(ux * vx + uy * vy)) := by ring
        linarith
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (add_nonneg dist_nonneg dist_nonneg)] at h1
    linarith
  linarith [trianglePerimeter_le_max htri', hopt.2]

/-- Helper: when the top vertex `c` lies strictly inside `T.region` (`c ∉ T.boundary`), the right
leg `segment ℝ b c` must pass through at least two distinct vertices of `T`. -/
theorem largestPerimeterTriangle_right_leg_two_vertices {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab : a 0 ≤ b 0) (hc_int : c ∉ T.boundary) :
    ∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
      v₁ ∈ segment ℝ b c ∧ v₂ ∈ segment ℝ b c := by
  obtain ⟨hab_lt, hc_pos⟩ := largestPerimeterTriangle_base_nondegenerate hopt ha hb hab
  obtain ⟨⟨hac, hcb⟩, _, _⟩ := base_angles_le_pi_div_two hopt ha hb hab
  have hvis := (triangleInTerrain_iff_visible T a b c).mp hopt.1
  have hc_reg := hvis.2.1 (right_mem_segment ℝ b c)
  have hc_xL : T.leftX < c 0 := lt_of_le_of_ne hc_reg.1 fun h ↦
    hc_int (Or.inr ⟨hc_reg, Or.inl h.symm⟩)
  have hc_xR : c 0 < T.rightX := lt_of_le_of_ne hc_reg.2.1 fun h ↦
    hc_int (Or.inr ⟨hc_reg, Or.inr h⟩)
  have hc_yU : c 1 < T.upperEnv (c 0) := lt_of_le_of_ne hc_reg.2.2.2 fun h ↦
    hc_int (Or.inl (Or.inr ⟨hc_reg.1, hc_reg.2.1, h⟩))
  obtain ⟨v, hv_vert, hv_seg⟩ :=
    largestPerimeterTriangle_right_leg_contains_vertex hopt ha hb hab
  by_contra hno2
  have hv_uniq : ∀ w ∈ T.vertices, w ∈ segment ℝ b c → w = v := by
    intro w hw hws
    by_contra hne
    exact hno2 ⟨v, w, hv_vert, hw, Ne.symm hne, hv_seg, hws⟩
  have hv_ne_c : v ≠ c := fun h ↦ hc_int (h ▸ T.vertices_subset_boundary hv_vert)
  -- Continuity of `upperEnv` gives a positive neighborhood around `c 0` where `c 1 < upperEnv`.
  have hcont_c : ContinuousAt T.upperEnv (c 0) :=
    T.continuousOn_upperEnv.continuousAt (Icc_mem_nhds hc_xL hc_xR)
  -- Distance from `c 0` to every knot other than `c 0`.
  have hex_gapC : ∃ dC > 0, T.leftX < c 0 - dC ∧ c 0 + dC < T.rightX ∧
      ∀ i : Fin (T.m + 1), T.xs i ≠ c 0 → dC ≤ |T.xs i - c 0| := by
    let f : Fin (T.m + 1) → ℝ := fun i ↦
      if T.xs i ≠ c 0 then |T.xs i - c 0| else min (c 0 - T.leftX) (T.rightX - c 0)
    have hf_pos : ∀ i, 0 < f i := fun i ↦ by
      dsimp only [f]; split_ifs with h
      · exact abs_pos.mpr (sub_ne_zero.mpr h)
      · exact lt_min (sub_pos.mpr hc_xL) (sub_pos.mpr hc_xR)
    let dC0 := min (min ((c 0 - T.leftX) / 2) ((T.rightX - c 0) / 2))
      (Finset.univ.inf' Finset.univ_nonempty f)
    have hdC0 : 0 < dC0 := lt_min (lt_min (by linarith) (by linarith))
      ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hf_pos i)
    have hdL : dC0 ≤ (c 0 - T.leftX) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hdR' : dC0 ≤ (T.rightX - c 0) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨dC0, hdC0, by linarith, by linarith, fun i hi ↦ ?_⟩
    have h1 : dC0 ≤ f i := (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ i))
    simpa [f, hi] using h1
  obtain ⟨dC, hdC_pos, hdC_L, hdC_R, hdC_knots⟩ := hex_gapC
  -- Split on `v 1 = 0` (`v = b`) vs `0 < v 1` (strictly interior reflex vertex pivot).
  have hv_reg : v ∈ T.region := hvis.2.1 hv_seg
  rcases eq_or_lt_of_le hv_reg.2.2.1 with hv0 | hv_pos
  · -- Subcase 1: `v 1 = 0`, so `v = b` and `c 0 < b 0`. Push `c` outward along ray `a → c`.
    have hvb : v = b := by
      obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hv_seg
      rw [hb.2.2] at hy
      have ht_zero : t = 0 := by
        have h1 : t * c 1 = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_right hc_pos.ne'
      exact point_ext (by rw [hx, ht_zero]; ring) (by linarith [hb.2.2])
    subst v
    exact right_leg_two_vertices_of_base_vertex hopt ha hb hab_lt hc_pos hac hcb hvis hc_reg
      hc_xR hc_yU hcont_c hdC_pos hdC_knots hv_vert hv_uniq
  · -- Subcase 2: `0 < v 1`. Then `v` is an upper vertex strictly inside `segment ℝ b c`,
    -- `c 0 < v 0 < b 0 < T.rightX`, and rotating the right leg around `v` in CW/CCW directions
    -- strictly increases perimeter by `wedge_rotation_strict_quasiconvex`!
    obtain ⟨t_v, ⟨htv0, htv1⟩, hvx, hvy⟩ := mem_segment_iff_exists_t.mp hv_seg
    rw [hb.2.2, mul_zero, zero_add] at hvy
    have htv_pos : 0 < t_v := by
      by_contra h0; push Not at h0
      have ht0 : t_v = 0 := le_antisymm h0 htv0
      rw [ht0, zero_mul] at hvy; linarith
    have htv_lt1 : t_v < 1 := by
      refine lt_of_le_of_ne htv1 fun h1 ↦ hv_ne_c ?_
      exact point_ext (by rw [hvx, h1]; ring) (by rw [hvy, h1, one_mul])
    have hv_lt_c : v 1 < c 1 := by nlinarith
    -- `v` must be an upper vertex `T.upperVertex k`, so `v 1 = T.upperEnv (v 0)`.
    have hv_up : ∃ k : Fin (T.m + 1), v = T.upperVertex k := by
      rw [T.mem_vertices_iff] at hv_vert
      rcases hv_vert with rfl | rfl | hk
      · simp at hv_pos
      · simp at hv_pos
      · exact hk
    obtain ⟨kv, hkv⟩ := hv_up
    have hcb_lt : c 0 < b 0 := lt_of_le_of_ne hcb fun heq ↦ by
      have hvx_eq : v 0 = c 0 := by rw [hvx, ← heq]; ring
      have hv1_eq : v 1 = T.upperEnv (c 0) := by
        rw [hkv]; simp only [Terrain.upperVertex_one]
        have hxs : T.xs kv = c 0 := by
          have := congrArg (· 0) hkv; simp at this; linarith
        rw [← hxs, T.upperEnv_knot]
      linarith
    have hcv_lt : c 0 < v 0 := by rw [hvx]; nlinarith
    have hvb_lt : v 0 < b 0 := by rw [hvx]; nlinarith
    -- `b ≠ T.rightBase`, hence `b 0 < T.rightX`, and `b ∉ T.vertices`.
    have hb_not_vert : b ∉ T.vertices := fun hbv ↦ by
      have hbv' := hv_uniq b hbv (left_mem_segment ℝ b c)
      linarith [hb.2.2, congrArg (· 1) hbv']
    have hb_lt_R : b 0 < T.rightX := lt_of_le_of_ne hb.2.1 fun heq ↦ by
      have hb_eq : b = T.rightBase := point_ext heq hb.2.2
      exact hb_not_vert (hb_eq ▸ T.rightBase_mem_vertices)
    -- Every knot `i ≠ kv` in `(c 0, b 0]` lies strictly above `lineY c b` (and at `c 0`, `c 1 <
    -- ys`).
    have hmargin : ∀ i : Fin (T.m + 1), c 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
        lineY c b (T.xs i) < T.ys i := by
      intro i hi1 hi2 hine
      rcases eq_or_lt_of_le hi1 with h1eq | h1lt
      · have hline : lineY c b (T.xs i) = c 1 := by
          simp only [lineY_eq_formula, ← h1eq, sub_self, zero_div, mul_zero, add_zero]
        rw [hline, ← T.upperEnv_knot i, ← h1eq]
        exact hc_yU
      · rcases eq_or_lt_of_le hi2 with h2eq | h2lt
        · have hline : lineY c b (T.xs i) = 0 := by
            simp only [lineY_eq_formula, h2eq, hb.2.2]
            have hne : b 0 - c 0 ≠ 0 := (sub_pos.mpr hcb_lt).ne'
            field_simp [hne]; ring
          rw [hline]
          refine lt_of_le_of_ne (T.hys_nonneg i) (Ne.symm fun hy0 ↦ ?_)
          have hb_eq : b = T.upperVertex i := point_ext h2eq.symm (hb.2.2.trans hy0.symm)
          exact hb_not_vert (hb_eq ▸ T.upperVertex_mem_vertices i)
        · have hle : lineY c b (T.xs i) ≤ T.ys i :=
            (T.visible_iff_knots hc_reg (T.base_subset_region hb) hcb_lt).mp hvis.2.1.symm i
              h1lt h2lt
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have hmem : T.upperVertex i ∈ segment ℝ b c := by
            rw [segment_symm]
            have h := mkPt_lineY_mem_segment hcb_lt h1lt.le h2lt.le
            have hpt : mkPt (T.xs i) (lineY c b (T.xs i)) = T.upperVertex i :=
              point_ext (by simp) (by simp [heq])
            rwa [hpt] at h
          have hEq := hv_uniq (T.upperVertex i) (T.upperVertex_mem_vertices i) hmem
          rw [hkv] at hEq
          have hxs : T.xs i = T.xs kv := by
            have := congrArg (· 0) hEq; simpa using this
          exact hine (T.hxs.injective hxs)
    -- Minimum distance from `b 0` to every knot other than `b 0`.
    have hex_gapB : ∃ dB > 0, b 0 + dB ≤ T.rightX ∧ v 0 < b 0 - dB ∧
        ∀ i : Fin (T.m + 1), T.xs i ≠ b 0 → dB ≤ |T.xs i - b 0| := by
      let f : Fin (T.m + 1) → ℝ := fun i ↦
        if T.xs i ≠ b 0 then |T.xs i - b 0| else min (T.rightX - b 0) ((b 0 - v 0) / 2)
      have hf_pos : ∀ i, 0 < f i := fun i ↦ by
        dsimp only [f]; split_ifs with h
        · exact abs_pos.mpr (sub_ne_zero.mpr h)
        · exact lt_min (sub_pos.mpr hb_lt_R) (by linarith)
      let dB := min (min (T.rightX - b 0) ((b 0 - v 0) / 2))
        (Finset.univ.inf' Finset.univ_nonempty f)
      have hdB : 0 < dB := lt_min (lt_min (sub_pos.mpr hb_lt_R) (by linarith))
        ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hf_pos i)
      refine ⟨dB, hdB,
        by linarith [min_le_left (T.rightX - b 0) ((b 0 - v 0) / 2),
          min_le_left (min (T.rightX - b 0) ((b 0 - v 0) / 2))
            (Finset.univ.inf' Finset.univ_nonempty f)],
        by linarith [min_le_right (T.rightX - b 0) ((b 0 - v 0) / 2),
          min_le_left (min (T.rightX - b 0) ((b 0 - v 0) / 2))
            (Finset.univ.inf' Finset.univ_nonempty f)], fun i hi ↦ ?_⟩
      have h1 : dB ≤ f i := (min_le_right _ _).trans (Finset.inf'_le f (Finset.mem_univ i))
      simpa [f, hi] using h1
    obtain ⟨dB, hdB_pos, hdB_R, hdB_v, hdB_knots⟩ := hex_gapB
    -- Set up the wedge at origin `a` for `wedge_rotation_strict_quasiconvex`.
    let L0 : ℝ := dist a c
    have hL0_pos : 0 < L0 := by
      dsimp only [L0]; rw [dist_eq_sqrt, ha.2.2]
      exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos hc_pos])
    let cx : ℝ := (c 0 - a 0) / L0
    let sy : ℝ := c 1 / L0
    have hunit : cx ^ 2 + sy ^ 2 = 1 := by
      have hLsq : L0 ^ 2 = (c 0 - a 0) ^ 2 + c 1 ^ 2 := by
        dsimp only [L0]; rw [dist_eq_sqrt, ha.2.2, Real.sq_sqrt (by positivity)]; ring
      simp only [cx, sy]; field_simp [hL0_pos.ne']; linarith
    have hsy : 0 < sy := div_pos hc_pos hL0_pos
    let ox : ℝ := v 0 - a 0
    let oy : ℝ := v 1
    have hO_eq : ox * (L0 * sy) + oy * ((b 0 - a 0) - L0 * cx) = L0 * (b 0 - a 0) * sy := by
      have h1 : L0 * sy = c 1 := mul_div_cancel₀ _ hL0_pos.ne'
      have h2 : L0 * cx = c 0 - a 0 := mul_div_cancel₀ _ hL0_pos.ne'
      have h3 : L0 * (b 0 - a 0) * sy = (b 0 - a 0) * c 1 := by
        rw [mul_right_comm, h1, mul_comm]
      rw [h1, h2, h3]
      simp only [ox, oy, hvx, hvy]; ring
    have hin : 0 < ox * sy - oy * cx := by
      have h1 : ox * sy - oy * cx = ((v 0 - a 0) * c 1 - v 1 * (c 0 - a 0)) / L0 := by
        simp only [ox, oy, cx, sy]; ring
      rw [h1]
      refine div_pos ?_ hL0_pos
      have h2 : (v 0 - a 0) * c 1 - v 1 * (c 0 - a 0) = (1 - t_v) * (b 0 - a 0) * c 1 := by
        rw [hvx, hvy]; ring
      rw [h2]
      exact mul_pos (mul_pos (sub_pos.mpr htv_lt1) (sub_pos.mpr hab_lt)) hc_pos
    -- Define the ray intersection `r(c_x) = oy * c_x / (c_x * sy - (ox * sy - oy * cx))`
    -- and top point `p(c_x) = a + r(c_x) • (cx, sy)`.
    let u_in : ℝ := ox * sy - oy * cx
    have hden0 : (b 0 - a 0) * sy - u_in = oy * (b 0 - a 0) / L0 := by
      have h1 : (b 0 - a 0) * sy - u_in = (b 0 - a 0) * sy - (ox * sy - oy * cx) := rfl
      have h2 : L0 * ((b 0 - a 0) * sy - (ox * sy - oy * cx)) = oy * (b 0 - a 0) := by
        linarith [hO_eq]
      rw [h1, eq_div_iff hL0_pos.ne']
      linarith
    have hden0_pos : 0 < (b 0 - a 0) * sy - u_in := by
      rw [hden0]; exact div_pos (mul_pos hv_pos (sub_pos.mpr hab_lt)) hL0_pos
    let rFn : ℝ → ℝ := fun cx_b ↦ oy * cx_b / (cx_b * sy - u_in)
    let pFn : ℝ → Point := fun cx_b ↦ mkPt (a 0 + rFn cx_b * cx) (rFn cx_b * sy)
    have hrFn0 : rFn (b 0 - a 0) = L0 := by
      simp only [rFn, hden0, oy]
      field_simp [hL0_pos.ne', hv_pos.ne', (sub_pos.mpr hab_lt).ne']
    have hpFn0 : pFn (b 0 - a 0) = c := by
      refine point_ext ?_ ?_
      · simp only [pFn, mkPt_zero, hrFn0, cx]; field_simp [hL0_pos.ne']; ring
      · simp only [pFn, mkPt_one, hrFn0, sy]; field_simp [hL0_pos.ne']
    -- Continuity of `rFn` and `pFn` at `b 0 - a 0`.
    have hcont_r : ContinuousAt rFn (b 0 - a 0) := by
      refine ContinuousAt.div (continuousAt_const.mul continuousAt_id)
        ((continuousAt_id.mul continuousAt_const).sub continuousAt_const) hden0_pos.ne'
    have hcont_px : ContinuousAt (fun x : ℝ ↦ ((pFn x) 0 : ℝ)) (b 0 - a 0) := by
      change ContinuousAt (fun x : ℝ ↦ (a 0 : ℝ) + rFn x * cx) (b 0 - a 0)
      exact continuousAt_const.add (hcont_r.mul continuousAt_const)
    have hcont_py : ContinuousAt (fun x : ℝ ↦ ((pFn x) 1 : ℝ)) (b 0 - a 0) := by
      change ContinuousAt (fun x : ℝ ↦ rFn x * sy) (b 0 - a 0)
      exact hcont_r.mul continuousAt_const
    -- Continuity of `upperEnv (pFn x 0) - pFn x 1` at `b 0 - a 0`, positive at `b 0 - a 0`.
    have hcont_up : ContinuousAt (fun x ↦ T.upperEnv ((pFn x) 0) - (pFn x) 1) (b 0 - a 0) := by
      have hcc : ContinuousAt T.upperEnv ((pFn (b 0 - a 0)) 0) := by rw [hpFn0]; exact hcont_c
      exact (ContinuousAt.comp (g := T.upperEnv) (f := fun x : ℝ ↦ ((pFn x) 0 : ℝ))
        hcc hcont_px).sub hcont_py
    have hup0 : 0 < T.upperEnv ((pFn (b 0 - a 0)) 0) - (pFn (b 0 - a 0)) 1 := by
      rw [hpFn0]; exact sub_pos.mpr hc_yU
    -- Continuity of `lineY (pFn x) (mkPt (a 0 + x) 0) (T.xs i)` at `b 0 - a 0` for each knot `i`.
    have hcont_line : ∀ i : Fin (T.m + 1),
        ContinuousAt (fun x ↦ lineY (pFn x) (mkPt (a 0 + x) 0) (T.xs i)) (b 0 - a 0) := by
      intro i
      simp only [lineY_eq_formula]
      simp only [mkPt_zero, mkPt_one]
      refine hcont_py.add ((continuousAt_const.sub hcont_py).mul
        ((continuousAt_const.sub hcont_px).div
          ((continuousAt_const.add continuousAt_id).sub hcont_px) ?_))
      rw [hpFn0]; linarith
    -- Collect a single small `δ > 0` where all strict inequalities hold on `[b0-a0 - δ, b0-a0 +
    -- δ]`.
    let x0 : ℝ := b 0 - a 0
    have hnhds_all : ∀ᶠ x in nhds x0,
        0 < x ∧ 0 < x * sy - u_in ∧ 0 < rFn x ∧
        T.leftX < (pFn x) 0 ∧ (pFn x) 0 < T.rightX ∧
        0 < (pFn x) 1 ∧ (pFn x) 1 < T.upperEnv ((pFn x) 0) ∧
        (pFn x) 0 < v 0 ∧ v 0 < a 0 + x ∧
        |(pFn x) 0 - c 0| < dC ∧ |x - x0| < dB ∧
        ∀ i : Fin (T.m + 1), c 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
          lineY (pFn x) (mkPt (a 0 + x) 0) (T.xs i) < T.ys i := by
      have h1 : ∀ᶠ x in nhds x0, 0 < x :=
        (continuousAt_id.eventually (Ioi_mem_nhds (sub_pos.mpr hab_lt)))
      have h2 : ∀ᶠ x in nhds x0, 0 < x * sy - u_in :=
        (((continuousAt_id.mul continuousAt_const).sub continuousAt_const).eventually
          (Ioi_mem_nhds hden0_pos))
      have h3 : ∀ᶠ x in nhds x0, 0 < rFn x :=
        hcont_r.eventually (Ioi_mem_nhds (by rw [hrFn0]; exact hL0_pos))
      have h4 : ∀ᶠ x in nhds x0, T.leftX < (pFn x) 0 :=
        hcont_px.eventually (Ioi_mem_nhds (by dsimp only; rw [hpFn0]; exact hc_xL))
      have h5 : ∀ᶠ x in nhds x0, (pFn x) 0 < T.rightX :=
        hcont_px.eventually (Iio_mem_nhds (by dsimp only; rw [hpFn0]; exact hc_xR))
      have h6 : ∀ᶠ x in nhds x0, 0 < (pFn x) 1 :=
        hcont_py.eventually (Ioi_mem_nhds (by dsimp only; rw [hpFn0]; exact hc_pos))
      have h7 : ∀ᶠ x in nhds x0, (pFn x) 1 < T.upperEnv ((pFn x) 0) :=
        (hcont_up.eventually (Ioi_mem_nhds hup0)).mono fun x hx ↦ by linarith
      have h8 : ∀ᶠ x in nhds x0, (pFn x) 0 < v 0 :=
        hcont_px.eventually (Iio_mem_nhds (by dsimp only; rw [hpFn0]; exact hcv_lt))
      have h9 : ∀ᶠ x in nhds x0, v 0 < a 0 + x :=
        ((continuousAt_const.add continuousAt_id).eventually
          (Ioi_mem_nhds (by change v 0 < a 0 + (b 0 - a 0); linarith)))
      have h10 : ∀ᶠ x in nhds x0, |(pFn x) 0 - c 0| < dC :=
        ((hcont_px.sub continuousAt_const).abs.eventually
          (Iio_mem_nhds (by
            change |(pFn (b 0 - a 0)) 0 - c 0| < dC
            rw [hpFn0, sub_self, abs_zero]; exact hdC_pos)))
      have h11 : ∀ᶠ x in nhds x0, |x - x0| < dB :=
        ((continuousAt_id.sub continuousAt_const).abs.eventually
          (Iio_mem_nhds (by
            change |x0 - x0| < dB
            rw [sub_self, abs_zero]; exact hdB_pos)))
      have h12 : ∀ᶠ x in nhds x0, ∀ i : Fin (T.m + 1), c 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
          lineY (pFn x) (mkPt (a 0 + x) 0) (T.xs i) < T.ys i := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : c 0 ≤ T.xs i ∧ T.xs i ≤ b 0 ∧ i ≠ kv
        · have h0 : lineY (pFn x0) (mkPt (a 0 + x0) 0) (T.xs i) < T.ys i := by
            have hb_eq : mkPt (a 0 + x0) 0 = b := point_ext (by simp [x0]) (by simp [hb.2.2])
            rw [hpFn0, hb_eq]
            exact hmargin i hi.1 hi.2.1 hi.2.2
          exact ((hcont_line i).eventually (Iio_mem_nhds h0)).mono fun x hx _ _ _ ↦ hx
        · exact Filter.Eventually.of_forall fun _ h1 h2 h3 ↦ (hi ⟨h1, h2, h3⟩).elim
      filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] with
        x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds_all
    let c₁ := x0 - δ / 2
    let c₂ := x0 + δ / 2
    have hc₁_good := hδ (y := c₁) (by
      rw [Real.dist_eq]; simp only [c₁, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hc₂_good := hδ (y := c₂) (by
      rw [Real.dist_eq]; simp only [c₂, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    -- Helper: any `cx_b` satisfying the neighborhood bundle yields a valid `TriangleInTerrain T`.
    have hvalid : ∀ cx_b : ℝ,
        (0 < cx_b ∧ 0 < cx_b * sy - u_in ∧ 0 < rFn cx_b ∧
          T.leftX < (pFn cx_b) 0 ∧ (pFn cx_b) 0 < T.rightX ∧
          0 < (pFn cx_b) 1 ∧ (pFn cx_b) 1 < T.upperEnv ((pFn cx_b) 0) ∧
          (pFn cx_b) 0 < v 0 ∧ v 0 < a 0 + cx_b ∧
          |(pFn cx_b) 0 - c 0| < dC ∧ |cx_b - x0| < dB ∧
          ∀ i : Fin (T.m + 1), c 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
            lineY (pFn cx_b) (mkPt (a 0 + cx_b) 0) (T.xs i) < T.ys i) →
        TriangleInTerrain T a (mkPt (a 0 + cx_b) 0) (pFn cx_b) := by
      intro cx_b ⟨hcx_pos, hden_p, hr_pos, hpxL, hpxR, hpy0, hpyU, hpxv, hvbx, hgapC, hgapB, hmar⟩
      let bx := mkPt (a 0 + cx_b) 0
      let px := pFn cx_b
      have hbx_base : bx ∈ T.base := by
        refine ⟨by simp [bx]; linarith [ha.1], ?_, rfl⟩
        simp only [bx, mkPt_zero]
        have := abs_lt.mp hgapB
        simp only [x0] at this
        linarith
      have hpx_reg : px ∈ T.region := ⟨hpxL.le, hpxR.le, hpy0.le, hpyU.le⟩
      -- Line through `px` and `bx` passes exactly through `v`!
      have hline_v : lineY px bx (v 0) = v 1 := by
        have hO : ox * (rFn cx_b * sy) + oy * (cx_b - rFn cx_b * cx) = rFn cx_b * cx_b * sy := by
          have hr_eq : rFn cx_b * (cx_b * sy - u_in) = oy * cx_b :=
            div_mul_cancel₀ _ hden_p.ne'
          simp only [u_in] at hr_eq
          linarith
        simp only [lineY_eq_formula, px, bx, pFn, mkPt_zero, mkPt_one]
        have hden_pb : a 0 + cx_b - (a 0 + rFn cx_b * cx) ≠ 0 := by
          have : (pFn cx_b) 0 < a 0 + cx_b := hpxv.trans hvbx
          simp only [pFn, mkPt_zero] at this; linarith
        field_simp [hden_pb]
        simp only [ox, oy] at hO
        linarith
      -- Visibility of base `a -- bx`.
      have hvis_base : T.Visible a bx := T.visible_of_mem_base ha hbx_base
      -- Visibility of left leg `a -- px` (same ray as `a -- c`!).
      have hvis_left : T.Visible a px := by
        rcases eq_or_lt_of_le hac with hac_eq | hac_lt
        · have hcx0 : cx = 0 := by simp [cx, hac_eq]
          exact T.visible_of_same_x (T.base_subset_region ha) hpx_reg
            (by simp [px, pFn, hcx0])
        · have hcx_pos' : 0 < cx := div_pos (sub_pos.mpr hac_lt) hL0_pos
          rw [T.visible_iff_knots (T.base_subset_region ha) hpx_reg
            (by
              simp only [px, pFn, mkPt_zero, lt_add_iff_pos_right]
              exact mul_pos hr_pos hcx_pos')]
          intro i hi1 hi2
          have hxi_le : T.xs i ≤ c 0 := by
            by_contra hgt; push Not at hgt
            have h1 := hdC_knots i hgt.ne'
            rw [abs_of_pos (sub_pos.mpr hgt)] at h1
            have := (abs_lt.mp hgapC).2
            linarith
          have hline_eq : lineY a px (T.xs i) = lineY a c (T.xs i) := by
            simp only [lineY_eq_formula, px, pFn, mkPt_zero, mkPt_one, ha.2.2, sub_zero, zero_add]
            have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac_lt).ne'
            have h2 : a 0 + rFn cx_b * cx - a 0 = rFn cx_b * cx := by ring
            have h3 : rFn cx_b * cx ≠ 0 := mul_ne_zero hr_pos.ne' hcx_pos'.ne'
            rw [h2]; simp only [cx, sy]
            field_simp [h1, hL0_pos.ne', hr_pos.ne']
          rw [hline_eq]
          rcases eq_or_lt_of_le hxi_le with hxi_eq | hxi_lt
          · have hlc : lineY a c (T.xs i) = c 1 := by
              simp only [lineY_eq_formula, hxi_eq, ha.2.2]
              have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac_lt).ne'
              field_simp [h1]; ring
            rw [hlc, ← T.upperEnv_knot i, hxi_eq]
            exact hc_yU.le
          · exact (T.visible_iff_knots (T.base_subset_region ha) hc_reg hac_lt).mp
              hvis.2.2.symm i hi1 hxi_lt
      -- Visibility of right leg `px -- bx`.
      have hvis_right : T.Visible px bx := by
        rw [T.visible_iff_knots hpx_reg (T.base_subset_region hbx_base) (hpxv.trans hvbx)]
        intro i hi1 hi2
        have hxi_ge : c 0 ≤ T.xs i := by
          by_contra hlt; push Not at hlt
          have h1 := hdC_knots i hlt.ne
          rw [abs_of_neg (sub_neg.mpr hlt)] at h1
          have := (abs_lt.mp hgapC).1
          linarith
        have hxi_le : T.xs i ≤ b 0 := by
          by_contra hgt; push Not at hgt
          have h1 := hdB_knots i hgt.ne'
          rw [abs_of_pos (sub_pos.mpr hgt)] at h1
          have := (abs_lt.mp hgapB).2
          simp only [bx, mkPt_zero, x0] at hi2 this
          linarith
        by_cases hik : i = kv
        · subst i
          have hxs : T.xs kv = v 0 := by
            have := congrArg (· 0) hkv; simpa using this.symm
          have hys : T.ys kv = v 1 := by
            have := congrArg (· 1) hkv; simpa using this.symm
          rw [hxs, hline_v, hys]
        · exact (hmar i hxi_ge hxi_le hik).le
      rw [triangleInTerrain_iff_visible]
      exact ⟨hvis_base, hvis_right.symm, hvis_left.symm⟩
    have htri₁ := hvalid c₁ hc₁_good
    have htri₂ := hvalid c₂ hc₂_good
    -- Translate by `-a` to invoke `wedge_rotation_strict_quasiconvex`!
    have hO₁ : ox * (rFn c₁ * sy) + oy * (c₁ - rFn c₁ * cx) = rFn c₁ * c₁ * sy := by
      have hr_eq : rFn c₁ * (c₁ * sy - u_in) = oy * c₁ := div_mul_cancel₀ _ hc₁_good.2.1.ne'
      simp only [u_in] at hr_eq
      linear_combination -hr_eq
    have hO₂ : ox * (rFn c₂ * sy) + oy * (c₂ - rFn c₂ * cx) = rFn c₂ * c₂ * sy := by
      have hr_eq : rFn c₂ * (c₂ * sy - u_in) = oy * c₂ := div_mul_cancel₀ _ hc₂_good.2.1.ne'
      simp only [u_in] at hr_eq
      linear_combination -hr_eq
    have hc₁_lt : c₁ < b 0 - a 0 := sub_lt_self (b 0 - a 0) (half_pos hδ_pos)
    have hc₂_gt : b 0 - a 0 < c₂ := lt_add_of_pos_right (b 0 - a 0) (half_pos hδ_pos)
    have hstrict := wedge_rotation_strict_quasiconvex hunit hsy hv_pos
      hc₁_good.2.2.1 hc₁_good.1 hL0_pos (sub_pos.mpr hab_lt) hc₂_good.2.2.1 hc₂_good.1
      hc₁_lt hc₂_gt hO₁ hO_eq hO₂
    have hper_eq : ∀ r cx_b : ℝ,
        trianglePerimeter (mkPt 0 0) (mkPt (r * cx) (r * sy)) (mkPt cx_b 0) =
          trianglePerimeter a (mkPt (a 0 + cx_b) 0) (mkPt (a 0 + r * cx) (r * sy)) :=
      fun r cx_b ↦ trianglePerimeter_translate_x a ha.2.2 cx sy r cx_b
    have h0_eq : trianglePerimeter (mkPt 0 0) (mkPt (L0 * cx) (L0 * sy)) (mkPt (b 0 - a 0) 0) =
        trianglePerimeter a b c := by
      rw [hper_eq L0 (b 0 - a 0)]
      have hb_eq : mkPt (a 0 + (b 0 - a 0)) 0 = b := point_ext (by simp) (by simp [hb.2.2])
      have hc_eq : mkPt (a 0 + L0 * cx) (L0 * sy) = c := by
        have := hpFn0; simpa [pFn, hrFn0] using this
      rw [hb_eq, hc_eq]
    rw [h0_eq, hper_eq (rFn c₁) c₁, hper_eq (rFn c₂) c₂] at hstrict
    have hle1 : trianglePerimeter a (mkPt (a 0 + c₁) 0) (pFn c₁) ≤ maxTrianglePerimeter T :=
      trianglePerimeter_le_max htri₁
    have hle2 : trianglePerimeter a (mkPt (a 0 + c₂) 0) (pFn c₂) ≤ maxTrianglePerimeter T :=
      trianglePerimeter_le_max htri₂
    have hmax_le : max (trianglePerimeter a (mkPt (a 0 + c₁) 0) (pFn c₁))
        (trianglePerimeter a (mkPt (a 0 + c₂) 0) (pFn c₂)) ≤ maxTrianglePerimeter T :=
      max_le hle1 hle2
    exact not_lt_of_ge (hmax_le.trans_eq hopt.2.symm) hstrict

/-- **Lemma 3 (`lem:alg`, `main.tex:215-299`)**: a largest-perimeter triangle `△abc` with its base
on `ℬ` (`a, b ∈ T.base`, `a 0 ≤ b 0`) satisfies either:
(i) its top vertex `c` lies on `T.boundary`, and each leg `segment ℝ a c`, `segment ℝ b c` passes
    through at least one vertex of `T`; or
(ii) `c ∉ T.boundary`, and each side is supported by two distinct vertices of `T`: the left leg
    contains two distinct vertices of `T`, the right leg contains two distinct vertices of `T`, and
    the base supporting line contains the two distinct vertices `T.leftBase ≠ T.rightBase`. -/
theorem largestPerimeterTriangle_on_base_characterization {T : Terrain} {a b c : Point}
    (hopt : IsLargestPerimeterTriangle T a b c) (ha : a ∈ T.base) (hb : b ∈ T.base)
    (hab : a 0 ≤ b 0) :
    (c ∈ T.boundary ∧
      (∃ v ∈ T.vertices, v ∈ segment ℝ a c) ∧
      (∃ v ∈ T.vertices, v ∈ segment ℝ b c)) ∨
    (c ∉ T.boundary ∧
      (∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
        v₁ ∈ segment ℝ a c ∧ v₂ ∈ segment ℝ a c) ∧
      (∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
        v₁ ∈ segment ℝ b c ∧ v₂ ∈ segment ℝ b c) ∧
      (T.leftBase ∈ T.vertices ∧ T.rightBase ∈ T.vertices ∧ T.leftBase ≠ T.rightBase)) := by
  by_cases hc_bd : c ∈ T.boundary
  · left
    exact ⟨hc_bd, largestPerimeterTriangle_leg_contains_vertex hopt ha hb hab⟩
  · right
    have hR := largestPerimeterTriangle_right_leg_two_vertices hopt ha hb hab hc_bd
    have hL : ∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
        v₁ ∈ segment ℝ a c ∧ v₂ ∈ segment ℝ a c := by
      have hopt' := T.reflect_isLargestPerimeterTriangle hopt
      have hb' : reflectX b ∈ T.reflect.base := (T.mem_reflect_base b).mpr hb
      have ha' : reflectX a ∈ T.reflect.base := (T.mem_reflect_base a).mpr ha
      have hba' : reflectX b 0 ≤ reflectX a 0 := by simp; linarith
      have hc_bd' : reflectX c ∉ T.reflect.boundary := fun h ↦
        hc_bd ((T.mem_reflect_boundary c).mp h)
      obtain ⟨v₁, v₂, hv₁, hv₂, hne, hs₁, hs₂⟩ :=
        largestPerimeterTriangle_right_leg_two_vertices hopt' hb' ha' hba' hc_bd'
      refine ⟨reflectX v₁, reflectX v₂,
        (T.mem_reflect_vertices (reflectX v₁)).mp (by simpa using hv₁),
        (T.mem_reflect_vertices (reflectX v₂)).mp (by simpa using hv₂),
        fun h ↦ hne (by simpa using congrArg reflectX h), ?_, ?_⟩
      · obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hs₁
        rw [mem_segment_iff_exists_t]
        exact ⟨t, ⟨ht0, ht1⟩, by simp only [reflectX_zero] at hx ⊢; linarith,
          by simpa using hy⟩
      · obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hs₂
        rw [mem_segment_iff_exists_t]
        exact ⟨t, ⟨ht0, ht1⟩, by simp only [reflectX_zero] at hx ⊢; linarith,
          by simpa using hy⟩
    have hbase_ne : T.leftBase ≠ T.rightBase := fun h ↦
      T.leftX_lt_rightX.ne (congrArg (· 0) h)
    exact ⟨hc_bd, hL, hR, ⟨T.leftBase_mem_vertices, T.rightBase_mem_vertices, hbase_ne⟩⟩

end Papers.arxiv_2206_02396
