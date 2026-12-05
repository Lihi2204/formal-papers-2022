module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASAreaGeom

/-!
# Terrain Height and Exact 1D Edge Visibility Intervals

This module establishes the 2-vertex segment lower bounds `2 * W_T, 2 * H_T ≤ maxKGonPerimeter T k`
and the exact 1D edge visibility interval characterizations (`edgeSuperlevelInterval`,
`visible_iff_vertices_above`, `leftVisLowerBound`, `rightVisUpperBound`) used by the Perimeter
FPTAS (Theorem 3).

## Main definitions

* `Papers.arxiv_2206_02396.terrainHeight`, `Papers.arxiv_2206_02396.baseSeg`.
* `Papers.arxiv_2206_02396.edgeSuperlevelInterval`,
  `Papers.arxiv_2206_02396.leftVisLowerBound`, `Papers.arxiv_2206_02396.rightVisUpperBound`.

## Main results

* `Papers.arxiv_2206_02396.two_mul_width_le_maxPerim`,
  `Papers.arxiv_2206_02396.two_mul_height_le_maxPerim`,
  `Papers.arxiv_2206_02396.visible_iff_vertices_above`,
  `Papers.arxiv_2206_02396.leftVisLowerBound_iff`, and
  `Papers.arxiv_2206_02396.rightVisUpperBound_iff`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Terrain Height and Trivial 2-Vertex Segment Lower Bounds -/

/-- Maximum vertex height `H_T = max_{i} T.ys i` of a 1.5D terrain. -/
@[expose] noncomputable def terrainHeight (T : Terrain) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ T.ys

theorem ys_le_terrainHeight (T : Terrain) (i : Fin (T.m + 1)) :
    T.ys i ≤ terrainHeight T :=
  Finset.le_sup' T.ys (Finset.mem_univ i)

theorem terrainHeight_nonneg (T : Terrain) : 0 ≤ terrainHeight T :=
  (T.hys_nonneg ⟨0, by omega⟩).trans (ys_le_terrainHeight T ⟨0, by omega⟩)

theorem exists_vertex_eq_terrainHeight (T : Terrain) :
    ∃ i : Fin (T.m + 1), T.ys i = terrainHeight T := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ T.ys ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨i, le_antisymm (ys_le_terrainHeight T i)
    (Finset.sup'_le _ _ fun j _ ↦ hi j (Finset.mem_univ _))⟩

theorem eval_le_terrainHeight (T : Terrain) {x : ℝ} (h1 : T.leftX ≤ x) (h2 : x ≤ T.rightX) :
    T.upperEnv x ≤ terrainHeight T := by
  obtain ⟨e, hx1, hx2⟩ := T.exists_edge_containing h1 h2
  change T.xs ⟨e.val, by omega⟩ ≤ x at hx1
  change x ≤ T.xs ⟨e.val + 1, by omega⟩ at hx2
  rw [T.upperEnv_on_edge e hx1 hx2]
  have hdx : 0 < T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩ :=
    sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp; omega)))
  set u := (x - T.xs ⟨e.val, by omega⟩) /
    (T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx1) hdx.le
  have hu1 : u ≤ 1 := (div_le_one hdx).mpr (by linarith)
  have hy0 := ys_le_terrainHeight T ⟨e.val, by omega⟩
  have hy1 := ys_le_terrainHeight T ⟨e.val + 1, by omega⟩
  have hlin : T.ys ⟨e.val, by omega⟩ +
      (T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩) * u =
      (1 - u) * T.ys ⟨e.val, by omega⟩ + u * T.ys ⟨e.val + 1, by omega⟩ := by ring
  change T.ys ⟨e.val, by omega⟩ +
    (T.ys ⟨e.val + 1, by omega⟩ - T.ys ⟨e.val, by omega⟩) * u ≤ terrainHeight T
  rw [hlin]; nlinarith

/-- Base horizontal 2-vertex segment `[ (T.leftX, 0), (T.rightX, 0) ]`. -/
@[expose] noncomputable def baseSeg (T : Terrain) : List Point :=
  [mkPt T.leftX 0, mkPt T.rightX 0]

/-- Explicit two-endpoint list representation of `baseSeg T`. -/
theorem baseSeg_eq_pair (T : Terrain) : baseSeg T = [mkPt T.leftX 0, mkPt T.rightX 0] := rfl

theorem baseSeg_valid (T : Terrain) {k : ℕ} (hk : 2 ≤ k) :
    IsConvexPolygonInTerrain T k (baseSeg T) := by
  refine ⟨by simp [baseSeg]; omega, Or.inl (by simp [baseSeg]), ?_⟩
  have hset : ({p | p ∈ baseSeg T} : Set Point) = {mkPt T.leftX 0, mkPt T.rightX 0} := by
    ext p; simp [baseSeg, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hset, convexHull_pair]
  rintro p hp
  obtain ⟨t, ⟨ht0, ht1⟩, hpx, hpy⟩ := mem_segment_iff_exists_t.mp hp
  simp only [mkPt_zero, mkPt_one] at hpx hpy
  have hlr : T.leftX < T.rightX := T.leftX_lt_rightX
  have h1 : T.leftX ≤ p 0 := by nlinarith
  have h2 : p 0 ≤ T.rightX := by nlinarith
  refine ⟨h1, h2, by linarith, ?_⟩
  have hev := T.upperEnv_nonneg h1 h2
  linarith

theorem polyPerimeter_baseSeg (T : Terrain) :
    polyPerimeter (baseSeg T) = 2 * (T.rightX - T.leftX) := by
  rw [baseSeg, polyPerimeter_two, dist_mkPt]
  have hdx : 0 ≤ T.rightX - T.leftX := (T.leftX_lt_rightX).le |> sub_nonneg.mpr
  have hsq : (T.leftX - T.rightX) ^ 2 + (0 - 0 : ℝ) ^ 2 = (T.rightX - T.leftX) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hdx]

theorem two_mul_width_le_maxPerim (T : Terrain) {k : ℕ} (hk : 2 ≤ k) :
    2 * (T.rightX - T.leftX) ≤ maxKGonPerimeter T k := by
  rw [← polyPerimeter_baseSeg T]
  exact polyPerimeter_le_maxKGon (baseSeg_valid T hk)

theorem tallSeg_valid (T : Terrain) (i : Fin (T.m + 1)) {k : ℕ} (hk : 2 ≤ k) :
    IsConvexPolygonInTerrain T k [mkPt (T.xs i) 0, mkPt (T.xs i) (T.ys i)] := by
  refine ⟨by simp; omega, Or.inl (by simp), ?_⟩
  have hset : ({p | p ∈ ([mkPt (T.xs i) 0, mkPt (T.xs i) (T.ys i)] : List Point)} : Set Point) =
      {mkPt (T.xs i) 0, mkPt (T.xs i) (T.ys i)} := by
    ext p; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hset, convexHull_pair]
  rintro p hp
  obtain ⟨t, ⟨ht0, ht1⟩, hpx, hpy⟩ := mem_segment_iff_exists_t.mp hp
  simp only [mkPt_zero, mkPt_one] at hpx hpy
  have hpx' : p 0 = T.xs i := by linarith
  have hy_nn := T.hys_nonneg i
  refine ⟨hpx' ▸ T.xs_leftX_le i, hpx' ▸ T.xs_le_rightX i, by nlinarith, ?_⟩
  rw [hpx', T.upperEnv_knot]; nlinarith

theorem polyPerimeter_tallSeg (T : Terrain) (i : Fin (T.m + 1)) :
    polyPerimeter [mkPt (T.xs i) 0, mkPt (T.xs i) (T.ys i)] = 2 * T.ys i := by
  rw [polyPerimeter_two, dist_mkPt]
  have hy_nn := T.hys_nonneg i
  have hsq : (T.xs i - T.xs i) ^ 2 + (0 - T.ys i) ^ 2 = (T.ys i) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hy_nn]

theorem two_mul_height_le_maxPerim (T : Terrain) {k : ℕ} (hk : 2 ≤ k) :
    2 * terrainHeight T ≤ maxKGonPerimeter T k := by
  obtain ⟨i, hi⟩ := exists_vertex_eq_terrainHeight T
  rw [← hi, ← polyPerimeter_tallSeg T i]
  exact polyPerimeter_le_maxKGon (tallSeg_valid T i hk)

theorem maxKGonPerimeter_pos (T : Terrain) {k : ℕ} (hk : 2 ≤ k) :
    0 < maxKGonPerimeter T k := by
  have h1 := two_mul_width_le_maxPerim T hk
  have h2 := T.leftX_lt_rightX
  linarith

/-! ## Section 2: Exact 1D Visibility Intervals on a Terrain Edge `e : Fin T.m` -/

/-- Exact horizontal subinterval `[a, b] ⊆ [T.xs e, T.xs (e+1)]` where `y ≤ T.upperEnv x` on edge
`e`. Returns `(1, 0)` (empty, `a > b`) if `T.upperEnv < y` everywhere on edge `e`. -/
@[expose] noncomputable def edgeSuperlevelInterval (T : Terrain) (y : ℝ) (e : Fin T.m) : ℝ × ℝ :=
  let x0 := T.xs ⟨e.val, by omega⟩
  let x1 := T.xs ⟨e.val + 1, by omega⟩
  let y0 := T.ys ⟨e.val, by omega⟩
  let y1 := T.ys ⟨e.val + 1, by omega⟩
  if y ≤ y0 ∧ y ≤ y1 then (x0, x1)
  else if y0 < y ∧ y ≤ y1 then (x0 + ((y - y0) / (y1 - y0)) * (x1 - x0), x1)
  else if y ≤ y0 ∧ y1 < y then (x0, x0 + ((y0 - y) / (y0 - y1)) * (x1 - x0))
  else (1, 0)

/-- Piecewise formula for `edgeSuperlevelInterval`. -/
theorem edgeSuperlevelInterval_eq_formula (T : Terrain) (y : ℝ) (e : Fin T.m) :
    edgeSuperlevelInterval T y e =
      let x0 := T.xs ⟨e.val, by omega⟩
      let x1 := T.xs ⟨e.val + 1, by omega⟩
      let y0 := T.ys ⟨e.val, by omega⟩
      let y1 := T.ys ⟨e.val + 1, by omega⟩
      if y ≤ y0 ∧ y ≤ y1 then (x0, x1)
      else if y0 < y ∧ y ≤ y1 then (x0 + ((y - y0) / (y1 - y0)) * (x1 - x0), x1)
      else if y ≤ y0 ∧ y1 < y then (x0, x0 + ((y0 - y) / (y0 - y1)) * (x1 - x0))
      else (1, 0) := rfl

theorem edgeSuperlevelInterval_iff {T : Terrain} {y : ℝ} {e : Fin T.m} {x : ℝ}
    (hx1 : T.xs ⟨e.val, by omega⟩ ≤ x) (hx2 : x ≤ T.xs ⟨e.val + 1, by omega⟩) :
    y ≤ T.upperEnv x ↔
      (edgeSuperlevelInterval T y e).1 ≤ x ∧ x ≤ (edgeSuperlevelInterval T y e).2 := by
  set x0 := T.xs ⟨e.val, by omega⟩
  set x1 := T.xs ⟨e.val + 1, by omega⟩
  set y0 := T.ys ⟨e.val, by omega⟩
  set y1 := T.ys ⟨e.val + 1, by omega⟩
  have hdx : 0 < x1 - x0 := sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp; omega)))
  rw [T.upperEnv_on_edge e hx1 hx2]
  change y ≤ y0 + (y1 - y0) * ((x - x0) / (x1 - x0)) ↔ _
  set u := (x - x0) / (x1 - x0)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx1) hdx.le
  have hu1 : u ≤ 1 := (div_le_one hdx).mpr (by linarith)
  have hlin : y0 + (y1 - y0) * u = (1 - u) * y0 + u * y1 := by ring
  unfold edgeSuperlevelInterval
  dsimp only
  split_ifs with h1 h2 h3
  · constructor
    · intro _; exact ⟨hx1, hx2⟩
    · intro _; rw [hlin]; nlinarith [h1.1, h1.2]
  · have hdy : 0 < y1 - y0 := by linarith [h2.1, h2.2]
    constructor
    · intro hy
      refine ⟨?_, hx2⟩
      have hmul : (y - y0) * (x1 - x0) ≤ (y1 - y0) * (x - x0) := by
        have h' : (y - y0) ≤ (y1 - y0) * u := by linarith
        have := mul_le_mul_of_nonneg_right h' hdx.le
        have hs : (y1 - y0) * u * (x1 - x0) = (y1 - y0) * (x - x0) := by
          dsimp only [u]; field_simp [hdx.ne']
        linarith
      have hdiv : (y - y0) / (y1 - y0) * (x1 - x0) ≤ x - x0 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hdy]; linarith
      linarith
    · intro ⟨hlo, _⟩
      have hdiv : (y - y0) / (y1 - y0) * (x1 - x0) ≤ x - x0 := by linarith
      have hmul : (y - y0) * (x1 - x0) ≤ (y1 - y0) * (x - x0) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hdy] at hdiv; linarith
      have hu_ge : (y - y0) / (y1 - y0) ≤ u := by
        dsimp only [u]; rw [div_le_div_iff₀ hdy hdx]; linarith
      have hyt : y0 + (y1 - y0) * ((y - y0) / (y1 - y0)) = y := by field_simp [hdy.ne']; ring
      nlinarith
  · have hdy : 0 < y0 - y1 := by linarith [h3.1, h3.2]
    constructor
    · intro hy
      refine ⟨hx1, ?_⟩
      have hmul : (y0 - y1) * (x - x0) ≤ (y0 - y) * (x1 - x0) := by
        have h' : (y0 - y1) * u ≤ y0 - y := by linarith
        have := mul_le_mul_of_nonneg_right h' hdx.le
        have hs : (y0 - y1) * u * (x1 - x0) = (y0 - y1) * (x - x0) := by
          dsimp only [u]; field_simp [hdx.ne']
        linarith
      have hdiv : x - x0 ≤ (y0 - y) / (y0 - y1) * (x1 - x0) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hdy]; linarith
      linarith
    · intro ⟨_, hhi⟩
      have hdiv : x - x0 ≤ (y0 - y) / (y0 - y1) * (x1 - x0) := by linarith
      have hmul : (y0 - y1) * (x - x0) ≤ (y0 - y) * (x1 - x0) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hdy] at hdiv; linarith
      have hu_le : u ≤ (y0 - y) / (y0 - y1) := by
        dsimp only [u]; rw [div_le_div_iff₀ hdx hdy]; linarith
      have hyt : y0 + (y1 - y0) * ((y0 - y) / (y0 - y1)) = y := by field_simp [hdy.ne']; ring
      nlinarith
  · have hy0 : y0 < y := by
      by_contra hle; push Not at hle
      by_cases hy1 : y ≤ y1
      · exact h1 ⟨hle, hy1⟩
      · push Not at hy1; exact h3 ⟨hle, hy1⟩
    have hy1 : y1 < y := by
      by_contra hle; push Not at hle; exact h2 ⟨hy0, hle⟩
    constructor
    · intro hy; exfalso; rw [hlin] at hy
      rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
      · rw [← hu_eq] at hy; linarith
      · have h1 := mul_le_mul_of_nonneg_left hy0.le (sub_nonneg.mpr hu1)
        have h2 := mul_lt_mul_of_pos_left hy1 hu_pos
        linarith
    · intro ⟨ha, hb⟩; linarith

/-- Exact terrain-vertex characterization of `T.Visible p q` for `p 0 < q 0`:
both endpoints lie in `T.region`, and every terrain vertex `j` strictly between `p 0` and `q 0`
lies on or above the chord `p → q` (`lineY p q (T.xs j) ≤ T.ys j`). -/
theorem visible_iff_vertices_above {T : Terrain} {p q : Point} (hpq : p 0 < q 0) :
    T.Visible p q ↔
      p ∈ T.region ∧ q ∈ T.region ∧
      ∀ j : Fin (T.m + 1), p 0 < T.xs j → T.xs j < q 0 → lineY p q (T.xs j) ≤ T.ys j := by
  constructor
  · intro hvis
    have hp_reg : p ∈ T.region := hvis (left_mem_segment ℝ p q)
    have hq_reg : q ∈ T.region := hvis (right_mem_segment ℝ p q)
    refine ⟨hp_reg, hq_reg, fun j h1 h2 ↦ ?_⟩
    have hmem := hvis (mkPt_lineY_mem_segment hpq h1.le h2.le)
    simpa [T.upperEnv_knot] using hmem.2.2.2
  · rintro ⟨hp_reg, hq_reg, hverts⟩ r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    have hr_x1 : p 0 ≤ r 0 := by nlinarith
    have hr_x2 : r 0 ≤ q 0 := by nlinarith
    have hr_y_eq : r 1 = lineY p q (r 0) := by
      simp only [lineY_eq_formula]; rw [hrx, hry]; field_simp [(sub_pos.mpr hpq).ne']; ring
    have hr_nn : 0 ≤ r 1 := by nlinarith [hp_reg.2.2.1, hq_reg.2.2.1]
    refine ⟨hp_reg.1.trans hr_x1, hr_x2.trans hq_reg.2.1, hr_nn, ?_⟩
    obtain ⟨e, he1, he2⟩ := T.exists_edge_containing (hp_reg.1.trans hr_x1) (hr_x2.trans hq_reg.2.1)
    -- On edge `e = [x0, x1]`, `[max (p 0) x0, min (q 0) x1]` satisfies `lineY ≤ T.upperEnv`:
    set xA := max (p 0) (T.xs ⟨e.val, by omega⟩)
    set xB := min (q 0) (T.xs ⟨e.val + 1, by omega⟩)
    have hxA_le_r : xA ≤ r 0 := max_le hr_x1 he1
    have hr_le_xB : r 0 ≤ xB := le_min hr_x2 he2
    have hA_ok : lineY p q xA ≤ T.upperEnv xA := by
      rcases le_total (p 0) (T.xs ⟨e.val, by omega⟩) with hle | hge
      · rw [show xA = T.xs ⟨e.val, by omega⟩ from max_eq_right hle, T.upperEnv_knot]
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq]; simp only [lineY_eq_formula]; simp only [sub_self, zero_div, mul_zero,
          add_zero]
          rw [← T.upperEnv_knot, ← heq]; exact hp_reg.2.2.2
        · rcases lt_or_ge (T.xs ⟨e.val, by omega⟩) (q 0) with hltq | hgeq
          · exact hverts ⟨e.val, by omega⟩ hlt hltq
          · have hqeq : T.xs ⟨e.val, by omega⟩ = q 0 := le_antisymm (he1.trans hr_x2) hgeq
            rw [hqeq]; simp only [lineY_eq_formula]
            have : (q 0 - p 0) / (q 0 - p 0) = 1 := div_self (sub_pos.mpr hpq).ne'
            rw [this, mul_one, add_sub_cancel, ← T.upperEnv_knot, hqeq]; exact hq_reg.2.2.2
      · rw [show xA = p 0 from max_eq_left hge]
        simp only [lineY_eq_formula]; simp only [sub_self, zero_div, mul_zero,
          add_zero]; exact hp_reg.2.2.2
    have hB_ok : lineY p q xB ≤ T.upperEnv xB := by
      rcases le_total (q 0) (T.xs ⟨e.val + 1, by omega⟩) with hle | hge
      · rw [show xB = q 0 from min_eq_left hle]
        simp only [lineY_eq_formula]
        have : (q 0 - p 0) / (q 0 - p 0) = 1 := div_self (sub_pos.mpr hpq).ne'
        rw [this, mul_one, add_sub_cancel]; exact hq_reg.2.2.2
      · rw [show xB = T.xs ⟨e.val + 1, by omega⟩ from min_eq_right hge, T.upperEnv_knot]
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [heq]; simp only [lineY_eq_formula]
          have : (q 0 - p 0) / (q 0 - p 0) = 1 := div_self (sub_pos.mpr hpq).ne'
          rw [this, mul_one, add_sub_cancel, ← T.upperEnv_knot, heq]; exact hq_reg.2.2.2
        · rcases lt_or_ge (p 0) (T.xs ⟨e.val + 1, by omega⟩) with hltp | hgep
          · exact hverts ⟨e.val + 1, by omega⟩ hltp hlt
          · have hpeq : T.xs ⟨e.val + 1, by omega⟩ = p 0 := le_antisymm hgep (hr_x1.trans he2)
            rw [hpeq]; simp only [lineY_eq_formula]; simp only [sub_self, zero_div, mul_zero,
              add_zero]
            rw [← T.upperEnv_knot, hpeq]; exact hp_reg.2.2.2
    -- Both `lineY p q` and `T.upperEnv` are affine on `[xA, xB] ⊆ [T.xs e, T.xs (e+1)]`:
    rcases eq_or_lt_of_le (hxA_le_r.trans hr_le_xB) with heq | hltAB
    · have hreq : r 0 = xA := le_antisymm (hr_le_xB.trans heq.symm.le) hxA_le_r
      rw [hr_y_eq, hreq]; exact hA_ok
    · set s := (r 0 - xA) / (xB - xA)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxA_le_r) (sub_pos.mpr hltAB).le
      have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hltAB)).mpr (by linarith)
      have hline_aff : lineY p q (r 0) = (1 - s) * lineY p q xA + s * lineY p q xB := by
        simp only [lineY_eq_formula]; dsimp only [s]; field_simp [(sub_pos.mpr hltAB).ne']; ring
      have heval_aff : T.upperEnv (r 0) = (1 - s) * T.upperEnv xA + s * T.upperEnv xB := by
        have hA_in : T.xs ⟨e.val, by omega⟩ ≤ xA ∧ xA ≤ T.xs ⟨e.val + 1, by omega⟩ :=
          ⟨le_max_right _ _, hxA_le_r.trans he2⟩
        have hB_in : T.xs ⟨e.val, by omega⟩ ≤ xB ∧ xB ≤ T.xs ⟨e.val + 1, by omega⟩ :=
          ⟨he1.trans hr_le_xB, min_le_right _ _⟩
        rw [T.upperEnv_on_edge e he1 he2, T.upperEnv_on_edge e hA_in.1 hA_in.2,
          T.upperEnv_on_edge e hB_in.1 hB_in.2]
        have hdx : 0 < T.xs ⟨e.val + 1, by omega⟩ - T.xs ⟨e.val, by omega⟩ :=
          sub_pos.mpr (T.hxs (Fin.lt_def.mpr (by dsimp; omega)))
        dsimp only [s]; field_simp [(sub_pos.mpr hltAB).ne', hdx.ne']; ring
      rw [hr_y_eq, hline_aff, heval_aff]; nlinarith

/-- Lower bound on `x ∈ [T.xs e, T.xs (e+1)]` (`xL ≤ x`) for `mkPt x yTop` to see left point
`mkPt xL yL` (`yL ≤ yTop`). Returns `none` iff impossible on edge `e`. -/
@[expose] noncomputable def leftVisLowerBound (T : Terrain) (xL yL yTop : ℝ) (e : Fin T.m) :
    Option ℝ :=
  let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦ xL < T.xs j ∧ T.xs j ≤ T.xs ⟨e.val, by omega⟩
  if hne : S.Nonempty then
    if yL = yTop then
      if ∀ j ∈ S, yTop ≤ T.ys j then some xL else none
    else
      let m := S.inf' hne (fun j ↦ (T.ys j - yL) / (T.xs j - xL))
      if 0 < m then some (max xL (xL + (yTop - yL) / m)) else none
  else some xL

/-- Upper bound on `x ∈ [T.xs e, T.xs (e+1)]` (`x ≤ xR`) for `mkPt x yTop` to see right point
`mkPt xR yR` (`yR ≤ yTop`). Returns `none` iff impossible on edge `e`. -/
@[expose] noncomputable def rightVisUpperBound (T : Terrain) (xR yR yTop : ℝ) (e : Fin T.m) :
    Option ℝ :=
  let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦
    T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR
  if hne : S.Nonempty then
    if yR = yTop then
      if ∀ j ∈ S, yTop ≤ T.ys j then some xR else none
    else
      let m := S.inf' hne (fun j ↦ (T.ys j - yR) / (xR - T.xs j))
      if 0 < m then some (min xR (xR - (yTop - yR) / m)) else none
  else some xR

/-- Formula characterization of `leftVisLowerBound`. -/
theorem leftVisLowerBound_eq_formula (T : Terrain) (xL yL yTop : ℝ) (e : Fin T.m) :
    leftVisLowerBound T xL yL yTop e =
      let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦
        xL < T.xs j ∧ T.xs j ≤ T.xs ⟨e.val, by omega⟩
      if hne : S.Nonempty then
        if yL = yTop then
          if ∀ j ∈ S, yTop ≤ T.ys j then some xL else none
        else
          let m := S.inf' hne (fun j ↦ (T.ys j - yL) / (T.xs j - xL))
          if 0 < m then some (max xL (xL + (yTop - yL) / m)) else none
      else some xL := rfl

/-- Formula characterization of `rightVisUpperBound`. -/
theorem rightVisUpperBound_eq_formula (T : Terrain) (xR yR yTop : ℝ) (e : Fin T.m) :
    rightVisUpperBound T xR yR yTop e =
      let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦
        T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR
      if hne : S.Nonempty then
        if yR = yTop then
          if ∀ j ∈ S, yTop ≤ T.ys j then some xR else none
        else
          let m := S.inf' hne (fun j ↦ (T.ys j - yR) / (xR - T.xs j))
          if 0 < m then some (min xR (xR - (yTop - yR) / m)) else none
      else some xR := rfl

theorem leftVisLowerBound_iff {T : Terrain} {xL yL yTop : ℝ} {e : Fin T.m} {x : ℝ}
    (hp_reg : mkPt xL yL ∈ T.region) (hy_le : yL ≤ yTop)
    (hx1 : T.xs ⟨e.val, by omega⟩ ≤ x) (hx2 : x ≤ T.xs ⟨e.val + 1, by omega⟩)
    (hxL_le : xL ≤ x) (hyTop_ok : yTop ≤ T.upperEnv x) :
    T.Visible (mkPt xL yL) (mkPt x yTop) ↔
      ∃ lo, leftVisLowerBound T xL yL yTop e = some lo ∧ lo ≤ x := by
  have hq_reg : mkPt x yTop ∈ T.region :=
    ⟨(T.xs_leftX_le _).trans hx1, hx2.trans (T.xs_le_rightX _),
      (by simpa using hp_reg.2.2.1 : 0 ≤ yL).trans hy_le, by simpa using hyTop_ok⟩
  let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦ xL < T.xs j ∧ T.xs j ≤ T.xs ⟨e.val, by omega⟩
  have hverts_eq : ∀ j : Fin (T.m + 1), xL < T.xs j → T.xs j < x → j ∈ S := by
    intro j h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩
    by_contra hgt; push Not at hgt
    have hj_gt : e.val < j.val := by
      by_contra hle; push Not at hle
      have : T.xs j ≤ T.xs ⟨e.val, by omega⟩ := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [show j = ⟨e.val, by omega⟩ from Fin.ext heq]
        · exact (T.hxs (Fin.lt_def.mpr hlt)).le
      linarith
    have hj_ge1 : T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs j := by
      rcases eq_or_lt_of_le (show e.val + 1 ≤ j.val by omega) with heq | hlt
      · rw [show (⟨e.val + 1, by omega⟩ : Fin (T.m + 1)) = j from Fin.ext heq]
      · exact (T.hxs (Fin.lt_def.mpr hlt)).le
    linarith
  rcases eq_or_lt_of_le hxL_le with hx_eq | hx_lt
  · -- Vertical pair `xL = x`: `S` is empty!
    have hS_empty : ¬ S.Nonempty := by
      rintro ⟨j, hj⟩
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      linarith
    have hvis : T.Visible (mkPt xL yL) (mkPt x yTop) := by
      intro r hr
      obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
      simp only [mkPt_zero, mkPt_one] at hrx hry
      have hrx' : r 0 = x := by rw [hrx, hx_eq]; ring
      refine ⟨hrx' ▸ hq_reg.1, hrx' ▸ hq_reg.2.1,
        by nlinarith [show 0 ≤ yL by simpa using hp_reg.2.2.1], ?_⟩
      rw [hrx']; nlinarith
    have hbd : leftVisLowerBound T xL yL yTop e = some xL := by
      unfold leftVisLowerBound; dsimp only
      rw [dite_eq_right_iff]; intro h; exact (hS_empty h).elim
    rw [hbd]; exact ⟨fun _ ↦ ⟨xL, rfl, hxL_le⟩, fun _ ↦ hvis⟩
  · rw [visible_iff_vertices_above (by simpa using hx_lt)]
    simp only [hp_reg, hq_reg, true_and, mkPt_zero]
    -- Every `j ∈ S` has `T.xs j ≤ x`; if `T.xs j = x` then `T.ys j = T.upperEnv x ≥ yTop`:
    have hS_iff : (∀ j : Fin (T.m + 1), xL < T.xs j → T.xs j < x →
        lineY (mkPt xL yL) (mkPt x yTop) (T.xs j) ≤ T.ys j) ↔
        (∀ j ∈ S, (yTop - yL) * (T.xs j - xL) ≤ (T.ys j - yL) * (x - xL)) := by
      have hdx : 0 < x - xL := sub_pos.mpr hx_lt
      constructor
      · intro h j hj
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        rcases eq_or_lt_of_le (h2.trans hx1) with heq | hlt
        · have hyj : yTop ≤ T.ys j := by rw [← T.upperEnv_knot, heq]; exact hyTop_ok
          nlinarith
        · have hline := h j h1 hlt
          simp only [lineY_eq_formula] at hline; simp only [mkPt_zero, mkPt_one] at hline
          have hsub : (yTop - yL) * ((T.xs j - xL) / (x - xL)) ≤ T.ys j - yL := by linarith
          have hmul := mul_le_mul_of_nonneg_right hsub hdx.le
          have hs : (yTop - yL) * ((T.xs j - xL) / (x - xL)) * (x - xL) =
              (yTop - yL) * (T.xs j - xL) := by field_simp [hdx.ne']
          linarith
      · intro h j h1 h2
        have hmul := h j (hverts_eq j h1 h2)
        simp only [lineY_eq_formula]; simp only [mkPt_zero, mkPt_one]
        have hdiv : (yTop - yL) * ((T.xs j - xL) / (x - xL)) ≤ T.ys j - yL := by
          rw [← mul_div_assoc, div_le_iff₀ hdx]; linarith
        linarith
    rw [hS_iff]
    unfold leftVisLowerBound
    dsimp only
    split_ifs with hne hy_eq hall hm_pos
    · simp only [Option.some.injEq, exists_eq_left']
      refine ⟨fun _ ↦ hxL_le, fun _ j hj ↦ ?_⟩
      rw [hy_eq]; simp only [sub_self, zero_mul]
      exact mul_nonneg (sub_nonneg.mpr (hall j hj)) (sub_pos.mpr hx_lt).le
    · simp only [false_and, exists_false, iff_false]
      intro h; apply hall; intro j hj
      have h1 := h j hj
      rw [hy_eq] at h1; simp only [sub_self, zero_mul] at h1
      have := nonneg_of_mul_nonneg_left h1 (sub_pos.mpr hx_lt)
      linarith
    · set m := S.inf' hne (fun j ↦ (T.ys j - yL) / (T.xs j - xL))
      have hy_lt : yL < yTop := lt_of_le_of_ne hy_le hy_eq
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · intro h
        refine max_le hxL_le ?_
        obtain ⟨jM, hjM_mem, hjM_min⟩ := Finset.exists_min_image S
          (fun j ↦ (T.ys j - yL) / (T.xs j - xL)) hne
        have hm_eq : (T.ys jM - yL) / (T.xs jM - xL) = m := le_antisymm
          (Finset.le_inf' _ _ fun j hj ↦ hjM_min j hj)
          (Finset.inf'_le (fun j ↦ (T.ys j - yL) / (T.xs j - xL)) hjM_mem)
        have hjM_dx : 0 < T.xs jM - xL := sub_pos.mpr (Finset.mem_filter.mp hjM_mem).2.1
        have h1 := h jM hjM_mem
        have h2 : yTop - yL ≤ m * (x - xL) := by
          rw [← hm_eq, div_mul_eq_mul_div, le_div_iff₀ hjM_dx]; linarith
        have h3 := (div_le_iff₀ hm_pos).mpr (by linarith : yTop - yL ≤ (x - xL) * m)
        linarith
      · intro hmax j hj
        have hge : xL + (yTop - yL) / m ≤ x := (le_max_right _ _).trans hmax
        have hj_dx : 0 < T.xs j - xL := sub_pos.mpr (Finset.mem_filter.mp hj).2.1
        have hm_le : m ≤ (T.ys j - yL) / (T.xs j - xL) :=
          Finset.inf'_le (fun k ↦ (T.ys k - yL) / (T.xs k - xL)) hj
        have h1 : yTop - yL ≤ m * (x - xL) := by
          have := (div_le_iff₀ hm_pos).mp (by linarith : (yTop - yL) / m ≤ x - xL); linarith
        have h2 : m * (T.xs j - xL) ≤ T.ys j - yL := (le_div_iff₀ hj_dx).mp hm_le
        nlinarith [sub_pos.mpr hx_lt]
    · simp only [false_and, exists_false, iff_false]
      intro h
      push Not at hm_pos
      have hy_lt : yL < yTop := lt_of_le_of_ne hy_le hy_eq
      obtain ⟨jM, hjM_mem, hjM_min⟩ := Finset.exists_min_image S
        (fun j ↦ (T.ys j - yL) / (T.xs j - xL)) hne
      have hm_eq : (T.ys jM - yL) / (T.xs jM - xL) =
          S.inf' hne (fun j ↦ (T.ys j - yL) / (T.xs j - xL)) := le_antisymm
        (Finset.le_inf' _ _ fun j hj ↦ hjM_min j hj)
        (Finset.inf'_le (fun j ↦ (T.ys j - yL) / (T.xs j - xL)) hjM_mem)
      have hjM_dx : 0 < T.xs jM - xL := sub_pos.mpr (Finset.mem_filter.mp hjM_mem).2.1
      have hdiv_le : (T.ys jM - yL) / (T.xs jM - xL) ≤ 0 := hm_eq.symm ▸ hm_pos
      have hyM_le : T.ys jM - yL ≤ 0 := by
        have := (div_le_iff₀ hjM_dx).mp hdiv_le; linarith
      have h1 := h jM hjM_mem
      nlinarith [sub_pos.mpr hx_lt]
    · simp only [Option.some.injEq, exists_eq_left']
      exact ⟨fun _ ↦ hxL_le, fun _ j hj ↦ (hne ⟨j, hj⟩).elim⟩

theorem rightVisUpperBound_iff {T : Terrain} {xR yR yTop : ℝ} {e : Fin T.m} {x : ℝ}
    (hq_reg : mkPt xR yR ∈ T.region) (hy_le : yR ≤ yTop)
    (hx1 : T.xs ⟨e.val, by omega⟩ ≤ x) (hx2 : x ≤ T.xs ⟨e.val + 1, by omega⟩)
    (hxR_ge : x ≤ xR) (hyTop_ok : yTop ≤ T.upperEnv x) :
    T.Visible (mkPt x yTop) (mkPt xR yR) ↔
      ∃ hi, rightVisUpperBound T xR yR yTop e = some hi ∧ x ≤ hi := by
  have hp_reg : mkPt x yTop ∈ T.region :=
    ⟨(T.xs_leftX_le _).trans hx1, hx2.trans (T.xs_le_rightX _),
      (by simpa using hq_reg.2.2.1 : 0 ≤ yR).trans hy_le, by simpa using hyTop_ok⟩
  let S := Finset.univ.filter fun j : Fin (T.m + 1) ↦
    T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs j ∧ T.xs j < xR
  have hverts_eq : ∀ j : Fin (T.m + 1), x < T.xs j → T.xs j < xR → j ∈ S := by
    intro j h1 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, h2⟩
    by_contra hlt; push Not at hlt
    have hj_le : j.val ≤ e.val := by
      by_contra hgt; push Not at hgt
      have : T.xs ⟨e.val + 1, by omega⟩ ≤ T.xs j := by
        rcases eq_or_lt_of_le (show e.val + 1 ≤ j.val by omega) with heq | hlt'
        · rw [show (⟨e.val + 1, by omega⟩ : Fin (T.m + 1)) = j from Fin.ext heq]
        · exact (T.hxs (Fin.lt_def.mpr hlt')).le
      linarith
    have hj_le0 : T.xs j ≤ T.xs ⟨e.val, by omega⟩ := by
      rcases eq_or_lt_of_le hj_le with heq | hlt'
      · rw [show j = ⟨e.val, by omega⟩ from Fin.ext heq]
      · exact (T.hxs (Fin.lt_def.mpr hlt')).le
    linarith
  rcases eq_or_lt_of_le hxR_ge with hx_eq | hx_lt
  · have hS_empty : ¬ S.Nonempty := by
      rintro ⟨j, hj⟩
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
      linarith
    have hvis : T.Visible (mkPt x yTop) (mkPt xR yR) := by
      intro r hr
      obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
      simp only [mkPt_zero, mkPt_one] at hrx hry
      have hrx' : r 0 = x := by rw [hrx, ← hx_eq]; ring
      refine ⟨hrx' ▸ hp_reg.1, hrx' ▸ hp_reg.2.1,
        by nlinarith [show 0 ≤ yR by simpa using hq_reg.2.2.1], ?_⟩
      rw [hrx']; nlinarith
    have hbd : rightVisUpperBound T xR yR yTop e = some xR := by
      unfold rightVisUpperBound; dsimp only
      rw [dite_eq_right_iff]; intro h; exact (hS_empty h).elim
    rw [hbd]; exact ⟨fun _ ↦ ⟨xR, rfl, hxR_ge⟩, fun _ ↦ hvis⟩
  · rw [visible_iff_vertices_above (by simpa using hx_lt)]
    simp only [hp_reg, hq_reg, true_and, mkPt_zero]
    have hS_iff : (∀ j : Fin (T.m + 1), x < T.xs j → T.xs j < xR →
        lineY (mkPt x yTop) (mkPt xR yR) (T.xs j) ≤ T.ys j) ↔
        (∀ j ∈ S, (yTop - yR) * (xR - T.xs j) ≤ (T.ys j - yR) * (xR - x)) := by
      have hdx : 0 < xR - x := sub_pos.mpr hx_lt
      constructor
      · intro h j hj
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
        rcases eq_or_lt_of_le (hx2.trans h1) with heq | hlt
        · have hyj : yTop ≤ T.ys j := by rw [← T.upperEnv_knot, ← heq]; exact hyTop_ok
          nlinarith
        · have hline := h j hlt h2
          simp only [lineY_eq_formula] at hline; simp only [mkPt_zero, mkPt_one] at hline
          have hid : (yTop + (yR - yTop) * ((T.xs j - x) / (xR - x))) * (xR - x) =
              yTop * (xR - T.xs j) + yR * (T.xs j - x) := by field_simp [hdx.ne']; ring
          have hmul := mul_le_mul_of_nonneg_right hline hdx.le
          rw [hid] at hmul; linarith
      · intro h j h1 h2
        have hmul := h j (hverts_eq j h1 h2)
        simp only [lineY_eq_formula]; simp only [mkPt_zero, mkPt_one]
        have hid : (yTop + (yR - yTop) * ((T.xs j - x) / (xR - x))) * (xR - x) =
            yTop * (xR - T.xs j) + yR * (T.xs j - x) := by field_simp [hdx.ne']; ring
        have hmul2 : (yTop + (yR - yTop) * ((T.xs j - x) / (xR - x))) * (xR - x) ≤
            T.ys j * (xR - x) := by rw [hid]; linarith
        exact le_of_mul_le_mul_right hmul2 hdx
    rw [hS_iff]
    unfold rightVisUpperBound
    dsimp only
    split_ifs with hne hy_eq hall hm_pos
    · simp only [Option.some.injEq, exists_eq_left']
      refine ⟨fun _ ↦ hxR_ge, fun _ j hj ↦ ?_⟩
      rw [hy_eq]; simp only [sub_self, zero_mul]
      exact mul_nonneg (sub_nonneg.mpr (hall j hj)) (sub_pos.mpr hx_lt).le
    · simp only [false_and, exists_false, iff_false]
      intro h; apply hall; intro j hj
      have h1 := h j hj
      rw [hy_eq] at h1; simp only [sub_self, zero_mul] at h1
      have := nonneg_of_mul_nonneg_left h1 (sub_pos.mpr hx_lt)
      linarith
    · set m := S.inf' hne (fun j ↦ (T.ys j - yR) / (xR - T.xs j))
      have hy_lt : yR < yTop := lt_of_le_of_ne hy_le hy_eq
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · intro h
        refine le_min hxR_ge ?_
        obtain ⟨jM, hjM_mem, hjM_min⟩ := Finset.exists_min_image S
          (fun j ↦ (T.ys j - yR) / (xR - T.xs j)) hne
        have hm_eq : (T.ys jM - yR) / (xR - T.xs jM) = m := le_antisymm
          (Finset.le_inf' _ _ fun j hj ↦ hjM_min j hj)
          (Finset.inf'_le (fun j ↦ (T.ys j - yR) / (xR - T.xs j)) hjM_mem)
        have hjM_dx : 0 < xR - T.xs jM := sub_pos.mpr (Finset.mem_filter.mp hjM_mem).2.2
        have h1 := h jM hjM_mem
        have h2 : yTop - yR ≤ m * (xR - x) := by
          rw [← hm_eq, div_mul_eq_mul_div, le_div_iff₀ hjM_dx]; linarith
        have h3 := (div_le_iff₀ hm_pos).mpr (by linarith : yTop - yR ≤ (xR - x) * m)
        linarith
      · intro hmin j hj
        have hle : x ≤ xR - (yTop - yR) / m := hmin.trans (min_le_right _ _)
        have hj_dx : 0 < xR - T.xs j := sub_pos.mpr (Finset.mem_filter.mp hj).2.2
        have hm_le : m ≤ (T.ys j - yR) / (xR - T.xs j) :=
          Finset.inf'_le (fun k ↦ (T.ys k - yR) / (xR - T.xs k)) hj
        have h1 : yTop - yR ≤ m * (xR - x) := by
          have := (div_le_iff₀ hm_pos).mp (by linarith : (yTop - yR) / m ≤ xR - x); linarith
        have h2 : m * (xR - T.xs j) ≤ T.ys j - yR := (le_div_iff₀ hj_dx).mp hm_le
        nlinarith [sub_pos.mpr hx_lt]
    · simp only [false_and, exists_false, iff_false]
      intro h
      push Not at hm_pos
      have hy_lt : yR < yTop := lt_of_le_of_ne hy_le hy_eq
      obtain ⟨jM, hjM_mem, hjM_min⟩ := Finset.exists_min_image S
        (fun j ↦ (T.ys j - yR) / (xR - T.xs j)) hne
      have hm_eq : (T.ys jM - yR) / (xR - T.xs jM) =
          S.inf' hne (fun j ↦ (T.ys j - yR) / (xR - T.xs j)) := le_antisymm
        (Finset.le_inf' _ _ fun j hj ↦ hjM_min j hj)
        (Finset.inf'_le (fun j ↦ (T.ys j - yR) / (xR - T.xs j)) hjM_mem)
      have hjM_dx : 0 < xR - T.xs jM := sub_pos.mpr (Finset.mem_filter.mp hjM_mem).2.2
      have hdiv_le : (T.ys jM - yR) / (xR - T.xs jM) ≤ 0 := hm_eq.symm ▸ hm_pos
      have hyM_le : T.ys jM - yR ≤ 0 := by
        have := (div_le_iff₀ hjM_dx).mp hdiv_le; linarith
      have h1 := h jM hjM_mem
      nlinarith [sub_pos.mpr hx_lt]
    · simp only [Option.some.injEq, exists_eq_left']
      exact ⟨fun _ ↦ hxR_ge, fun _ j hj ↦ (hne ⟨j, hj⟩).elim⟩


end Papers.arxiv_2206_02396
