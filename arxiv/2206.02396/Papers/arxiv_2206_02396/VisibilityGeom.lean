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

/-!
# Geometry of Finer-Cell Sides and Maximal Terrain Intervals

This module develops the geometric foundations for the pairwise cell-interval visibility lemma
(`main.tex:544-546`) of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.CellSide`: an axis-aligned (horizontal or vertical) line segment
  representing a side of a finer grid cell.
* `Papers.arxiv_2206_02396.FinerCell`: an axis-aligned square grid cell and its four sides.
* `Papers.arxiv_2206_02396.IsMaximalTerrainInterval`: maximal subsegment of a `CellSide`
  contained in `T.region`.
* `Papers.arxiv_2206_02396.IntervalsVisible`: existence of a terrain-visible segment connecting
  two maximal terrain intervals.
* `Papers.arxiv_2206_02396.horizMaxIntervals`: exact edge-sweep computation of all maximal
  terrain intervals on a horizontal `CellSide`.

## Main results

* `Papers.arxiv_2206_02396.vertical_interval_visible_iff`: visibility to a vertical terrain
  interval reduces to its bottom endpoint.
* `Papers.arxiv_2206_02396.horiz_point_visible_right_le`,
  `Papers.arxiv_2206_02396.horiz_point_visible_right_gt`,
  `Papers.arxiv_2206_02396.horiz_point_visible_left_le`,
  `Papers.arxiv_2206_02396.horiz_point_visible_left_gt`: dominant-endpoint reductions between a
  horizontal terrain interval and any point.
* `Papers.arxiv_2206_02396.horiz_horiz_visible_right`,
  `Papers.arxiv_2206_02396.horiz_horiz_visible_left`,
  `Papers.arxiv_2206_02396.horiz_horiz_visible_same_superlevel`: dominant-endpoint and
  superlevel-component reductions between two horizontal terrain intervals.
* `Papers.arxiv_2206_02396.visible_slope_right_iff`,
  `Papers.arxiv_2206_02396.visible_slope_left_iff`: exact slope characterization of visibility.
* `Papers.arxiv_2206_02396.horizMaxIntervals_spec`: soundness, completeness, strict separation,
  and `≤ T.m + 1` cardinality bound for `horizMaxIntervals`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Cell Sides, Finer Cells, and Maximal Terrain Intervals -/

/-- An axis-aligned (horizontal or vertical) line segment forming a side of a finer cell. -/
@[ext] structure CellSide where
  /-- `true` for horizontal `{(t, coord) | lo ≤ t ≤ hi}`,
  `false` for vertical `{(coord, t) | lo ≤ t ≤ hi}`. -/
  isHoriz : Bool
  /-- Constant coordinate (`y` if horizontal, `x` if vertical). -/
  coord : ℝ
  /-- Lower endpoint along the varying coordinate. -/
  lo : ℝ
  /-- Upper endpoint along the varying coordinate. -/
  hi : ℝ
  /-- Non-empty parameter range. -/
  hlo : lo ≤ hi

/-- Parametric point on a `CellSide`. -/
@[expose] def CellSide.point (s : CellSide) (t : ℝ) : Point :=
  if s.isHoriz then mkPt t s.coord else mkPt s.coord t

@[simp] theorem CellSide.point_of_isHoriz {s : CellSide} (h : s.isHoriz = true) (t : ℝ) :
    s.point t = mkPt t s.coord := by
  simp [CellSide.point, h]

@[simp] theorem CellSide.point_of_not_isHoriz {s : CellSide} (h : s.isHoriz = false) (t : ℝ) :
    s.point t = mkPt s.coord t := by
  simp [CellSide.point, h]

/-- Piecewise coordinate formula for `CellSide.point`. -/
theorem CellSide.point_eq_ite (s : CellSide) (t : ℝ) :
    s.point t = if s.isHoriz then mkPt t s.coord else mkPt s.coord t := rfl

/-- Point set of a `CellSide`. -/
@[expose] def CellSide.points (s : CellSide) : Set Point :=
  s.point '' Set.Icc s.lo s.hi

/-- An axis-aligned square finer cell `[x0, x0 + side] × [y0, y0 + side]`. -/
@[ext] structure FinerCell where
  /-- Left x-coordinate of the cell. -/
  x0 : ℝ
  /-- Bottom y-coordinate of the cell. -/
  y0 : ℝ
  /-- Side length of the cell. -/
  side : ℝ
  /-- Non-negative side length. -/
  hside : 0 ≤ side

/-- The four sides of a `FinerCell`: `0` bottom, `1` top, `2` left, `3` right. -/
@[expose] def FinerCell.sideAt (c : FinerCell) : Fin 4 → CellSide
  | ⟨0, _⟩ => ⟨true, c.y0, c.x0, c.x0 + c.side, by linarith [c.hside]⟩
  | ⟨1, _⟩ => ⟨true, c.y0 + c.side, c.x0, c.x0 + c.side, by linarith [c.hside]⟩
  | ⟨2, _⟩ => ⟨false, c.x0, c.y0, c.y0 + c.side, by linarith [c.hside]⟩
  | ⟨3, _⟩ => ⟨false, c.x0 + c.side, c.y0, c.y0 + c.side, by linarith [c.hside]⟩

@[simp] theorem FinerCell.sideAt_zero (c : FinerCell) :
    c.sideAt 0 = ⟨true, c.y0, c.x0, c.x0 + c.side, by linarith [c.hside]⟩ := rfl
@[simp] theorem FinerCell.sideAt_one (c : FinerCell) :
    c.sideAt 1 = ⟨true, c.y0 + c.side, c.x0, c.x0 + c.side, by linarith [c.hside]⟩ := rfl
@[simp] theorem FinerCell.sideAt_two (c : FinerCell) :
    c.sideAt 2 = ⟨false, c.x0, c.y0, c.y0 + c.side, by linarith [c.hside]⟩ := rfl
@[simp] theorem FinerCell.sideAt_three (c : FinerCell) :
    c.sideAt 3 = ⟨false, c.x0 + c.side, c.y0, c.y0 + c.side, by linarith [c.hside]⟩ := rfl

/-- `[a, b]` is a maximal subinterval of `s` contained entirely in `T.region` (`main.tex:526`). -/
@[expose] def IsMaximalTerrainInterval (T : Terrain) (s : CellSide) (a b : ℝ) : Prop :=
  s.lo ≤ a ∧ a ≤ b ∧ b ≤ s.hi ∧
  (∀ t ∈ Set.Icc a b, s.point t ∈ T.region) ∧
  ∀ a' b', s.lo ≤ a' → a' ≤ a → b ≤ b' → b' ≤ s.hi →
    (∀ t ∈ Set.Icc a' b', s.point t ∈ T.region) → a' = a ∧ b' = b

/-- Two intervals `[a₁, b₁]` on `s₁` and `[a₂, b₂]` on `s₂` are mutually visible in `T`
(`main.tex:538`). -/
@[expose] def IntervalsVisible (T : Terrain) (s₁ : CellSide) (a₁ b₁ : ℝ)
    (s₂ : CellSide) (a₂ b₂ : ℝ) : Prop :=
  ∃ t₁ ∈ Set.Icc a₁ b₁, ∃ t₂ ∈ Set.Icc a₂ b₂, T.Visible (s₁.point t₁) (s₂.point t₂)

/-- Witness characterization of `IntervalsVisible`. -/
theorem intervalsVisible_iff (T : Terrain) (s₁ : CellSide) (a₁ b₁ : ℝ)
    (s₂ : CellSide) (a₂ b₂ : ℝ) :
    IntervalsVisible T s₁ a₁ b₁ s₂ a₂ b₂ ↔
      ∃ t₁ ∈ Set.Icc a₁ b₁, ∃ t₂ ∈ Set.Icc a₂ b₂, T.Visible (s₁.point t₁) (s₂.point t₂) := Iff.rfl

/-! ## Basic Visibility & Slope Characterizations -/

/-- Symmetry of visibility in a 1.5D terrain. -/
private theorem visible_symm_iff {T : Terrain} {p q : Point} : T.Visible p q ↔ T.Visible q p := by
  simp only [Terrain.visible_iff_segment_subset, segment_symm]

/-- Any two terrain points on the same vertical line are mutually visible in `T`. -/
theorem visible_vertical_segment {T : Terrain} {p q : Point}
    (hp : p ∈ T.region) (hq : q ∈ T.region) (hx : p 0 = q 0) :
    T.Visible p q := by
  intro r hr
  obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
  have hrx' : r 0 = p 0 := by rw [hrx, ← hx]; ring
  refine ⟨by rw [hrx']; exact hp.1, by rw [hrx']; exact hp.2.1, ?_, ?_⟩
  · rw [hry]; nlinarith [hp.2.2.1, hq.2.2.1]
  · rw [hrx', hry]
    have hq_u : q 1 ≤ T.upperEnv (p 0) := by rw [hx]; exact hq.2.2.2
    nlinarith [hp.2.2.2, hq_u]

/-- Exact slope characterization of visibility for `p 0 < q 0`: `T.Visible p q` iff the slope from
`p` to `q` is at most the slope from `p` to every intermediate terrain knot. -/
theorem visible_slope_right_iff {T : Terrain} {p q : Point}
    (hp : p ∈ T.region) (hq : q ∈ T.region) (hpq : p 0 < q 0) :
    T.Visible p q ↔
      ∀ k : Fin (T.m + 1), p 0 < T.xs k → T.xs k < q 0 →
        (q 1 - p 1) / (q 0 - p 0) ≤ (T.ys k - p 1) / (T.xs k - p 0) := by
  rw [T.visible_iff_knots hp hq hpq]
  constructor
  · intro h k h1 h2
    have hle := h k h1 h2
    simp only [lineY_eq_formula] at hle
    have hdx1 : 0 < T.xs k - p 0 := sub_pos.mpr h1
    have hdx2 : 0 < q 0 - p 0 := sub_pos.mpr hpq
    rw [div_le_div_iff₀ hdx2 hdx1]
    have hmul : (q 1 - p 1) * (T.xs k - p 0) ≤ (T.ys k - p 1) * (q 0 - p 0) := by
      have hsub : (q 1 - p 1) * ((T.xs k - p 0) / (q 0 - p 0)) ≤ T.ys k - p 1 := by linarith
      have := mul_le_mul_of_nonneg_right hsub hdx2.le
      have hEq : (q 1 - p 1) * ((T.xs k - p 0) / (q 0 - p 0)) * (q 0 - p 0) =
          (q 1 - p 1) * (T.xs k - p 0) := by field_simp [hdx2.ne']
      linarith
    exact hmul
  · intro h k h1 h2
    have hsl := h k h1 h2
    have hdx1 : 0 < T.xs k - p 0 := sub_pos.mpr h1
    have hdx2 : 0 < q 0 - p 0 := sub_pos.mpr hpq
    rw [div_le_div_iff₀ hdx2 hdx1] at hsl
    simp only [lineY_eq_formula]
    have hdiv : (q 1 - p 1) * ((T.xs k - p 0) / (q 0 - p 0)) ≤ T.ys k - p 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hdx2]; exact hsl
    linarith

/-- Exact slope characterization of visibility for `q 0 < p 0` (viewing leftward from `p` to
`q`). -/
theorem visible_slope_left_iff {T : Terrain} {p q : Point}
    (hp : p ∈ T.region) (hq : q ∈ T.region) (hqp : q 0 < p 0) :
    T.Visible p q ↔
      ∀ k : Fin (T.m + 1), q 0 < T.xs k → T.xs k < p 0 →
        (q 1 - p 1) / (p 0 - q 0) ≤ (T.ys k - p 1) / (p 0 - T.xs k) := by
  rw [visible_symm_iff, T.visible_iff_knots hq hp hqp]
  constructor
  · intro h k h1 h2
    have hle := h k h1 h2
    simp only [lineY_eq_formula] at hle
    have hdx1 : 0 < p 0 - T.xs k := sub_pos.mpr h2
    have hdx2 : 0 < p 0 - q 0 := sub_pos.mpr hqp
    rw [div_le_div_iff₀ hdx2 hdx1]
    have hEq : q 1 + (p 1 - q 1) * ((T.xs k - q 0) / (p 0 - q 0)) =
        p 1 + (q 1 - p 1) * ((p 0 - T.xs k) / (p 0 - q 0)) := by
      field_simp [hdx2.ne']; ring
    rw [hEq] at hle
    have hsub : (q 1 - p 1) * ((p 0 - T.xs k) / (p 0 - q 0)) ≤ T.ys k - p 1 := by linarith
    have := mul_le_mul_of_nonneg_right hsub hdx2.le
    have hEq2 : (q 1 - p 1) * ((p 0 - T.xs k) / (p 0 - q 0)) * (p 0 - q 0) =
        (q 1 - p 1) * (p 0 - T.xs k) := by field_simp [hdx2.ne']
    linarith
  · intro h k h1 h2
    have hsl := h k h1 h2
    have hdx1 : 0 < p 0 - T.xs k := sub_pos.mpr h2
    have hdx2 : 0 < p 0 - q 0 := sub_pos.mpr hqp
    rw [div_le_div_iff₀ hdx2 hdx1] at hsl
    simp only [lineY_eq_formula]
    have hEq : q 1 + (p 1 - q 1) * ((T.xs k - q 0) / (p 0 - q 0)) =
        p 1 + (q 1 - p 1) * ((p 0 - T.xs k) / (p 0 - q 0)) := by
      field_simp [hdx2.ne']; ring
    rw [hEq]
    have hdiv : (q 1 - p 1) * ((p 0 - T.xs k) / (p 0 - q 0)) ≤ T.ys k - p 1 := by
      rw [← mul_div_assoc, div_le_iff₀ hdx2]; exact hsl
    linarith

/-! ## Vertical Interval Characterization & Dominance -/

/-- Exact characterization of the (at most one) maximal terrain interval on a vertical side. -/
theorem vertical_maximal_interval_iff {T : Terrain} {s : CellSide} (hv : s.isHoriz = false)
    {a b : ℝ} :
    IsMaximalTerrainInterval T s a b ↔
      T.leftX ≤ s.coord ∧ s.coord ≤ T.rightX ∧
      max s.lo 0 ≤ min s.hi (T.upperEnv s.coord) ∧
      a = max s.lo 0 ∧ b = min s.hi (T.upperEnv s.coord) := by
  have hpt : ∀ t, s.point t = mkPt s.coord t := fun t ↦ by simp [CellSide.point, hv]
  constructor
  · rintro ⟨hlo, hab, hhi, hreg, hmax⟩
    have ha := hreg a ⟨le_refl a, hab⟩
    rw [hpt] at ha
    have hL : T.leftX ≤ s.coord := ha.1
    have hR : s.coord ≤ T.rightX := ha.2.1
    have hA_ge : max s.lo 0 ≤ a := max_le hlo ha.2.2.1
    have hb := hreg b ⟨hab, le_refl b⟩
    rw [hpt] at hb
    have hB_le : b ≤ min s.hi (T.upperEnv s.coord) := le_min hhi hb.2.2.2
    have hle : max s.lo 0 ≤ min s.hi (T.upperEnv s.coord) := hA_ge.trans (hab.trans hB_le)
    have hall : ∀ t ∈ Set.Icc (max s.lo 0) (min s.hi (T.upperEnv s.coord)),
        s.point t ∈ T.region := by
      intro t ht
      rw [hpt]
      exact ⟨hL, hR, (le_max_right s.lo 0).trans ht.1, ht.2.trans (min_le_right _ _)⟩
    obtain ⟨hA_eq, hB_eq⟩ := hmax (max s.lo 0) (min s.hi (T.upperEnv s.coord))
      (le_max_left _ _) hA_ge hB_le (min_le_left _ _) hall
    exact ⟨hL, hR, hle, hA_eq.symm, hB_eq.symm⟩
  · rintro ⟨hL, hR, hle, rfl, rfl⟩
    refine ⟨le_max_left _ _, hle, min_le_left _ _, fun t ht ↦ ?_,
      fun a' b' hlo' ha' hb' hhi' hreg' ↦ ?_⟩
    · rw [hpt]
      exact ⟨hL, hR, (le_max_right _ _).trans ht.1, ht.2.trans (min_le_right _ _)⟩
    · have ha_reg := hreg' a' ⟨le_refl a', ha'.trans (hle.trans hb')⟩
      have hb_reg := hreg' b' ⟨ha'.trans (hle.trans hb'), le_refl b'⟩
      rw [hpt] at ha_reg hb_reg
      exact ⟨le_antisymm ha' (max_le hlo' ha_reg.2.2.1),
        le_antisymm (le_min hhi' hb_reg.2.2.2) hb'⟩

/-- Visibility between a vertical terrain interval `{x} × [a, b]` and any terrain point `q`
reduces to the bottom endpoint `(x, a)`. -/
theorem vertical_interval_visible_iff {T : Terrain} {x a b : ℝ} {q : Point}
    (hab : a ≤ b) (hreg : ∀ y ∈ Set.Icc a b, mkPt x y ∈ T.region) (hq : q ∈ T.region) :
    (∃ y ∈ Set.Icc a b, T.Visible (mkPt x y) q) ↔ T.Visible (mkPt x a) q := by
  have ha_reg : mkPt x a ∈ T.region := hreg a ⟨le_refl a, hab⟩
  constructor
  · rintro ⟨y, ⟨hay, hyb⟩, hvis⟩
    rcases lt_trichotomy x (q 0) with hlt | heq | hgt
    · rw [T.visible_iff_knots ha_reg hq hlt]
      have hy_reg := hreg y ⟨hay, hyb⟩
      intro k hk1 hk2
      have hky := (T.visible_iff_knots hy_reg hq hlt).mp hvis k hk1 hk2
      have hle : lineY (mkPt x a) q (T.xs k) ≤ lineY (mkPt x y) q (T.xs k) := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have hdx : 0 < q 0 - x := sub_pos.mpr hlt
        have hrat : (T.xs k - x) / (q 0 - x) ≤ 1 := (div_le_one hdx).mpr (by linarith)
        have hdiff : y + (q 1 - y) * ((T.xs k - x) / (q 0 - x)) -
            (a + (q 1 - a) * ((T.xs k - x) / (q 0 - x))) =
            (y - a) * (1 - (T.xs k - x) / (q 0 - x)) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hay) (sub_nonneg.mpr hrat)]
      exact hle.trans hky
    · exact visible_vertical_segment ha_reg hq heq
    · rw [visible_symm_iff, T.visible_iff_knots hq ha_reg hgt]
      have hy_reg := hreg y ⟨hay, hyb⟩
      intro k hk1 hk2
      have hky := (T.visible_iff_knots hq hy_reg hgt).mp (visible_symm_iff.mp hvis) k hk1 hk2
      have hle : lineY q (mkPt x a) (T.xs k) ≤ lineY q (mkPt x y) (T.xs k) := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have hrat : 0 ≤ (T.xs k - q 0) / (x - q 0) :=
          div_nonneg (sub_pos.mpr hk1).le (sub_pos.mpr hgt).le
        have hdiff : q 1 + (y - q 1) * ((T.xs k - q 0) / (x - q 0)) -
            (q 1 + (a - q 1) * ((T.xs k - q 0) / (x - q 0))) =
            (y - a) * ((T.xs k - q 0) / (x - q 0)) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hay) hrat]
      exact hle.trans hky
  · intro h; exact ⟨a, ⟨le_refl a, hab⟩, h⟩

/-! ## Horizontal Dominant-Endpoint & Superlevel-Component Reductions -/

/-- When `q 0 ∈ [a, b]`, the vertical segment from `(q 0, y)` to `q` witnesses visibility. -/
theorem horiz_point_visible_of_mem {T : Terrain} {y a b : ℝ} {q : Point}
    (hreg : ∀ t ∈ Set.Icc a b, mkPt t y ∈ T.region) (hq : q ∈ T.region)
    (ha : a ≤ q 0) (hb : q 0 ≤ b) :
    ∃ t ∈ Set.Icc a b, T.Visible (mkPt t y) q :=
  ⟨q 0, ⟨ha, hb⟩, visible_vertical_segment (hreg (q 0) ⟨ha, hb⟩) hq rfl⟩

/-- Horizontal interval `[a, b] × {y}` strictly left of `q` with `q 1 ≤ y`: the left endpoint
`(a, y)` is dominant. -/
theorem horiz_point_visible_right_le {T : Terrain} {y a b : ℝ} {q : Point}
    (hab : a ≤ b) (hreg : ∀ t ∈ Set.Icc a b, mkPt t y ∈ T.region) (hq : q ∈ T.region)
    (hbq : b < q 0) (hyq : q 1 ≤ y) :
    (∃ t ∈ Set.Icc a b, T.Visible (mkPt t y) q) ↔ T.Visible (mkPt a y) q := by
  have ha_reg := hreg a ⟨le_refl a, hab⟩
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, hvis⟩
    have haq : a < q 0 := hab.trans_lt hbq
    have htq : t < q 0 := htb.trans_lt hbq
    rw [T.visible_iff_knots ha_reg hq haq]
    intro k hk1 hk2
    by_cases hkb : T.xs k ≤ b
    · have hline_le_y : lineY (mkPt a y) q (T.xs k) ≤ y := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have hrat : 0 ≤ (T.xs k - a) / (q 0 - a) :=
          div_nonneg (sub_pos.mpr hk1).le (sub_pos.mpr haq).le
        nlinarith
      exact hline_le_y.trans (by simpa [T.upperEnv_knot] using (hreg (T.xs k) ⟨hk1.le, hkb⟩).2.2.2)
    · push Not at hkb
      have hkt : t < T.xs k := htb.trans_lt hkb
      have hky := (T.visible_iff_knots (hreg t ⟨hat, htb⟩) hq htq).mp hvis k hkt hk2
      have hle : lineY (mkPt a y) q (T.xs k) ≤ lineY (mkPt t y) q (T.xs k) := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have h1 : 0 < q 0 - t := sub_pos.mpr htq
        have h2 : 0 < q 0 - a := sub_pos.mpr haq
        have h3 : 0 < q 0 - T.xs k := sub_pos.mpr hk2
        have hEq : y + (q 1 - y) * ((T.xs k - t) / (q 0 - t)) -
            (y + (q 1 - y) * ((T.xs k - a) / (q 0 - a))) =
            (y - q 1) * (q 0 - T.xs k) * (t - a) / ((q 0 - t) * (q 0 - a)) := by
          field_simp [h1.ne', h2.ne']; ring
        have hnn : 0 ≤ (y - q 1) * (q 0 - T.xs k) * (t - a) / ((q 0 - t) * (q 0 - a)) :=
          div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hyq) h3.le) (sub_nonneg.mpr hat))
            (mul_pos h1 h2).le
        linarith
      exact hle.trans hky
  · intro h; exact ⟨a, ⟨le_refl a, hab⟩, h⟩

/-- Horizontal interval `[a, b] × {y}` strictly left of `q` with `y < q 1`: the right endpoint
`(b, y)` is dominant. -/
theorem horiz_point_visible_right_gt {T : Terrain} {y a b : ℝ} {q : Point}
    (hab : a ≤ b) (hreg : ∀ t ∈ Set.Icc a b, mkPt t y ∈ T.region) (hq : q ∈ T.region)
    (hbq : b < q 0) (hyq : y < q 1) :
    (∃ t ∈ Set.Icc a b, T.Visible (mkPt t y) q) ↔ T.Visible (mkPt b y) q := by
  have hb_reg := hreg b ⟨hab, le_refl b⟩
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, hvis⟩
    have htq : t < q 0 := htb.trans_lt hbq
    rw [T.visible_iff_knots hb_reg hq hbq]
    intro k hk1 hk2
    have hkt : t < T.xs k := htb.trans_lt hk1
    have hky := (T.visible_iff_knots (hreg t ⟨hat, htb⟩) hq htq).mp hvis k hkt hk2
    have hle : lineY (mkPt b y) q (T.xs k) ≤ lineY (mkPt t y) q (T.xs k) := by
      simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
      have h1 : 0 < q 0 - b := sub_pos.mpr hbq
      have h2 : 0 < q 0 - t := sub_pos.mpr htq
      have h3 : 0 < q 0 - T.xs k := sub_pos.mpr hk2
      have hEq : y + (q 1 - y) * ((T.xs k - t) / (q 0 - t)) -
          (y + (q 1 - y) * ((T.xs k - b) / (q 0 - b))) =
          (q 1 - y) * (q 0 - T.xs k) * (b - t) / ((q 0 - t) * (q 0 - b)) := by
        field_simp [h1.ne', h2.ne']; ring
      have hnn : 0 ≤ (q 1 - y) * (q 0 - T.xs k) * (b - t) / ((q 0 - t) * (q 0 - b)) :=
        div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hyq).le h3.le) (sub_nonneg.mpr htb))
          (mul_pos h2 h1).le
      linarith
    exact hle.trans hky
  · intro h; exact ⟨b, ⟨hab, le_refl b⟩, h⟩

/-- Horizontal interval `[a, b] × {y}` strictly right of `q` with `q 1 ≤ y`: the right endpoint
`(b, y)` is dominant. -/
theorem horiz_point_visible_left_le {T : Terrain} {y a b : ℝ} {q : Point}
    (hab : a ≤ b) (hreg : ∀ t ∈ Set.Icc a b, mkPt t y ∈ T.region) (hq : q ∈ T.region)
    (hqa : q 0 < a) (hyq : q 1 ≤ y) :
    (∃ t ∈ Set.Icc a b, T.Visible (mkPt t y) q) ↔ T.Visible (mkPt b y) q := by
  have hb_reg := hreg b ⟨hab, le_refl b⟩
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, hvis⟩
    have hqb : q 0 < b := hqa.trans_le hab
    have hqt : q 0 < t := hqa.trans_le hat
    rw [visible_symm_iff, T.visible_iff_knots hq hb_reg hqb]
    intro k hk1 hk2
    by_cases hka : a ≤ T.xs k
    · have hk2' : T.xs k < b := by simpa only [mkPt_zero] using hk2
      have hline_le_y : lineY q (mkPt b y) (T.xs k) ≤ y := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have hrat : (T.xs k - q 0) / (b - q 0) ≤ 1 :=
          (div_le_one (sub_pos.mpr hqb)).mpr (by linarith)
        have hdiff : y - (q 1 + (y - q 1) * ((T.xs k - q 0) / (b - q 0))) =
            (y - q 1) * (1 - (T.xs k - q 0) / (b - q 0)) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hyq) (sub_nonneg.mpr hrat)]
      exact hline_le_y.trans (by simpa [T.upperEnv_knot] using (hreg (T.xs k) ⟨hka, hk2'.le⟩).2.2.2)
    · push Not at hka
      have hkt : T.xs k < t := hka.trans_le hat
      have hky := (T.visible_iff_knots hq (hreg t ⟨hat, htb⟩) hqt).mp (visible_symm_iff.mp hvis) k
        hk1 hkt
      have hle : lineY q (mkPt b y) (T.xs k) ≤ lineY q (mkPt t y) (T.xs k) := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have h1 : 0 < t - q 0 := sub_pos.mpr hqt
        have h2 : 0 < b - q 0 := sub_pos.mpr hqb
        have h3 : 0 < T.xs k - q 0 := sub_pos.mpr hk1
        have hEq : q 1 + (y - q 1) * ((T.xs k - q 0) / (t - q 0)) -
            (q 1 + (y - q 1) * ((T.xs k - q 0) / (b - q 0))) =
            (y - q 1) * (T.xs k - q 0) * (b - t) / ((t - q 0) * (b - q 0)) := by
          field_simp [h1.ne', h2.ne']; ring
        have hnn : 0 ≤ (y - q 1) * (T.xs k - q 0) * (b - t) / ((t - q 0) * (b - q 0)) :=
          div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hyq) h3.le) (sub_nonneg.mpr htb))
            (mul_pos h1 h2).le
        linarith
      exact hle.trans hky
  · intro h; exact ⟨b, ⟨hab, le_refl b⟩, h⟩

/-- Horizontal interval `[a, b] × {y}` strictly right of `q` with `y < q 1`: the left endpoint
`(a, y)` is dominant. -/
theorem horiz_point_visible_left_gt {T : Terrain} {y a b : ℝ} {q : Point}
    (hab : a ≤ b) (hreg : ∀ t ∈ Set.Icc a b, mkPt t y ∈ T.region) (hq : q ∈ T.region)
    (hqa : q 0 < a) (hyq : y < q 1) :
    (∃ t ∈ Set.Icc a b, T.Visible (mkPt t y) q) ↔ T.Visible (mkPt a y) q := by
  have ha_reg := hreg a ⟨le_refl a, hab⟩
  constructor
  · rintro ⟨t, ⟨hat, htb⟩, hvis⟩
    have hqt : q 0 < t := hqa.trans_le hat
    rw [visible_symm_iff, T.visible_iff_knots hq ha_reg hqa]
    intro k hk1 hk2
    have hkt : T.xs k < t := hk2.trans_le hat
    have hky := (T.visible_iff_knots hq (hreg t ⟨hat, htb⟩) hqt).mp (visible_symm_iff.mp hvis) k
      hk1 hkt
    have hle : lineY q (mkPt a y) (T.xs k) ≤ lineY q (mkPt t y) (T.xs k) := by
      simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
      have h1 : 0 < a - q 0 := sub_pos.mpr hqa
      have h2 : 0 < t - q 0 := sub_pos.mpr hqt
      have h3 : 0 < T.xs k - q 0 := sub_pos.mpr hk1
      have hEq : q 1 + (y - q 1) * ((T.xs k - q 0) / (t - q 0)) -
          (q 1 + (y - q 1) * ((T.xs k - q 0) / (a - q 0))) =
          (q 1 - y) * (T.xs k - q 0) * (t - a) / ((t - q 0) * (a - q 0)) := by
        field_simp [h1.ne', h2.ne']; ring
      have hnn : 0 ≤ (q 1 - y) * (T.xs k - q 0) * (t - a) / ((t - q 0) * (a - q 0)) :=
        div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hyq).le h3.le) (sub_nonneg.mpr hat))
          (mul_pos h2 h1).le
      linarith
    exact hle.trans hky
  · intro h; exact ⟨a, ⟨le_refl a, hab⟩, h⟩

/-- Two horizontal terrain intervals with overlapping x-projections are always visible. -/
theorem horiz_horiz_visible_of_overlap {T : Terrain} {y₁ a b y₂ c d : ℝ}
    (h1 : ∀ t ∈ Set.Icc a b, mkPt t y₁ ∈ T.region)
    (h2 : ∀ t ∈ Set.Icc c d, mkPt t y₂ ∈ T.region)
    (hov : max a c ≤ min b d) :
    ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc c d, T.Visible (mkPt t₁ y₁) (mkPt t₂ y₂) := by
  let x := max a c
  have hx1 : x ∈ Set.Icc a b := ⟨le_max_left _ _, hov.trans (min_le_left _ _)⟩
  have hx2 : x ∈ Set.Icc c d := ⟨le_max_right _ _, hov.trans (min_le_right _ _)⟩
  exact ⟨x, hx1, x, hx2, visible_vertical_segment (h1 x hx1) (h2 x hx2) rfl⟩

/-- Two horizontal terrain intervals with `y₁ ≤ y₂` and `b < c`: the pair `(b, y₁) -- (d, y₂)` is
dominant. -/
theorem horiz_horiz_visible_right {T : Terrain} {y₁ a b y₂ c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hy : y₁ ≤ y₂) (hbc : b < c)
    (h1 : ∀ t ∈ Set.Icc a b, mkPt t y₁ ∈ T.region)
    (h2 : ∀ t ∈ Set.Icc c d, mkPt t y₂ ∈ T.region) :
    (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc c d, T.Visible (mkPt t₁ y₁) (mkPt t₂ y₂)) ↔
      T.Visible (mkPt b y₁) (mkPt d y₂) := by
  constructor
  · rintro ⟨t₁, ht₁, t₂, ht₂, hvis⟩
    have hv1 : T.Visible (mkPt b y₁) (mkPt t₂ y₂) := by
      rcases eq_or_lt_of_le hy with rfl | hlt
      · have hle := (horiz_point_visible_right_le hab h1 (h2 t₂ ht₂)
          (hbc.trans_le ht₂.1) (le_refl y₁)).mp ⟨t₁, ht₁, hvis⟩
        -- Actually for `y₁ = y₂`, `(b, y₁) -- (t₂, y₁)` is a subsegment of `(a, y₁) -- (t₂, y₁)`!
        rw [T.visible_iff_knots (h1 b ⟨hab, le_refl b⟩) (h2 t₂ ht₂) (hbc.trans_le ht₂.1)]
        intro k hk1 hk2
        have hka : a < T.xs k := hab.trans_lt hk1
        have hky := (T.visible_iff_knots (h1 a ⟨le_refl a, hab⟩) (h2 t₂ ht₂)
          (hab.trans_lt (hbc.trans_le ht₂.1))).mp hle k hka hk2
        have heq : lineY (mkPt b y₁) (mkPt t₂ y₁) (T.xs k) =
            lineY (mkPt a y₁) (mkPt t₂ y₁) (T.xs k) := by
          simp only [lineY_eq_formula, mkPt_one, sub_self, zero_mul]
        rwa [heq]
      · exact (horiz_point_visible_right_gt hab h1 (h2 t₂ ht₂)
          (hbc.trans_le ht₂.1) hlt).mp ⟨t₁, ht₁, hvis⟩
    exact visible_symm_iff.mp ((horiz_point_visible_left_le hcd h2 (h1 b ⟨hab, le_refl b⟩)
      hbc hy).mp ⟨t₂, ht₂, visible_symm_iff.mp hv1⟩)
  · intro h; exact ⟨b, ⟨hab, le_refl b⟩, d, ⟨hcd, le_refl d⟩, h⟩

/-- Two horizontal terrain intervals with `y₁ ≤ y₂` and `d < a`: the pair `(a, y₁) -- (c, y₂)` is
dominant. -/
theorem horiz_horiz_visible_left {T : Terrain} {y₁ a b y₂ c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hy : y₁ ≤ y₂) (hda : d < a)
    (h1 : ∀ t ∈ Set.Icc a b, mkPt t y₁ ∈ T.region)
    (h2 : ∀ t ∈ Set.Icc c d, mkPt t y₂ ∈ T.region) :
    (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc c d, T.Visible (mkPt t₁ y₁) (mkPt t₂ y₂)) ↔
      T.Visible (mkPt a y₁) (mkPt c y₂) := by
  constructor
  · rintro ⟨t₁, ht₁, t₂, ht₂, hvis⟩
    have hv1 : T.Visible (mkPt a y₁) (mkPt t₂ y₂) := by
      rcases eq_or_lt_of_le hy with rfl | hlt
      · have hle := (horiz_point_visible_left_le hab h1 (h2 t₂ ht₂)
          (ht₂.2.trans_lt hda) (le_refl y₁)).mp ⟨t₁, ht₁, hvis⟩
        rw [visible_symm_iff, T.visible_iff_knots (h2 t₂ ht₂) (h1 a ⟨le_refl a, hab⟩)
          (ht₂.2.trans_lt hda)]
        intro k hk1 hk2
        have hkb : T.xs k < b := hk2.trans_le hab
        have hky := (T.visible_iff_knots (h2 t₂ ht₂) (h1 b ⟨hab, le_refl b⟩)
          ((ht₂.2.trans_lt hda).trans_le hab)).mp (visible_symm_iff.mp hle) k hk1 hkb
        have heq : lineY (mkPt t₂ y₁) (mkPt a y₁) (T.xs k) =
            lineY (mkPt t₂ y₁) (mkPt b y₁) (T.xs k) := by
          simp only [lineY_eq_formula, mkPt_one, sub_self, zero_mul]
        rwa [heq]
      · exact (horiz_point_visible_left_gt hab h1 (h2 t₂ ht₂)
          (ht₂.2.trans_lt hda) hlt).mp ⟨t₁, ht₁, hvis⟩
    exact visible_symm_iff.mp ((horiz_point_visible_right_le hcd h2 (h1 a ⟨le_refl a, hab⟩)
      hda hy).mp ⟨t₂, ht₂, visible_symm_iff.mp hv1⟩)
  · intro h; exact ⟨a, ⟨le_refl a, hab⟩, c, ⟨le_refl c, hcd⟩, h⟩

/-- Any two visible horizontal intervals at heights `y₁ ≤ y₂` lie inside the same `y₁`-superlevel
component of `T.upperEnv`. -/
theorem horiz_horiz_visible_same_superlevel {T : Terrain} {y₁ a b y₂ c d : ℝ}
    (hy : y₁ ≤ y₂)
    (h1 : ∀ t ∈ Set.Icc a b, mkPt t y₁ ∈ T.region)
    (h2 : ∀ t ∈ Set.Icc c d, mkPt t y₂ ∈ T.region)
    (hvis : ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc c d, T.Visible (mkPt t₁ y₁) (mkPt t₂ y₂)) :
    ∀ x ∈ Set.Icc (min a c) (max b d), mkPt x y₁ ∈ T.region := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hv⟩ := hvis
  intro x hx
  have hmem_seg_low : ∀ z, min t₁ t₂ ≤ z → z ≤ max t₁ t₂ → mkPt z y₁ ∈ T.region := by
    intro z hz1 hz2
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · rw [min_eq_left hlt.le] at hz1; rw [max_eq_right hlt.le] at hz2
      have hseg : mkPt z (lineY (mkPt t₁ y₁) (mkPt t₂ y₂) z) ∈
          segment ℝ (mkPt t₁ y₁) (mkPt t₂ y₂) :=
        mkPt_lineY_mem_segment (by simpa using hlt) hz1 hz2
      have hreg := hv hseg
      have hly : y₁ ≤ lineY (mkPt t₁ y₁) (mkPt t₂ y₂) z := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have hrat : 0 ≤ (z - t₁) / (t₂ - t₁) := div_nonneg (sub_nonneg.mpr hz1) (sub_pos.mpr hlt).le
        nlinarith
      exact ⟨hreg.1, hreg.2.1, (h1 t₁ ht₁).2.2.1, hly.trans hreg.2.2.2⟩
    · subst heq; simp only [min_self, max_self] at hz1 hz2
      have : z = t₁ := le_antisymm hz2 hz1
      rw [this]; exact h1 t₁ ht₁
    · rw [min_eq_right hgt.le] at hz1; rw [max_eq_left hgt.le] at hz2
      have hseg : mkPt z (lineY (mkPt t₂ y₂) (mkPt t₁ y₁) z) ∈
          segment ℝ (mkPt t₂ y₂) (mkPt t₁ y₁) :=
        mkPt_lineY_mem_segment (by simpa using hgt) hz1 hz2
      have hreg := visible_symm_iff.mp hv hseg
      have hly : y₁ ≤ lineY (mkPt t₂ y₂) (mkPt t₁ y₁) z := by
        simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
        have hrat : (z - t₂) / (t₁ - t₂) ≤ 1 := (div_le_one (sub_pos.mpr hgt)).mpr (by linarith)
        have hdiff : y₂ + (y₁ - y₂) * ((z - t₂) / (t₁ - t₂)) - y₁ =
            (y₂ - y₁) * (1 - (z - t₂) / (t₁ - t₂)) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hrat)]
      exact ⟨hreg.1, hreg.2.1, (h1 t₁ ht₁).2.2.1, hly.trans hreg.2.2.2⟩
  by_cases hx1 : x ∈ Set.Icc a b
  · exact h1 x hx1
  · by_cases hx2 : x ∈ Set.Icc c d
    · have hr := h2 x hx2
      exact ⟨hr.1, hr.2.1, (h1 t₁ ht₁).2.2.1, hy.trans hr.2.2.2⟩
    · apply hmem_seg_low x
      · rcases le_total a c with hac | hca
        · rw [min_eq_left hac] at hx
          have hxb : b < x := by
            by_contra hle; push Not at hle; exact hx1 ⟨hx.1, hle⟩
          exact (min_le_left t₁ t₂).trans (ht₁.2.trans hxb.le)
        · rw [min_eq_right hca] at hx
          have hxd : d < x := by
            by_contra hle; push Not at hle; exact hx2 ⟨hx.1, hle⟩
          exact (min_le_right t₁ t₂).trans (ht₂.2.trans hxd.le)
      · rcases le_total b d with hbd | hdb
        · rw [max_eq_right hbd] at hx
          have hxc : x < c := by
            by_contra hle; push Not at hle; exact hx2 ⟨hle, hx.2⟩
          exact (hxc.le.trans ht₂.1).trans (le_max_right t₁ t₂)
        · rw [max_eq_left hdb] at hx
          have hxa : x < a := by
            by_contra hle; push Not at hle; exact hx1 ⟨hle, hx.2⟩
          exact (hxa.le.trans ht₁.1).trans (le_max_left t₁ t₂)

/-! ## Edge-by-Edge Horizontal Maximal Terrain Intervals -/

/-- The closed subinterval of `edge j` clipped to `[xL, xR]` where `y ≤ T.edgeLinear j x`. -/
@[expose] noncomputable def edgeAboveSeg (T : Terrain) (y xL xR : ℝ) (j : Fin T.m) :
    Option (ℝ × ℝ) :=
  let eL := max xL (T.xs j.castSucc)
  let eR := min xR (T.xs j.succ)
  if eL ≤ eR then
    let uL := T.edgeLinear j eL
    let uR := T.edgeLinear j eR
    if y ≤ uL then
      if y ≤ uR then some (eL, eR)
      else some (eL, eL + (uL - y) * (eR - eL) / (uL - uR))
    else
      if y ≤ uR then some (eL + (y - uL) * (eR - eL) / (uR - uL), eR)
      else none
  else none

/-- Piecewise formula for `edgeAboveSeg`. -/
theorem edgeAboveSeg_eq_formula (T : Terrain) (y xL xR : ℝ) (j : Fin T.m) :
    edgeAboveSeg T y xL xR j =
      let eL := max xL (T.xs j.castSucc)
      let eR := min xR (T.xs j.succ)
      if eL ≤ eR then
        let uL := T.edgeLinear j eL
        let uR := T.edgeLinear j eR
        if y ≤ uL then
          if y ≤ uR then some (eL, eR)
          else some (eL, eL + (uL - y) * (eR - eL) / (uL - uR))
        else
          if y ≤ uR then some (eL + (y - uL) * (eR - eL) / (uR - uL), eR)
          else none
      else none := rfl

/-- Exact characterization of `edgeAboveSeg`. -/
theorem edgeAboveSeg_spec (T : Terrain) (y xL xR : ℝ) (j : Fin T.m) :
    (edgeAboveSeg T y xL xR j = none →
      ∀ x, max xL (T.xs j.castSucc) ≤ x → x ≤ min xR (T.xs j.succ) → T.edgeLinear j x < y) ∧
    (∀ segL segR, edgeAboveSeg T y xL xR j = some (segL, segR) →
      max xL (T.xs j.castSucc) ≤ segL ∧ segL ≤ segR ∧ segR ≤ min xR (T.xs j.succ) ∧
      ∀ x, max xL (T.xs j.castSucc) ≤ x → x ≤ min xR (T.xs j.succ) →
        (y ≤ T.edgeLinear j x ↔ segL ≤ x ∧ x ≤ segR)) := by
  set eL := max xL (T.xs j.castSucc)
  set eR := min xR (T.xs j.succ)
  set uL := T.edgeLinear j eL
  set uR := T.edgeLinear j eR
  -- Affine interpolation identity for `T.edgeLinear j` on `[eL, eR]`:
  have hlin : ∀ x, eL < eR →
      T.edgeLinear j x = uL + (uR - uL) * ((x - eL) / (eR - eL)) := by
    intro x hlt
    have hdx : T.xs j.succ - T.xs j.castSucc ≠ 0 :=
      (sub_pos.mpr (T.hxs j.castSucc_lt_succ)).ne'
    have hde : eR - eL ≠ 0 := (sub_pos.mpr hlt).ne'
    simp only [uL, uR, Terrain.edgeLinear_eq_formula]
    field_simp [hdx, hde]; ring
  constructor
  · intro hnone x hx1 hx2
    have hle : eL ≤ eR := hx1.trans hx2
    unfold edgeAboveSeg at hnone
    dsimp only at hnone
    split_ifs at hnone with hle' h1 h2 h2'
    · rcases eq_or_lt_of_le hle with heq | hlt
      · have hx_eq : x = eL := le_antisymm (hx2.trans heq.symm.le) hx1
        rw [hx_eq]; exact not_le.mp h1
      · rw [hlin x hlt]
        let r : ℝ := (x - eL) / (eR - eL)
        have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hlt).le
        have hr1 : r ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        have h1' : uL < y := not_le.mp h1
        have h2' : uR < y := not_le.mp h2'
        have hEq : uL + (uR - uL) * r = (1 - r) * uL + r * uR := by ring
        change uL + (uR - uL) * r < y
        rw [hEq]
        rcases eq_or_lt_of_le hr0 with hr0' | hr0'
        · rw [← hr0']; linarith
        · have h_pos : 0 < r * (y - uR) := mul_pos hr0' (sub_pos.mpr h2')
          have h_nn : 0 ≤ (1 - r) * (y - uL) :=
            mul_nonneg (sub_nonneg.mpr hr1) (sub_pos.mpr h1').le
          linarith
    · exact (hle' hle).elim
  · intro segL segR hsome
    unfold edgeAboveSeg at hsome
    dsimp only at hsome
    split_ifs at hsome with hle h1 h2 h2'
    · injection hsome with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      refine ⟨le_refl _, hle, le_refl _, fun x hx1 hx2 ↦ ⟨fun _ ↦ ⟨hx1, hx2⟩, fun _ ↦ ?_⟩⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · have : x = eL := le_antisymm (hx2.trans heq.symm.le) hx1
        rw [this]; exact h1
      · rw [hlin x hlt]
        let r : ℝ := (x - eL) / (eR - eL)
        have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hlt).le
        have hr1 : r ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
        have hEq : uL + (uR - uL) * r = (1 - r) * uL + r * uR := by ring
        change y ≤ uL + (uR - uL) * r
        rw [hEq]; nlinarith
    · push Not at h2
      injection hsome with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hlt : eL < eR := lt_of_le_of_ne hle fun heq ↦ by
        have : uL = uR := by simp only [uL, uR, heq]
        linarith
      have hu_pos : 0 < uL - uR := by linarith
      have hde_pos : 0 < eR - eL := sub_pos.mpr hlt
      have hseg_ge : eL ≤ eL + (uL - y) * (eR - eL) / (uL - uR) := by
        have := div_nonneg (mul_nonneg (sub_nonneg.mpr h1) hde_pos.le) hu_pos.le
        linarith
      have hseg_le : eL + (uL - y) * (eR - eL) / (uL - uR) ≤ eR := by
        have hfrac : (uL - y) * (eR - eL) / (uL - uR) ≤ eR - eL := by
          rw [div_le_iff₀ hu_pos]; nlinarith
        linarith
      refine ⟨le_refl _, hseg_ge, hseg_le, fun x hx1 hx2 ↦ ?_⟩
      rw [hlin x hlt]
      constructor
      · intro hy
        refine ⟨hx1, ?_⟩
        have hmul : (uL - uR) * (x - eL) ≤ (uL - y) * (eR - eL) := by
          have hsub : (uL - uR) * ((x - eL) / (eR - eL)) ≤ uL - y := by linarith
          have := mul_le_mul_of_nonneg_right hsub hde_pos.le
          have hEq : (uL - uR) * ((x - eL) / (eR - eL)) * (eR - eL) =
              (uL - uR) * (x - eL) := by field_simp [hde_pos.ne']
          linarith
        have hdiv : x - eL ≤ (uL - y) * (eR - eL) / (uL - uR) := by
          rw [le_div_iff₀ hu_pos]; linarith
        linarith
      · rintro ⟨_, hxr⟩
        have hmul : (uL - uR) * (x - eL) ≤ (uL - y) * (eR - eL) := by
          have h1' : x - eL ≤ (uL - y) * (eR - eL) / (uL - uR) := by linarith
          rw [le_div_iff₀ hu_pos] at h1'; linarith
        have hdiv : (uL - uR) * ((x - eL) / (eR - eL)) ≤ uL - y := by
          rw [← mul_div_assoc, div_le_iff₀ hde_pos]; exact hmul
        linarith
    · push Not at h1
      injection hsome with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hlt : eL < eR := lt_of_le_of_ne hle fun heq ↦ by
        have : uL = uR := by simp only [uL, uR, heq]
        linarith
      have hu_pos : 0 < uR - uL := by linarith
      have hde_pos : 0 < eR - eL := sub_pos.mpr hlt
      have hseg_ge : eL ≤ eL + (y - uL) * (eR - eL) / (uR - uL) := by
        have := div_nonneg (mul_nonneg (sub_pos.mpr h1).le hde_pos.le) hu_pos.le
        linarith
      have hseg_le : eL + (y - uL) * (eR - eL) / (uR - uL) ≤ eR := by
        have hfrac : (y - uL) * (eR - eL) / (uR - uL) ≤ eR - eL := by
          rw [div_le_iff₀ hu_pos]; nlinarith
        linarith
      refine ⟨hseg_ge, hseg_le, le_refl _, fun x hx1 hx2 ↦ ?_⟩
      rw [hlin x hlt]
      constructor
      · intro hy
        refine ⟨?_, hx2⟩
        have hmul : (y - uL) * (eR - eL) ≤ (uR - uL) * (x - eL) := by
          have hsub : y - uL ≤ (uR - uL) * ((x - eL) / (eR - eL)) := by linarith
          have := mul_le_mul_of_nonneg_right hsub hde_pos.le
          have hEq : (uR - uL) * ((x - eL) / (eR - eL)) * (eR - eL) =
              (uR - uL) * (x - eL) := by field_simp [hde_pos.ne']
          linarith
        have hdiv : (y - uL) * (eR - eL) / (uR - uL) ≤ x - eL := by
          rw [div_le_iff₀ hu_pos]; linarith
        linarith
      · rintro ⟨hxl, _⟩
        have hmul : (y - uL) * (eR - eL) ≤ (uR - uL) * (x - eL) := by
          have h1' : (y - uL) * (eR - eL) / (uR - uL) ≤ x - eL := by linarith
          rw [div_le_iff₀ hu_pos] at h1'; linarith
        have hdiv : y - uL ≤ (uR - uL) * ((x - eL) / (eR - eL)) := by
          rw [← mul_div_assoc, le_div_iff₀ hde_pos]; exact hmul
        linarith

/-- Merge one edge subinterval into an accumulator `(flushed, active)` (stored in reverse order
for `O(1)` cons). -/
@[expose] noncomputable def mergeEdgeSeg (acc : List (ℝ × ℝ) × Option (ℝ × ℝ))
    (seg : Option (ℝ × ℝ)) : List (ℝ × ℝ) × Option (ℝ × ℝ) :=
  match seg, acc.2 with
  | none, _ => acc
  | some (sL, sR), none => (acc.1, some (sL, sR))
  | some (sL, sR), some (cA, cB) =>
      if cB = sL then (acc.1, some (cA, sR))
      else ((cA, cB) :: acc.1, some (sL, sR))

@[simp] theorem mergeEdgeSeg_none (acc : List (ℝ × ℝ) × Option (ℝ × ℝ)) :
    mergeEdgeSeg acc none = acc := rfl

@[simp] theorem mergeEdgeSeg_some_none {acc : List (ℝ × ℝ) × Option (ℝ × ℝ)} (h : acc.2 = none)
    (sL sR : ℝ) :
    mergeEdgeSeg acc (some (sL, sR)) = (acc.1, some (sL, sR)) := by
  rcases acc with ⟨fl, opt⟩; simp only at h; subst h; rfl

theorem mergeEdgeSeg_some_some {acc : List (ℝ × ℝ) × Option (ℝ × ℝ)} {cA cB : ℝ}
    (h : acc.2 = some (cA, cB)) (sL sR : ℝ) :
    mergeEdgeSeg acc (some (sL, sR)) =
      if cB = sL then (acc.1, some (cA, sR)) else ((cA, cB) :: acc.1, some (sL, sR)) := by
  rcases acc with ⟨fl, opt⟩; simp only at h; subst h; rfl

/-- Exact functional specification of the edge-by-edge horizontal maximal-interval sweep across
edges `0..k-1`. -/
@[expose] noncomputable def horizSweepLoop (T : Terrain) (y xL xR : ℝ) :
    (k : ℕ) → k ≤ T.m → List (ℝ × ℝ) × Option (ℝ × ℝ)
  | 0, _ => ([], none)
  | k + 1, hk =>
      mergeEdgeSeg (horizSweepLoop T y xL xR k (by omega))
        (edgeAboveSeg T y xL xR ⟨k, hk⟩)

@[simp] theorem horizSweepLoop_zero (T : Terrain) (y xL xR : ℝ) (h : 0 ≤ T.m) :
    horizSweepLoop T y xL xR 0 h = ([], none) := rfl

@[simp] theorem horizSweepLoop_succ (T : Terrain) (y xL xR : ℝ) (k : ℕ) (hk : k + 1 ≤ T.m) :
    horizSweepLoop T y xL xR (k + 1) hk =
      mergeEdgeSeg (horizSweepLoop T y xL xR k (by omega))
        (edgeAboveSeg T y xL xR ⟨k, hk⟩) := rfl

/-- Complete ordered list of all maximal terrain intervals on `[xL, xR] × {y}`. -/
@[expose] noncomputable def horizMaxIntervals (T : Terrain) (y xL xR : ℝ) : List (ℝ × ℝ) :=
  if y < 0 ∨ xR < T.leftX ∨ T.rightX < xL then []
  else
    let res := horizSweepLoop T y (max xL T.leftX) (min xR T.rightX) T.m (le_refl _)
    match res.2 with
    | none => res.1.reverse
    | some p => (p :: res.1).reverse

/-- Exact list representation `L` of an accumulator `(flushed, active)` in left-to-right order. -/
@[expose] def accToList (acc : List (ℝ × ℝ) × Option (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (match acc.2 with | none => acc.1 | some p => p :: acc.1).reverse

@[simp] theorem accToList_none (flushed : List (ℝ × ℝ)) :
    accToList (flushed, none) = flushed.reverse := rfl

@[simp] theorem accToList_some (flushed : List (ℝ × ℝ)) (p : ℝ × ℝ) :
    accToList (flushed, some p) = (p :: flushed).reverse := rfl

/-- `horizMaxIntervals` vanishes outside the terrain bounding box. -/
theorem horizMaxIntervals_of_out (T : Terrain) {y xL xR : ℝ}
    (h : y < 0 ∨ xR < T.leftX ∨ T.rightX < xL) :
    horizMaxIntervals T y xL xR = [] := by
  simp [horizMaxIntervals, h]

/-- Inside the terrain bounding box, `horizMaxIntervals` equals `accToList` of the sweep loop. -/
theorem horizMaxIntervals_of_in (T : Terrain) {y xL xR : ℝ}
    (h : ¬ (y < 0 ∨ xR < T.leftX ∨ T.rightX < xL)) :
    horizMaxIntervals T y xL xR =
      accToList (horizSweepLoop T y (max xL T.leftX) (min xR T.rightX) T.m (le_refl _)) := by
  simp only [horizMaxIntervals, h, ↓reduceIte, accToList]
  cases (horizSweepLoop T y (max xL T.leftX) (min xR T.rightX) T.m (le_refl _)).2 <;> rfl

/-- Helper invariant predicate for `horizSweepLoop`. -/
private def SweepInv (T : Terrain) (y xL xR bound : ℝ) (k : ℕ) (L : List (ℝ × ℝ)) : Prop :=
  L.length ≤ k ∧
  (∀ i (hi : i < L.length), xL ≤ (L[i]'hi).1 ∧ (L[i]'hi).1 ≤ (L[i]'hi).2 ∧
    (L[i]'hi).2 ≤ bound) ∧
  (∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).2 < (L[i + 1]'hi).1) ∧
  (∀ x, (∃ j : Fin T.m, j.val < k ∧ max xL (T.xs j.castSucc) ≤ x ∧ x ≤ min xR (T.xs j.succ)) →
    (y ≤ T.upperEnv x ↔ ∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2)) ∧
  (∀ p ∈ L, ∀ x, p.1 ≤ x → x ≤ p.2 → y ≤ T.upperEnv x) ∧
  (∀ i (hi : i + 1 < L.length),
    ∃ z, (L[i]'(by omega)).2 < z ∧ z < (L[i + 1]'hi).1 ∧ T.upperEnv z < y)

/-- Helper specification predicate for `horizMaxIntervals`. -/
private def MaxIntSpec (T : Terrain) (s : CellSide) (L : List (ℝ × ℝ)) : Prop :=
  L.length ≤ T.m ∧
  (∀ i (hi : i < L.length), s.lo ≤ (L[i]'hi).1 ∧ (L[i]'hi).1 ≤ (L[i]'hi).2 ∧
    (L[i]'hi).2 ≤ s.hi) ∧
  (∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).2 < (L[i + 1]'hi).1) ∧
  (∀ a b, (a, b) ∈ L ↔ IsMaximalTerrainInterval T s a b)

/-- Prefix invariant of `horizSweepLoop` over the first `k` terrain edges. -/
theorem horizSweepLoop_invariant (T : Terrain) (y xL xR : ℝ)
    (hL : T.leftX ≤ xL) (hR : xR ≤ T.rightX)
    (k : ℕ) (hk : k ≤ T.m) :
    let res := horizSweepLoop T y xL xR k hk
    let L := accToList res
    let bound := min xR (T.xs ⟨k, by omega⟩)
    L.length ≤ k ∧
    (∀ i (hi : i < L.length), xL ≤ (L[i]'hi).1 ∧ (L[i]'hi).1 ≤ (L[i]'hi).2 ∧
      (L[i]'hi).2 ≤ bound) ∧
    (∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).2 < (L[i + 1]'hi).1) ∧
    (∀ x, (∃ j : Fin T.m, j.val < k ∧ max xL (T.xs j.castSucc) ≤ x ∧ x ≤ min xR (T.xs j.succ)) →
      (y ≤ T.upperEnv x ↔ ∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2)) ∧
    (∀ p ∈ L, ∀ x, p.1 ≤ x → x ≤ p.2 → y ≤ T.upperEnv x) ∧
    (∀ i (hi : i + 1 < L.length),
      ∃ z, (L[i]'(by omega)).2 < z ∧ z < (L[i + 1]'hi).1 ∧ T.upperEnv z < y) := by
  change SweepInv T y xL xR (min xR (T.xs ⟨k, by omega⟩)) k
    (accToList (horizSweepLoop T y xL xR k hk))
  induction k with
  | zero =>
    unfold SweepInv
    simp only [horizSweepLoop, accToList, List.reverse_nil, List.length_nil]
    refine ⟨le_refl _, fun _ hi ↦ by omega, fun _ hi ↦ by omega, ?_, ?_, fun _ hi ↦ by omega⟩
    · intro _ ⟨j, hj, _⟩; omega
    · intro _ hp; simp at hp
  | succ k ih =>
    obtain ⟨hlen, hbnd, hsep, hcov, hall, hgap⟩ := ih (by omega)
    set prev := horizSweepLoop T y xL xR k (by omega) with hprev_def
    set L0 := accToList prev with hL0_def
    set bound0 := min xR (T.xs ⟨k, by omega⟩) with hbd0_def
    set bound1 := min xR (T.xs ⟨k + 1, by omega⟩) with hbd1_def
    let j0 : Fin T.m := ⟨k, hk⟩
    have hxs_lt : T.xs j0.castSucc < T.xs j0.succ := T.hxs j0.castSucc_lt_succ
    have hbd_le : bound0 ≤ bound1 := min_le_min_left xR hxs_lt.le
    have hstep_eq : horizSweepLoop T y xL xR (k + 1) hk =
        mergeEdgeSeg prev (edgeAboveSeg T y xL xR j0) := rfl
    have hEdge := edgeAboveSeg_spec T y xL xR j0
    have hupper_j0 : ∀ x, max xL (T.xs j0.castSucc) ≤ x → x ≤ min xR (T.xs j0.succ) →
        T.upperEnv x = T.edgeLinear j0 x := fun x hx1 hx2 ↦
      T.upperEnv_eq_edgeLinear j0 ((le_max_right _ _).trans hx1) (hx2.trans (min_le_right _ _))
    cases hseg : edgeAboveSeg T y xL xR j0 with
    | none =>
      have hL1 : accToList (horizSweepLoop T y xL xR (k + 1) hk) = L0 := by
        rw [hstep_eq, hseg]; rfl
      rw [hL1]; unfold SweepInv
      refine ⟨by omega, fun i hi ↦ ⟨(hbnd i hi).1, (hbnd i hi).2.1, (hbnd i hi).2.2.trans hbd_le⟩,
        hsep, ?_, hall, hgap⟩
      intro x ⟨j, hj, hxj1, hxj2⟩
      by_cases hjk : j.val < k
      · exact hcov x ⟨j, hjk, hxj1, hxj2⟩
      · have hjeq : j = j0 := Fin.ext (by change j.val = k; omega)
        subst hjeq
        have hlt_y : T.upperEnv x < y := by
          rw [hupper_j0 x hxj1 hxj2]; exact hEdge.1 hseg x hxj1 hxj2
        constructor
        · intro hy; linarith
        · rintro ⟨p, hp, hx1, hx2⟩; linarith [hall p hp x hx1 hx2]
    | some seg =>
      rcases seg with ⟨sL, sR⟩
      obtain ⟨hsL_ge, hsLR, hsR_le, hs_iff⟩ := hEdge.2 sL sR hseg
      have hsL_xL : xL ≤ sL := (le_max_left _ _).trans hsL_ge
      have hsL_bd0 : bound0 ≤ sL := (min_le_right _ _).trans ((le_max_right _ _).trans hsL_ge)
      have hsR_bd1 : sR ≤ bound1 := hsR_le
      have hs_all : ∀ x, sL ≤ x → x ≤ sR → y ≤ T.upperEnv x := by
        intro x hx1 hx2
        have he1 : max xL (T.xs j0.castSucc) ≤ x := hsL_ge.trans hx1
        have he2 : x ≤ min xR (T.xs j0.succ) := hx2.trans hsR_le
        rw [hupper_j0 x he1 he2]
        exact (hs_iff x he1 he2).mpr ⟨hx1, hx2⟩
      -- Analyze `prev.2`: either `none` (so `L0 = []` or `prev.1` only), or `some (cA, cB)`.
      cases hact : prev.2 with
      | none =>
        have hL0_eq : L0 = prev.1.reverse := by simp [hL0_def, accToList, hact]
        have hL1_eq : accToList (horizSweepLoop T y xL xR (k + 1) hk) = L0 ++ [(sL, sR)] := by
          rw [hstep_eq, hseg]; simp [mergeEdgeSeg, accToList, hact, hL0_eq]
        -- Note: if `prev.2 = none`, then `prev.1 = []` (Wait: prove `prev.2 = none → prev.1 = []`!)
        have hprev_nil : prev.1 = [] := by
          have hnil : ∀ (n : ℕ) (hn : n ≤ T.m),
              (horizSweepLoop T y xL xR n hn).2 = none →
              (horizSweepLoop T y xL xR n hn).1 = [] := by
            intro n; induction n with
            | zero => intro _ _; rfl
            | succ n ihn =>
              intro hn h2
              dsimp only [horizSweepLoop, mergeEdgeSeg] at h2 ⊢
              cases he : edgeAboveSeg T y xL xR ⟨n, hn⟩ with
              | none =>
                simp only [he] at h2 ⊢
                exact ihn (by omega) h2
              | some p =>
                rcases p with ⟨a, b⟩
                cases h2' : (horizSweepLoop T y xL xR n (by omega)).2 with
                | none => simp [he, h2'] at h2
                | some q => rcases q with ⟨u, v⟩; simp only [he, h2'] at h2; split_ifs at h2
          exact hnil k (by omega) hact
        have hL0_nil : L0 = [] := by simp [hL0_eq, hprev_nil]
        rw [hL1_eq, hL0_nil, List.nil_append]; unfold SweepInv
        refine ⟨by simp, fun i hi ↦ ?_, fun _ hi ↦ by simp at hi, ?_, ?_,
          fun _ hi ↦ by simp at hi⟩
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨hsL_xL, hsLR, hsR_bd1⟩
        · intro x ⟨j, hj, hxj1, hxj2⟩
          by_cases hjk : j.val < k
          · have hc := hcov x ⟨j, hjk, hxj1, hxj2⟩
            rw [hL0_nil] at hc
            simp only [List.not_mem_nil, false_and, exists_false, iff_false, not_le] at hc
            constructor
            · intro hy; linarith
            · rintro ⟨p, hp, hx1, hx2⟩
              simp only [List.mem_singleton] at hp; subst hp
              linarith [hs_all x hx1 hx2]
          · have hjeq : j = j0 := Fin.ext (by change j.val = k; omega)
            subst hjeq
            rw [hupper_j0 x hxj1 hxj2, hs_iff x hxj1 hxj2]
            simp
        · intro p hp x hx1 hx2
          simp only [List.mem_singleton] at hp; subst hp
          exact hs_all x hx1 hx2
      | some act =>
        rcases act with ⟨cA, cB⟩
        have hL0_eq : L0 = prev.1.reverse ++ [(cA, cB)] := by
          simp [hL0_def, accToList, hact]
        have hL0_len : L0.length = prev.1.reverse.length + 1 := by simp [hL0_eq]
        have hc_idx : L0.length - 1 < L0.length := by rw [hL0_len]; omega
        have hc_get : L0[L0.length - 1]'hc_idx = (cA, cB) := by
          simp [hL0_eq]
        have hc_bnd : xL ≤ cA ∧ cA ≤ cB ∧ cB ≤ bound0 := by
          simpa [hc_get] using hbnd (L0.length - 1) hc_idx
        by_cases hmerge : cB = sL
        · -- Contiguous merge: replace `(cA, cB)` at end of `L0` with `(cA, sR)`.
          have hL1_eq : accToList (horizSweepLoop T y xL xR (k + 1) hk) =
              prev.1.reverse ++ [(cA, sR)] := by
            rw [hstep_eq, hseg]; simp [mergeEdgeSeg, accToList, hact, hmerge]
          have hlen_eq : (prev.1.reverse ++ [(cA, sR)]).length = L0.length := by
            simp [hL0_len]
          rw [hL1_eq]; unfold SweepInv
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hlast : i < prev.1.reverse.length
            · have hi0 : i < L0.length := by omega
              have hget : (prev.1.reverse ++ [(cA, sR)])[i]'hi = L0[i]'hi0 := by
                simp [hL0_eq, List.getElem_append_left hlast]
              rw [hget]
              exact ⟨(hbnd i hi0).1, (hbnd i hi0).2.1, (hbnd i hi0).2.2.trans hbd_le⟩
            · have heq : i = prev.1.reverse.length := by
                simp only [List.length_append, List.length_singleton] at hi; omega
              subst heq
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨hc_bnd.1, hc_bnd.2.1.trans (hmerge.le.trans hsLR), hsR_bd1⟩
          · intro i hi
            have hi0 : i + 1 < L0.length := by omega
            have h1 : (prev.1.reverse ++ [(cA, sR)])[i]'(by omega) = L0[i]'(by omega) := by
              have hlt : i < prev.1.reverse.length := by simp at hi; omega
              simp [hL0_eq, List.getElem_append_left hlt]
            have h2 : ((prev.1.reverse ++ [(cA, sR)])[i + 1]'hi).1 = (L0[i + 1]'hi0).1 := by
              by_cases hlt : i + 1 < prev.1.reverse.length
              · simp [hL0_eq, List.getElem_append_left hlt]
              · have heq : i + 1 = prev.1.reverse.length := by simp at hi; omega
                simp [hL0_eq, heq, List.getElem_append_right]
            rw [h1, h2]; exact hsep i hi0
          · intro x ⟨j, hj, hxj1, hxj2⟩
            by_cases hjk : j.val < k
            · rw [hcov x ⟨j, hjk, hxj1, hxj2⟩]
              have hx_bd0 : x ≤ bound0 := by
                refine le_min (hxj2.trans (min_le_left _ _)) ?_
                have hjs : j.succ ≤ ⟨k, by omega⟩ := by
                  change j.val + 1 ≤ k; omega
                exact (hxj2.trans (min_le_right _ _)).trans (T.hxs.monotone hjs)
              constructor
              · rintro ⟨p, hp, hx1, hx2⟩
                rw [hL0_eq, List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact ⟨p, List.mem_append_left _ hp, hx1, hx2⟩
                · exact ⟨(cA, sR), List.mem_append_right _ (List.mem_singleton.mpr rfl),
                    hx1, hx2.trans (hmerge.le.trans hsLR)⟩
              · rintro ⟨p, hp, hx1, hx2⟩
                rw [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact ⟨p, by rw [hL0_eq]; exact List.mem_append_left _ hp, hx1, hx2⟩
                · have hmem_cB : (cA, cB) ∈ L0 := by
                    rw [hL0_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                  exact ⟨(cA, cB), hmem_cB, hx1, hx_bd0.trans (hsL_bd0.trans hmerge.symm.le)⟩
            · have hjeq : j = j0 := Fin.ext (by change j.val = k; omega)
              subst hjeq
              rw [hupper_j0 x hxj1 hxj2, hs_iff x hxj1 hxj2]
              have hx_ge_bd0 : bound0 ≤ x :=
                (min_le_right _ _).trans ((le_max_right _ _).trans hxj1)
              constructor
              · rintro ⟨hx1, hx2⟩
                exact ⟨(cA, sR), List.mem_append_right _ (List.mem_singleton.mpr rfl),
                  hc_bnd.2.1.trans (hmerge.le.trans hx1), hx2⟩
              · rintro ⟨p, hp, hx1, hx2⟩
                rw [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
                  have hlt : idx < prev.1.reverse.length := hidx
                  have hsep_c : (L0[idx]'(by omega)).2 < (L0[L0.length - 1]'hc_idx).1 := by
                    have hmono : ∀ a b, (ha : a < b) → (hb : b < L0.length) →
                        (L0[a]'(by omega)).2 < (L0[b]'hb).1 := by
                      intro a b hab hb
                      induction b with
                      | zero => omega
                      | succ b ihb =>
                        by_cases hEq : a = b
                        · subst hEq; exact hsep a hb
                        · exact (ihb (by omega) (by omega)).trans
                            ((hbnd b (by omega)).2.1.trans_lt (hsep b hb))
                    exact hmono idx (L0.length - 1) (by omega) hc_idx
                  have hp_eq : p = L0[idx]'(by omega) := by
                    rw [← hget]; simp [hL0_eq, List.getElem_append_left hlt]
                  rw [hc_get, ← hp_eq] at hsep_c
                  linarith [hc_bnd.2.1, hc_bnd.2.2]
                · exact ⟨hmerge ▸ hc_bnd.2.2.trans hx_ge_bd0, hx2⟩
          · intro p hp x hx1 hx2
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hall p (by rw [hL0_eq]; exact List.mem_append_left _ hp) x hx1 hx2
            · by_cases hxc : x ≤ cB
              · have hmem_cB : (cA, cB) ∈ L0 := by
                  rw [hL0_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                exact hall (cA, cB) hmem_cB x hx1 hxc
              · push Not at hxc
                exact hs_all x (hmerge ▸ hxc.le) hx2
          · intro i hi
            have hi0 : i + 1 < L0.length := by omega
            have h1 : (prev.1.reverse ++ [(cA, sR)])[i]'(by omega) = L0[i]'(by omega) := by
              have hlt : i < prev.1.reverse.length := by simp at hi; omega
              simp [hL0_eq, List.getElem_append_left hlt]
            have h2 : ((prev.1.reverse ++ [(cA, sR)])[i + 1]'hi).1 = (L0[i + 1]'hi0).1 := by
              by_cases hlt : i + 1 < prev.1.reverse.length
              · simp [hL0_eq, List.getElem_append_left hlt]
              · have heq : i + 1 = prev.1.reverse.length := by simp at hi; omega
                simp [hL0_eq, heq, List.getElem_append_right]
            rw [h1, h2]; exact hgap i hi0
        · -- Disjoint new interval: flush `(cA, cB)` and start `(sL, sR)`.
          have hcB_lt_sL : cB < sL := lt_of_le_of_ne (hc_bnd.2.2.trans hsL_bd0) hmerge
          have hL1_eq : accToList (horizSweepLoop T y xL xR (k + 1) hk) = L0 ++ [(sL, sR)] := by
            rw [hstep_eq, hseg]; simp [mergeEdgeSeg, accToList, hact, hmerge, hL0_eq]
          -- Show there is `z ∈ (cB, sL)` with `T.upperEnv z < y`!
          have hgap_new : ∃ z, cB < z ∧ z < sL ∧ T.upperEnv z < y := by
            by_cases hlt_k : cB < T.xs j0.castSucc
            · -- Pick `z = (cB + T.xs j0.castSucc) / 2`! Wait: check `xL ≤ z ≤ T.xs j0.castSucc`!
              let z := (cB + T.xs j0.castSucc) / 2
              have hz1 : cB < z := by dsimp only [z]; linarith
              have hz2 : z < T.xs j0.castSucc := by dsimp only [z]; linarith
              have hz_sL : z < sL := hz2.trans_le ((le_max_right _ _).trans hsL_ge)
              have hz_xL : xL ≤ z := hc_bnd.1.trans (hc_bnd.2.1.trans hz1.le)
              have hz_xR : z ≤ xR := hz_sL.le.trans (hsLR.trans (hsR_le.trans (min_le_left _ _)))
              have hz_reg_x : T.leftX ≤ z ∧ z ≤ T.rightX := ⟨hL.trans hz_xL, hz_xR.trans hR⟩
              obtain ⟨jz, hjz1, hjz2⟩ := T.exists_edge_containing hz_reg_x.1 hz_reg_x.2
              have hjz_lt_k : jz.val < k := by
                by_contra hge; push Not at hge
                have : j0.castSucc ≤ jz.castSucc := by
                  change k ≤ jz.val; omega
                linarith [T.hxs.monotone this]
              have hnot_y : ¬ (y ≤ T.upperEnv z) := by
                intro hy
                obtain ⟨p, hp, hpx1, hpx2⟩ :=
                  (hcov z ⟨jz, hjz_lt_k, max_le hz_xL hjz1, le_min hz_xR hjz2⟩).mp hy
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
                have hp_le_cB : p.2 ≤ cB := by
                  have hmono : ∀ a b, (hab : a ≤ b) → (hb : b < L0.length) →
                      (L0[a]'(by omega)).2 ≤ (L0[b]'hb).2 := by
                    intro a b hab hb
                    induction b with
                    | zero =>
                      have : a = 0 := by omega
                      subst this; exact le_refl _
                    | succ b ihb =>
                      rcases eq_or_lt_of_le hab with rfl | hlt
                      · exact le_refl _
                      · exact (ihb (by omega) (by omega)).trans
                          ((hsep b hb).le.trans (hbnd (b + 1) hb).2.1)
                  have := hmono idx (L0.length - 1) (by omega) hc_idx
                  rw [hget, hc_get] at this; exact this
                linarith
              exact ⟨z, hz1, hz_sL, not_le.mp hnot_y⟩
            · push Not at hlt_k
              have hcB_eq : cB = T.xs j0.castSucc :=
                le_antisymm (hc_bnd.2.2.trans (min_le_right _ _)) hlt_k
              have heL_eq : max xL (T.xs j0.castSucc) = cB :=
                max_eq_right (hc_bnd.1.trans (hc_bnd.2.1.trans hcB_eq.le)) |>.trans hcB_eq.symm
              have hmem_cB : (cA, cB) ∈ L0 := by
                rw [hL0_eq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              have hy_cB : y ≤ T.upperEnv cB :=
                hall (cA, cB) hmem_cB cB hc_bnd.2.1 (le_refl cB)
              have hcB_le_eR : cB ≤ min xR (T.xs j0.succ) :=
                hcB_lt_sL.le.trans (hsLR.trans hsR_le)
              rw [hupper_j0 cB heL_eq.le hcB_le_eR, hs_iff cB heL_eq.le hcB_le_eR] at hy_cB
              linarith [hy_cB.1]
          rw [hL1_eq]; unfold SweepInv
          refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hlt : i < L0.length
            · rw [List.getElem_append_left hlt]
              exact ⟨(hbnd i hlt).1, (hbnd i hlt).2.1, (hbnd i hlt).2.2.trans hbd_le⟩
            · have heq : i = L0.length := by simp at hi; omega
              subst heq
              simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                List.getElem_cons_zero]
              exact ⟨hsL_xL, hsLR, hsR_bd1⟩
          · intro i hi
            by_cases hlt : i + 1 < L0.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hsep i hlt
            · have heq : i + 1 = L0.length := by simp at hi; omega
              have hi_eq : i = L0.length - 1 := by omega
              rw [List.getElem_append_left (by omega),
                List.getElem_append_right (by omega)]
              simp only [heq, Nat.sub_self, List.getElem_cons_zero]
              have hget : L0[i]'(by omega) = (cA, cB) := by
                simpa [hi_eq] using hc_get
              rw [hget]; exact hcB_lt_sL
          · intro x ⟨j, hj, hxj1, hxj2⟩
            by_cases hjk : j.val < k
            · rw [hcov x ⟨j, hjk, hxj1, hxj2⟩]
              have hx_bd0 : x ≤ bound0 := by
                refine le_min (hxj2.trans (min_le_left _ _)) ?_
                have hjs : j.succ ≤ ⟨k, by omega⟩ := by change j.val + 1 ≤ k; omega
                exact (hxj2.trans (min_le_right _ _)).trans (T.hxs.monotone hjs)
              constructor
              · rintro ⟨p, hp, hx1, hx2⟩; exact ⟨p, List.mem_append_left _ hp, hx1, hx2⟩
              · rintro ⟨p, hp, hx1, hx2⟩
                rw [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · exact ⟨p, hp, hx1, hx2⟩
                · -- `x ≤ bound0 ≤ sL ≤ x`, so `x = sL = bound0 = T.xs k`!
                  have hxeq : x = sL := le_antisymm (hx_bd0.trans hsL_bd0) hx1
                  have : y ≤ T.upperEnv x := hs_all x hx1 hx2
                  exact (hcov x ⟨j, hjk, hxj1, hxj2⟩).mp this
            · have hjeq : j = j0 := Fin.ext (by change j.val = k; omega)
              subst hjeq
              rw [hupper_j0 x hxj1 hxj2, hs_iff x hxj1 hxj2]
              have hx_ge_bd0 : bound0 ≤ x :=
                (min_le_right _ _).trans ((le_max_right _ _).trans hxj1)
              constructor
              · rintro ⟨hx1, hx2⟩
                exact ⟨(sL, sR), List.mem_append_right _ (List.mem_singleton.mpr rfl), hx1, hx2⟩
              · rintro ⟨p, hp, hx1, hx2⟩
                rw [List.mem_append, List.mem_singleton] at hp
                rcases hp with hp | rfl
                · -- `p ∈ L0`, so `p.2 ≤ cB < sL`, forcing `x = cB = bound0`.
                  have hmono : ∀ a b, (hab : a ≤ b) → (hb : b < L0.length) →
                      (L0[a]'(by omega)).2 ≤ (L0[b]'hb).2 := by
                    intro a b hab hb
                    induction b with
                    | zero =>
                      have : a = 0 := by omega
                      subst this; exact le_refl _
                    | succ b ihb =>
                      rcases eq_or_lt_of_le hab with rfl | hlt
                      · exact le_refl _
                      · exact (ihb (by omega) (by omega)).trans
                          ((hsep b hb).le.trans (hbnd (b + 1) hb).2.1)
                  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
                  have hp_le_cB : p.2 ≤ cB := by
                    have := hmono idx (L0.length - 1) (by omega) hc_idx
                    rw [hget, hc_get] at this; exact this
                  have hxeq : x = cB :=
                    le_antisymm (hx2.trans hp_le_cB) (hc_bnd.2.2.trans hx_ge_bd0)
                  have hyx : y ≤ T.upperEnv x := hall p hp x hx1 hx2
                  rw [hupper_j0 x hxj1 hxj2, hs_iff x hxj1 hxj2] at hyx
                  exact hyx
                · exact ⟨hx1, hx2⟩
          · intro p hp x hx1 hx2
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hall p hp x hx1 hx2
            · exact hs_all x hx1 hx2
          · intro i hi
            by_cases hlt : i + 1 < L0.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hgap i hlt
            · have heq : i + 1 = L0.length := by simp at hi; omega
              have hi_eq : i = L0.length - 1 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp only [heq, Nat.sub_self, List.getElem_cons_zero]
              have hget : L0[i]'(by omega) = (cA, cB) := by simpa [hi_eq] using hc_get
              rw [hget]; exact hgap_new

/-- Complete specification of `horizMaxIntervals`: exact enumeration of all maximal terrain
intervals on a horizontal `CellSide`, in strictly increasing order, of length `≤ T.m`. -/
theorem horizMaxIntervals_spec (T : Terrain) (s : CellSide) (hh : s.isHoriz = true) :
    let L := horizMaxIntervals T s.coord s.lo s.hi
    L.length ≤ T.m ∧
    (∀ i (hi : i < L.length), s.lo ≤ (L[i]'hi).1 ∧ (L[i]'hi).1 ≤ (L[i]'hi).2 ∧
      (L[i]'hi).2 ≤ s.hi) ∧
    (∀ i (hi : i + 1 < L.length), (L[i]'(by omega)).2 < (L[i + 1]'hi).1) ∧
    (∀ a b, (a, b) ∈ L ↔ IsMaximalTerrainInterval T s a b) := by
  change MaxIntSpec T s (horizMaxIntervals T s.coord s.lo s.hi)
  have hpt : ∀ t, s.point t = mkPt t s.coord := fun t ↦ by simp [CellSide.point, hh]
  by_cases hemp : s.coord < 0 ∨ s.hi < T.leftX ∨ T.rightX < s.lo
  · have hL : horizMaxIntervals T s.coord s.lo s.hi = [] := by
      simp [horizMaxIntervals, hemp]
    rw [hL]; unfold MaxIntSpec
    refine ⟨Nat.zero_le _, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi, fun a b ↦ ?_⟩
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hlo, hab, hhi, hreg, _⟩
    have ha := hreg a ⟨le_refl a, hab⟩
    rw [hpt] at ha
    simp only [Terrain.mem_region_iff, mkPt_zero, mkPt_one] at ha
    rcases hemp with h1 | h2 | h3
    · linarith [ha.2.2.1]
    · linarith [ha.1]
    · linarith [ha.2.1]
  · push Not at hemp
    obtain ⟨hy0, hhiL, hloR⟩ := hemp
    let xL := max s.lo T.leftX
    let xR := min s.hi T.rightX
    have hL_ge : T.leftX ≤ xL := le_max_right _ _
    have hR_le : xR ≤ T.rightX := min_le_right _ _
    have hL_eq : horizMaxIntervals T s.coord s.lo s.hi =
        accToList (horizSweepLoop T s.coord xL xR T.m (le_refl _)) := by
      have hnot : ¬ (s.coord < 0 ∨ s.hi < T.leftX ∨ T.rightX < s.lo) := by
        push Not; exact ⟨hy0, hhiL, hloR⟩
      simp only [horizMaxIntervals, hnot, ↓reduceIte, accToList, xL, xR]
      cases (horizSweepLoop T s.coord (max s.lo T.leftX) (min s.hi T.rightX) T.m (le_refl _)).2 <;>
        rfl
    obtain ⟨hlen, hbnd, hsep, hcov, hall, hgap⟩ :=
      horizSweepLoop_invariant T s.coord xL xR hL_ge hR_le T.m (le_refl _)
    have hbd_eq : min xR (T.xs ⟨T.m, by omega⟩) = xR := min_eq_left hR_le
    rw [hL_eq]; unfold MaxIntSpec
    set L := accToList (horizSweepLoop T s.coord xL xR T.m (le_refl _))
    have hmono1 : ∀ u v, (huv : u ≤ v) → (hv : v < L.length) →
        (L[u]'(by omega)).1 ≤ (L[v]'hv).1 := by
      intro u v huv hv
      induction v with
      | zero =>
        have hu0 : u = 0 := by omega
        subst hu0; exact le_refl _
      | succ v ihv =>
        rcases eq_or_lt_of_le huv with rfl | hlt'
        · exact le_refl _
        · exact (ihv (by omega) (by omega)).trans ((hbnd v (by omega)).2.1.trans (hsep v hv).le)
    have hmono2 : ∀ u v, (huv : u ≤ v) → (hv : v < L.length) →
        (L[u]'(by omega)).2 ≤ (L[v]'hv).2 := by
      intro u v huv hv
      induction v with
      | zero =>
        have hu0 : u = 0 := by omega
        subst hu0; exact le_refl _
      | succ v ihv =>
        rcases eq_or_lt_of_le huv with rfl | hlt'
        · exact le_refl _
        · exact (ihv (by omega) (by omega)).trans ((hsep v hv).le.trans (hbnd (v + 1) hv).2.1)
    have hreg_iff : ∀ t, s.lo ≤ t → t ≤ s.hi →
        (s.point t ∈ T.region ↔ xL ≤ t ∧ t ≤ xR ∧ s.coord ≤ T.upperEnv t) := by
      intro t ht1 ht2
      rw [hpt]
      constructor
      · intro hr; exact ⟨max_le ht1 hr.1, le_min ht2 hr.2.1, hr.2.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨hL_ge.trans h1, h2.trans hR_le, hy0, h3⟩
    have hcov_all : ∀ x, xL ≤ x → x ≤ xR →
        (s.coord ≤ T.upperEnv x ↔ ∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) := by
      intro x hx1 hx2
      obtain ⟨j, hj1, hj2⟩ := T.exists_edge_containing (hL_ge.trans hx1) (hx2.trans hR_le)
      exact hcov x ⟨j, j.isLt, max_le hx1 hj1, le_min hx2 hj2⟩
    refine ⟨hlen, fun i hi ↦ ⟨(le_max_left _ _).trans (hbnd i hi).1, (hbnd i hi).2.1,
        (hbnd i hi).2.2.trans (hbd_eq.le.trans (min_le_left _ _))⟩, hsep, fun a b ↦ ?_⟩
    constructor
    · intro hmem
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
      have hab_bnd := hbnd idx hidx
      rw [hget, hbd_eq] at hab_bnd
      refine ⟨(le_max_left _ _).trans hab_bnd.1, hab_bnd.2.1,
        hab_bnd.2.2.trans (min_le_left _ _), fun t ht ↦ ?_,
        fun a' b' hlo' ha' hb' hhi' hreg' ↦ ?_⟩
      · rw [hreg_iff t ((le_max_left _ _).trans (hab_bnd.1.trans ht.1))
          ((ht.2.trans hab_bnd.2.2).trans (min_le_left _ _))]
        exact ⟨hab_bnd.1.trans ht.1, ht.2.trans hab_bnd.2.2, hall (a, b) hmem t ht.1 ht.2⟩
      · have ha'_reg := (hreg_iff a' hlo' (ha'.trans (hab_bnd.2.1.trans (hb'.trans hhi')))).mp
          (hreg' a' ⟨le_refl _, ha'.trans (hab_bnd.2.1.trans hb')⟩)
        have hb'_reg := (hreg_iff b' (hlo'.trans (ha'.trans (hab_bnd.2.1.trans hb'))) hhi').mp
          (hreg' b' ⟨ha'.trans (hab_bnd.2.1.trans hb'), le_refl _⟩)
        constructor
        · refine le_antisymm ha' ?_
          by_contra hlt; push Not at hlt
          have hlt_u : ∃ z ∈ Set.Icc a' a, T.upperEnv z < s.coord := by
            by_cases hidx0 : idx = 0
            · refine ⟨a', ⟨le_refl _, hlt.le⟩, ?_⟩
              by_contra hge; push Not at hge
              obtain ⟨p, hp, hp1, hp2⟩ := (hcov_all a' ha'_reg.1 ha'_reg.2.1).mp hge
              obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hp
              have hle_a : a ≤ p.1 := by
                have := hmono1 0 k (Nat.zero_le k) hk
                rw [hgk] at this
                have h0 : L[0]'(by omega) = (a, b) := by simpa [hidx0] using hget
                rw [h0] at this; exact this
              linarith
            · have hidx_gap : (idx - 1) + 1 < L.length := by omega
              obtain ⟨z, hz1, hz2, hzu⟩ := hgap (idx - 1) (by simpa only [L] using hidx_gap)
              have hget' : L[(idx - 1) + 1]'(by omega) = (a, b) := by
                have : (idx - 1) + 1 = idx := by omega
                simpa [this] using hget
              rw [hget'] at hz2
              by_cases ha'z : a' ≤ z
              · exact ⟨z, ⟨ha'z, hz2.le⟩, hzu⟩
              · push Not at ha'z
                refine ⟨a', ⟨le_refl _, hlt.le⟩, ?_⟩
                by_contra hge; push Not at hge
                obtain ⟨p, hp, hp1, hp2⟩ := (hcov_all a' ha'_reg.1 ha'_reg.2.1).mp hge
                obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hp
                by_cases hki : k ≤ idx - 1
                · have := hmono2 k (idx - 1) hki (by omega)
                  rw [hgk] at this; linarith
                · have := hmono1 idx k (by omega) hk
                  rw [hget, hgk] at this; linarith
          obtain ⟨z, hz, hzu⟩ := hlt_u
          have hzr := hreg' z ⟨hz.1, hz.2.trans (hab_bnd.2.1.trans hb')⟩
          rw [hpt] at hzr
          simp only [Terrain.mem_region_iff, mkPt_zero, mkPt_one] at hzr
          linarith [hzr.2.2.2]
        · refine le_antisymm ?_ hb'
          by_contra hlt; push Not at hlt
          have hlt_u : ∃ z ∈ Set.Icc b b', T.upperEnv z < s.coord := by
            by_cases hlast : idx + 1 < L.length
            · obtain ⟨z, hz1, hz2, hzu⟩ := hgap idx hlast
              rw [hget] at hz1
              by_cases hzb' : z ≤ b'
              · exact ⟨z, ⟨hz1.le, hzb'⟩, hzu⟩
              · push Not at hzb'
                refine ⟨b', ⟨hlt.le, le_refl _⟩, ?_⟩
                by_contra hge; push Not at hge
                obtain ⟨p, hp, hp1, hp2⟩ := (hcov_all b' hb'_reg.1 hb'_reg.2.1).mp hge
                obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hp
                by_cases hki : k ≤ idx
                · have := hmono2 k idx hki hidx
                  rw [hgk, hget] at this; linarith
                · have := hmono1 (idx + 1) k (by omega) hk
                  rw [hgk] at this; linarith
            · refine ⟨b', ⟨hlt.le, le_refl _⟩, ?_⟩
              by_contra hge; push Not at hge
              obtain ⟨p, hp, hp1, hp2⟩ := (hcov_all b' hb'_reg.1 hb'_reg.2.1).mp hge
              obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hp
              have := hmono2 k idx (by omega) hidx
              rw [hgk, hget] at this; linarith
          obtain ⟨z, hz, hzu⟩ := hlt_u
          have hzr := hreg' z ⟨ha'.trans (hab_bnd.2.1.trans hz.1), hz.2⟩
          rw [hpt] at hzr
          simp only [Terrain.mem_region_iff, mkPt_zero, mkPt_one] at hzr
          linarith [hzr.2.2.2]
    · rintro ⟨hlo, hab, hhi, hreg, hmax⟩
      have ha_r := (hreg_iff a hlo (hab.trans hhi)).mp (hreg a ⟨le_refl a, hab⟩)
      obtain ⟨p, hp, hp1, hp2⟩ := (hcov_all a ha_r.1 ha_r.2.1).mp ha_r.2.2
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
      have hp_bnd := hbnd idx hidx
      rw [hget, hbd_eq] at hp_bnd
      have hb_le : b ≤ p.2 := by
        by_contra hlt; push Not at hlt
        have hb_r := (hreg_iff b (hlo.trans hab) hhi).mp (hreg b ⟨hab, le_refl b⟩)
        by_cases hlast : idx + 1 < L.length
        · obtain ⟨z, hz1, hz2, hzu⟩ := hgap idx hlast
          rw [hget] at hz1
          by_cases hzb : z ≤ b
          · have hzr' := hreg z ⟨hp2.trans hz1.le, hzb⟩
            rw [hpt] at hzr'
            simp only [Terrain.mem_region_iff, mkPt_zero, mkPt_one] at hzr'
            linarith [hzr'.2.2.2]
          · push Not at hzb
            obtain ⟨q, hq, hq1, hq2⟩ := (hcov_all b hb_r.1 hb_r.2.1).mp hb_r.2.2
            obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hq
            by_cases hki : k ≤ idx
            · have := hmono2 k idx hki hidx; rw [hgk, hget] at this; linarith
            · have := hmono1 (idx + 1) k (by omega) hk; rw [hgk] at this; linarith
        · obtain ⟨q, hq, hq1, hq2⟩ := (hcov_all b hb_r.1 hb_r.2.1).mp hb_r.2.2
          obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hq
          have := hmono2 k idx (by omega) hidx; rw [hgk, hget] at this; linarith
      obtain ⟨hpa, hpb⟩ := hmax p.1 p.2 ((le_max_left _ _).trans hp_bnd.1) hp1 hb_le
        (hp_bnd.2.2.trans (min_le_left _ _)) fun t ht ↦ by
          rw [hreg_iff t ((le_max_left _ _).trans (hp_bnd.1.trans ht.1))
            ((ht.2.trans hp_bnd.2.2).trans (min_le_left _ _))]
          exact ⟨hp_bnd.1.trans ht.1, ht.2.trans hp_bnd.2.2, hall p hp t ht.1 ht.2⟩
      have hpeq : (a, b) = p := Prod.ext hpa.symm hpb.symm
      rwa [hpeq]

end Papers.arxiv_2206_02396
