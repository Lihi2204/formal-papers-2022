module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.DiameterGeometry
public import Papers.arxiv_2206_02396.MonotoneStack

/-!
# Geometric Bridge Between Terrain Diameters and the Monotone Stack

This module bridges **Lemma 4** (`DiameterGeometry`) and the lower-convex-hull monotone stack
(`MonotoneStack`) for **Theorem 2** (`thm:diameteroft`, `main.tex:438-446`) of Vahideh Keikha,
*"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`).

## Main results

* `Papers.arxiv_2206_02396.grounded_chord_visible_of_push`: visibility soundness of pushed-pair
  chords `(mkPt (rayBaseX (Q u) (Q w)) 0, Q w)`.
* `Papers.arxiv_2206_02396.grounded_chord_visible_of_wall`: visibility soundness of final-stack
  right-wall exit chords.
* `Papers.arxiv_2206_02396.diameter_captured_by_monotoneStack`: every positive-slope
  base-touching diameter segment is realized by a pushed pair, popped triple, or final-stack edge
  of `runMonotoneStack T`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set


/-! ## Geometric Soundness and Completeness of Monotone-Stack Candidates -/

/-- Visibility soundness of a pushed-pair candidate `(mkPt (rayBaseX (Q u) (Q w)) 0, Q w)`. -/
theorem grounded_chord_visible_of_push {T : Terrain} {u w : Fin (T.m + 1)}
    (huw : u < w) (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    (hbase : T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (habove : ∀ r : Fin (T.m + 1), r < w →
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    let p := mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0
    let q := T.groundedKnot w
    p ∈ T.base ∧ T.Visible p q := by
  intro p q
  have hux_lt : (T.groundedKnot u) 0 < (T.groundedKnot w) 0 := by
    simp only [Terrain.groundedKnot_zero_x]; exact T.hxs huw
  have hu_reg : T.groundedKnot u ∈ T.region := T.groundedKnot_mem_region u
  have hq_reg : q ∈ T.region := T.groundedKnot_mem_region w
  have hp_le_u : p 0 ≤ (T.groundedKnot u) 0 := by
    simp only [p, mkPt_zero, rayBaseX_eq_formula]
    have hnn : 0 ≤ (T.groundedKnot u) 1 * ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) /
        ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) :=
      div_nonneg (mul_nonneg hu_reg.2.2.1 (sub_pos.mpr hux_lt).le) (sub_pos.mpr hy).le
    linarith
  have hp_lt_q : p 0 < q 0 := hp_le_u.trans_lt hux_lt
  have hp_base : p ∈ T.base := ⟨hbase, hp_lt_q.le.trans hq_reg.2.1, rfl⟩
  refine ⟨hp_base, ?_⟩
  rw [T.visible_iff_knots (T.base_subset_region hp_base) hq_reg hp_lt_q]
  intro i hi1 hi2
  have hiw : i < w := T.hxs.lt_iff_lt.mp (by simpa only [q, Terrain.groundedKnot_zero_x] using hi2)
  have hcr := habove i hiw
  have hp_line : lineY (T.groundedKnot u) (T.groundedKnot w) (p 0) = 0 := by
    simp only [lineY_eq_formula, p, mkPt_zero, rayBaseX_eq_formula]
    have h1 : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := (sub_pos.mpr hux_lt).ne'
    have h2 : (T.groundedKnot w) 1 - (T.groundedKnot u) 1 ≠ 0 := (sub_pos.mpr hy).ne'
    field_simp [h1, h2]; ring
  have hline_eq : lineY p q (T.xs i) = lineY (T.groundedKnot u) (T.groundedKnot w) (T.xs i) := by
    simp only [lineY_eq_formula] at hp_line ⊢
    have hq0 : q 0 = (T.groundedKnot w) 0 := rfl
    have hq1 : q 1 = (T.groundedKnot w) 1 := rfl
    have hp1 : p 1 = 0 := rfl
    have h1 : (T.groundedKnot w) 0 - p 0 ≠ 0 := (sub_pos.mpr hp_lt_q).ne'
    have h2 : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := (sub_pos.mpr hux_lt).ne'
    rw [hp1, hq0, hq1]
    field_simp [h1, h2] at hp_line ⊢
    linear_combination (T.xs i - (T.groundedKnot w) 0) * hp_line
  rw [hline_eq]
  have hle_g : lineY (T.groundedKnot u) (T.groundedKnot w) (T.xs i) ≤ (T.groundedKnot i) 1 := by
    simp only [lineY_eq_formula]
    have hpos : 0 < (T.groundedKnot w) 0 - (T.groundedKnot u) 0 := sub_pos.mpr hux_lt
    simp only [cross2_eq_det, Terrain.groundedKnot_zero_x] at hcr ⊢
    rw [← sub_nonneg]
    have hEq : (T.groundedKnot i) 1 -
        ((T.groundedKnot u) 1 + ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) *
          ((T.xs i - T.xs u) / (T.xs w - T.xs u))) =
        ((T.xs w - T.xs u) * ((T.groundedKnot i) 1 - (T.groundedKnot u) 1) -
          ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) * (T.xs i - T.xs u)) /
          (T.xs w - T.xs u) := by
      have hne : T.xs w - T.xs u ≠ 0 := (sub_pos.mpr (T.hxs huw)).ne'
      field_simp [hne]; ring
    rw [hEq]
    exact div_nonneg hcr (sub_pos.mpr (T.hxs huw)).le
  exact hle_g.trans (T.groundedKnot_y_le_ys i)

/-- Visibility soundness of a final-stack candidate reaching the right vertical wall
`x = rightX`. -/
theorem grounded_chord_visible_of_wall {T : Terrain} {u w : Fin (T.m + 1)}
    (huw : u < w) (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    (hbase : T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (habove : ∀ r : Fin (T.m + 1),
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    let p := mkPt (rayBaseX (T.groundedKnot u) (T.groundedKnot w)) 0
    let q := mkPt T.rightX (lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX)
    p ∈ T.base ∧ q ∈ T.region ∧ T.Visible p q := by
  intro p q
  have hux_lt : (T.groundedKnot u) 0 < (T.groundedKnot w) 0 := by
    simp only [Terrain.groundedKnot_zero_x]; exact T.hxs huw
  have hu_reg : T.groundedKnot u ∈ T.region := T.groundedKnot_mem_region u
  have hw_reg : T.groundedKnot w ∈ T.region := T.groundedKnot_mem_region w
  have hp_le_u : p 0 ≤ (T.groundedKnot u) 0 := by
    simp only [p, mkPt_zero, rayBaseX_eq_formula]
    have hnn : 0 ≤ (T.groundedKnot u) 1 * ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) /
        ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) :=
      div_nonneg (mul_nonneg hu_reg.2.2.1 (sub_pos.mpr hux_lt).le) (sub_pos.mpr hy).le
    linarith
  have hp_lt_q : p 0 < q 0 := by
    have : p 0 < (T.groundedKnot w) 0 := hp_le_u.trans_lt hux_lt
    exact this.trans_le hw_reg.2.1
  have hp_base : p ∈ T.base := ⟨hbase, hp_lt_q.le, rfl⟩
  have hline_le_g : ∀ r : Fin (T.m + 1),
      lineY (T.groundedKnot u) (T.groundedKnot w) (T.xs r) ≤ (T.groundedKnot r) 1 := by
    intro r
    have hcr := habove r
    simp only [lineY_eq_formula, cross2_eq_det, Terrain.groundedKnot_zero_x] at hcr ⊢
    rw [← sub_nonneg]
    have hpos : 0 < T.xs w - T.xs u := sub_pos.mpr (T.hxs huw)
    have hEq : (T.groundedKnot r) 1 -
        ((T.groundedKnot u) 1 + ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) *
          ((T.xs r - T.xs u) / (T.xs w - T.xs u))) =
        ((T.xs w - T.xs u) * ((T.groundedKnot r) 1 - (T.groundedKnot u) 1) -
          ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) * (T.xs r - T.xs u)) /
          (T.xs w - T.xs u) := by
      field_simp [hpos.ne']; ring
    rw [hEq]
    exact div_nonneg hcr hpos.le
  have hq_nonneg : 0 ≤ q 1 := by
    simp only [q, mkPt_one, lineY_eq_formula]
    have h1 : 0 ≤ T.rightX - (T.groundedKnot u) 0 := by
      simp only [Terrain.groundedKnot_zero_x]; exact sub_nonneg.mpr (T.hxs.monotone (Fin.le_last u))
    have h2 : 0 ≤ ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) *
        ((T.rightX - (T.groundedKnot u) 0) / ((T.groundedKnot w) 0 - (T.groundedKnot u) 0)) :=
      mul_nonneg (sub_pos.mpr hy).le (div_nonneg h1 (sub_pos.mpr hux_lt).le)
    linarith [hu_reg.2.2.1]
  have hq_le_up : q 1 ≤ T.upperEnv (q 0) := by
    simp only [q, mkPt_zero, mkPt_one, Terrain.rightX_eq_xs_last, T.upperEnv_knot]
    exact (hline_le_g (Fin.last T.m)).trans (T.groundedKnot_y_le_ys (Fin.last T.m))
  have hq_reg : q ∈ T.region := ⟨T.leftX_lt_rightX.le, le_refl _, hq_nonneg, hq_le_up⟩
  refine ⟨hp_base, hq_reg, ?_⟩
  rw [T.visible_iff_knots (T.base_subset_region hp_base) hq_reg hp_lt_q]
  intro i _ _
  have hp_line : lineY (T.groundedKnot u) (T.groundedKnot w) (p 0) = 0 := by
    simp only [lineY_eq_formula, p, mkPt_zero, rayBaseX_eq_formula]
    have h1 : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := (sub_pos.mpr hux_lt).ne'
    have h2 : (T.groundedKnot w) 1 - (T.groundedKnot u) 1 ≠ 0 := (sub_pos.mpr hy).ne'
    field_simp [h1, h2]; ring
  have hline_eq : lineY p q (T.xs i) = lineY (T.groundedKnot u) (T.groundedKnot w) (T.xs i) := by
    have hq_line : q 1 = lineY (T.groundedKnot u) (T.groundedKnot w) (q 0) := rfl
    simp only [lineY_eq_formula] at hp_line hq_line ⊢
    have h1 : q 0 - p 0 ≠ 0 := (sub_pos.mpr hp_lt_q).ne'
    have h2 : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := (sub_pos.mpr hux_lt).ne'
    have hp1 : p 1 = 0 := rfl
    rw [hp1, hq_line]
    field_simp [h1, h2] at hp_line ⊢
    linear_combination (T.xs i - q 0) * hp_line
  rw [hline_eq]
  exact (hline_le_g i).trans (T.groundedKnot_y_le_ys i)

/-- Lifting `0 ≤ cross2 (Q u) (Q w) (Q r)` to `T.upperVertex r` when `u < w`. -/
private theorem cross2_upperVertex_nonneg_of_groundedKnot {T : Terrain}
    {u w r : Fin (T.m + 1)} (huw : u < w)
    (hcr : 0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.upperVertex r) := by
  have hle_y : (T.groundedKnot r) 1 ≤ (T.upperVertex r) 1 := T.groundedKnot_y_le_ys r
  have hdx : 0 < T.xs w - T.xs u := sub_pos.mpr (T.hxs huw)
  have hdiff : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.upperVertex r) -
      cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r) =
      (T.xs w - T.xs u) * ((T.upperVertex r) 1 - (T.groundedKnot r) 1) := by
    simp only [cross2_eq_det, Terrain.groundedKnot_zero_x, Terrain.upperVertex_zero,
      Terrain.upperVertex_one]
    ring
  linarith [mul_nonneg hdx.le (sub_nonneg.mpr hle_y)]

/-- Strictly extending a positive-length segment along its line strictly increases distance. -/
private theorem dist_gt_of_collinear_extend {p q r : Point}
    (hpq : p 0 < q 0) (hqr : q 0 < r 0) (hry : r 1 = lineY p q (r 0)) :
    dist p q < dist p r := by
  have hdx : 0 < q 0 - p 0 := sub_pos.mpr hpq
  let lam : ℝ := (r 0 - p 0) / (q 0 - p 0)
  have hlam : 1 < lam := (one_lt_div hdx).mpr (by linarith)
  have hx_sc : r 0 - p 0 = lam * (q 0 - p 0) :=
    (div_mul_cancel₀ (r 0 - p 0) hdx.ne').symm
  have hy_sc : r 1 - p 1 = lam * (q 1 - p 1) := by
    rw [hry]; simp only [lineY_eq_formula, lam]; ring
  rw [dist_eq_sqrt, dist_eq_sqrt]
  have hEq : (p 0 - r 0) ^ 2 + (p 1 - r 1) ^ 2 =
      lam ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    have h1 : p 0 - r 0 = -(lam * (q 0 - p 0)) := by linarith
    have h2 : p 1 - r 1 = -(lam * (q 1 - p 1)) := by linarith
    rw [h1, h2]; ring
  rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  have hpos : 0 < Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < (p 0 - q 0) ^ 2 := sq_pos_of_ne_zero (by linarith)
    linarith [sq_nonneg (p 1 - q 1)]
  exact lt_mul_of_one_lt_left hpos hlam

/-- Uniqueness of intersection of two non-parallel lines specified by `lineY`. -/
private theorem eq_of_lineY_intersect {a b e₁ e₂ q hit : Point}
    (hab : a 0 < b 0) (he : e₁ 0 < e₂ 0)
    (hc1 : 0 ≤ cross2 a b e₁) (hc2 : cross2 a b e₂ < 0)
    (hq1 : q 1 = lineY a b (q 0)) (hq2 : q 1 = lineY e₁ e₂ (q 0))
    (hh1 : hit 1 = lineY a b (hit 0)) (hh2 : hit 1 = lineY e₁ e₂ (hit 0)) :
    q = hit := by
  have hden1 : b 0 - a 0 ≠ 0 := (sub_pos.mpr hab).ne'
  have hden2 : e₂ 0 - e₁ 0 ≠ 0 := (sub_pos.mpr he).ne'
  have hslope_ne : (b 1 - a 1) / (b 0 - a 0) ≠ (e₂ 1 - e₁ 1) / (e₂ 0 - e₁ 0) := by
    intro hEq
    have hpar : (b 1 - a 1) * (e₂ 0 - e₁ 0) = (e₂ 1 - e₁ 1) * (b 0 - a 0) := by
      field_simp [hden1, hden2] at hEq; linarith
    have hcdiff : cross2 a b e₂ - cross2 a b e₁ =
        (b 0 - a 0) * (e₂ 1 - e₁ 1) - (b 1 - a 1) * (e₂ 0 - e₁ 0) := by
      simp only [cross2_eq_det]; ring
    linarith
  have hdiff : ((b 1 - a 1) / (b 0 - a 0) - (e₂ 1 - e₁ 1) / (e₂ 0 - e₁ 0)) *
      (q 0 - hit 0) = 0 := by
    have hqeq : lineY a b (q 0) = lineY e₁ e₂ (q 0) := hq1.symm.trans hq2
    have hheq : lineY a b (hit 0) = lineY e₁ e₂ (hit 0) := hh1.symm.trans hh2
    simp only [lineY_eq_formula] at hqeq hheq
    field_simp [hden1, hden2] at hqeq hheq ⊢
    linear_combination hqeq - hheq
  have hqx : q 0 = hit 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (sub_ne_zero.mpr hslope_ne))
  exact point_ext hqx (by rw [hq1, hqx, ← hh1])

/-- Every positive-slope base-touching diameter segment `(p, q)` (`p ∈ T.base`, `p 0 < q 0`,
`0 < q 1`) is captured exactly by one of the three monotone-stack candidate families of
`runMonotoneStack T (T.m + 1) le_rfl`. -/
theorem diameter_captured_by_monotoneStack {T : Terrain} {p q : Point}
    (h : IsDiameterSegment T p q) (hpq : p 0 < q 0) (hp_base : p ∈ T.base) (hq_pos : 0 < q 1) :
    let res := runMonotoneStack T (T.m + 1) (le_refl _)
    ∃ i₁ i₂ : Fin (T.m + 1), i₁ < i₂ ∧
      (T.groundedKnot i₁) 1 < (T.groundedKnot i₂) 1 ∧
      T.leftX ≤ rayBaseX (T.groundedKnot i₁) (T.groundedKnot i₂) ∧
      p = mkPt (rayBaseX (T.groundedKnot i₁) (T.groundedKnot i₂)) 0 ∧
      (((i₁, i₂) ∈ res.2.2 ∧ q = T.groundedKnot i₂) ∨
       (∃ k : Fin (T.m + 1), ∃ hk : 1 ≤ k.val,
          (i₁, i₂, k) ∈ res.2.1 ∧
          cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) < 0 ∧
          q = rayEdgeHit (T.groundedKnot i₁) (T.groundedKnot i₂)
                (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) ∨
       ((∃ j, ∃ hj : j + 1 < res.1.length,
          res.1[j + 1]'hj = i₁ ∧ res.1[j]'(by omega) = i₂) ∧
          q = mkPt T.rightX (lineY (T.groundedKnot i₁) (T.groundedKnot i₂) T.rightX))) := by
  intro res
  have hp_reg := h.1 (left_mem_segment ℝ p q)
  have hq_reg := h.1 (right_mem_segment ℝ p q)
  -- Every vertex of `T` on `segment ℝ p q` is a `groundedKnot`.
  have hvert_grounded : ∀ v ∈ T.vertices, v ∈ segment ℝ p q →
      ∃ i : Fin (T.m + 1), v = T.groundedKnot i := by
    intro v hv hvs
    obtain ⟨t, ⟨ht0, ht1⟩, hvx, hvy⟩ := mem_segment_iff_exists_t.mp hvs
    rw [T.mem_vertices_iff] at hv
    rcases hv with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, rfl⟩
    · exfalso
      have ht_zero : t = 0 := by
        simp only [Terrain.rightBase_one, hp_base.2.2, mul_zero, zero_add] at hvy
        exact (mul_eq_zero.mp hvy.symm).resolve_right hq_pos.ne'
      simp only [Terrain.rightBase_zero, ht_zero, sub_zero, one_mul, zero_mul,
        add_zero] at hvx
      linarith [hq_reg.2.1]
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        have hx0 : p 0 = T.leftX := by
          simp only [Terrain.upperVertex_zero] at hvx
          have hle : T.leftX ≤ p 0 := hp_base.1
          have hle2 : p 0 ≤ (1 - t) * p 0 + t * q 0 := by nlinarith
          have hvx' : T.leftX = (1 - t) * p 0 + t * q 0 := hvx
          linarith
        have ht_zero : t = 0 := by
          simp only [Terrain.upperVertex_zero] at hvx
          have hvx' : T.leftX = (1 - t) * p 0 + t * q 0 := hvx
          have : t * (q 0 - p 0) = 0 := by linarith [hx0, hvx']
          exact (mul_eq_zero.mp this).resolve_right (sub_pos.mpr hpq).ne'
        have hy0 : T.ys 0 = 0 := by
          simp only [Terrain.upperVertex_one, ht_zero, hp_base.2.2, mul_zero,
            zero_mul, zero_add] at hvy
          exact hvy
        refine ⟨0, point_ext rfl ?_⟩
        simp [hy0]
      · exact ⟨i, (T.groundedKnot_eq_upperVertex (by omega)).symm⟩
  -- Collect all grounded knots on `segment ℝ p q` and pick extremal `i₁ < i₂`.
  classical
  let S : Finset (Fin (T.m + 1)) :=
    Finset.univ.filter fun i ↦ T.groundedKnot i ∈ segment ℝ p q
  obtain ⟨⟨v₁, v₂, hv₁, hv₂, hne, hs₁, hs₂⟩, _⟩ := diameter_supported_by_two_vertices h
  obtain ⟨k₁, hk₁⟩ := hvert_grounded v₁ hv₁ hs₁
  obtain ⟨k₂, hk₂⟩ := hvert_grounded v₂ hv₂ hs₂
  have hk₁S : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁ ▸ hs₁⟩
  have hk₂S : k₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂ ▸ hs₂⟩
  have hSne : S.Nonempty := ⟨k₁, hk₁S⟩
  let i₁ := S.min' hSne
  let i₂ := S.max' hSne
  have hi₁_seg : T.groundedKnot i₁ ∈ segment ℝ p q :=
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hi₂_seg : T.groundedKnot i₂ ∈ segment ℝ p q :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hi_lt : i₁ < i₂ := by
    have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hne (by rw [hk₁, hk₂, hEq])
    have hle1 : i₁ ≤ k₁ := Finset.min'_le S k₁ hk₁S
    have hle2 : i₁ ≤ k₂ := Finset.min'_le S k₂ hk₂S
    have hge1 : k₁ ≤ i₂ := Finset.le_max' S k₁ hk₁S
    have hge2 : k₂ ≤ i₂ := Finset.le_max' S k₂ hk₂S
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact hle1.trans_lt (hlt.trans_le hge2)
    · exact hle2.trans_lt (hgt.trans_le hge1)
  -- Collinearity of `p, Q i₁, Q i₂, q`: same supporting line and positive slope!
  obtain ⟨t₁, ⟨ht₁0, ht₁1⟩, hx₁, hy₁⟩ := mem_segment_iff_exists_t.mp hi₁_seg
  obtain ⟨t₂, ⟨ht₂0, ht₂1⟩, hx₂, hy₂⟩ := mem_segment_iff_exists_t.mp hi₂_seg
  have ht₁_lt_t₂ : t₁ < t₂ := by
    have hx_lt : (T.groundedKnot i₁) 0 < (T.groundedKnot i₂) 0 := by
      simp only [Terrain.groundedKnot_zero_x]; exact T.hxs hi_lt
    nlinarith
  have hy_lt : (T.groundedKnot i₁) 1 < (T.groundedKnot i₂) 1 := by
    rw [hy₁, hy₂, hp_base.2.2]; nlinarith
  have hp_baseX : p 0 = rayBaseX (T.groundedKnot i₁) (T.groundedKnot i₂) := by
    simp only [rayBaseX_eq_formula, hx₁, hx₂, hy₁, hy₂, hp_base.2.2, mul_zero, zero_add]
    have hden : t₂ * q 1 - t₁ * q 1 ≠ 0 := by
      have hfac : t₂ * q 1 - t₁ * q 1 = (t₂ - t₁) * q 1 := by ring
      rw [hfac]; exact mul_ne_zero (sub_pos.mpr ht₁_lt_t₂).ne' hq_pos.ne'
    field_simp [hden]; ring
  have hbase_ge : T.leftX ≤ rayBaseX (T.groundedKnot i₁) (T.groundedKnot i₂) := by
    rw [← hp_baseX]; exact hp_base.1
  have hp_eq : p = mkPt (rayBaseX (T.groundedKnot i₁) (T.groundedKnot i₂)) 0 :=
    point_ext (by simp [hp_baseX]) (by simp [hp_base.2.2])
  have hcross_eq : ∀ z : Point,
      cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) z = (t₂ - t₁) * cross2 p q z := by
    intro z
    simp only [cross2_eq_det, hx₁, hx₂, hy₁, hy₂]; ring
  have hline_eq : ∀ x : ℝ, lineY (T.groundedKnot i₁) (T.groundedKnot i₂) x = lineY p q x := by
    intro x
    simp only [lineY_eq_formula, hx₁, hx₂, hy₁, hy₂]
    have h1 : q 0 - p 0 ≠ 0 := (sub_pos.mpr hpq).ne'
    have h2 : (1 - t₂) * p 0 + t₂ * q 0 - ((1 - t₁) * p 0 + t₁ * q 0) ≠ 0 := by
      have hfac : (1 - t₂) * p 0 + t₂ * q 0 - ((1 - t₁) * p 0 + t₁ * q 0) =
          (t₂ - t₁) * (q 0 - p 0) := by ring
      rw [hfac]; exact mul_ne_zero (sub_pos.mpr ht₁_lt_t₂).ne' h1
    field_simp [h1, h2]; ring
  have hcross_sign : ∀ z : Point,
      (0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) z ↔ lineY p q (z 0) < z 1) ∧
      (0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) z ↔ lineY p q (z 0) ≤ z 1) := by
    intro z
    rw [hcross_eq z]
    have htd : 0 < t₂ - t₁ := sub_pos.mpr ht₁_lt_t₂
    have hdx : 0 < q 0 - p 0 := sub_pos.mpr hpq
    have hid : cross2 p q z = (q 0 - p 0) * (z 1 - lineY p q (z 0)) := by
      simp only [cross2_eq_det, lineY_eq_formula]; field_simp [hdx.ne']; ring
    rw [hid]
    constructor
    · constructor
      · intro hpos
        have := pos_of_mul_pos_right (pos_of_mul_pos_right hpos htd.le) hdx.le
        linarith
      · intro hlt; exact mul_pos htd (mul_pos hdx (sub_pos.mpr hlt))
    · constructor
      · intro hnn
        have := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hnn htd) hdx
        linarith
      · intro hle; exact mul_nonneg htd.le (mul_nonneg hdx.le (sub_nonneg.mpr hle))
  -- Verify `hleft` and `hmid` for `monotoneStack_captures_pair`.
  have hleft : ∀ r : Fin (T.m + 1), r < i₁ →
      0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) := by
    intro r hr
    rw [(hcross_sign (T.groundedKnot r)).1, Terrain.groundedKnot_zero_x]
    have hxr_lt_i1 : T.xs r < (T.groundedKnot i₁) 0 := by
      simp only [Terrain.groundedKnot_zero_x]; exact T.hxs hr
    have hr_reg := T.groundedKnot_mem_region r
    rcases lt_trichotomy (T.xs r) (p 0) with hlt | heq | hgt
    · have hline_neg : lineY p q (T.xs r) < 0 := by
        simp only [lineY_eq_formula, hp_base.2.2, sub_zero, zero_add]
        exact mul_neg_of_pos_of_neg hq_pos
          (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hpq))
      linarith [hr_reg.2.2.1]
    · rw [heq, lineY_left, hp_base.2.2]
      refine lt_of_le_of_ne hr_reg.2.2.1 (Ne.symm fun hy0 ↦ ?_)
      have hreq : T.groundedKnot r = p :=
        point_ext (by rw [Terrain.groundedKnot_zero_x, heq]) (hy0.trans hp_base.2.2.symm)
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreq ▸ left_mem_segment ℝ p q⟩
      exact not_le.mpr hr (Finset.min'_le S r hrS)
    · have hr_pos : 0 < r.val := by
        by_contra h0; push Not at h0
        have hr0 : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
        subst hr0
        have hL : T.leftX = T.xs 0 := rfl
        linarith [hp_base.1]
      have hqr : T.groundedKnot r = T.upperVertex r := T.groundedKnot_eq_upperVertex hr_pos
      have hxr_lt_q : T.xs r < q 0 := hxr_lt_i1.trans_le (by rw [hx₁]; nlinarith)
      have hle : lineY p q (T.xs r) ≤ (T.groundedKnot r) 1 := by
        rw [hqr, Terrain.upperVertex_one]
        exact (T.visible_iff_knots hp_reg hq_reg hpq).mp h.1 r hgt hxr_lt_q
      refine lt_of_le_of_ne hle fun heq' ↦ ?_
      have hr_mem : T.groundedKnot r ∈ segment ℝ p q := by
        have hpt : T.groundedKnot r = mkPt (T.xs r) (lineY p q (T.xs r)) :=
          point_ext (T.groundedKnot_zero_x r) heq'.symm
        rw [hpt]; exact mkPt_lineY_mem_segment hpq hgt.le hxr_lt_q.le
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_mem⟩
      exact not_le.mpr hr (Finset.min'_le S r hrS)
  have hmid : ∀ r : Fin (T.m + 1), i₁ < r → r < i₂ →
      0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) := by
    intro r hr1 hr2
    rw [(hcross_sign (T.groundedKnot r)).2, Terrain.groundedKnot_zero_x]
    have hr_pos : 0 < r.val := by have : i₁.val < r.val := hr1; omega
    have hqr : T.groundedKnot r = T.upperVertex r := T.groundedKnot_eq_upperVertex hr_pos
    have hp_le_i1 : p 0 ≤ (T.groundedKnot i₁) 0 := by rw [hx₁]; nlinarith
    have hi2_le_q : (T.groundedKnot i₂) 0 ≤ q 0 := by rw [hx₂]; nlinarith
    have hgt : p 0 < T.xs r := hp_le_i1.trans_lt
      (by simpa only [Terrain.groundedKnot_zero_x] using T.hxs hr1)
    have hlt : T.xs r < q 0 :=
      (T.hxs hr2).trans_le (by simpa only [Terrain.groundedKnot_zero_x] using hi2_le_q)
    rw [hqr, Terrain.upperVertex_one]
    exact (T.visible_iff_knots hp_reg hq_reg hpq).mp h.1 r hgt hlt
  obtain ⟨hpush, hcases⟩ := monotoneStack_captures_pair T hi_lt hleft hmid
  refine ⟨i₁, i₂, hi_lt, hy_lt, hbase_ge, hp_eq, ?_⟩
  by_cases hq_i2 : q = T.groundedKnot i₂
  · exact Or.inl ⟨hpush, hq_i2⟩
  · have hi2_lt_q : T.xs i₂ < q 0 := by
      have hle : (T.groundedKnot i₂) 0 ≤ q 0 := by rw [hx₂]; nlinarith
      simp only [Terrain.groundedKnot_zero_x] at hle
      refine lt_of_le_of_ne hle fun heq ↦ hq_i2 ?_
      have ht2_1 : t₂ = 1 := by
        have : (1 - t₂) * (q 0 - p 0) = 0 := by
          have := hx₂; simp only [Terrain.groundedKnot_zero_x] at this; linarith
        have := (mul_eq_zero.mp this).resolve_right (sub_pos.mpr hpq).ne'
        linarith
      exact point_ext (by simp [heq]) (by rw [hy₂, ht2_1]; ring)
    -- Helper: `q` cannot lie on any upper edge `j` with `i₂ < j.succ` where `cross2 > 0` at
    -- `j.succ`
    -- and `cross2 ≥ 0` at `j.castSucc`.
    have hno_edge : ∀ j : Fin T.m, T.xs j.castSucc ≤ q 0 → q 0 ≤ T.xs j.succ →
        q ∈ T.upperBoundary →
        0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex j.castSucc) →
        0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex j.succ) → False := by
      intro j hj1 hj2 hqu hc1 hc2
      have hj1_lt : T.xs j.castSucc < q 0 := lt_of_le_of_ne hj1 fun heq ↦ by
        have hq_eq : q = T.upperVertex j.castSucc :=
          point_ext heq.symm (by rw [hqu.2.2, ← heq, T.upperEnv_knot]; rfl)
        have hpos_j : 0 < j.castSucc.val := by
          by_contra h0; push Not at h0
          have hj0 : j.castSucc = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
          rw [hj0] at heq
          have hL : T.leftX = T.xs 0 := rfl
          linarith [hp_base.1]
        have hjS : j.castSucc ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by
            rw [T.groundedKnot_eq_upperVertex hpos_j, ← hq_eq]; exact right_mem_segment ℝ p q⟩
        have hle_i2 : j.castSucc ≤ i₂ := Finset.le_max' S j.castSucc hjS
        have : T.xs j.castSucc ≤ T.xs i₂ := T.hxs.monotone hle_i2
        linarith
      have hq_lin : q 1 = T.edgeLinear j (q 0) := by
        rw [hqu.2.2, T.upperEnv_eq_edgeLinear j hj1 hj2]
      have hdx : 0 < T.xs j.succ - T.xs j.castSucc := sub_pos.mpr (T.hxs j.castSucc_lt_succ)
      let τ : ℝ := (q 0 - T.xs j.castSucc) / (T.xs j.succ - T.xs j.castSucc)
      have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hj1_lt) hdx
      have hτ_le1 : τ ≤ 1 := (div_le_one hdx).mpr (by linarith)
      have hq_x : q 0 = (1 - τ) * (T.upperVertex j.castSucc) 0 + τ * (T.upperVertex j.succ) 0 := by
        simp only [Terrain.upperVertex_zero, τ]; field_simp [hdx.ne']; ring
      have hq_y : q 1 = (1 - τ) * (T.upperVertex j.castSucc) 1 + τ * (T.upperVertex j.succ) 1 := by
        simp only [hq_lin, Terrain.edgeLinear_eq_formula, Terrain.upperVertex_one, τ]
        field_simp [hdx.ne']; ring
      have hcr_q : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) q =
          (1 - τ) * cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex j.castSucc) +
            τ * cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex j.succ) := by
        simp only [cross2_eq_det, hq_x, hq_y]; ring
      have hcr_zero : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) q = 0 := by
        rw [hcross_eq q, cross2_self_right, mul_zero]
      nlinarith
    rcases hcases with ⟨k, hk_gt, hk_le, hk_min, hmem_pop⟩ | ⟨hall_pos, j, hj, hj1, hj2⟩
    · -- Case A: `(i₁, i₂, k) ∈ res.2.1`!
      right; left
      have hk1 : 1 ≤ k.val := by have : i₂.val < k.val := hk_gt; omega
      obtain ⟨_, _, _, _, _, _, _, hpops_inv, _⟩ :=
        runMonotoneStack_invariant T (T.m + 1) (le_refl _) (by omega)
      obtain ⟨_, _, _, _, hlow_k⟩ := hpops_inv i₁ i₂ k hmem_pop
      -- `q 0 < T.xs k`.
      have hq_lt_k : q 0 < T.xs k := by
        by_contra hge; push Not at hge
        have hqk_eq : T.groundedKnot k = T.upperVertex k := T.groundedKnot_eq_upperVertex (by omega)
        rcases eq_or_lt_of_le hge with hEq | hlt
        · have hle_k : lineY p q (T.xs k) ≤ (T.groundedKnot k) 1 := by
            rw [hEq, lineY_right hpq.ne, hqk_eq, Terrain.upperVertex_one, ← T.upperEnv_knot k,
              hEq]
            exact hq_reg.2.2.2
          have hge0 : 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) := by
            rw [(hcross_sign _).2, Terrain.groundedKnot_zero_x]; exact hle_k
          have hcr0 : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) = 0 :=
            le_antisymm hk_le hge0
          have hy_eq : (T.groundedKnot k) 1 = q 1 := by
            have h1 := (hcross_sign (T.groundedKnot k)).1
            have h2 := (hcross_sign (T.groundedKnot k)).2
            rw [Terrain.groundedKnot_zero_x, hEq, lineY_right hpq.ne] at h1 h2
            linarith [h1.not.mp (not_lt.mpr hk_le), h2.mp hge0]
          have hkeq : T.groundedKnot k = q := point_ext (by simp [hEq]) hy_eq
          have hkS : k ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hkeq ▸ right_mem_segment ℝ p q⟩
          exact not_le.mpr hk_gt (Finset.le_max' S k hkS)
        · have hxp_lt_k : p 0 < T.xs k :=
          (by rw [hx₂]; nlinarith : p 0 < (T.groundedKnot i₂) 0).trans
            (by simpa only [Terrain.groundedKnot_zero_x] using T.hxs hk_gt)
          have hle_k : lineY p q (T.xs k) ≤ (T.groundedKnot k) 1 := by
            rw [hqk_eq, Terrain.upperVertex_one]
            exact (T.visible_iff_knots hp_reg hq_reg hpq).mp h.1 k hxp_lt_k hlt
          have hge0 : 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) := by
            rw [(hcross_sign _).2, Terrain.groundedKnot_zero_x]; exact hle_k
          have hcr0 : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) = 0 :=
            le_antisymm hk_le hge0
          have hy_eq : (T.groundedKnot k) 1 = lineY p q (T.xs k) := by
            have h1 := (hcross_sign (T.groundedKnot k)).1
            rw [Terrain.groundedKnot_zero_x] at h1
            linarith [h1.not.mp (not_lt.mpr hk_le)]
          have hk_seg : T.groundedKnot k ∈ segment ℝ p q := by
            have hpt : T.groundedKnot k = mkPt (T.xs k) (lineY p q (T.xs k)) :=
              point_ext (T.groundedKnot_zero_x k) hy_eq
            rw [hpt]; exact mkPt_lineY_mem_segment hpq hxp_lt_k.le hlt.le
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_seg⟩
          exact not_le.mpr hk_gt (Finset.le_max' S k hkS)
      -- `cross2 (Q i₁) (Q i₂) (Q k) < 0` (otherwise `p -- Q k` is visible and strictly longer!).
      have hk_neg : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) < 0 := by
        refine lt_of_le_of_ne hk_le fun hcr0 ↦ ?_
        have hqk_reg := T.groundedKnot_mem_region k
        have hp_lt_k : p 0 < (T.groundedKnot k) 0 := by
          simp only [Terrain.groundedKnot_zero_x]; exact hpq.trans hq_lt_k
        have hqk_y : (T.groundedKnot k) 1 = lineY p q (T.xs k) := by
          have h1 := (hcross_sign (T.groundedKnot k)).1
          have h2 := (hcross_sign (T.groundedKnot k)).2
          rw [Terrain.groundedKnot_zero_x] at h1 h2
          linarith [h1.not.mp (by linarith), h2.mp hcr0.ge]
        have hvis_pk : T.Visible p (T.groundedKnot k) := by
          rw [T.visible_iff_knots hp_reg hqk_reg hp_lt_k]
          intro r hr1 hr2
          have hrk : r < k :=
            T.hxs.lt_iff_lt.mp (by simpa only [Terrain.groundedKnot_zero_x] using hr2)
          have hline_pk : lineY p (T.groundedKnot k) (T.xs r) = lineY p q (T.xs r) := by
            simp only [lineY_eq_formula, Terrain.groundedKnot_zero_x, hqk_y]
            have h1 : q 0 - p 0 ≠ 0 := (sub_pos.mpr hpq).ne'
            have h2 : T.xs k - p 0 ≠ 0 := (sub_pos.mpr (hpq.trans hq_lt_k)).ne'
            field_simp [h1, h2]; ring
          rw [hline_pk]
          exact (by simpa only [Terrain.groundedKnot_zero_x] using
            (hcross_sign (T.groundedKnot r)).2.mp (hlow_k r hrk) :
              lineY p q (T.xs r) ≤ (T.groundedKnot r) 1).trans (T.groundedKnot_y_le_ys r)
        have hd_gt : dist p q < dist p (T.groundedKnot k) :=
          dist_gt_of_collinear_extend hpq
            (by simpa only [Terrain.groundedKnot_zero_x] using hq_lt_k)
            (by simpa only [Terrain.groundedKnot_zero_x] using hqk_y)
        linarith [dist_le_terrainDiameter hvis_pk, h.2]
      -- `q` lies on upper edge `(k - 1, k)`, hence `q = rayEdgeHit ...`.
      have hq_bd : q ∈ T.boundary := (diameter_endpoints_on_boundary h).2
      have hq_up : q ∈ T.upperBoundary := by
        rcases hq_bd with (hb | hu) | ⟨_, hwall⟩
        · linarith [hb.2.2]
        · exact hu
        · rcases hwall with hL | hR
          · linarith [hp_base.1]
          · have hleR : T.xs k ≤ T.rightX := T.hxs.monotone (Fin.le_last k)
            linarith
      obtain ⟨j, hj1, hj2⟩ := T.exists_edge_containing hq_up.1 hq_up.2.1
      have hj_le_k : j.succ ≤ k := by
        have hlt : j.castSucc < k := T.hxs.lt_iff_lt.mp (hj1.trans_lt hq_lt_k)
        change j.val + 1 ≤ k.val; change j.val < k.val at hlt; omega
      have hj_eq_k : j.succ = k := by
        refine le_antisymm hj_le_k ?_
        by_contra hlt; push Not at hlt
        have hi2_lt_js : i₂ < j.succ := T.hxs.lt_iff_lt.mp (hi2_lt_q.trans_le hj2)
        have hc2 : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex j.succ) := by
          have hpos : 0 < j.succ.val := by simp [Fin.succ]
          rw [← T.groundedKnot_eq_upperVertex hpos]
          exact hk_min j.succ hi2_lt_js hlt
        have hc1 : 0 ≤
          cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex j.castSucc) :=
          cross2_upperVertex_nonneg_of_groundedKnot hi_lt
            (hlow_k j.castSucc (j.castSucc_lt_succ.trans hlt))
        exact hno_edge j hj1 hj2 hq_up hc1 hc2
      refine ⟨k, hk1, hmem_pop, hk_neg, ?_⟩
      -- Both `q` and `rayEdgeHit` lie on `line(Q i₁, Q i₂)` AND `line(e₁, e₂)`!
      let e₁ := T.upperVertex ⟨k.val - 1, by omega⟩
      let e₂ := T.upperVertex k
      have hjc : j.castSucc = ⟨k.val - 1, by omega⟩ := Fin.ext (by
        have hval : j.val + 1 = k.val := congrArg Fin.val hj_eq_k
        change j.val = k.val - 1; omega)
      have hc1 : 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) e₁ :=
        cross2_upperVertex_nonneg_of_groundedKnot hi_lt
          (hlow_k ⟨k.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      have hc2 : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) e₂ < 0 := by
        rwa [T.groundedKnot_eq_upperVertex (i := k) (by omega)] at hk_neg
      have he_lt : e₁ 0 < e₂ 0 :=
        T.hxs (Fin.mk_lt_mk.mpr (by omega) : (⟨k.val - 1, by omega⟩ : Fin (T.m + 1)) < k)
      obtain ⟨h_seg, _, _, h_line⟩ := rayEdgeHit_spec
        (by simp only [Terrain.groundedKnot_zero_x]; exact T.hxs hi_lt) he_lt hc1 hc2
      let hit := rayEdgeHit (T.groundedKnot i₁) (T.groundedKnot i₂) e₁ e₂
      have hq_line1 : q 1 = lineY (T.groundedKnot i₁) (T.groundedKnot i₂) (q 0) := by
        rw [hline_eq, lineY_right hpq.ne]
      have hq_line2 : q 1 = lineY e₁ e₂ (q 0) := by
        rw [hq_up.2.2, T.upperEnv_eq_edgeLinear j hj1 hj2, T.edgeLinear_eq_lineY, hjc, hj_eq_k]
      have hhit_line2 : hit 1 = lineY e₁ e₂ (hit 0) := by
        obtain ⟨τ, _, hxτ, hyτ⟩ := mem_segment_iff_exists_t.mp h_seg
        simp only [lineY_eq_formula]
        have hdx : e₂ 0 - e₁ 0 ≠ 0 := (sub_pos.mpr he_lt).ne'
        have htx : hit 0 - e₁ 0 = τ * (e₂ 0 - e₁ 0) := by linarith
        have hty : hit 1 - e₁ 1 = τ * (e₂ 1 - e₁ 1) := by linarith
        rw [htx]; field_simp [hdx]; linarith
      exact eq_of_lineY_intersect
        (by simp only [Terrain.groundedKnot_zero_x]; exact T.hxs hi_lt)
        he_lt hc1 hc2 hq_line1 hq_line2 h_line hhit_line2
    · -- Case B: `∀ r > i₂, 0 < cross2 (Q i₁) (Q i₂) (Q r)` and `(i₁, i₂)` on final stack!
      right; right
      refine ⟨⟨j, hj, hj1, hj2⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, hlow_st, _, _⟩ :=
        runMonotoneStack_invariant T (T.m + 1) (le_refl _) (by omega)
      have hq_xR : q 0 = T.rightX := by
        refine le_antisymm hq_reg.2.1 ?_
        by_contra hlt; push Not at hlt
        have hq_bd : q ∈ T.boundary := (diameter_endpoints_on_boundary h).2
        have hq_up : q ∈ T.upperBoundary := by
          rcases hq_bd with (hb | hu) | ⟨_, hwall⟩
          · linarith [hb.2.2]
          · exact hu
          · rcases hwall with hL | hR
            · linarith [hp_base.1]
            · linarith
        obtain ⟨e, he1, he2⟩ := T.exists_edge_containing hq_up.1 hq_up.2.1
        have hi2_lt_es : i₂ < e.succ := T.hxs.lt_iff_lt.mp (hi2_lt_q.trans_le he2)
        have hc2 : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex e.succ) := by
          have hpos : 0 < e.succ.val := by simp [Fin.succ]
          rw [← T.groundedKnot_eq_upperVertex hpos]
          exact hall_pos e.succ hi2_lt_es
        have hc1 : 0 ≤
          cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex e.castSucc) := by
          have hcr := hlow_st j hj e.castSucc e.castSucc.isLt
          rw [hj1, hj2] at hcr
          exact cross2_upperVertex_nonneg_of_groundedKnot hi_lt hcr
        exact hno_edge e he1 he2 hq_up hc1 hc2
      exact point_ext (by simp [hq_xR]) (by rw [hline_eq, ← hq_xR, lineY_right hpq.ne]; simp)

end Papers.arxiv_2206_02396
