module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.TriangleStructure

import Mathlib.Analysis.Real.Sqrt

/-!
# Diameter Geometry and Reflex/Convex Classification (Lemma 4)

This module formalizes **Lemma 4** (`lem:longstick`, `main.tex:391-404`) and the existence of a
base-touching diameter segment in a 1.5D terrain from Vahideh Keikha, *"Large $k$-gons in a 1.5D
Terrain"* (`arXiv:2206.02396`).

## Main results

* `Papers.arxiv_2206_02396.diameter_nonvertical`: no diameter segment of a 1.5D terrain is
  vertical.
* `Papers.arxiv_2206_02396.diameter_endpoints_on_boundary`: both endpoints of every diameter
  segment lie on `T.boundary`.
* `Papers.arxiv_2206_02396.diameter_supported_by_two_vertices`: **Lemma 4** (`lem:longstick`,
  `main.tex:391-404`) — every diameter segment passes through two distinct vertices of `T`,
  classified into (1) two convex vertices, (2) one reflex and one convex vertex, or (3) two reflex
  vertices.
* `Papers.arxiv_2206_02396.exists_diameter_touching_base`: every 1.5D terrain has a diameter
  segment with at least one endpoint on `ℬ`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Reflex/Convex Helpers -/

/-- Every reflex vertex belongs to `T.vertices`. -/
theorem Terrain.IsReflexVertex.mem_vertices {T : Terrain} {v : Point} (h : T.IsReflexVertex v) :
    v ∈ T.vertices := by
  obtain ⟨i, _, _, rfl, _⟩ := h
  exact T.upperVertex_mem_vertices i

/-- Every vertex of `T` is either convex or reflex (mutually exclusive). -/
theorem Terrain.mem_vertices_iff_convex_or_reflex (T : Terrain) (v : Point) :
    v ∈ T.vertices ↔ T.IsConvexVertex v ∨ T.IsReflexVertex v := by
  constructor
  · exact T.isConvexVertex_or_isReflexVertex
  · rintro (⟨hv, _⟩ | hr)
    · exact hv
    · exact hr.mem_vertices

/-! ## Purely Algebraic Convexity Helpers for Lemma 4 -/

/-- Parallelogram-law strict convexity of squared distance along any line `p + t • d` (`d ≠ 0`). -/
private theorem max_dist_shift_gt {p q d : Point} (hd : d ≠ 0) {t : ℝ} (ht : 0 < t) :
    dist p q < max (dist (p + t • d) q) (dist (p - t • d) q) := by
  have hdn : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    exact hd (point_ext h0 h1)
  have hsq : 2 * dist p q ^ 2 < dist (p + t • d) q ^ 2 + dist (p - t • d) q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq, dist_sq_eq]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hEq :
        (p 0 + t * d 0 - q 0) ^ 2 + (p 1 + t * d 1 - q 1) ^ 2 +
          ((p 0 - t * d 0 - q 0) ^ 2 + (p 1 - t * d 1 - q 1) ^ 2) =
          2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) + 2 * t ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
      ring
    rw [hEq]
    nlinarith [sq_pos_of_pos ht]
  have hmax_sq : dist p q ^ 2 < max (dist (p + t • d) q ^ 2) (dist (p - t • d) q ^ 2) := by
    rcases le_total (dist (p + t • d) q ^ 2) (dist (p - t • d) q ^ 2) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  rcases lt_max_iff.mp hmax_sq with h1 | h2
  · refine lt_max_of_lt_left ?_
    have := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this
  · refine lt_max_of_lt_right ?_
    have := Real.sqrt_lt_sqrt (sq_nonneg _) h2
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

/-- Purely algebraic strict convexity of `s ↦ h * √(1 + s²) / (a + b * s)` at `s = 0`
(the exact secant-rotation identity without trigonometry or calculus). -/
private theorem sec_rotation_strict_sum {h a b s : ℝ} (hh : 0 < h) (ha : 0 < a) (hs : s ≠ 0)
    (hp : 0 < a + b * s) (hm : 0 < a - b * s) :
    2 * (h / a) <
      h * Real.sqrt (1 + s ^ 2) / (a + b * s) + h * Real.sqrt (1 + s ^ 2) / (a - b * s) := by
  have hsqrt_gt : 1 < Real.sqrt (1 + s ^ 2) := by
    have h1 : (1 : ℝ) ^ 2 < 1 + s ^ 2 := by nlinarith [sq_pos_of_ne_zero hs]
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    simpa using h2
  have hprod : (a + b * s) * (a - b * s) = a ^ 2 - (b * s) ^ 2 := by ring
  have hsum :
      h * Real.sqrt (1 + s ^ 2) / (a + b * s) + h * Real.sqrt (1 + s ^ 2) / (a - b * s) =
        2 * h * a * Real.sqrt (1 + s ^ 2) / (a ^ 2 - (b * s) ^ 2) := by
    rw [← hprod, div_add_div _ _ hp.ne' hm.ne']
    congr 1; ring
  rw [hsum]
  have hden_pos : 0 < a ^ 2 - (b * s) ^ 2 := by
    rw [← hprod]; exact mul_pos hp hm
  rw [show 2 * (h / a) = 2 * h / a by ring, div_lt_div_iff₀ ha hden_pos]
  have h1 : a ^ 2 - (b * s) ^ 2 ≤ a ^ 2 := by linarith [sq_nonneg (b * s)]
  have h2 : a ^ 2 < a ^ 2 * Real.sqrt (1 + s ^ 2) := by nlinarith [sq_pos_of_pos ha]
  nlinarith [mul_pos (show (0 : ℝ) < 2 by norm_num) hh]

/-! ## Basic Properties of Diameter Segments -/

/-- `reflectX` preserves `terrainDiameter`. -/
theorem Terrain.reflect_terrainDiameter (T : Terrain) :
    terrainDiameter T.reflect = terrainDiameter T := by
  have hdist_refl : ∀ u v : Point, dist (reflectX u) (reflectX v) = dist u v := fun u v ↦ by
    rw [dist_eq_sqrt, dist_eq_sqrt]
    simp only [reflectX_zero, reflectX_one]
    congr 1; ring
  apply le_antisymm
  · obtain ⟨u, v, huv, hopt⟩ := exists_isDiameterSegment T.reflect
    rw [← hopt]
    have huv' : T.Visible (reflectX u) (reflectX v) := by
      rw [← T.reflect_visible]; simpa using huv
    rw [← hdist_refl u v]
    exact dist_le_terrainDiameter huv'
  · obtain ⟨u, v, huv, hopt⟩ := exists_isDiameterSegment T
    rw [← hopt]
    have huv' : T.reflect.Visible (reflectX u) (reflectX v) := T.reflect_visible.mpr huv
    rw [← hdist_refl u v]
    exact dist_le_terrainDiameter huv'

/-- `reflectX` preserves `IsDiameterSegment`. -/
theorem Terrain.reflect_isDiameterSegment {T : Terrain} {p q : Point}
    (h : IsDiameterSegment T p q) :
    IsDiameterSegment T.reflect (reflectX q) (reflectX p) := by
  refine ⟨(T.reflect_visible.mpr h.1).symm, ?_⟩
  rw [T.reflect_terrainDiameter, ← h.2, dist_comm (reflectX q) (reflectX p),
    dist_eq_sqrt, dist_eq_sqrt]
  simp only [reflectX_zero, reflectX_one]
  congr 1; ring

/-- **No diameter segment of a 1.5D terrain can be vertical**: perturbing its lower endpoint
horizontally within an incident knot interval stays inside `T` and strictly increases length. -/
theorem diameter_nonvertical {T : Terrain} {p q : Point} (h : IsDiameterSegment T p q) :
    p 0 ≠ q 0 := by
  intro heq
  have hp := h.1 (left_mem_segment ℝ p q)
  have hq := h.1 (right_mem_segment ℝ p q)
  have hdpq : dist p q = |p 1 - q 1| := by
    rw [dist_eq_sqrt, heq, sub_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  have hpos : 0 < dist p q := h.2 ▸ terrainDiameter_pos T
  let x : ℝ := p 0
  let top := mkPt x (T.upperEnv x)
  have hq2 : q 1 ≤ T.upperEnv x := by simpa only [x, heq] using hq.2.2.2
  have htop_reg : top ∈ T.region := ⟨hp.1, hp.2.1, T.upperEnv_nonneg hp.1 hp.2.1, le_refl _⟩
  have hle_top : dist p q ≤ T.upperEnv x := by
    rw [hdpq, abs_le]
    exact ⟨by linarith [hp.2.2.1, hq2], by linarith [hq.2.2.1, hp.2.2.2]⟩
  have htop_pos : 0 < T.upperEnv x := hpos.trans_le hle_top
  obtain ⟨j, hj1, hj2⟩ := T.exists_edge_containing hp.1 hp.2.1
  rcases lt_or_eq_of_le hj2 with hltR | heqR
  · let δ : ℝ := (T.xs j.succ - x) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hltR)
    let bot' := mkPt (x + δ) 0
    have hbot'_base : bot' ∈ T.base :=
      ⟨by simp only [bot', mkPt_zero]; linarith [hp.1],
        by simp only [bot', mkPt_zero, δ]
           exact (show x + (T.xs j.succ - x) / 2 ≤ T.xs j.succ by linarith).trans
             (T.hxs.monotone (Fin.le_last _)), rfl⟩
    have hvis' : T.Visible top bot' := by
      rw [T.visible_iff_knots htop_reg (T.base_subset_region hbot'_base) (by simp [top, bot', hδ])]
      intro k hk1 hk2
      exfalso
      have h1 : j.castSucc < k := T.hxs.lt_iff_lt.mp (hj1.trans_lt (by simpa [top] using hk1))
      have h2 : k < j.succ :=
        T.hxs.lt_iff_lt.mp ((by simpa [bot'] using hk2 : T.xs k < x + δ).trans_le
          (by simp only [δ]; linarith))
      change j.val < k.val at h1; change k.val < j.val + 1 at h2; omega
    have hd_gt : T.upperEnv x < dist top bot' := by
      rw [dist_mkPt]
      have hsq : T.upperEnv x ^ 2 < (x - (x + δ)) ^ 2 + (T.upperEnv x - 0) ^ 2 := by
        nlinarith [sq_pos_of_pos hδ]
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq htop_pos.le] at h1
    linarith [dist_le_terrainDiameter hvis', h.2]
  · have hltL : T.xs j.castSucc < x := by
      have hlt := T.hxs j.castSucc_lt_succ
      dsimp only [x]; linarith
    let δ : ℝ := (x - T.xs j.castSucc) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hltL)
    let bot' := mkPt (x - δ) 0
    have hbot'_base : bot' ∈ T.base :=
      ⟨(T.hxs.monotone (Fin.zero_le j.castSucc)).trans
          (by simp only [bot', mkPt_zero, δ]; linarith [hltL]),
        by simp only [bot', mkPt_zero]; linarith [hp.2.1], rfl⟩
    have hvis' : T.Visible bot' top := by
      rw [T.visible_iff_knots (T.base_subset_region hbot'_base) htop_reg (by simp [top, bot', hδ])]
      intro k hk1 hk2
      exfalso
      have h1 : j.castSucc < k := T.hxs.lt_iff_lt.mp
        ((by simp only [δ]; linarith : T.xs j.castSucc ≤ x - δ).trans_lt
          (by simpa [bot'] using hk1))
      have h2 : k < j.succ :=
        T.hxs.lt_iff_lt.mp ((by simpa [top] using hk2 : T.xs k < x).trans_le hj2)
      change j.val < k.val at h1; change k.val < j.val + 1 at h2; omega
    have hd_gt : T.upperEnv x < dist bot' top := by
      rw [dist_mkPt]
      have hsq : T.upperEnv x ^ 2 < (x - δ - x) ^ 2 + (0 - T.upperEnv x) ^ 2 := by
        nlinarith [sq_pos_of_pos hδ]
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq htop_pos.le] at h1
    linarith [dist_le_terrainDiameter hvis', h.2]

/-- Both endpoints of any diameter segment lie on `T.boundary`. -/
theorem diameter_endpoints_on_boundary {T : Terrain} {p q : Point} (h : IsDiameterSegment T p q) :
    p ∈ T.boundary ∧ q ∈ T.boundary := by
  have hright : ∀ (T' : Terrain) (u v : Point), IsDiameterSegment T' u v → u 0 < v 0 →
      v ∈ T'.boundary := by
    intro T' u v hopt huv
    by_contra hnot
    have hu := hopt.1 (left_mem_segment ℝ u v)
    have hv := hopt.1 (right_mem_segment ℝ u v)
    have hvL : T'.leftX < v 0 := lt_of_le_of_ne hv.1 fun heq ↦ hnot (Or.inr ⟨hv, Or.inl heq.symm⟩)
    have hvR : v 0 < T'.rightX := lt_of_le_of_ne hv.2.1 fun heq ↦ hnot (Or.inr ⟨hv, Or.inr heq⟩)
    have hv0 : 0 < v 1 := lt_of_le_of_ne hv.2.2.1 fun heq ↦
      hnot (Or.inl (Or.inl ⟨hv.1, hv.2.1, heq.symm⟩))
    have hvU : v 1 < T'.upperEnv (v 0) := lt_of_le_of_ne hv.2.2.2 fun heq ↦
      hnot (Or.inl (Or.inr ⟨hv.1, hv.2.1, heq⟩))
    let vx : ℝ := v 0
    let vy : ℝ := v 1
    let dx : ℝ := v 0 - u 0
    let dy : ℝ := v 1 - u 1
    have hcont_x : ContinuousAt (fun ε : ℝ ↦ vx + ε * dx) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hcont_y : ContinuousAt (fun ε : ℝ ↦ vy + ε * dy) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hcont_up : ContinuousAt (fun ε : ℝ ↦ T'.upperEnv (vx + ε * dx) - (vy + ε * dy)) 0 := by
      have hcu : ContinuousAt T'.upperEnv (vx + 0 * dx) := by
        rw [zero_mul, add_zero]
        exact T'.continuousOn_upperEnv.continuousAt (Icc_mem_nhds hvL hvR)
      exact (ContinuousAt.comp (g := T'.upperEnv) (f := fun ε : ℝ ↦ vx + ε * dx) hcu hcont_x).sub
        hcont_y
    have hnhds : ∀ᶠ ε in nhds (0 : ℝ),
        vx + ε * dx < T'.rightX ∧
        0 < vy + ε * dy ∧
        vy + ε * dy < T'.upperEnv (vx + ε * dx) ∧
        ∀ i : Fin (T'.m + 1), vx < T'.xs i → vx + ε * dx < T'.xs i := by
      have h1 := hcont_x.eventually (Iio_mem_nhds (by
        change vx + 0 * dx < T'.rightX; rw [zero_mul, add_zero]; exact hvR))
      have h2 := hcont_y.eventually (Ioi_mem_nhds (by
        change 0 < vy + 0 * dy; rw [zero_mul, add_zero]; exact hv0))
      have h3 := (hcont_up.eventually (Ioi_mem_nhds (by
        change 0 < T'.upperEnv (vx + 0 * dx) - (vy + 0 * dy)
        simp only [zero_mul, add_zero]; exact sub_pos.mpr hvU))).mono fun _ hε ↦ sub_pos.mp hε
      have h4 : ∀ᶠ ε in nhds (0 : ℝ), ∀ i : Fin (T'.m + 1), vx < T'.xs i →
          vx + ε * dx < T'.xs i := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : vx < T'.xs i
        · exact (hcont_x.eventually (Iio_mem_nhds (by
            change vx + 0 * dx < T'.xs i; rw [zero_mul, add_zero]; exact hi))).mono
            fun ε hε _ ↦ hε
        · exact Filter.Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
      filter_upwards [h1, h2, h3, h4] with ε h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ :=
      ⟨δ / 2, half_pos hδ_pos, half_lt_self hδ_pos⟩
    have hε := hδ (y := ε) (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt)
    let v' := mkPt (vx + ε * dx) (vy + ε * dy)
    have hv'_reg : v' ∈ T'.region :=
      ⟨by simp only [v', mkPt_zero, vx, dx]; linarith [mul_pos hε_pos (sub_pos.mpr huv)],
        hε.1.le, hε.2.1.le, hε.2.2.1.le⟩
    have hvis' : T'.Visible u v' := by
      rw [T'.visible_iff_knots hu hv'_reg
        (by simp only [v', mkPt_zero, vx, dx]; nlinarith [sub_pos.mpr huv])]
      intro i hi1 hi2
      have hxi_le : T'.xs i ≤ v 0 := by
        by_contra hgt; push Not at hgt
        have := hε.2.2.2 i hgt
        simp only [v', mkPt_zero] at hi2
        linarith
      have hline : lineY u v' (T'.xs i) = lineY u v (T'.xs i) := by
        simp only [lineY_eq_formula, v', mkPt_zero, mkPt_one, vx, vy, dx, dy]
        have h1 : v 0 - u 0 ≠ 0 := (sub_pos.mpr huv).ne'
        have h2 : v 0 + ε * (v 0 - u 0) - u 0 = (1 + ε) * (v 0 - u 0) := by ring
        have h3 : v 1 + ε * (v 1 - u 1) - u 1 = (1 + ε) * (v 1 - u 1) := by ring
        have h4 : 1 + ε ≠ 0 := by linarith
        rw [h2, h3]; field_simp [h1, h4]
      rw [hline]
      rcases eq_or_lt_of_le hxi_le with hxi_eq | hxi_lt
      · rw [hxi_eq, lineY_right huv.ne, ← T'.upperEnv_knot i, hxi_eq]
        exact hvU.le
      · exact (T'.visible_iff_knots hu hv huv).mp hopt.1 i hi1 hxi_lt
    have hd_gt : dist u v < dist u v' := by
      rw [dist_eq_sqrt, dist_eq_sqrt]
      have hEq : (u 0 - v' 0) ^ 2 + (u 1 - v' 1) ^ 2 =
          (1 + ε) ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
        simp only [v', mkPt_zero, mkPt_one, vx, vy, dx, dy]; ring
      rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      have hpos : 0 < Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
        rw [← dist_eq_sqrt, hopt.2]; exact terrainDiameter_pos T'
      nlinarith
    linarith [dist_le_terrainDiameter hvis', hopt.2]
  rcases lt_or_gt_of_ne (diameter_nonvertical h) with hpq | hqp
  · refine ⟨?_, hright T p q h hpq⟩
    have h' := hright T.reflect (reflectX q) (reflectX p) (T.reflect_isDiameterSegment h)
      (by simp; linarith)
    exact (T.mem_reflect_boundary p).mp h'
  · have hsym : IsDiameterSegment T q p := ⟨h.1.symm, by rw [dist_comm, h.2]⟩
    refine ⟨hright T q p hsym hqp, ?_⟩
    have h' := hright T.reflect (reflectX p) (reflectX q) (T.reflect_isDiameterSegment hsym)
      (by simp; linarith)
    exact (T.mem_reflect_boundary q).mp h'

/-- Every boundary point of `T` that is not a vertex lies strictly in the interior of a boundary
edge of `T`, yielding a nonzero tangent direction `d` along which small perturbations stay in
`T.boundary ⊆ T.region`. -/
private theorem exists_boundary_tangent {T : Terrain} {p : Point}
    (hp_bd : p ∈ T.boundary) (hp_nv : p ∉ T.vertices) :
    ∃ d : Point, d ≠ 0 ∧
      ∃ η > 0, ∀ t : ℝ, |t| ≤ η → p + t • d ∈ T.region := by
  rcases hp_bd with (hp_base | hp_up) | ⟨hp_reg, hp_wall⟩
  · have hL : T.leftX < p 0 := lt_of_le_of_ne hp_base.1 fun heq ↦ by
      have hp_eq : p = T.leftBase := point_ext heq.symm hp_base.2.2
      exact hp_nv (hp_eq ▸ T.leftBase_mem_vertices)
    have hR : p 0 < T.rightX := lt_of_le_of_ne hp_base.2.1 fun heq ↦ by
      have hp_eq : p = T.rightBase := point_ext heq hp_base.2.2
      exact hp_nv (hp_eq ▸ T.rightBase_mem_vertices)
    refine ⟨mkPt 1 0, fun h ↦ by have := congrArg (· 0) h; simp at this,
      min (p 0 - T.leftX) (T.rightX - p 0), lt_min (sub_pos.mpr hL) (sub_pos.mpr hR), fun t ht ↦ ?_⟩
    have h1 := abs_le.mp (ht.trans (min_le_left _ _))
    have h2 := abs_le.mp (ht.trans (min_le_right _ _))
    exact T.base_subset_region ⟨by simp; linarith, by simp; linarith, by simp [hp_base.2.2]⟩
  · obtain ⟨j, hj1, hj2⟩ := T.exists_edge_containing hp_up.1 hp_up.2.1
    have h1 : T.xs j.castSucc < p 0 := lt_of_le_of_ne hj1 fun heq ↦ by
      have hp_eq : p = T.upperVertex j.castSucc :=
        point_ext heq.symm (by rw [hp_up.2.2, ← heq, T.upperEnv_knot]; rfl)
      exact hp_nv (hp_eq ▸ T.upperVertex_mem_vertices _)
    have h2 : p 0 < T.xs j.succ := lt_of_le_of_ne hj2 fun heq ↦ by
      have hp_eq : p = T.upperVertex j.succ :=
        point_ext heq (by rw [hp_up.2.2, heq, T.upperEnv_knot]; rfl)
      exact hp_nv (hp_eq ▸ T.upperVertex_mem_vertices _)
    let dx := T.xs j.succ - T.xs j.castSucc
    let dy := T.ys j.succ - T.ys j.castSucc
    have hdx : 0 < dx := sub_pos.mpr (T.hxs j.castSucc_lt_succ)
    let d := mkPt 1 (dy / dx)
    refine ⟨d, fun h ↦ by have := congrArg (· 0) h; simp [d] at this,
      min (p 0 - T.xs j.castSucc) (T.xs j.succ - p 0),
      lt_min (sub_pos.mpr h1) (sub_pos.mpr h2), fun t ht ↦ ?_⟩
    have ht1 := abs_le.mp (ht.trans (min_le_left _ _))
    have ht2 := abs_le.mp (ht.trans (min_le_right _ _))
    have hx1 : T.xs j.castSucc ≤ (p + t • d) 0 := by simp [d]; linarith
    have hx2 : (p + t • d) 0 ≤ T.xs j.succ := by simp [d]; linarith
    have hy_eq : (p + t • d) 1 = T.upperEnv ((p + t • d) 0) := by
      rw [T.upperEnv_eq_edgeLinear j hx1 hx2]
      have hp_lin : p 1 = T.edgeLinear j (p 0) := by
        rw [hp_up.2.2, T.upperEnv_eq_edgeLinear j hj1 hj2]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d, mkPt_zero, mkPt_one,
        hp_lin, Terrain.edgeLinear_eq_formula, dx, dy]
      field_simp [hdx.ne']; ring
    exact T.upperBoundary_subset_region
      ⟨(T.hxs.monotone (Fin.zero_le _)).trans hx1,
        hx2.trans (T.hxs.monotone (Fin.le_last _)), hy_eq⟩
  · have hy0 : 0 < p 1 := lt_of_le_of_ne hp_reg.2.2.1 fun heq ↦ by
      rcases hp_wall with hL | hR
      · have hp_eq : p = T.leftBase := point_ext hL heq.symm
        exact hp_nv (hp_eq ▸ T.leftBase_mem_vertices)
      · have hp_eq : p = T.rightBase := point_ext hR heq.symm
        exact hp_nv (hp_eq ▸ T.rightBase_mem_vertices)
    have hyU : p 1 < T.upperEnv (p 0) := lt_of_le_of_ne hp_reg.2.2.2 fun heq ↦ by
      rcases hp_wall with hL | hR
      · have hp_eq : p = T.upperVertex 0 :=
          point_ext hL (by rw [heq, hL, Terrain.leftX_eq_xs_zero, T.upperEnv_knot]; rfl)
        exact hp_nv (hp_eq ▸ T.upperVertex_mem_vertices 0)
      · have hp_eq : p = T.upperVertex (Fin.last T.m) :=
          point_ext hR (by rw [heq, hR, Terrain.rightX_eq_xs_last, T.upperEnv_knot]; rfl)
        exact hp_nv (hp_eq ▸ T.upperVertex_mem_vertices (Fin.last T.m))
    refine ⟨mkPt 0 1, fun h ↦ by have := congrArg (· 1) h; simp at this,
      min (p 1) (T.upperEnv (p 0) - p 1), lt_min hy0 (sub_pos.mpr hyU), fun t ht ↦ ?_⟩
    have ht1 := abs_le.mp (ht.trans (min_le_left _ _))
    have ht2 := abs_le.mp (ht.trans (min_le_right _ _))
    have hx_same : (p + t • mkPt 0 1) 0 = p 0 := by simp
    exact ⟨hx_same ▸ hp_reg.1, hx_same ▸ hp_reg.2.1, by simp; linarith,
      by rw [hx_same]; simp; linarith⟩

/-! ## Modular Contradiction Helpers for Lemma 4 -/

/-- If `u ∉ T.vertices` and no vertex lies on `segment ℝ u v \ {v}`, wiggling `u` along its
boundary edge strictly increases `dist` by the parallelogram law. -/
private theorem diameter_wiggle_left (T : Terrain) (u v : Point)
    (hopt : IsDiameterSegment T u v) (huv : u 0 < v 0) (hu_nv : u ∉ T.vertices)
    (huniq : ∀ w ∈ T.vertices, w ∈ segment ℝ u v → w = v) : False := by
  obtain ⟨hu_bd, _⟩ := diameter_endpoints_on_boundary hopt
  have hu_r := hopt.1 (left_mem_segment ℝ u v)
  have hv_r := hopt.1 (right_mem_segment ℝ u v)
  obtain ⟨d, hd_ne, η, hη_pos, hη⟩ := exists_boundary_tangent hu_bd hu_nv
  have hmar : ∀ i : Fin (T.m + 1), u 0 ≤ T.xs i → T.xs i < v 0 →
      lineY u v (T.xs i) < T.ys i := by
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi1 with h1eq | h1lt
    · rw [← h1eq, lineY_left]
      refine lt_of_le_of_ne (by rw [← T.upperEnv_knot i, ← h1eq]; exact hu_r.2.2.2) fun hy ↦ ?_
      have hu_eq : u = T.upperVertex i := point_ext h1eq hy
      exact hu_nv (hu_eq ▸ T.upperVertex_mem_vertices i)
    · have hle := (T.visible_iff_knots hu_r hv_r huv).mp hopt.1 i h1lt hi2
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hmem : T.upperVertex i ∈ segment ℝ u v := by
        have h := mkPt_lineY_mem_segment huv h1lt.le hi2.le
        have hpt : mkPt (T.xs i) (lineY u v (T.xs i)) = T.upperVertex i :=
          point_ext (by simp) (by simp [heq])
        rwa [hpt] at h
      have hwv := huniq (T.upperVertex i) (T.upperVertex_mem_vertices i) hmem
      have : T.xs i = v 0 := congrArg (· 0) hwv
      linarith
  have hx_cont : ContinuousAt (fun t : ℝ ↦ ((u + t • d) 0 : ℝ)) 0 := by
    change ContinuousAt (fun t : ℝ ↦ (u 0 : ℝ) + t * (d 0 : ℝ)) 0
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hy_cont : ContinuousAt (fun t : ℝ ↦ ((u + t • d) 1 : ℝ)) 0 := by
    change ContinuousAt (fun t : ℝ ↦ (u 1 : ℝ) + t * (d 1 : ℝ)) 0
    exact continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hcont_line : ∀ i : Fin (T.m + 1),
      ContinuousAt (fun t : ℝ ↦ lineY (u + t • d) v (T.xs i)) 0 := by
    intro i; simp only [lineY_eq_formula]
    exact hy_cont.add ((continuousAt_const.sub hy_cont).mul
      ((continuousAt_const.sub hx_cont).div (continuousAt_const.sub hx_cont) (by
        change (v 0 : ℝ) - ((u + (0 : ℝ) • d) 0 : ℝ) ≠ 0; simp; linarith)))
  have hnhds : ∀ᶠ t in nhds (0 : ℝ),
      |t| ≤ η ∧ (u + t • d) 0 < v 0 ∧
      (∀ i : Fin (T.m + 1), T.xs i < u 0 → T.xs i < (u + t • d) 0) ∧
      (∀ i : Fin (T.m + 1), u 0 ≤ T.xs i → T.xs i < v 0 →
        lineY (u + t • d) v (T.xs i) < T.ys i) := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), |t| ≤ η :=
      (continuousAt_id.abs.eventually (Iio_mem_nhds (by simpa using hη_pos))).mono fun t ht ↦ ht.le
    have h2 : ∀ᶠ t in nhds (0 : ℝ), (u + t • d) 0 < v 0 :=
      hx_cont.eventually (Iio_mem_nhds (by change (u + (0 : ℝ) • d) 0 < v 0; simpa using huv))
    have h3 : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin (T.m + 1),
        T.xs i < u 0 → T.xs i < (u + t • d) 0 := by
      rw [Filter.eventually_all]; intro i
      by_cases hi : T.xs i < u 0
      · exact (hx_cont.eventually (Ioi_mem_nhds (by
          change T.xs i < (u + (0 : ℝ) • d) 0; simpa using hi))).mono fun t ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
    have h4 : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin (T.m + 1),
        u 0 ≤ T.xs i → T.xs i < v 0 → lineY (u + t • d) v (T.xs i) < T.ys i := by
      rw [Filter.eventually_all]; intro i
      by_cases hi : u 0 ≤ T.xs i ∧ T.xs i < v 0
      · exact ((hcont_line i).eventually (Iio_mem_nhds (by
          change lineY (u + (0 : ℝ) • d) v (T.xs i) < T.ys i
          simpa using hmar i hi.1 hi.2))).mono fun t ht _ _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hi ⟨h1, h2⟩).elim
    filter_upwards [h1, h2, h3, h4] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ t < δ :=
    ⟨δ / 2, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have ht_p := hδ (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt)
  have ht_m := hδ (y := -t) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]; exact ht_lt)
  have hvis_t : ∀ s : ℝ,
      (|s| ≤ η ∧ (u + s • d) 0 < v 0 ∧
        (∀ i : Fin (T.m + 1), T.xs i < u 0 → T.xs i < (u + s • d) 0) ∧
        (∀ i : Fin (T.m + 1), u 0 ≤ T.xs i → T.xs i < v 0 →
          lineY (u + s • d) v (T.xs i) < T.ys i)) →
      T.Visible (u + s • d) v := by
    intro s ⟨hsη, hsuv, hsk, hsm⟩
    rw [T.visible_iff_knots (hη s hsη) hv_r hsuv]
    intro i hi1 hi2
    have hge : u 0 ≤ T.xs i := by
      by_contra hlt; push Not at hlt
      linarith [hsk i hlt]
    exact (hsm i hge hi2).le
  have hv1 := hvis_t t ht_p
  have hv2 : T.Visible (u - t • d) v := by
    have hEq : u - t • d = u + (-t) • d := by ext i; simp; ring
    rw [hEq]; exact hvis_t (-t) ht_m
  have hmax_lt := max_dist_shift_gt (p := u) (q := v) hd_ne ht_pos
  have hmax_le : max (dist (u + t • d) v) (dist (u - t • d) v) ≤ terrainDiameter T :=
    max_le (dist_le_terrainDiameter hv1) (dist_le_terrainDiameter hv2)
  linarith [hopt.2]

/-- If the boundary tangent `d` at `u` is collinear with diameter `u -- z`, sliding `u` away from
`z` along `d` yields a strictly longer visible segment. -/
private theorem diameter_slide_collinear (T : Terrain) (u w z d : Point) (η : ℝ)
    (hopt : IsDiameterSegment T u z) (huw : u 0 < w 0) (hwz : w 0 < z 0)
    (hw_seg : w ∈ segment ℝ u z) (hd_ne : d ≠ 0) (hη : 0 < η)
    (hη_reg : ∀ t, |t| ≤ η → u + t • d ∈ T.region)
    (hcol : cross2 u (u + d) w = 0) : False := by
  have hu_r := hopt.1 (left_mem_segment ℝ u z)
  have hz_r := hopt.1 (right_mem_segment ℝ u z)
  have huz : u 0 < z 0 := huw.trans hwz
  have hcross_z : cross2 u (u + d) z = 0 := by
    obtain ⟨τ, ⟨hτ0, _⟩, hwx, hwy⟩ := mem_segment_iff_exists_t.mp hw_seg
    have hτ_pos : 0 < τ := by
      by_contra h0; push Not at h0
      have : τ = 0 := le_antisymm h0 hτ0
      rw [this] at hwx; linarith
    have hEq : cross2 u (u + d) w = τ * cross2 u (u + d) z := by
      simp only [cross2_eq_det, PiLp.add_apply, hwx, hwy]; ring
    rw [hEq] at hcol
    exact (mul_eq_zero.mp hcol).resolve_left hτ_pos.ne'
  have hd0_ne : d 0 ≠ 0 := by
    intro hd0
    simp only [cross2_eq_det, PiLp.add_apply, add_sub_cancel_left, hd0, zero_mul, zero_sub,
      neg_eq_zero] at hcross_z
    have hd1 : d 1 = 0 := (mul_eq_zero.mp hcross_z).resolve_right (sub_pos.mpr huz).ne'
    exact hd_ne (point_ext hd0 hd1)
  let sgn : ℝ := if 0 < d 0 then -1 else 1
  have hsgn_abs : |sgn| = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hsd_neg : sgn * d 0 < 0 := by
    simp only [sgn]; split_ifs with hpos
    · linarith
    · have hlt : d 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd0_ne
      linarith
  let ux : ℝ := u 0
  let sd : ℝ := sgn * d 0
  have hcont_u : ContinuousAt (fun t : ℝ ↦ ux + t * sd) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  have hnhds : ∀ᶠ t in nhds (0 : ℝ),
      |t| ≤ η ∧ ∀ i : Fin (T.m + 1), T.xs i < ux → T.xs i < ux + t * sd := by
    have h1 : ∀ᶠ t in nhds (0 : ℝ), |t| ≤ η :=
      (continuousAt_id.abs.eventually (Iio_mem_nhds (by simpa using hη))).mono fun t ht ↦ ht.le
    have h2 : ∀ᶠ t in nhds (0 : ℝ), ∀ i : Fin (T.m + 1), T.xs i < ux → T.xs i < ux + t * sd := by
      rw [Filter.eventually_all]; intro i
      by_cases hi : T.xs i < ux
      · exact (hcont_u.eventually (Ioi_mem_nhds (by
          change T.xs i < ux + 0 * sd; rw [zero_mul, add_zero]; exact hi))).mono fun t ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
    filter_upwards [h1, h2] with t h1 h2; exact ⟨h1, h2⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ t < δ :=
    ⟨δ / 2, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have ht := hδ (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt)
  let u' := u + (t * sgn) • d
  have hu'_reg : u' ∈ T.region := hη_reg (t * sgn) (by rw [abs_mul, hsgn_abs, mul_one]; exact ht.1)
  have hu'_lt_u : u' 0 < u 0 := by
    simp only [u', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hvis' : T.Visible u' z := by
    rw [T.visible_iff_knots hu'_reg hz_r (hu'_lt_u.trans huz)]
    intro i hi1 hi2
    have hxi_ge : u 0 ≤ T.xs i := by
      by_contra hlt; push Not at hlt
      have hti := ht.2 i hlt
      simp only [u', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi1
      simp only [ux, sd] at hti
      linarith
    have hline : lineY u' z (T.xs i) = lineY u z (T.xs i) := by
      simp only [lineY_eq_formula, u', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : z 0 - u 0 ≠ 0 := (sub_pos.mpr huz).ne'
      have h2 : z 0 - (u 0 + t * sgn * d 0) ≠ 0 := by
        simp only [u', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu'_lt_u
        linarith
      simp only [cross2_eq_det, PiLp.add_apply, add_sub_cancel_left] at hcross_z
      field_simp [h1, h2]
      linear_combination -(t * sgn * (z 0 - T.xs i)) * hcross_z
    rw [hline]
    rcases eq_or_lt_of_le hxi_ge with hxi_eq | hxi_lt
    · rw [← hxi_eq, lineY_left, ← T.upperEnv_knot i, ← hxi_eq]
      exact hu_r.2.2.2
    · exact (T.visible_iff_knots hu_r hz_r huz).mp hopt.1 i hxi_lt hi2
  have hd_gt : dist u z < dist u' z := by
    have hrat : u' 0 - z 0 = (1 + (-t * sgn * d 0) / (z 0 - u 0)) * (u 0 - z 0) := by
      simp only [u', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : z 0 - u 0 ≠ 0 := (sub_pos.mpr huz).ne'
      field_simp [h1]; ring
    have hrat1 : u' 1 - z 1 = (1 + (-t * sgn * d 0) / (z 0 - u 0)) * (u 1 - z 1) := by
      simp only [u', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : z 0 - u 0 ≠ 0 := (sub_pos.mpr huz).ne'
      simp only [cross2_eq_det, PiLp.add_apply, add_sub_cancel_left] at hcross_z
      field_simp [h1]
      linear_combination -(t * sgn) * hcross_z
    let lam : ℝ := 1 + (-t * sgn * d 0) / (z 0 - u 0)
    have hlam_gt : 1 < lam := by
      simp only [lam]
      have hnum : 0 < -t * sgn * d 0 := by nlinarith
      linarith [div_pos hnum (sub_pos.mpr huz)]
    rw [dist_eq_sqrt, dist_eq_sqrt]
    have hEq : (u' 0 - z 0) ^ 2 + (u' 1 - z 1) ^ 2 =
        lam ^ 2 * ((u 0 - z 0) ^ 2 + (u 1 - z 1) ^ 2) := by
      rw [hrat, hrat1]; simp only [lam]; ring
    rw [hEq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hpos : 0 < Real.sqrt ((u 0 - z 0) ^ 2 + (u 1 - z 1) ^ 2) := by
      rw [← dist_eq_sqrt, hopt.2]; exact terrainDiameter_pos T
    nlinarith
  linarith [dist_le_terrainDiameter hvis', hopt.2]

private theorem sq_add_sq_pos_of_ne_zero {d : Point} (hd : d ≠ 0) : 0 < d 0 ^ 2 + d 1 ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  exact hd (point_ext (by simpa using h0) (by simpa using h1))

private theorem lineY_opposite_rays (vx vy ra rb dx dy : ℝ)
    (hden : (vx + rb * dx) - (vx + ra * (-dx)) ≠ 0) :
    lineY (mkPt (vx + ra * (-dx)) (vy + ra * (-dy)))
      (mkPt (vx + rb * dx) (vy + rb * dy)) vx = vy := by
  have hden' : (ra + rb) * dx ≠ 0 := fun h ↦ hden (by linarith)
  simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
  have h1 : vx + rb * dx - (vx + ra * -dx) = (ra + rb) * dx := by ring
  have h2 : vx - (vx + ra * -dx) = ra * dx := by ring
  have h3 : vy + rb * dy - (vy + ra * -dy) = (ra + rb) * dy := by ring
  rw [h1, h2, h3]
  have h4 : (ra + rb) * dy * (ra * dx / ((ra + rb) * dx)) = ra * dy := by
    rw [← mul_div_assoc, show (ra + rb) * dy * (ra * dx) = (ra * dy) * ((ra + rb) * dx) by ring,
      mul_div_cancel_right₀ _ hden']
  rw [h4]; ring

private theorem dist_opposite_rays (vx vy ra rb ux uy r : ℝ)
    (hu : ux ^ 2 + uy ^ 2 = 1) (hra : 0 < ra) (hrb : 0 < rb) :
    dist (mkPt (vx + ra * (-ux + r * uy)) (vy + ra * (-uy - r * ux)))
      (mkPt (vx + rb * (ux - r * uy)) (vy + rb * (uy + r * ux))) =
      ra * Real.sqrt (1 + r ^ 2) + rb * Real.sqrt (1 + r ^ 2) := by
  rw [dist_mkPt]
  have hsq :
      (vx + ra * (-ux + r * uy) - (vx + rb * (ux - r * uy))) ^ 2 +
        (vy + ra * (-uy - r * ux) - (vy + rb * (uy + r * ux))) ^ 2 =
        (ra + rb) ^ 2 * ((1 + r ^ 2) * (ux ^ 2 + uy ^ 2)) := by ring
  rw [hsq, hu, mul_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_pos hra hrb).le]
  ring

/-- Main pivot-rotation contradiction for Lemma 4: if `segment ℝ a b` contains a unique terrain
vertex `v = T.upperVertex kv` strictly in its interior and neither endpoint tangent is collinear
with `a -- b`, rotating around `v` by `±s` strictly increases `dist`. -/
private theorem diameter_pivot_rotate (T : Terrain) (a b v da db : Point)
    (ηa ηb t_v : ℝ) (kv : Fin (T.m + 1))
    (hopt : IsDiameterSegment T a b) (hab : a 0 < b 0)
    (ha_nv : a ∉ T.vertices) (hb_nv : b ∉ T.vertices)
    (hv_uniq : ∀ w ∈ T.vertices, w ∈ segment ℝ a b → w = v)
    (htv_pos : 0 < t_v) (htv_lt1 : t_v < 1)
    (hvx : v 0 = (1 - t_v) * a 0 + t_v * b 0) (hvy : v 1 = (1 - t_v) * a 1 + t_v * b 1)
    (hav_lt : a 0 < v 0) (hvb_lt : v 0 < b 0) (hkv : v = T.upperVertex kv)
    (hda_ne : da ≠ 0) (hηa_pos : 0 < ηa) (hηa : ∀ t, |t| ≤ ηa → a + t • da ∈ T.region)
    (hdb_ne : db ≠ 0) (hηb_pos : 0 < ηb) (hηb : ∀ t, |t| ≤ ηb → b + t • db ∈ T.region)
    (hcol_a : cross2 a (a + da) v ≠ 0) (hcol_b : cross2 b (b + db) v ≠ 0) : False := by
  have ha_reg := hopt.1 (left_mem_segment ℝ a b)
  have hb_reg := hopt.1 (right_mem_segment ℝ a b)
  let L : ℝ := dist a b
  have hL_pos : 0 < L := by dsimp only [L]; rw [hopt.2]; exact terrainDiameter_pos T
  let ux : ℝ := (b 0 - a 0) / L
  let uy : ℝ := (b 1 - a 1) / L
  have hu_unit : ux ^ 2 + uy ^ 2 = 1 := by
    have hLsq : L ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      dsimp only [L]; rw [dist_sq_eq]; ring
    simp only [ux, uy]; field_simp [hL_pos.ne']; linarith
  let crA : ℝ := cross2 a (a + da) v
  let sgnA : ℝ := if 0 < crA then -1 else 1
  let nax : ℝ := sgnA * (-da 1)
  let nay : ℝ := sgnA * da 0
  have h_ha_pos : 0 < (a 0 - v 0) * nax + (a 1 - v 1) * nay := by
    have hEq : (a 0 - v 0) * nax + (a 1 - v 1) * nay = -sgnA * crA := by
      simp only [nax, nay, crA, cross2_eq_det, PiLp.add_apply]; ring
    rw [hEq]; simp only [sgnA]; split_ifs with hp
    · linarith
    · have hneg : crA < 0 := lt_of_le_of_ne (not_lt.mp hp) hcol_a
      linarith
  let crB : ℝ := cross2 b (b + db) v
  let sgnB : ℝ := if 0 < crB then -1 else 1
  let nbx : ℝ := sgnB * (-db 1)
  let nby : ℝ := sgnB * db 0
  have h_hb_pos : 0 < (b 0 - v 0) * nbx + (b 1 - v 1) * nby := by
    have hEq : (b 0 - v 0) * nbx + (b 1 - v 1) * nby = -sgnB * crB := by
      simp only [nbx, nby, crB, cross2_eq_det, PiLp.add_apply]; ring
    rw [hEq]; simp only [sgnB]; split_ifs with hp
    · linarith
    · have hneg : crB < 0 := lt_of_le_of_ne (not_lt.mp hp) hcol_b
      linarith
  let ha_val : ℝ := (a 0 - v 0) * nax + (a 1 - v 1) * nay
  let hb_val : ℝ := (b 0 - v 0) * nbx + (b 1 - v 1) * nby
  have hav_vec_x : a 0 - v 0 = -(t_v * L) * ux := by
    simp only [ux, hvx]; field_simp [hL_pos.ne']; ring
  have hav_vec_y : a 1 - v 1 = -(t_v * L) * uy := by
    simp only [uy, hvy]; field_simp [hL_pos.ne']; ring
  have hbv_vec_x : b 0 - v 0 = (1 - t_v) * L * ux := by
    simp only [ux, hvx]; field_simp [hL_pos.ne']; ring
  have hbv_vec_y : b 1 - v 1 = (1 - t_v) * L * uy := by
    simp only [uy, hvy]; field_simp [hL_pos.ne']; ring
  let aa : ℝ := (-ux) * nax + (-uy) * nay
  let ba : ℝ := uy * nax + (-ux) * nay
  let ab : ℝ := ux * nbx + uy * nby
  let bb : ℝ := (-uy) * nbx + ux * nby
  have hha_eq : ha_val = t_v * L * aa := by
    simp only [ha_val, aa, hav_vec_x, hav_vec_y]; ring
  have hhb_eq : hb_val = (1 - t_v) * L * ab := by
    simp only [hb_val, ab, hbv_vec_x, hbv_vec_y]; ring
  have haa_pos : 0 < aa := by
    have hprod : 0 < t_v * L := mul_pos htv_pos hL_pos
    nlinarith [h_ha_pos, hha_eq]
  have hab_pos : 0 < ab := by
    have hprod : 0 < (1 - t_v) * L := mul_pos (sub_pos.mpr htv_lt1) hL_pos
    nlinarith [h_hb_pos, hhb_eq]
  let aFn : ℝ → Point := fun s ↦
    let r := ha_val / (aa + ba * s)
    mkPt (v 0 + r * (-ux + s * uy)) (v 1 + r * (-uy - s * ux))
  let bFn : ℝ → Point := fun s ↦
    let r := hb_val / (ab + bb * s)
    mkPt (v 0 + r * (ux - s * uy)) (v 1 + r * (uy + s * ux))
  have haFn0 : aFn 0 = a := by
    have hha : ha_val / aa = t_v * L := by rw [div_eq_iff haa_pos.ne']; linarith [hha_eq]
    refine point_ext ?_ ?_
    · simp only [aFn, mkPt_zero, mul_zero, add_zero, hha]; linarith [hav_vec_x]
    · simp only [aFn, mkPt_one, mul_zero, add_zero, hha]; linarith [hav_vec_y]
  have hbFn0 : bFn 0 = b := by
    have hhb : hb_val / ab = (1 - t_v) * L := by rw [div_eq_iff hab_pos.ne']; linarith [hhb_eq]
    refine point_ext ?_ ?_
    · simp only [bFn, mkPt_zero, mul_zero, add_zero, hhb]; linarith [hbv_vec_x]
    · simp only [bFn, mkPt_one, mul_zero, add_zero, hhb]; linarith [hbv_vec_y]
  let daSq : ℝ := da 0 ^ 2 + da 1 ^ 2
  have hdaSq : 0 < daSq := sq_add_sq_pos_of_ne_zero hda_ne
  have hdaSq_ne : da 0 ^ 2 + da 1 ^ 2 ≠ 0 := hdaSq.ne'
  let taFn : ℝ → ℝ :=
    fun s ↦ (((aFn s) 0 - a 0) * da 0 + ((aFn s) 1 - a 1) * da 1) / daSq
  have haFn_on_line : ∀ s, aa + ba * s ≠ 0 → aFn s = a + taFn s • da := by
    intro s hden
    have hperp : ((aFn s) 0 - a 0) * (-da 1) + ((aFn s) 1 - a 1) * da 0 = 0 := by
      have h1 : ((aFn s) 0 - v 0) * nax + ((aFn s) 1 - v 1) * nay = ha_val := by
        simp only [aFn, mkPt_zero, mkPt_one, add_sub_cancel_left]
        have hEq :
            ha_val / (aa + ba * s) * (-ux + s * uy) * nax +
              ha_val / (aa + ba * s) * (-uy - s * ux) * nay =
              ha_val * ((aa + ba * s) / (aa + ba * s)) := by
          simp only [aa, ba]; ring
        rw [hEq, div_self hden, mul_one]
      have h2 : ((aFn s) 0 - a 0) * nax + ((aFn s) 1 - a 1) * nay = 0 := by
        simp only [ha_val] at h1; linarith
      have hsgn_ne : sgnA ≠ 0 := by simp only [sgnA]; split_ifs <;> norm_num
      have h3 : sgnA * (((aFn s) 0 - a 0) * (-da 1) + ((aFn s) 1 - a 1) * da 0) = 0 := by
        simp only [nax, nay] at h2; linarith
      exact (mul_eq_zero.mp h3).resolve_left hsgn_ne
    refine point_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, taFn, daSq]
      field_simp [hdaSq_ne]; linear_combination -da 1 * hperp
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, taFn, daSq]
      field_simp [hdaSq_ne]; linear_combination da 0 * hperp
  let dbSq : ℝ := db 0 ^ 2 + db 1 ^ 2
  have hdbSq : 0 < dbSq := sq_add_sq_pos_of_ne_zero hdb_ne
  have hdbSq_ne : db 0 ^ 2 + db 1 ^ 2 ≠ 0 := hdbSq.ne'
  let tbFn : ℝ → ℝ :=
    fun s ↦ (((bFn s) 0 - b 0) * db 0 + ((bFn s) 1 - b 1) * db 1) / dbSq
  have hbFn_on_line : ∀ s, ab + bb * s ≠ 0 → bFn s = b + tbFn s • db := by
    intro s hden
    have hperp : ((bFn s) 0 - b 0) * (-db 1) + ((bFn s) 1 - b 1) * db 0 = 0 := by
      have h1 : ((bFn s) 0 - v 0) * nbx + ((bFn s) 1 - v 1) * nby = hb_val := by
        simp only [bFn, mkPt_zero, mkPt_one, add_sub_cancel_left]
        have hEq :
            hb_val / (ab + bb * s) * (ux - s * uy) * nbx +
              hb_val / (ab + bb * s) * (uy + s * ux) * nby =
              hb_val * ((ab + bb * s) / (ab + bb * s)) := by
          simp only [ab, bb]; ring
        rw [hEq, div_self hden, mul_one]
      have h2 : ((bFn s) 0 - b 0) * nbx + ((bFn s) 1 - b 1) * nby = 0 := by
        simp only [hb_val] at h1; linarith
      have hsgn_ne : sgnB ≠ 0 := by simp only [sgnB]; split_ifs <;> norm_num
      have h3 : sgnB * (((bFn s) 0 - b 0) * (-db 1) + ((bFn s) 1 - b 1) * db 0) = 0 := by
        simp only [nbx, nby] at h2; linarith
      exact (mul_eq_zero.mp h3).resolve_left hsgn_ne
    refine point_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tbFn, dbSq]
      field_simp [hdbSq_ne]; linear_combination -db 1 * hperp
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tbFn, dbSq]
      field_simp [hdbSq_ne]; linear_combination db 0 * hperp
  have hcont_ra : ContinuousAt (fun s : ℝ ↦ ha_val / (aa + ba * s)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by simp [haa_pos.ne'])
  have hcont_rb : ContinuousAt (fun s : ℝ ↦ hb_val / (ab + bb * s)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by simp [hab_pos.ne'])
  have hcont_ax : ContinuousAt (fun s : ℝ ↦ ((aFn s) 0 : ℝ)) 0 := by
    change ContinuousAt (fun s : ℝ ↦ (v 0 : ℝ) + ha_val / (aa + ba * s) * (-ux + s * uy)) 0
    exact continuousAt_const.add
      (hcont_ra.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
  have hcont_ay : ContinuousAt (fun s : ℝ ↦ ((aFn s) 1 : ℝ)) 0 := by
    change ContinuousAt (fun s : ℝ ↦ (v 1 : ℝ) + ha_val / (aa + ba * s) * (-uy - s * ux)) 0
    exact continuousAt_const.add
      (hcont_ra.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
  have hcont_bx : ContinuousAt (fun s : ℝ ↦ ((bFn s) 0 : ℝ)) 0 := by
    change ContinuousAt (fun s : ℝ ↦ (v 0 : ℝ) + hb_val / (ab + bb * s) * (ux - s * uy)) 0
    exact continuousAt_const.add
      (hcont_rb.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
  have hcont_by : ContinuousAt (fun s : ℝ ↦ ((bFn s) 1 : ℝ)) 0 := by
    change ContinuousAt (fun s : ℝ ↦ (v 1 : ℝ) + hb_val / (ab + bb * s) * (uy + s * ux)) 0
    exact continuousAt_const.add
      (hcont_rb.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
  have hcont_ta : ContinuousAt taFn 0 :=
    (((hcont_ax.sub continuousAt_const).mul continuousAt_const).add
      ((hcont_ay.sub continuousAt_const).mul continuousAt_const)).div
      continuousAt_const hdaSq.ne'
  have hcont_tb : ContinuousAt tbFn 0 :=
    (((hcont_bx.sub continuousAt_const).mul continuousAt_const).add
      ((hcont_by.sub continuousAt_const).mul continuousAt_const)).div
      continuousAt_const hdbSq.ne'
  have hcont_line : ∀ i : Fin (T.m + 1),
      ContinuousAt (fun s : ℝ ↦ lineY (aFn s) (bFn s) (T.xs i)) 0 := by
    intro i; simp only [lineY_eq_formula]
    exact hcont_ay.add ((hcont_by.sub hcont_ay).mul
      ((continuousAt_const.sub hcont_ax).div (hcont_bx.sub hcont_ax) (by
        change ((bFn 0) 0 : ℝ) - ((aFn 0) 0 : ℝ) ≠ 0
        rw [haFn0, hbFn0]; linarith)))
  have hmar : ∀ i : Fin (T.m + 1), a 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
      lineY a b (T.xs i) < T.ys i := by
    intro i hi1 hi2 hine
    rcases eq_or_lt_of_le hi1 with h1eq | h1lt
    · rw [← h1eq, lineY_left]
      refine lt_of_le_of_ne (by rw [← T.upperEnv_knot i, ← h1eq]; exact ha_reg.2.2.2) fun hy ↦ ?_
      have ha_eq : a = T.upperVertex i := point_ext h1eq hy
      exact ha_nv (ha_eq ▸ T.upperVertex_mem_vertices i)
    · rcases eq_or_lt_of_le hi2 with h2eq | h2lt
      · rw [h2eq, lineY_right hab.ne]
        refine lt_of_le_of_ne (by rw [← T.upperEnv_knot i, h2eq]; exact hb_reg.2.2.2) fun hy ↦ ?_
        have hb_eq : b = T.upperVertex i := point_ext h2eq.symm hy
        exact hb_nv (hb_eq ▸ T.upperVertex_mem_vertices i)
      · have hle := (T.visible_iff_knots ha_reg hb_reg hab).mp hopt.1 i h1lt h2lt
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem : T.upperVertex i ∈ segment ℝ a b := by
          have h := mkPt_lineY_mem_segment hab h1lt.le h2lt.le
          have hpt : mkPt (T.xs i) (lineY a b (T.xs i)) = T.upperVertex i :=
            point_ext (by simp) (by simp [heq])
          rwa [hpt] at h
        have hEq := hv_uniq (T.upperVertex i) (T.upperVertex_mem_vertices i) hmem
        rw [hkv] at hEq
        exact hine (T.hxs.injective (by
          have := congrArg (· 0) hEq; simpa using this))
  have hnhds : ∀ᶠ s in nhds (0 : ℝ),
      0 < aa + ba * s ∧ 0 < ab + bb * s ∧
      |taFn s| ≤ ηa ∧ |tbFn s| ≤ ηb ∧
      (aFn s) 0 < v 0 ∧ v 0 < (bFn s) 0 ∧
      (∀ i : Fin (T.m + 1), T.xs i < a 0 → T.xs i < (aFn s) 0) ∧
      (∀ i : Fin (T.m + 1), b 0 < T.xs i → (bFn s) 0 < T.xs i) ∧
      (∀ i : Fin (T.m + 1), a 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
        lineY (aFn s) (bFn s) (T.xs i) < T.ys i) := by
    have h1 := ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (Ioi_mem_nhds (by change 0 < aa + ba * 0; simpa using haa_pos)))
    have h2 := ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually
      (Ioi_mem_nhds (by change 0 < ab + bb * 0; simpa using hab_pos)))
    have h3 := (hcont_ta.abs.eventually (Iio_mem_nhds (by
      change |taFn 0| < ηa; simp [taFn, haFn0, hηa_pos]))).mono fun s hs ↦ hs.le
    have h4 := (hcont_tb.abs.eventually (Iio_mem_nhds (by
      change |tbFn 0| < ηb; simp [tbFn, hbFn0, hηb_pos]))).mono fun s hs ↦ hs.le
    have h5 := hcont_ax.eventually (Iio_mem_nhds (by
      change (aFn 0) 0 < v 0; rw [haFn0]; exact hav_lt))
    have h6 := hcont_bx.eventually (Ioi_mem_nhds (by
      change v 0 < (bFn 0) 0; rw [hbFn0]; exact hvb_lt))
    have h7 : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin (T.m + 1), T.xs i < a 0 → T.xs i < (aFn s) 0 := by
      rw [Filter.eventually_all]; intro i
      by_cases hi : T.xs i < a 0
      · exact (hcont_ax.eventually (Ioi_mem_nhds (by
          change T.xs i < (aFn 0) 0; rw [haFn0]; exact hi))).mono fun s hs _ ↦ hs
      · exact Filter.Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
    have h8 : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin (T.m + 1), b 0 < T.xs i → (bFn s) 0 < T.xs i := by
      rw [Filter.eventually_all]; intro i
      by_cases hi : b 0 < T.xs i
      · exact (hcont_bx.eventually (Iio_mem_nhds (by
          change (bFn 0) 0 < T.xs i; rw [hbFn0]; exact hi))).mono fun s hs _ ↦ hs
      · exact Filter.Eventually.of_forall fun _ hlt ↦ (hi hlt).elim
    have h9 : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin (T.m + 1),
        a 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv → lineY (aFn s) (bFn s) (T.xs i) < T.ys i := by
      rw [Filter.eventually_all]; intro i
      by_cases hi : a 0 ≤ T.xs i ∧ T.xs i ≤ b 0 ∧ i ≠ kv
      · exact ((hcont_line i).eventually (Iio_mem_nhds (by
          change lineY (aFn 0) (bFn 0) (T.xs i) < T.ys i
          rw [haFn0, hbFn0]; exact hmar i hi.1 hi.2.1 hi.2.2))).mono fun s hs _ _ _ ↦ hs
      · exact Filter.Eventually.of_forall fun _ h1 h2 h3 ↦ (hi ⟨h1, h2, h3⟩).elim
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9] with s h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  obtain ⟨s, hs_pos, hs_lt⟩ : ∃ s : ℝ, 0 < s ∧ s < δ :=
    ⟨δ / 2, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hsp := hδ (y := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt)
  have hsm := hδ (y := -s) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hs_pos]; exact hs_lt)
  have hrun : ∀ r : ℝ,
      (0 < aa + ba * r ∧ 0 < ab + bb * r ∧
        |taFn r| ≤ ηa ∧ |tbFn r| ≤ ηb ∧
        (aFn r) 0 < v 0 ∧ v 0 < (bFn r) 0 ∧
        (∀ i : Fin (T.m + 1), T.xs i < a 0 → T.xs i < (aFn r) 0) ∧
        (∀ i : Fin (T.m + 1), b 0 < T.xs i → (bFn r) 0 < T.xs i) ∧
        (∀ i : Fin (T.m + 1), a 0 ≤ T.xs i → T.xs i ≤ b 0 → i ≠ kv →
          lineY (aFn r) (bFn r) (T.xs i) < T.ys i)) →
      T.Visible (aFn r) (bFn r) ∧
        dist (aFn r) (bFn r) =
          ha_val * Real.sqrt (1 + r ^ 2) / (aa + ba * r) +
            hb_val * Real.sqrt (1 + r ^ 2) / (ab + bb * r) := by
    intro r ⟨hra, hrb, hta, htb, havr, hvbr, hkL, hkR, hkm⟩
    have ha_r : aFn r ∈ T.region := by rw [haFn_on_line r hra.ne']; exact hηa (taFn r) hta
    have hb_r : bFn r ∈ T.region := by rw [hbFn_on_line r hrb.ne']; exact hηb (tbFn r) htb
    have hvis_r : T.Visible (aFn r) (bFn r) := by
      rw [T.visible_iff_knots ha_r hb_r (havr.trans hvbr)]
      intro i hi1 hi2
      have hge : a 0 ≤ T.xs i := by by_contra hlt; push Not at hlt; linarith [hkL i hlt]
      have hle : T.xs i ≤ b 0 := by by_contra hgt; push Not at hgt; linarith [hkR i hgt]
      by_cases hik : i = kv
      · subst i
        have hxs : T.xs kv = v 0 := by
          have := congrArg (· 0) hkv; simpa using this.symm
        have hys : T.ys kv = v 1 := by
          have := congrArg (· 1) hkv; simpa using this.symm
        rw [hxs, hys]
        have hline_v : lineY (aFn r) (bFn r) (v 0) = v 1 := by
          have h1 : aFn r = mkPt (v 0 + (ha_val / (aa + ba * r)) * (-(ux - r * uy)))
              (v 1 + (ha_val / (aa + ba * r)) * (-(uy + r * ux))) :=
            point_ext (by simp only [aFn, mkPt_zero]; ring) (by simp only [aFn, mkPt_one]; ring)
          have hden : (v 0 + (hb_val / (ab + bb * r)) * (ux - r * uy)) -
              (v 0 + (ha_val / (aa + ba * r)) * (-(ux - r * uy))) ≠ 0 := by
            have hne := (sub_pos.mpr (havr.trans hvbr)).ne'
            have hax : (aFn r) 0 = v 0 + (ha_val / (aa + ba * r)) * (-(ux - r * uy)) := by
              rw [h1]; simp
            have hbx : (bFn r) 0 = v 0 + (hb_val / (ab + bb * r)) * (ux - r * uy) := by
              simp [bFn]
            rwa [hax, hbx] at hne
          rw [h1]
          exact lineY_opposite_rays (v 0) (v 1) (ha_val / (aa + ba * r))
            (hb_val / (ab + bb * r)) (ux - r * uy) (uy + r * ux) hden
        rw [hline_v]
      · exact (hkm i hge hle hik).le
    refine ⟨hvis_r, ?_⟩
    have hd := dist_opposite_rays (v 0) (v 1) (ha_val / (aa + ba * r)) (hb_val / (ab + bb * r))
      ux uy r hu_unit (div_pos h_ha_pos hra) (div_pos h_hb_pos hrb)
    have hmul : ha_val / (aa + ba * r) * Real.sqrt (1 + r ^ 2) +
        hb_val / (ab + bb * r) * Real.sqrt (1 + r ^ 2) =
        ha_val * Real.sqrt (1 + r ^ 2) / (aa + ba * r) +
          hb_val * Real.sqrt (1 + r ^ 2) / (ab + bb * r) := by ring
    exact hd.trans hmul
  obtain ⟨hvis_p, hd_p⟩ := hrun s hsp
  obtain ⟨hvis_m, hd_m⟩ := hrun (-s) hsm
  have hba_m : aa + ba * (-s) = aa - ba * s := by ring
  have hbb_m : ab + bb * (-s) = ab - bb * s := by ring
  have h1 := sec_rotation_strict_sum h_ha_pos haa_pos hs_pos.ne' hsp.1
    (by rw [← hba_m]; exact hsm.1)
  have h2 := sec_rotation_strict_sum h_hb_pos hab_pos hs_pos.ne' hsp.2.1
    (by rw [← hbb_m]; exact hsm.2.1)
  have hL_eq : ha_val / aa + hb_val / ab = L := by
    have hha : ha_val / aa = t_v * L := by rw [div_eq_iff haa_pos.ne']; linarith [hha_eq]
    have hhb : hb_val / ab = (1 - t_v) * L := by rw [div_eq_iff hab_pos.ne']; linarith [hhb_eq]
    linarith
  have hsq_neg : (-s) ^ 2 = s ^ 2 := neg_sq s
  rw [hsq_neg, hba_m, hbb_m] at hd_m
  have hsum_gt : 2 * L < dist (aFn s) (bFn s) + dist (aFn (-s)) (bFn (-s)) := by linarith
  have hle_p := dist_le_terrainDiameter hvis_p
  have hle_m := dist_le_terrainDiameter hvis_m
  have hL_diam : L = terrainDiameter T := hopt.2
  linarith

/-! ## Lemma 4 (`lem:longstick`) and Base-Touching Diameter Existence -/

/-- **Lemma 4 (`lem:longstick`, `main.tex:391-404`)**: every diameter segment
`IsDiameterSegment T p q` passes through at least two distinct vertices of `T`, hence is supported
by (1) two convex vertices, (2) a reflex vertex and a convex vertex, or (3) two reflex vertices. -/
theorem diameter_supported_by_two_vertices {T : Terrain} {p q : Point}
    (h : IsDiameterSegment T p q) :
    (∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
      v₁ ∈ segment ℝ p q ∧ v₂ ∈ segment ℝ p q) ∧
    ((∃ v₁ v₂, T.IsConvexVertex v₁ ∧ T.IsConvexVertex v₂ ∧ v₁ ≠ v₂ ∧
        v₁ ∈ segment ℝ p q ∧ v₂ ∈ segment ℝ p q) ∨
     (∃ v₁ v₂, T.IsReflexVertex v₁ ∧ T.IsConvexVertex v₂ ∧
        v₁ ∈ segment ℝ p q ∧ v₂ ∈ segment ℝ p q) ∨
     (∃ v₁ v₂, T.IsReflexVertex v₁ ∧ T.IsReflexVertex v₂ ∧ v₁ ≠ v₂ ∧
        v₁ ∈ segment ℝ p q ∧ v₂ ∈ segment ℝ p q)) := by
  have htwo : ∀ (T' : Terrain) (a b : Point), IsDiameterSegment T' a b → a 0 < b 0 →
      ∃ v₁ v₂ : Point, v₁ ∈ T'.vertices ∧ v₂ ∈ T'.vertices ∧ v₁ ≠ v₂ ∧
        v₁ ∈ segment ℝ a b ∧ v₂ ∈ segment ℝ a b := by
    intro T' a b hopt hab
    by_contra hno2
    obtain ⟨ha_bd, hb_bd⟩ := diameter_endpoints_on_boundary hopt
    have ha_reg := hopt.1 (left_mem_segment ℝ a b)
    have hb_reg := hopt.1 (right_mem_segment ℝ a b)
    by_cases hex1 : ∃ v ∈ T'.vertices, v ∈ segment ℝ a b
    · obtain ⟨v, hv_vert, hv_seg⟩ := hex1
      have hv_uniq : ∀ w ∈ T'.vertices, w ∈ segment ℝ a b → w = v := by
        intro w hw hws; by_contra hne
        exact hno2 ⟨v, w, hv_vert, hw, Ne.symm hne, hv_seg, hws⟩
      by_cases hvb : v = b
      · subst v
        have ha_nv : a ∉ T'.vertices := fun hav ↦
          hab.ne (congrArg (· 0) (hv_uniq a hav (left_mem_segment ℝ a b)))
        exact diameter_wiggle_left T' a b hopt hab ha_nv hv_uniq
      · by_cases hva : v = a
        · subst v
          have hb_nv : b ∉ T'.vertices := fun hbv ↦
            hab.ne' (congrArg (· 0) (hv_uniq b hbv (right_mem_segment ℝ a b)))
          refine diameter_wiggle_left T'.reflect (reflectX b) (reflectX a)
            (T'.reflect_isDiameterSegment hopt) (by simp; linarith)
            (fun hbv ↦ hb_nv ((T'.mem_reflect_vertices b).mp hbv)) fun w hw hws ↦ ?_
          have hw' : reflectX w ∈ T'.vertices :=
            (T'.mem_reflect_vertices (reflectX w)).mp (by simpa using hw)
          have hws' : reflectX w ∈ segment ℝ a b := by
            obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hws
            rw [mem_segment_iff_exists_t]
            refine ⟨1 - t, ⟨sub_nonneg.mpr ht1, by linarith⟩, ?_, ?_⟩
            · simp only [reflectX_zero] at hx ⊢; linarith
            · simp only [reflectX_one] at hy ⊢; linarith
          have heq := hv_uniq (reflectX w) hw' hws'
          simpa using congrArg reflectX heq
        · have ha_nv : a ∉ T'.vertices := fun hav ↦
            hva (hv_uniq a hav (left_mem_segment ℝ a b)).symm
          have hb_nv : b ∉ T'.vertices := fun hbv ↦
            hvb (hv_uniq b hbv (right_mem_segment ℝ a b)).symm
          obtain ⟨t_v, ⟨htv0, htv1⟩, hvx, hvy⟩ := mem_segment_iff_exists_t.mp hv_seg
          have htv_pos : 0 < t_v := lt_of_le_of_ne htv0 fun h0 ↦ hva
            (point_ext (by rw [hvx, ← h0]; ring) (by rw [hvy, ← h0]; ring))
          have htv_lt1 : t_v < 1 := lt_of_le_of_ne htv1 fun h1 ↦ hvb
            (point_ext (by rw [hvx, h1]; ring) (by rw [hvy, h1]; ring))
          have hav_lt : a 0 < v 0 := by rw [hvx]; nlinarith
          have hvb_lt : v 0 < b 0 := by rw [hvx]; nlinarith
          have hv_up : ∃ kv : Fin (T'.m + 1), v = T'.upperVertex kv := by
            rw [T'.mem_vertices_iff] at hv_vert
            rcases hv_vert with rfl | rfl | hk
            · simp only [Terrain.leftBase_zero] at hav_lt; linarith [ha_reg.1]
            · simp only [Terrain.rightBase_zero] at hvb_lt; linarith [hb_reg.2.1]
            · exact hk
          obtain ⟨kv, hkv⟩ := hv_up
          obtain ⟨da, hda_ne, ηa, hηa_pos, hηa⟩ := exists_boundary_tangent ha_bd ha_nv
          obtain ⟨db, hdb_ne, ηb, hηb_pos, hηb⟩ := exists_boundary_tangent hb_bd hb_nv
          by_cases hcol_a : cross2 a (a + da) v = 0
          · exact diameter_slide_collinear T' a v b da ηa hopt hav_lt hvb_lt hv_seg hda_ne hηa_pos
              hηa hcol_a
          · by_cases hcol_b : cross2 b (b + db) v = 0
            · have hrefl0 : reflectX (0 : Point) = 0 :=
                point_ext (by simp) (by simp)
              refine diameter_slide_collinear T'.reflect (reflectX b) (reflectX v) (reflectX a)
                (reflectX db) ηb (T'.reflect_isDiameterSegment hopt)
                (by simp; linarith) (by simp; linarith) ?_
                (fun h ↦ hdb_ne (by simpa [hrefl0] using congrArg reflectX h)) hηb_pos ?_ ?_
              · rw [mem_segment_iff_exists_t]
                refine ⟨1 - t_v, ⟨sub_nonneg.mpr htv1, by linarith⟩, ?_, ?_⟩
                · simp only [reflectX_zero, hvx]; ring
                · simp only [reflectX_one, hvy]; ring
              · intro t ht
                have hreg := hηb t ht
                have hEq : reflectX b + t • reflectX db = reflectX (b + t • db) :=
                  point_ext (by simp; ring) (by simp)
                rw [hEq]; exact (T'.mem_reflect_region _).mpr hreg
              · simp only [cross2_eq_det, PiLp.add_apply, reflectX_zero, reflectX_one] at hcol_b ⊢
                linarith
            · exact diameter_pivot_rotate T' a b v da db ηa ηb t_v kv hopt hab ha_nv hb_nv
                hv_uniq htv_pos htv_lt1 hvx hvy hav_lt hvb_lt hkv hda_ne hηa_pos hηa
                hdb_ne hηb_pos hηb hcol_a hcol_b
    · push Not at hex1
      have ha_nv : a ∉ T'.vertices := fun hav ↦ hex1 a hav (left_mem_segment ℝ a b)
      exact diameter_wiggle_left T' a b hopt hab ha_nv fun w hw hws ↦ (hex1 w hw hws).elim
  have hpair : ∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
      v₁ ∈ segment ℝ p q ∧ v₂ ∈ segment ℝ p q := by
    rcases lt_or_gt_of_ne (diameter_nonvertical h) with hpq | hqp
    · exact htwo T p q h hpq
    · have hsym : IsDiameterSegment T q p := ⟨h.1.symm, by rw [dist_comm, h.2]⟩
      obtain ⟨v₁, v₂, hv₁, hv₂, hne, hs₁, hs₂⟩ := htwo T q p hsym hqp
      exact ⟨v₁, v₂, hv₁, hv₂, hne, by rwa [segment_symm], by rwa [segment_symm]⟩
  refine ⟨hpair, ?_⟩
  obtain ⟨v₁, v₂, hv₁, hv₂, hne, hs₁, hs₂⟩ := hpair
  rcases (T.mem_vertices_iff_convex_or_reflex v₁).mp hv₁ with hc₁ | hr₁ <;>
    rcases (T.mem_vertices_iff_convex_or_reflex v₂).mp hv₂ with hc₂ | hr₂
  · exact Or.inl ⟨v₁, v₂, hc₁, hc₂, hne, hs₁, hs₂⟩
  · exact Or.inr (Or.inl ⟨v₂, v₁, hr₂, hc₁, hs₂, hs₁⟩)
  · exact Or.inr (Or.inl ⟨v₁, v₂, hr₁, hc₂, hs₁, hs₂⟩)
  · exact Or.inr (Or.inr ⟨v₁, v₂, hr₁, hr₂, hne, hs₁, hs₂⟩)

/-- **Base-touching diameter existence (`thm:diameteroft`, geometric half)**: every 1.5D terrain
contains a diameter segment having at least one endpoint on `ℬ`. -/
theorem exists_diameter_touching_base (T : Terrain) :
    ∃ p q : Point, IsDiameterSegment T p q ∧ (p ∈ T.base ∨ q ∈ T.base) := by
  obtain ⟨u, v, huv, hdiam⟩ := exists_isDiameterSegment T
  have hu := huv (left_mem_segment ℝ u v)
  have hv := huv (right_mem_segment ℝ u v)
  let δ := min (u 1) (v 1)
  have hδ0 : 0 ≤ δ := le_min hu.2.2.1 hv.2.2.1
  let p := shiftY u (-δ)
  let q := shiftY v (-δ)
  have hvis : T.Visible p q := by
    intro r hr
    obtain ⟨t, ⟨ht0, ht1⟩, hrx, hry⟩ := mem_segment_iff_exists_t.mp hr
    let r' := (1 - t) • u + t • v
    have hr'_reg : r' ∈ T.region := huv (by rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    have hrx' : r 0 = r' 0 := by simpa [r', p, q] using hrx
    have hry' : r 1 = r' 1 - δ := by
      simp only [p, q, shiftY_one] at hry
      simp only [r', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    have hry0 : 0 ≤ r 1 := by
      have huδ : δ ≤ u 1 := min_le_left _ _
      have hvδ : δ ≤ v 1 := min_le_right _ _
      simp only [p, q, shiftY_one] at hry
      nlinarith
    have hdown := T.downward_closed hr'_reg hry0 (by linarith)
    have hpt : mkPt (r' 0) (r 1) = r := point_ext (by simp [hrx']) (by simp)
    rwa [hpt] at hdown
  have hdist : dist p q = terrainDiameter T := by
    rw [← hdiam, dist_eq_sqrt, dist_eq_sqrt]
    simp only [p, q, shiftY_zero, shiftY_one]
    congr 1; ring
  refine ⟨p, q, ⟨hvis, hdist⟩, ?_⟩
  have hp_r := hvis (left_mem_segment ℝ p q)
  have hq_r := hvis (right_mem_segment ℝ p q)
  rcases le_total (u 1) (v 1) with huv1 | hvu1
  · left
    exact ⟨hp_r.1, hp_r.2.1, by simp [p, δ, min_eq_left huv1]⟩
  · right
    exact ⟨hq_r.1, hq_r.2.1, by simp [q, δ, min_eq_right hvu1]⟩

end Papers.arxiv_2206_02396
