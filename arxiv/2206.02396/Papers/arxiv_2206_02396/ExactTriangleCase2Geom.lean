module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.DiameterBridge
public import Papers.arxiv_2206_02396.RealRAMLib
public import Papers.arxiv_2206_02396.TriangleStructure

import Mathlib.Analysis.Real.Sqrt

/-!
# Case (ii) Geometry, Half-Angle Perimeter Formula, and Threshold-Monotone Cross Optimization

This module establishes the geometric and algebraic core for Case (ii) (`c ∉ T.boundary`) of
**Theorem 1** (`thm:exacttri`, `main.tex:342-345`) in Vahideh Keikha, *"Large $k$-gons in a 1.5D
Terrain"* (`arXiv:2206.02396`):

1. **Exact Half-Angle Perimeter Formula**: for any positive-slope left chord `ℓ` (`a_i, m_i > 0`)
   and negative-slope right chord `r` (`b_j, n_j > 0`) with `a_i < b_j`, setting
   `u = (√(1 + m²) - 1) / m ∈ (0, 1)` and `v = (√(1 + n²) - 1) / n ∈ (0, 1)`, the intersection
   triangle `△((a, 0), (b, 0), ℓ ∩ r)` has exact perimeter
   `P = 2 * (b - a) / (1 - u * v)`.
2. **Exact Chord Intersection Soundness**: whenever `a_i < b_j` and `x'_j ≤ x_i`, the intersection
   `c = ℓ_i ∩ r_j` lies on both chords and `△((a_i, 0), (b_j, 0), c)` lies inside `T.region`.
3. **Exact Monotone-Stack Completeness**: every Case (ii) optimal triangle is realized by a pair
   `(ℓ_i, r_j)` extracted from the popped triples (`cross2 ≤ 0`) and final-stack right-wall edges
   of `runMonotoneStack T` (`≤ T.m` chords) and `runMonotoneStack T.reflect` (`≤ T.m` chords), with
   strict `x`-ordering `x'_j < x_i`.
4. **Automatic Feasibility**: for any threshold `λ > 0`, `2 * (b_j - a_i) > λ * (1 - u_i * v_j)`
   automatically implies `a_i < b_j`.

## Main definitions

* `Papers.arxiv_2206_02396.halfAngleParam`: half-angle parameter `(√(1 + m²) - 1) / m`.
* `Papers.arxiv_2206_02396.case2Apex`: intersection point of `y = m (x - a)` and `y = n (b - x)`.
* `Papers.arxiv_2206_02396.Case2LeftChord` / `Case2RightChord`: valid positive-slope and
  negative-slope maximal chords in `T`.

## Main results

* `Papers.arxiv_2206_02396.case2_triangle_perimeter_eq`: exact `2 * (b - a) / (1 - u * v)`
  perimeter identity.
* `Papers.arxiv_2206_02396.case2_chords_intersect_sound`: `a < b ∧ xR ≤ xL` implies
  `TriangleInTerrain T (mkPt a 0) (mkPt b 0) (case2Apex a b m n)`.
* `Papers.arxiv_2206_02396.case2_tri_captured_by_stacks`: exact completeness of the `≤ T.m`
  monotone-stack chords on `T` and `T.reflect` for Case (ii) of Lemma 3.
* `Papers.arxiv_2206_02396.upperHull_tangent_bound`: upper-hull chord-slope inequality powering
  the deterministic linear-time two-pointer cross optimizer.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Half-Angle Parameter and Exact Perimeter Identity -/

/-- Half-angle parameter `u = tan(α / 2) = (√(1 + m²) - 1) / m` for a line of slope `m > 0`. -/
@[expose] noncomputable def halfAngleParam (m : ℝ) : ℝ :=
  (Real.sqrt (1 + m ^ 2) - 1) / m

/-- Explicit radical formula for `halfAngleParam m`. -/
theorem halfAngleParam_eq_formula (m : ℝ) :
    halfAngleParam m = (Real.sqrt (1 + m ^ 2) - 1) / m := rfl

theorem halfAngleParam_pos {m : ℝ} (hm : 0 < m) : 0 < halfAngleParam m := by
  unfold halfAngleParam
  apply div_pos _ hm
  have h1 : (1 : ℝ) < 1 + m ^ 2 := by nlinarith
  have h2 : (1 : ℝ) < Real.sqrt (1 + m ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + m ^ 2) := Real.sqrt_lt_sqrt zero_le_one h1
  linarith

theorem halfAngleParam_lt_one {m : ℝ} (hm : 0 < m) : halfAngleParam m < 1 := by
  unfold halfAngleParam
  rw [div_lt_one hm]
  have hsq : 1 + m ^ 2 < (1 + m) ^ 2 := by nlinarith
  have hlt : Real.sqrt (1 + m ^ 2) < 1 + m := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 1 + m)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

theorem sqrt_one_add_sq_eq_halfAngle {m : ℝ} (hm : 0 < m) :
    Real.sqrt (1 + m ^ 2) = 1 + m * halfAngleParam m := by
  unfold halfAngleParam
  field_simp [hm.ne']; ring

theorem slope_eq_of_halfAngleParam {m : ℝ} (hm : 0 < m) :
    2 * halfAngleParam m / (1 - (halfAngleParam m) ^ 2) = m := by
  have hu_lt := halfAngleParam_lt_one hm
  have hu_pos := halfAngleParam_pos hm
  have hden : 1 - (halfAngleParam m) ^ 2 ≠ 0 := by nlinarith
  have hsq : (1 + m * halfAngleParam m) ^ 2 = 1 + m ^ 2 := by
    rw [← sqrt_one_add_sq_eq_halfAngle hm, Real.sq_sqrt (by positivity)]
  have hlin : m * (1 - (halfAngleParam m) ^ 2) = 2 * halfAngleParam m := by
    nlinarith [hsq]
  rw [div_eq_iff hden]; linarith

/-- Intersection point of the positive-slope line `y = m * (x - a)` and the negative-slope line
`y = n * (b - x)`. -/
@[expose] noncomputable def case2Apex (a b m n : ℝ) : Point :=
  mkPt ((m * a + n * b) / (m + n)) (m * n * (b - a) / (m + n))

@[simp] theorem case2Apex_zero (a b m n : ℝ) :
    (case2Apex a b m n) 0 = (m * a + n * b) / (m + n) := rfl

@[simp] theorem case2Apex_one (a b m n : ℝ) :
    (case2Apex a b m n) 1 = m * n * (b - a) / (m + n) := rfl

/-- Exact perimeter identity for any triangle `△((a, 0), (b, 0), case2Apex a b m n)` with
`a < b`, `0 < m`, `0 < n`:
`trianglePerimeter (mkPt a 0) (mkPt b 0) (case2Apex a b m n) = 2 * (b - a) / (1 - u * v)`. -/
theorem case2_triangle_perimeter_eq {a b m n : ℝ} (hab : a < b) (hm : 0 < m) (hn : 0 < n) :
    trianglePerimeter (mkPt a 0) (mkPt b 0) (case2Apex a b m n) =
      2 * (b - a) / (1 - halfAngleParam m * halfAngleParam n) := by
  set u := halfAngleParam m
  set v := halfAngleParam n
  have hu0 : 0 < u := halfAngleParam_pos hm
  have hu1 : u < 1 := halfAngleParam_lt_one hm
  have hv0 : 0 < v := halfAngleParam_pos hn
  have hv1 : v < 1 := halfAngleParam_lt_one hn
  have hmn : 0 < m + n := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1uv : 0 < 1 - u * v := by nlinarith
  have hd_ab : dist (mkPt a 0) (mkPt b 0) = b - a := dist_of_y_zero rfl rfl hab.le
  have hd_ac : dist (case2Apex a b m n) (mkPt a 0) =
      n * (b - a) / (m + n) * Real.sqrt (1 + m ^ 2) := by
    rw [dist_eq_sqrt]
    have hdx : (case2Apex a b m n) 0 - (mkPt a 0) 0 = n * (b - a) / (m + n) := by
      simp only [case2Apex, mkPt_zero]; field_simp [hmn.ne']; ring
    have hdy : (case2Apex a b m n) 1 - (mkPt a 0) 1 = m * (n * (b - a) / (m + n)) := by
      simp only [case2Apex, mkPt_one]; field_simp [hmn.ne']; ring
    rw [hdx, hdy]
    have hfact : (n * (b - a) / (m + n)) ^ 2 + (m * (n * (b - a) / (m + n))) ^ 2 =
        (n * (b - a) / (m + n)) ^ 2 * (1 + m ^ 2) := by ring
    rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hd_bc : dist (mkPt b 0) (case2Apex a b m n) =
      m * (b - a) / (m + n) * Real.sqrt (1 + n ^ 2) := by
    rw [dist_eq_sqrt]
    have hdx : (mkPt b 0) 0 - (case2Apex a b m n) 0 = m * (b - a) / (m + n) := by
      simp only [case2Apex, mkPt_zero]; field_simp [hmn.ne']; ring
    have hdy : (mkPt b 0) 1 - (case2Apex a b m n) 1 = -(n * (m * (b - a) / (m + n))) := by
      simp only [case2Apex, mkPt_one]; field_simp [hmn.ne']; ring
    rw [hdx, hdy]
    have hfact : (m * (b - a) / (m + n)) ^ 2 + (-(n * (m * (b - a) / (m + n)))) ^ 2 =
        (m * (b - a) / (m + n)) ^ 2 * (1 + n ^ 2) := by ring
    rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp only [trianglePerimeter_eq_sum]
  rw [hd_ab, hd_ac, hd_bc, sqrt_one_add_sq_eq_halfAngle hm, sqrt_one_add_sq_eq_halfAngle hn]
  have hm_eq : m = 2 * u / (1 - u ^ 2) := (slope_eq_of_halfAngleParam hm).symm
  have hn_eq : n = 2 * v / (1 - v ^ 2) := (slope_eq_of_halfAngleParam hn).symm
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  have h1v2 : 1 - v ^ 2 ≠ 0 := by nlinarith
  have huv_ne : u + v ≠ 0 := by linarith
  have hm1 : 1 + m * u = (1 + u ^ 2) / (1 - u ^ 2) := by
    rw [hm_eq]; field_simp [h1u2]; ring
  have hn1 : 1 + n * v = (1 + v ^ 2) / (1 - v ^ 2) := by
    rw [hn_eq]; field_simp [h1v2]; ring
  have hmn_s : m + n = 2 * (u + v) * (1 - u * v) / ((1 - u ^ 2) * (1 - v ^ 2)) := by
    rw [hm_eq, hn_eq]; field_simp [h1u2, h1v2]; ring
  rw [hm1, hn1, hmn_s, hm_eq, hn_eq]
  field_simp [h1u2, h1v2, h1uv.ne', huv_ne]; ring

/-- Automatic `a < b` feasibility miracle: for any threshold `λ > 0` and `u, v ∈ (0, 1)`,
if `2 * (b - a) > λ * (1 - u * v)` then `a < b` automatically! -/
theorem lt_of_halfAngle_beat {a b u v lam : ℝ} (hlam : 0 < lam)
    (hu0 : 0 < u) (hu1 : u < 1) (hv1 : v < 1)
    (hbeat : lam * (1 - u * v) < 2 * (b - a)) : a < b := by
  have h1uv : 0 < 1 - u * v := by nlinarith
  have hpos : 0 < lam * (1 - u * v) := mul_pos hlam h1uv
  linarith

/-! ## Case (ii) Chord Structures and Intersection Soundness -/

/-- A valid positive-slope Case (ii) left chord in `T` from `(a, 0) ∈ T.base` to `(xEnd, yEnd)`
on the upper boundary or right wall. -/
@[ext] structure Case2LeftChord (T : Terrain) where
  /-- Base `x`-intercept `a` (`(a, 0) ∈ T.base`). -/
  a : ℝ
  /-- Right endpoint `x`-coordinate (`a < xEnd ≤ T.rightX`). -/
  xEnd : ℝ
  /-- Right endpoint `y`-coordinate (`0 < yEnd`). -/
  yEnd : ℝ
  ha_base : mkPt a 0 ∈ T.base
  hx_lt : a < xEnd
  hy_pos : 0 < yEnd
  hvis : T.Visible (mkPt a 0) (mkPt xEnd yEnd)
  hbd : xEnd < T.rightX → yEnd = T.upperEnv xEnd

/-- Positive slope `m = yEnd / (xEnd - a)` of a `Case2LeftChord`. -/
@[expose] noncomputable def Case2LeftChord.slope {T : Terrain} (ℓ : Case2LeftChord T) : ℝ :=
  ℓ.yEnd / (ℓ.xEnd - ℓ.a)

/-- Formula for `Case2LeftChord.slope`. -/
theorem Case2LeftChord.slope_eq_div {T : Terrain} (ℓ : Case2LeftChord T) :
    ℓ.slope = ℓ.yEnd / (ℓ.xEnd - ℓ.a) := rfl

theorem Case2LeftChord.slope_pos {T : Terrain} (ℓ : Case2LeftChord T) : 0 < ℓ.slope :=
  div_pos ℓ.hy_pos (sub_pos.mpr ℓ.hx_lt)

/-- A valid negative-slope Case (ii) right chord in `T` from `(xStart, yStart)` on the upper
boundary or left wall to `(b, 0) ∈ T.base`. -/
@[ext] structure Case2RightChord (T : Terrain) where
  /-- Base `x`-intercept `b` (`(b, 0) ∈ T.base`). -/
  b : ℝ
  /-- Left endpoint `x`-coordinate (`T.leftX ≤ xStart < b`). -/
  xStart : ℝ
  /-- Left endpoint `y`-coordinate (`0 < yStart`). -/
  yStart : ℝ
  hb_base : mkPt b 0 ∈ T.base
  hx_lt : xStart < b
  hy_pos : 0 < yStart
  hvis : T.Visible (mkPt xStart yStart) (mkPt b 0)
  hbd : T.leftX < xStart → yStart = T.upperEnv xStart

/-- Positive magnitude `n = yStart / (b - xStart)` of the slope of a `Case2RightChord`. -/
@[expose] noncomputable def Case2RightChord.slope {T : Terrain} (r : Case2RightChord T) : ℝ :=
  r.yStart / (r.b - r.xStart)

theorem Case2RightChord.slope_pos {T : Terrain} (r : Case2RightChord T) : 0 < r.slope :=
  div_pos r.hy_pos (sub_pos.mpr r.hx_lt)

/-- Reflection maps any `Case2LeftChord T.reflect` faithfully to a `Case2RightChord T` with
identical slope magnitude and negated `x`-coordinates. -/
noncomputable def Case2LeftChord.toRightChord {T : Terrain} (ℓ : Case2LeftChord T.reflect) :
    Case2RightChord T where
  b := -ℓ.a
  xStart := -ℓ.xEnd
  yStart := ℓ.yEnd
  hb_base := by
    have hpt : reflectX (mkPt (-ℓ.a) 0) = mkPt ℓ.a 0 := point_ext (by simp) (by simp)
    exact (T.mem_reflect_base (mkPt (-ℓ.a) 0)).mp (hpt.symm ▸ ℓ.ha_base)
  hx_lt := by linarith [ℓ.hx_lt]
  hy_pos := ℓ.hy_pos
  hvis := by
    have h1 : reflectX (mkPt (-ℓ.xEnd) ℓ.yEnd) = mkPt ℓ.xEnd ℓ.yEnd :=
      point_ext (by simp) (by simp)
    have h2 : reflectX (mkPt (-ℓ.a) 0) = mkPt ℓ.a 0 := point_ext (by simp) (by simp)
    exact (T.reflect_visible (p := mkPt (-ℓ.xEnd) ℓ.yEnd) (q := mkPt (-ℓ.a) 0)).mp
      (h1.symm ▸ h2.symm ▸ ℓ.hvis.symm)
  hbd := fun hlt ↦ by
    have hlt' : ℓ.xEnd < T.reflect.rightX := by
      simp only [Terrain.reflect_rightX]; linarith
    have heq := ℓ.hbd hlt'
    have hreg := (ℓ.hvis (right_mem_segment ℝ _ _))
    have hx_lo : T.leftX ≤ -ℓ.xEnd := by
      have := hreg.2.1; simp only [mkPt_zero, Terrain.reflect_rightX] at this; linarith
    have hx_hi : -ℓ.xEnd ≤ T.rightX := by
      have := hreg.1; simp only [mkPt_zero, Terrain.reflect_leftX] at this; linarith
    have href := T.reflect_upperEnv (x := -ℓ.xEnd) hx_lo hx_hi
    simpa [heq] using href

@[simp] theorem Case2LeftChord.toRightChord_b {T : Terrain} (ℓ : Case2LeftChord T.reflect) :
    ℓ.toRightChord.b = -ℓ.a := by rfl

@[simp] theorem Case2LeftChord.toRightChord_xStart {T : Terrain} (ℓ : Case2LeftChord T.reflect) :
    ℓ.toRightChord.xStart = -ℓ.xEnd := by rfl

@[simp] theorem Case2LeftChord.toRightChord_slope {T : Terrain} (ℓ : Case2LeftChord T.reflect) :
    ℓ.toRightChord.slope = ℓ.slope := by
  simp only [Case2RightChord.slope, Case2LeftChord.slope, Case2LeftChord.toRightChord]
  congr 1; ring

/-- Exact chord intersection soundness: whenever `ℓ.a < r.b` and `r.xStart ≤ ℓ.xEnd`, the apex
`c = case2Apex ℓ.a r.b ℓ.slope r.slope` lies on both chords and
`TriangleInTerrain T (mkPt ℓ.a 0) (mkPt r.b 0) c` holds! -/
theorem case2_chords_intersect_sound {T : Terrain} (ℓ : Case2LeftChord T) (r : Case2RightChord T)
    (hab : ℓ.a < r.b) (hx : r.xStart ≤ ℓ.xEnd) :
    let c := case2Apex ℓ.a r.b ℓ.slope r.slope
    c ∈ segment ℝ (mkPt ℓ.a 0) (mkPt ℓ.xEnd ℓ.yEnd) ∧
    c ∈ segment ℝ (mkPt r.xStart r.yStart) (mkPt r.b 0) ∧
    TriangleInTerrain T (mkPt ℓ.a 0) (mkPt r.b 0) c := by
  intro c
  set m := ℓ.slope
  set n := r.slope
  have hm : 0 < m := ℓ.slope_pos
  have hn : 0 < n := r.slope_pos
  have hmn : 0 < m + n := by linarith
  have hdxL : 0 < ℓ.xEnd - ℓ.a := sub_pos.mpr ℓ.hx_lt
  have hdxR : 0 < r.b - r.xStart := sub_pos.mpr r.hx_lt
  have hL_reg : mkPt ℓ.xEnd ℓ.yEnd ∈ T.region := ℓ.hvis (right_mem_segment ℝ _ _)
  have hR_reg : mkPt r.xStart r.yStart ∈ T.region := r.hvis (left_mem_segment ℝ _ _)
  let xLo := max ℓ.a r.xStart
  let xHi := min ℓ.xEnd r.b
  have hxLo_ineq : m * (xLo - ℓ.a) ≤ n * (r.b - xLo) := by
    rcases le_total r.xStart ℓ.a with hle | hlt
    · have hxLo : xLo = ℓ.a := max_eq_left hle
      rw [hxLo, sub_self, mul_zero]; exact mul_nonneg hn.le (sub_pos.mpr hab).le
    · have hxLo : xLo = r.xStart := max_eq_right hlt
      rw [hxLo]
      have hnr : n * (r.b - r.xStart) = r.yStart := div_mul_cancel₀ _ hdxR.ne'
      rw [hnr]
      rcases eq_or_lt_of_le hlt with heq | hgt
      · rw [← heq, sub_self, mul_zero]; exact r.hy_pos.le
      · have hgtL : T.leftX < r.xStart := ℓ.ha_base.1.trans_lt hgt
        rw [r.hbd hgtL]
        have hmem_seg : mkPt r.xStart (m * (r.xStart - ℓ.a)) ∈
            segment ℝ (mkPt ℓ.a 0) (mkPt ℓ.xEnd ℓ.yEnd) := by
          rw [mem_segment_iff_exists_t]
          refine ⟨(r.xStart - ℓ.a) / (ℓ.xEnd - ℓ.a),
            ⟨div_nonneg (sub_nonneg.mpr hlt) hdxL.le,
             (div_le_one hdxL).mpr (by linarith)⟩, ?_, ?_⟩
          · simp only [mkPt_zero]; field_simp [hdxL.ne']; ring
          · simp only [mkPt_one, m, Case2LeftChord.slope]; field_simp [hdxL.ne']; ring
        have hreg := ℓ.hvis hmem_seg
        simpa using hreg.2.2.2
  have hxHi_ineq : n * (r.b - xHi) ≤ m * (xHi - ℓ.a) := by
    rcases le_total r.b ℓ.xEnd with hle | hlt
    · have hxHi : xHi = r.b := min_eq_right hle
      rw [hxHi, sub_self, mul_zero]; exact mul_nonneg hm.le (sub_pos.mpr hab).le
    · have hxHi : xHi = ℓ.xEnd := min_eq_left hlt
      rw [hxHi]
      have hml : m * (ℓ.xEnd - ℓ.a) = ℓ.yEnd := div_mul_cancel₀ _ hdxL.ne'
      rw [hml]
      rcases eq_or_lt_of_le hlt with heq | hgt
      · rw [heq, sub_self, mul_zero]; exact ℓ.hy_pos.le
      · have hltR : ℓ.xEnd < T.rightX := hgt.trans_le r.hb_base.2.1
        rw [ℓ.hbd hltR]
        have hmem_seg : mkPt ℓ.xEnd (n * (r.b - ℓ.xEnd)) ∈
            segment ℝ (mkPt r.xStart r.yStart) (mkPt r.b 0) := by
          rw [mem_segment_iff_exists_t]
          refine ⟨(ℓ.xEnd - r.xStart) / (r.b - r.xStart),
            ⟨div_nonneg (sub_nonneg.mpr hx) hdxR.le,
             (div_le_one hdxR).mpr (by linarith)⟩, ?_, ?_⟩
          · simp only [mkPt_zero]; field_simp [hdxR.ne']; ring
          · simp only [mkPt_one, n, Case2RightChord.slope]; field_simp [hdxR.ne']; ring
        have hreg := r.hvis hmem_seg
        simpa using hreg.2.2.2
  have hmn_ne : m + n ≠ 0 := hmn.ne'
  have hc0_ge : xLo ≤ c 0 := by
    have h1 : (m + n) * (c 0 - xLo) = n * (r.b - xLo) - m * (xLo - ℓ.a) := by
      change (m + n) * ((m * ℓ.a + n * r.b) / (m + n) - xLo) = _
      field_simp [hmn_ne]; ring
    nlinarith
  have hc0_le : c 0 ≤ xHi := by
    have h1 : (m + n) * (xHi - c 0) = m * (xHi - ℓ.a) - n * (r.b - xHi) := by
      change (m + n) * (xHi - (m * ℓ.a + n * r.b) / (m + n)) = _
      field_simp [hmn_ne]; ring
    nlinarith
  have hc_segL : c ∈ segment ℝ (mkPt ℓ.a 0) (mkPt ℓ.xEnd ℓ.yEnd) := by
    rw [mem_segment_iff_exists_t]
    have h1 : ℓ.a ≤ c 0 := (le_max_left _ _).trans hc0_ge
    have h2 : c 0 ≤ ℓ.xEnd := hc0_le.trans (min_le_left _ _)
    refine ⟨(c 0 - ℓ.a) / (ℓ.xEnd - ℓ.a),
      ⟨div_nonneg (sub_nonneg.mpr h1) hdxL.le, (div_le_one hdxL).mpr (by linarith)⟩, ?_, ?_⟩
    · simp only [mkPt_zero]; field_simp [hdxL.ne']; ring
    · have hm_mul : m * (ℓ.xEnd - ℓ.a) = ℓ.yEnd := div_mul_cancel₀ _ hdxL.ne'
      simp only [mkPt_one]
      change m * n * (r.b - ℓ.a) / (m + n) =
        (1 - ((m * ℓ.a + n * r.b) / (m + n) - ℓ.a) / (ℓ.xEnd - ℓ.a)) * 0 +
          (((m * ℓ.a + n * r.b) / (m + n) - ℓ.a) / (ℓ.xEnd - ℓ.a)) * ℓ.yEnd
      rw [← hm_mul]; field_simp [hdxL.ne', hmn_ne]; ring
  have hc_segR : c ∈ segment ℝ (mkPt r.xStart r.yStart) (mkPt r.b 0) := by
    rw [mem_segment_iff_exists_t]
    have h1 : r.xStart ≤ c 0 := (le_max_right _ _).trans hc0_ge
    have h2 : c 0 ≤ r.b := hc0_le.trans (min_le_right _ _)
    refine ⟨(c 0 - r.xStart) / (r.b - r.xStart),
      ⟨div_nonneg (sub_nonneg.mpr h1) hdxR.le, (div_le_one hdxR).mpr (by linarith)⟩, ?_, ?_⟩
    · simp only [mkPt_zero]; field_simp [hdxR.ne']; ring
    · have hn_mul : n * (r.b - r.xStart) = r.yStart := div_mul_cancel₀ _ hdxR.ne'
      simp only [mkPt_one]
      change m * n * (r.b - ℓ.a) / (m + n) =
        (1 - ((m * ℓ.a + n * r.b) / (m + n) - r.xStart) / (r.b - r.xStart)) * r.yStart +
          (((m * ℓ.a + n * r.b) / (m + n) - r.xStart) / (r.b - r.xStart)) * 0
      rw [← hn_mul]; field_simp [hdxR.ne', hmn_ne]; ring
  refine ⟨hc_segL, hc_segR, ?_⟩
  rw [triangleInTerrain_iff_visible]
  refine ⟨T.visible_of_mem_base ℓ.ha_base r.hb_base, ?_, ?_⟩
  · intro p hp
    exact r.hvis ((convex_segment (mkPt r.xStart r.yStart) (mkPt r.b 0)).segment_subset
      (right_mem_segment ℝ _ _) hc_segR hp)
  · intro p hp
    exact ℓ.hvis ((convex_segment (mkPt ℓ.a 0) (mkPt ℓ.xEnd ℓ.yEnd)).segment_subset
      hc_segL (left_mem_segment ℝ _ _) hp)

/-! ## Monotone-Stack Extraction Soundness & Completeness for Case (ii) -/

/-- Soundness of a popped triple `(u, w, k)` with `cross2 (Q u) (Q w) (Q k) ≤ 0` (including the
collinear `cross2 = 0` case!): yields a valid `Case2LeftChord T` with `xEnd = rayEdgeHit ... 0`. -/
noncomputable def poppedTripleToLeftChord {T : Terrain} {u w k : Fin (T.m + 1)}
    (huw : u < w) (hwk : w < k)
    (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    (hbase : T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (hbelow : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0)
    (habove : ∀ r : Fin (T.m + 1), r < k →
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    Case2LeftChord T := by
  have hk1 : 1 ≤ k.val := by have : w.val < k.val := hwk; omega
  have huw_x : (T.groundedKnot u) 0 < (T.groundedKnot w) 0 := by
    rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]; exact T.hxs huw
  have he_lt : (T.upperVertex ⟨k.val - 1, by omega⟩) 0 < (T.upperVertex k) 0 :=
    T.hxs (Fin.mk_lt_mk.mpr (by omega))
  by_cases hneg : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0
  · have hvis := grounded_chord_visible_of_pop hk1 huw_x hy (T.groundedKnot_mem_region u)
      (by rw [Terrain.groundedKnot_zero_x]; exact T.hxs.monotone (show w ≤
        ⟨k.val - 1, by omega⟩ from
        by change w.val ≤ k.val - 1; have : w.val < k.val := hwk; omega))
      hbase (fun r hr ↦ habove r (Fin.mk_lt_mk.mpr hr)) hneg
    let e₁ := T.upperVertex ⟨k.val - 1, by omega⟩
    let e₂ := T.upperVertex k
    let q := rayEdgeHit (T.groundedKnot u) (T.groundedKnot w) e₁ e₂
    have h1_above : 0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) e₁ := by
      have h0 := habove ⟨k.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      by_cases hk2 : k.val = 1
      · have he1_y : (T.groundedKnot ⟨k.val - 1, by omega⟩) 1 ≤ e₁ 1 := by
          simpa [e₁] using T.groundedKnot_y_le_ys ⟨k.val - 1, by omega⟩
        have he1_gx : (T.groundedKnot ⟨k.val - 1, by omega⟩) 0 = e₁ 0 := by
          simp [e₁]
        simp only [cross2_eq_det] at h0 ⊢; rw [he1_gx] at h0; nlinarith [sub_pos.mpr huw_x]
      · have hpos1 : 0 < (⟨k.val - 1, by omega⟩ : Fin (T.m + 1)).val := by dsimp; omega
        rw [T.groundedKnot_eq_upperVertex (i := ⟨k.val - 1, by omega⟩) hpos1] at h0
        exact h0
    have h2_below : cross2 (T.groundedKnot u) (T.groundedKnot w) e₂ < 0 := by
      rw [T.groundedKnot_eq_upperVertex (i := k) hk1] at hneg; exact hneg
    have hspec_hit := rayEdgeHit_spec huw_x he_lt h1_above h2_below
    have hq_line : q 1 = lineY (T.groundedKnot u) (T.groundedKnot w) (q 0) := hspec_hit.2.2.2
    have ha_le_u : rayBaseX (T.groundedKnot u) (T.groundedKnot w) ≤ (T.groundedKnot u) 0 := by
      simp only [rayBaseX_eq_formula]
      have hnn : 0 ≤ (T.groundedKnot u) 1 * ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) /
          ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) :=
        div_nonneg (mul_nonneg (T.groundedKnot_mem_region u).2.2.1 (sub_pos.mpr huw_x).le)
          (sub_pos.mpr hy).le
      linarith
    have hq_ge_w : (T.groundedKnot w) 0 ≤ q 0 := by
      have hw_le1 : (T.groundedKnot w) 0 ≤ e₁ 0 := by
        rw [Terrain.groundedKnot_zero_x]
        exact T.hxs.monotone (show w ≤ ⟨k.val - 1, by omega⟩ from
          by change w.val ≤ k.val - 1; have : w.val < k.val := hwk; omega)
      exact hw_le1.trans hspec_hit.2.1
    have hq_y_pos : 0 < q 1 := by
      rw [hq_line]; simp only [lineY_eq_formula]
      have hpos1 : 0 < (T.groundedKnot w) 1 - (T.groundedKnot u) 1 := sub_pos.mpr hy
      have hpos2 : 0 < (q 0 - (T.groundedKnot u) 0) /
          ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) :=
        div_pos (by linarith) (sub_pos.mpr huw_x)
      linarith [mul_pos hpos1 hpos2, (T.groundedKnot_mem_region u).2.2.1]
    exact
      { a := rayBaseX (T.groundedKnot u) (T.groundedKnot w)
        xEnd := q 0
        yEnd := q 1
        ha_base := hvis.1
        hx_lt := ha_le_u.trans_lt (huw_x.trans_le hq_ge_w)
        hy_pos := hq_y_pos
        hvis := by
          have hq_eq : mkPt (q 0) (q 1) = q := point_ext rfl rfl
          rw [hq_eq]; exact hvis.2.2
        hbd := fun _ ↦ hvis.2.1.2.2 }
  · -- Collinear case `cross2 (Q u) (Q w) (Q k) = 0`: chord ends at `Q k = T.upperVertex k`!
    have hcr0 : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) = 0 :=
      le_antisymm hbelow (not_lt.mp hneg)
    have hwk_x : (T.groundedKnot w) 0 < (T.groundedKnot k) 0 := by
      rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]; exact T.hxs hwk
    have huk_y : (T.groundedKnot u) 1 < (T.groundedKnot k) 1 := by
      simp only [cross2_eq_det] at hcr0
      have h1 : 0 < (T.groundedKnot w) 0 - (T.groundedKnot u) 0 := sub_pos.mpr huw_x
      have h2 : 0 < (T.groundedKnot k) 0 - (T.groundedKnot u) 0 := by linarith
      nlinarith
    have hray_eq : rayBaseX (T.groundedKnot u) (T.groundedKnot k) =
        rayBaseX (T.groundedKnot u) (T.groundedKnot w) := by
      simp only [rayBaseX_eq_formula]
      simp only [cross2_eq_det] at hcr0
      have h1 : (T.groundedKnot w) 1 - (T.groundedKnot u) 1 ≠ 0 := (sub_pos.mpr hy).ne'
      have h2 : (T.groundedKnot k) 1 - (T.groundedKnot u) 1 ≠ 0 := (sub_pos.mpr huk_y).ne'
      field_simp [h1, h2]; linear_combination (T.groundedKnot u) 1 * hcr0
    have habove_uk : ∀ r : Fin (T.m + 1), r < k →
        0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot k) (T.groundedKnot r) := by
      intro r hr
      have h := habove r hr
      have hid : ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) *
          cross2 (T.groundedKnot u) (T.groundedKnot k) (T.groundedKnot r) =
          ((T.groundedKnot k) 0 - (T.groundedKnot u) 0) *
            cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r) -
          ((T.groundedKnot r) 0 - (T.groundedKnot u) 0) *
            cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) := by
        simp only [cross2_eq_det]; ring
      rw [hcr0, mul_zero, sub_zero] at hid
      have h1 : 0 < (T.groundedKnot w) 0 - (T.groundedKnot u) 0 := sub_pos.mpr huw_x
      have h2 : 0 < (T.groundedKnot k) 0 - (T.groundedKnot u) 0 := by linarith
      nlinarith
    have hpush := grounded_chord_visible_of_push (huw.trans hwk) huk_y (hray_eq.symm ▸ hbase)
      habove_uk
    have ha_le_u : rayBaseX (T.groundedKnot u) (T.groundedKnot w) ≤ (T.groundedKnot u) 0 := by
      simp only [rayBaseX_eq_formula]
      have hnn : 0 ≤ (T.groundedKnot u) 1 * ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) /
          ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) :=
        div_nonneg (mul_nonneg (T.groundedKnot_mem_region u).2.2.1 (sub_pos.mpr huw_x).le)
          (sub_pos.mpr hy).le
      linarith
    have hgk : T.groundedKnot k = T.upperVertex k := T.groundedKnot_eq_upperVertex hk1
    exact
      { a := rayBaseX (T.groundedKnot u) (T.groundedKnot w)
        xEnd := T.xs k
        yEnd := T.ys k
        ha_base := hray_eq ▸ hpush.1
        hx_lt := ha_le_u.trans_lt (huw_x.trans (by
          rwa [Terrain.groundedKnot_zero_x (i := k)] at hwk_x))
        hy_pos := by
          have : 0 ≤ (T.groundedKnot u) 1 := (T.groundedKnot_mem_region u).2.2.1
          have : (T.groundedKnot k) 1 = T.ys k := by rw [hgk]; rfl
          linarith
        hvis := by
          have hq : mkPt (T.xs k) (T.ys k) = T.groundedKnot k := hgk.symm
          rw [hq, ← hray_eq]; exact hpush.2
        hbd := fun _ ↦ (T.upperEnv_knot k).symm }

/-- Exact coordinate and slope characterization of `poppedTripleToLeftChord`. -/
theorem poppedTripleToLeftChord_spec {T : Terrain} {u w k : Fin (T.m + 1)}
    (huw : u < w) (hwk : w < k)
    (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    (hbase : T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (hbelow : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0)
    (habove : ∀ r : Fin (T.m + 1), r < k →
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    let L := poppedTripleToLeftChord huw hwk hy hbase hbelow habove
    L.a = rayBaseX (T.groundedKnot u) (T.groundedKnot w) ∧
    L.xEnd = (if cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0 then
      (rayEdgeHit (T.groundedKnot u) (T.groundedKnot w)
        (T.upperVertex ⟨k.val - 1, by have : w.val < k.val := hwk; omega⟩)
        (T.upperVertex k)) 0 else T.xs k) ∧
    cross2 (T.groundedKnot u) (T.groundedKnot w) (mkPt L.xEnd L.yEnd) = 0 := by
  intro L
  have hk1 : 1 ≤ k.val := by have : w.val < k.val := hwk; omega
  have huw_x : (T.groundedKnot u) 0 < (T.groundedKnot w) 0 := by
    rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]; exact T.hxs huw
  have he_lt : (T.upperVertex ⟨k.val - 1, by omega⟩) 0 < (T.upperVertex k) 0 :=
    T.hxs (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨by unfold L poppedTripleToLeftChord; split_ifs <;> rfl,
    by unfold L poppedTripleToLeftChord; split_ifs <;> rfl, ?_⟩
  unfold L poppedTripleToLeftChord
  split_ifs with hneg
  · have h1_above : 0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w)
        (T.upperVertex ⟨k.val - 1, by omega⟩) := by
      have h0 := habove ⟨k.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      by_cases hk2 : k.val = 1
      · have he1_y : (T.groundedKnot ⟨k.val - 1, by omega⟩) 1 ≤
            (T.upperVertex ⟨k.val - 1, by omega⟩) 1 :=
          T.groundedKnot_y_le_ys ⟨k.val - 1, by omega⟩
        have he1_gx : (T.groundedKnot ⟨k.val - 1, by omega⟩) 0 =
            (T.upperVertex ⟨k.val - 1, by omega⟩) 0 := by simp
        simp only [cross2_eq_det] at h0 ⊢; rw [he1_gx] at h0; nlinarith [sub_pos.mpr huw_x]
      · have hpos1 : 0 < (⟨k.val - 1, by omega⟩ : Fin (T.m + 1)).val := by dsimp; omega
        rw [T.groundedKnot_eq_upperVertex (i := ⟨k.val - 1, by omega⟩) hpos1] at h0
        exact h0
    have h2_below : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.upperVertex k) < 0 := by
      rwa [← T.groundedKnot_eq_upperVertex hk1]
    have hsp := rayEdgeHit_spec huw_x he_lt h1_above h2_below
    have hq_line := hsp.2.2.2
    simp only [cross2_eq_det, mkPt_zero, mkPt_one, hq_line, lineY_eq_formula]
    have hdx : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := (sub_pos.mpr huw_x).ne'
    field_simp [hdx]; ring
  · have hcr0 : cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) = 0 :=
      le_antisymm hbelow (not_lt.mp hneg)
    rwa [T.groundedKnot_eq_upperVertex hk1] at hcr0

/-- Soundness of a final-stack edge `(u, w)` exiting on `T.rightWall`: yields a valid
`Case2LeftChord T` with `xEnd = T.rightX`. -/
noncomputable def wallEdgeToLeftChord {T : Terrain} {u w : Fin (T.m + 1)}
    (huw : u < w) (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    (hbase : T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (habove : ∀ r : Fin (T.m + 1),
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    Case2LeftChord T := by
  have huw_x : (T.groundedKnot u) 0 < (T.groundedKnot w) 0 := by
    rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]; exact T.hxs huw
  have hwall := grounded_chord_visible_of_wall huw hy hbase habove
  have ha_le_u : rayBaseX (T.groundedKnot u) (T.groundedKnot w) ≤ (T.groundedKnot u) 0 := by
    simp only [rayBaseX_eq_formula]
    have hnn : 0 ≤ (T.groundedKnot u) 1 * ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) /
        ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) :=
      div_nonneg (mul_nonneg (T.groundedKnot_mem_region u).2.2.1 (sub_pos.mpr huw_x).le)
        (sub_pos.mpr hy).le
    linarith
  have hw_le_R : (T.groundedKnot w) 0 ≤ T.rightX := by
    rw [Terrain.groundedKnot_zero_x]; exact T.hxs.monotone (Fin.le_last w)
  have hy_pos : 0 < lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX := by
    simp only [lineY_eq_formula]
    have h1 : 0 < (T.groundedKnot w) 1 - (T.groundedKnot u) 1 := sub_pos.mpr hy
    have h2 : 0 < (T.rightX - (T.groundedKnot u) 0) /
        ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) :=
      div_pos (by linarith) (sub_pos.mpr huw_x)
    linarith [mul_pos h1 h2, (T.groundedKnot_mem_region u).2.2.1]
  exact
    { a := rayBaseX (T.groundedKnot u) (T.groundedKnot w)
      xEnd := T.rightX
      yEnd := lineY (T.groundedKnot u) (T.groundedKnot w) T.rightX
      ha_base := hwall.1
      hx_lt := ha_le_u.trans_lt (huw_x.trans_le hw_le_R)
      hy_pos := hy_pos
      hvis := hwall.2.2
      hbd := fun h ↦ (lt_irrefl _ h).elim }

/-- Exact coordinate and collinearity characterization of `wallEdgeToLeftChord`. -/
theorem wallEdgeToLeftChord_spec {T : Terrain} {u w : Fin (T.m + 1)}
    (huw : u < w) (hy : (T.groundedKnot u) 1 < (T.groundedKnot w) 1)
    (hbase : T.leftX ≤ rayBaseX (T.groundedKnot u) (T.groundedKnot w))
    (habove : ∀ r : Fin (T.m + 1),
      0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) :
    let L := wallEdgeToLeftChord huw hy hbase habove
    L.a = rayBaseX (T.groundedKnot u) (T.groundedKnot w) ∧
    L.xEnd = T.rightX ∧
    cross2 (T.groundedKnot u) (T.groundedKnot w) (mkPt L.xEnd L.yEnd) = 0 := by
  refine ⟨rfl, rfl, ?_⟩
  have hdx : (T.groundedKnot w) 0 - (T.groundedKnot u) 0 ≠ 0 := by
    rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]
    exact (sub_pos.mpr (T.hxs huw)).ne'
  simp only [wallEdgeToLeftChord, cross2_eq_det, mkPt_zero, mkPt_one, lineY_eq_formula]
  field_simp [hdx]; ring

/-- Exact single-leg completeness: for any interior apex `c ∉ T.boundary`
(`T.leftX < c 0 < T.rightX`, `0 < c 1 < T.upperEnv (c 0)`), base point `a ∈ T.base` with
`a 0 < c 0`, `T.Visible a c`, and two distinct vertices `v₁ ≠ v₂ ∈ T.vertices` on `segment ℝ a c`,
the supporting line `a → c` is captured by either a popped triple `(u, w, k) ∈ res.2.1` or an
adjacent final-stack edge `(u, w)` of `res = runMonotoneStack T (T.m + 1) _`, with
`rayBaseX (Q u) (Q w) = a 0`, `slope(Q u, Q w) = c 1 / (c 0 - a 0)`, and exit `xEnd > c 0`! -/
theorem case2_left_leg_captured {T : Terrain} {a c : Point}
    (ha : a ∈ T.base) (hc_reg : c ∈ T.region) (hc_nbd : c ∉ T.boundary)
    (hac : a 0 < c 0) (hvis : T.Visible a c)
    (h2v : ∃ v₁ v₂ : Point, v₁ ∈ T.vertices ∧ v₂ ∈ T.vertices ∧ v₁ ≠ v₂ ∧
      v₁ ∈ segment ℝ a c ∧ v₂ ∈ segment ℝ a c) :
    let res := runMonotoneStack T (T.m + 1) (le_refl _)
    ∃ u w : Fin (T.m + 1), u < w ∧
      (T.groundedKnot u) 1 < (T.groundedKnot w) 1 ∧
      rayBaseX (T.groundedKnot u) (T.groundedKnot w) = a 0 ∧
      ((T.groundedKnot w) 1 - (T.groundedKnot u) 1) /
        ((T.groundedKnot w) 0 - (T.groundedKnot u) 0) = c 1 / (c 0 - a 0) ∧
      ((∃ k : Fin (T.m + 1), (u, w, k) ∈ res.2.1 ∧ ∃ hk1 : 1 ≤ k.val,
          c 0 < (if cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) < 0 then
            (rayEdgeHit (T.groundedKnot u) (T.groundedKnot w)
              (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) 0
            else T.xs k)) ∨
       (∃ j : ℕ, ∃ hj : j + 1 < res.1.length,
          res.1[j + 1]'hj = u ∧ res.1[j]'(by omega) = w ∧ c 0 < T.rightX)) := by
  classical
  intro res
  -- Extract strict interior inequalities from `c ∉ T.boundary`:
  have hc_xL : T.leftX < c 0 := lt_of_le_of_ne hc_reg.1 fun h ↦
    hc_nbd (Or.inr ⟨hc_reg, Or.inl h.symm⟩)
  have hc_xR : c 0 < T.rightX := lt_of_le_of_ne hc_reg.2.1 fun h ↦
    hc_nbd (Or.inr ⟨hc_reg, Or.inr h⟩)
  have hc_y0 : 0 < c 1 := lt_of_le_of_ne hc_reg.2.2.1 fun h ↦
    hc_nbd (Or.inl (Or.inl ⟨hc_reg.1, hc_reg.2.1, h.symm⟩))
  have hc_yU : c 1 < T.upperEnv (c 0) := lt_of_le_of_ne hc_reg.2.2.2 fun h ↦
    hc_nbd (Or.inl (Or.inr ⟨hc_reg.1, hc_reg.2.1, h⟩))
  -- Every vertex `v ∈ T.vertices ∩ segment ℝ a c` equals `T.groundedKnot i` for a unique `i`
  -- with `T.xs i < c 0`!
  have hv_to_knot : ∀ v ∈ T.vertices, v ∈ segment ℝ a c →
      ∃ i : Fin (T.m + 1), T.groundedKnot i = v ∧ T.xs i < c 0 := by
    intro v hv hvs
    have hv_le_c : v 0 ≤ c 0 := by
      obtain ⟨t, ⟨ht0, ht1⟩, hx, _⟩ := mem_segment_iff_exists_t.mp hvs; nlinarith
    have hv_ne_c : v ≠ c := fun h ↦ hc_nbd (h ▸ T.vertices_subset_boundary hv)
    have hv_lt_c : v 0 < c 0 := lt_of_le_of_ne hv_le_c fun heq ↦ by
      obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hvs
      have ht1' : t = 1 := by nlinarith
      subst ht1'
      exact hv_ne_c (point_ext (by linarith) (by linarith))
    rcases (T.mem_vertices_iff v).mp hv with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, by simp, hc_xL⟩
    · exact (not_lt_of_ge hc_xR.le (by simpa using hv_lt_c)).elim
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        subst hi_eq
        obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hvs
        have ha_le : T.leftX ≤ a 0 := ha.1
        have htx : (1 - t) * a 0 + t * c 0 = T.leftX := by
          simpa [Terrain.leftX_eq_xs_zero] using hx.symm
        have ht0' : t = 0 := by nlinarith
        subst ht0'
        have hv_eq : T.upperVertex 0 = T.leftBase :=
          point_ext (by simp [Terrain.leftX_eq_xs_zero])
            (by simp [ha.2.2] at hy ⊢; linarith)
        exact ⟨0, by simp [hv_eq], hc_xL⟩
      · exact ⟨i, T.groundedKnot_eq_upperVertex (Nat.pos_of_ne_zero hi0), hv_lt_c⟩
  -- Let `S = {i : Fin (T.m + 1) | T.groundedKnot i ∈ segment ℝ a c}`.
  let S : Finset (Fin (T.m + 1)) :=
    Finset.univ.filter fun i ↦ T.groundedKnot i ∈ segment ℝ a c
  obtain ⟨v₁, v₂, hv₁, hv₂, hne12, hs₁, hs₂⟩ := h2v
  obtain ⟨j₁, rfl, _⟩ := hv_to_knot v₁ hv₁ hs₁
  obtain ⟨j₂, rfl, _⟩ := hv_to_knot v₂ hv₂ hs₂
  have hjne : j₁ ≠ j₂ := fun h ↦ hne12 (by rw [h])
  have hS_card : 2 ≤ S.card := by
    have h1 : j₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁⟩
    have h2 : j₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩
    have hsub : ({j₁, j₂} : Finset _) ⊆ S :=
      Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair hjne] at hcard
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i₁ := S.min' hSne
  let i₂ := S.max' hSne
  have hi₁_mem : T.groundedKnot i₁ ∈ segment ℝ a c :=
    (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hi₂_mem : T.groundedKnot i₂ ∈ segment ℝ a c :=
    (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hi₁_lt_i₂ : i₁ < i₂ := by
    refine lt_of_le_of_ne (Finset.min'_le S i₂ (Finset.max'_mem S hSne)) fun heq ↦ ?_
    have hsub : S ⊆ {i₁} := fun x hx ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' S x hx).trans heq.symm.le) (Finset.min'_le S x hx)
    have hcard := Finset.card_le_card hsub
    simp at hcard; omega
  -- Collinearity & slope of `Q i₁`, `Q i₂` with `a → c`:
  have hline_seg : ∀ p ∈ segment ℝ a c,
      p 1 = c 1 * ((p 0 - a 0) / (c 0 - a 0)) ∧ a 0 ≤ p 0 ∧ p 0 ≤ c 0 := fun p hp ↦ by
    obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hp
    have hden : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac).ne'
    refine ⟨?_, by nlinarith, by nlinarith⟩
    rw [ha.2.2] at hy
    have htx : p 0 - a 0 = t * (c 0 - a 0) := by linarith
    rw [htx]; field_simp [hden]; linarith
  obtain ⟨hy1_eq, ha_le_1, h1_le_c⟩ := hline_seg _ hi₁_mem
  obtain ⟨hy2_eq, ha_le_2, h2_le_c⟩ := hline_seg _ hi₂_mem
  have h12_x : (T.groundedKnot i₁) 0 < (T.groundedKnot i₂) 0 := by
    rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]; exact T.hxs hi₁_lt_i₂
  have h12_y : (T.groundedKnot i₁) 1 < (T.groundedKnot i₂) 1 := by
    rw [hy1_eq, hy2_eq]
    have hpos : 0 < c 1 / (c 0 - a 0) := div_pos hc_y0 (sub_pos.mpr hac)
    have h1 : c 1 * (((T.groundedKnot i₁) 0 - a 0) / (c 0 - a 0)) =
        (c 1 / (c 0 - a 0)) * ((T.groundedKnot i₁) 0 - a 0) := by ring
    have h2 : c 1 * (((T.groundedKnot i₂) 0 - a 0) / (c 0 - a 0)) =
        (c 1 / (c 0 - a 0)) * ((T.groundedKnot i₂) 0 - a 0) := by ring
    rw [h1, h2]; nlinarith
  have hslope_eq : ((T.groundedKnot i₂) 1 - (T.groundedKnot i₁) 1) /
      ((T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0) = c 1 / (c 0 - a 0) := by
    rw [hy1_eq, hy2_eq]
    have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac).ne'
    have h2 : (T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0 ≠ 0 := (sub_pos.mpr h12_x).ne'
    field_simp [h1, h2]; ring
  have hray_eq : rayBaseX (T.groundedKnot i₁) (T.groundedKnot i₂) = a 0 := by
    have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac).ne'
    have h2 : (T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0 ≠ 0 := (sub_pos.mpr h12_x).ne'
    have hdy_eq : (T.groundedKnot i₂) 1 - (T.groundedKnot i₁) 1 =
        c 1 * ((T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0) / (c 0 - a 0) := by
      rw [hy1_eq, hy2_eq]; field_simp [h1]; ring
    simp only [rayBaseX_eq_formula]
    rw [hdy_eq, hy1_eq]
    field_simp [h1, h2, hc_y0.ne']; ring
  -- Helper: `cross2 (Q i₁) (Q i₂) p` has the exact same sign as `p 1 - lineY a c (p 0)`!
  have hcross_eq : ∀ p : Point,
      cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) p =
        ((T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0) *
          (p 1 - c 1 * ((p 0 - a 0) / (c 0 - a 0))) := by
    intro p
    simp only [cross2_eq_det]
    rw [hy1_eq, hy2_eq]
    have h1 : c 0 - a 0 ≠ 0 := (sub_pos.mpr hac).ne'
    field_simp [h1]; ring
  -- Every knot `r` with `T.xs r < c 0` satisfies `0 ≤ cross2 (Q i₁) (Q i₂) (Q r)`, and strictly
  -- `> 0` whenever `r < i₁` or `i₂ < r`!
  have hknot_nonneg : ∀ r : Fin (T.m + 1), T.xs r < c 0 →
      0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) := by
    intro r hr
    rw [hcross_eq, Terrain.groundedKnot_zero_x (i := r)]
    have hdx : 0 < (T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0 := sub_pos.mpr h12_x
    apply mul_nonneg hdx.le
    rcases le_or_gt (T.xs r) (a 0) with hle | hgt
    · have hnonpos : c 1 * ((T.xs r - a 0) / (c 0 - a 0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc_y0.le
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_pos.mpr hac).le)
      linarith [(T.groundedKnot_mem_region r).2.2.1]
    · have hr_pos : 0 < r.val := by
        by_contra h0
        have hr0 : r = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
        subst hr0
        have hxs0 : T.xs 0 = T.leftX := rfl
        linarith [ha.1]
      have hvis_r := (T.visible_iff_knots (T.base_subset_region ha) hc_reg hac).mp hvis r hgt hr
      rw [T.groundedKnot_eq_upperVertex hr_pos]
      simp only [Terrain.upperVertex_one, lineY_eq_formula, ha.2.2, zero_add,
        sub_zero] at hvis_r ⊢
      linarith
  have hknot_strict : ∀ r : Fin (T.m + 1), T.xs r < c 0 → (r < i₁ ∨ i₂ < r) →
      0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) := by
    intro r hr hside
    refine lt_of_le_of_ne (hknot_nonneg r hr) (fun h0 ↦ ?_)
    have hcr0 : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) = 0 := h0.symm
    rw [hcross_eq, Terrain.groundedKnot_zero_x (i := r)] at hcr0
    have hdx : (T.groundedKnot i₂) 0 - (T.groundedKnot i₁) 0 ≠ 0 := (sub_pos.mpr h12_x).ne'
    have hyr : (T.groundedKnot r) 1 = c 1 * ((T.xs r - a 0) / (c 0 - a 0)) := by
      have := (mul_eq_zero.mp hcr0).resolve_left hdx; linarith
    have hr_ge_a : a 0 ≤ T.xs r := by
      by_contra hlt; push Not at hlt
      have hneg : c 1 * ((T.xs r - a 0) / (c 0 - a 0)) < 0 :=
        mul_neg_of_pos_of_neg hc_y0 (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hac))
      linarith [(T.groundedKnot_mem_region r).2.2.1]
    have hr_seg : T.groundedKnot r ∈ segment ℝ a c := by
      rw [mem_segment_iff_exists_t]
      have hden : 0 < c 0 - a 0 := sub_pos.mpr hac
      refine ⟨(T.xs r - a 0) / (c 0 - a 0),
        ⟨div_nonneg (sub_nonneg.mpr hr_ge_a) hden.le, (div_le_one hden).mpr (by linarith)⟩, ?_, ?_⟩
      · rw [Terrain.groundedKnot_zero_x]; field_simp [hden.ne']; ring
      · rw [hyr, ha.2.2]; ring
    have hr_S : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_seg⟩
    rcases hside with hlt1 | hgt2
    · exact not_lt_of_ge (Finset.min'_le S r hr_S) hlt1
    · exact not_lt_of_ge (Finset.le_max' S r hr_S) hgt2
  have hi₂_lt_c : T.xs i₂ < c 0 := by
    have hne : T.groundedKnot i₂ ≠ c := fun h ↦
      hc_nbd (h ▸ T.vertices_subset_boundary (by
        rw [Terrain.groundedKnot_eq_ite]; split_ifs
        · exact T.leftBase_mem_vertices
        · exact T.upperVertex_mem_vertices i₂))
    rw [Terrain.groundedKnot_zero_x] at h2_le_c
    exact lt_of_le_of_ne h2_le_c fun heq ↦ by
      obtain ⟨t, ⟨ht0, ht1⟩, hx, hy⟩ := mem_segment_iff_exists_t.mp hi₂_mem
      rw [Terrain.groundedKnot_zero_x] at hx
      have ht1' : t = 1 := by nlinarith
      subst ht1'
      exact hne (point_ext (by rw [Terrain.groundedKnot_zero_x]; exact heq) (by linarith))
  -- Apply `monotoneStack_captures_pair` to `(i₁, i₂)`!
  have hcap := monotoneStack_captures_pair T hi₁_lt_i₂
    (fun r hr => hknot_strict r ((T.hxs (hr.trans hi₁_lt_i₂)).trans hi₂_lt_c) (Or.inl hr))
    (fun r _ hr2 => hknot_nonneg r ((T.hxs hr2).trans hi₂_lt_c))
  refine ⟨i₁, i₂, hi₁_lt_i₂, h12_y, hray_eq, hslope_eq, ?_⟩
  rcases hcap.2 with ⟨k, hwk, hle_k, hmin_k, hmem_pop⟩ | ⟨_, j, hj, hu_eq, hw_eq⟩
  · left
    have hk1 : 1 ≤ k.val := by have : i₂.val < k.val := hwk; omega
    refine ⟨k, hmem_pop, hk1, ?_⟩
    -- Since `cross2 (Q i₁) (Q i₂) (Q k) ≤ 0` and `i₂ < k`, we MUST have `c 0 ≤ T.xs k`!
    have hc_le_k : c 0 ≤ T.xs k := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle_k (hknot_strict k hlt (Or.inr hwk))
    -- In fact `c 0 < T.xs k` (if `c 0 = T.xs k`, then `c 1 < T.ys k = (Q k) 1`, so `cross2 > 0`!):
    have hc_lt_k : c 0 < T.xs k := lt_of_le_of_ne hc_le_k fun heq ↦ by
      have hk_pos : 0 < k.val := by have : i₂.val < k.val := hwk; omega
      have hcy_lt : c 1 < (T.groundedKnot k) 1 := by
        rw [T.groundedKnot_eq_upperVertex hk_pos]
        have hup : T.upperEnv (c 0) = T.ys k := by rw [heq, T.upperEnv_knot]
        simpa [hup] using hc_yU
      have hpos : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) := by
        rw [hcross_eq, Terrain.groundedKnot_zero_x (i := k), ← heq]
        have h1 : c 1 * ((c 0 - a 0) / (c 0 - a 0)) = c 1 := by
          field_simp [(sub_pos.mpr hac).ne']
        rw [h1]; exact mul_pos (sub_pos.mpr h12_x) (sub_pos.mpr hcy_lt)
      exact not_lt_of_ge hle_k hpos
    split_ifs with hneg
    · have hk_lt : k.val < T.m + 1 := k.isLt
      let km1 : Fin T.m := ⟨k.val - 1, by omega⟩
      have hkm1_c : km1.castSucc = ⟨k.val - 1, by omega⟩ := Fin.ext rfl
      have hkm1_s : km1.succ = k := Fin.ext (by simp [km1, Fin.succ]; omega)
      have hkm1_lt_k : km1.castSucc < k := by
        change k.val - 1 < k.val
        exact Nat.sub_lt hk1 Nat.zero_lt_one
      have he_lt : (T.upperVertex km1.castSucc) 0 < (T.upperVertex k) 0 :=
        T.hxs hkm1_lt_k
      have hc2_neg : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex k) < 0 := by
        rwa [← T.groundedKnot_eq_upperVertex hk1]
      rcases lt_or_ge (c 0) (T.xs km1.castSucc) with hc_lt_e1 | he1_le_c
      · have hi2_lt_km1 : i₂ < km1.castSucc := T.hxs.lt_iff_lt.mp (hi₂_lt_c.trans hc_lt_e1)
        have hpos_g : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
            (T.groundedKnot km1.castSucc) := hmin_k km1.castSucc hi2_lt_km1 hkm1_lt_k
        have hpos_e1 : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
            (T.upperVertex km1.castSucc) := by
          have hpos_v : 0 < km1.castSucc.val := by
            have : i₂.val < km1.castSucc.val := hi2_lt_km1; omega
          rwa [← T.groundedKnot_eq_upperVertex hpos_v]
        have hspec := rayEdgeHit_spec h12_x he_lt hpos_e1.le hc2_neg
        have hge : T.xs km1.castSucc ≤ (rayEdgeHit (T.groundedKnot i₁) (T.groundedKnot i₂)
            (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) 0 := hspec.2.1
        exact hc_lt_e1.trans_le hge
      · -- `T.xs (k-1) ≤ c 0 < T.xs k`: `c` lies strictly below edge `km1` (`c 1 < edgeLinear`),
        -- so `cross2 (Q i₁) (Q i₂)` at `(c 0, edgeLinear km1 (c 0))` is `> 0`, forcing `c1 > 0`
        -- and `c 0 < rayEdgeHit ... 0`!
        have hcTop_pos : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
            (mkPt (c 0) (T.edgeLinear km1 (c 0))) := by
          rw [hcross_eq, mkPt_zero, mkPt_one]
          have h1 : c 1 * ((c 0 - a 0) / (c 0 - a 0)) = c 1 := by
            field_simp [(sub_pos.mpr hac).ne']
          rw [h1, ← T.upperEnv_eq_edgeLinear km1 he1_le_c (by rw [hkm1_s]; exact hc_lt_k.le)]
          exact mul_pos (sub_pos.mpr h12_x) (sub_pos.mpr hc_yU)
        have haff : (T.xs k - T.xs km1.castSucc) *
            cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (mkPt (c 0) (T.edgeLinear km1 (c 0))) =
            (T.xs k - c 0) * cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
              (T.upperVertex km1.castSucc) +
            (c 0 - T.xs km1.castSucc) * cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
              (T.upperVertex k) := by
          have hne_e : T.xs k - T.xs km1.castSucc ≠ 0 := (sub_pos.mpr he_lt).ne'
          simp only [cross2_eq_det, Terrain.edgeLinear_eq_formula, hkm1_s, Terrain.upperVertex_zero,
            Terrain.upperVertex_one, mkPt_zero, mkPt_one]
          field_simp [hne_e]; ring
        have hpos_e1 : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
            (T.upperVertex km1.castSucc) := by
          have h1 : 0 < T.xs k - T.xs km1.castSucc := sub_pos.mpr he_lt
          have h2 : 0 < T.xs k - c 0 := sub_pos.mpr hc_lt_k
          have h3 : 0 ≤ c 0 - T.xs km1.castSucc := sub_nonneg.mpr he1_le_c
          have hprod : 0 < (T.xs k - c 0) * cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
              (T.upperVertex km1.castSucc) := by
            have hneg2 : (c 0 - T.xs km1.castSucc) *
                cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex k) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos h3 hc2_neg.le
            have hlhs : 0 < (T.xs k - T.xs km1.castSucc) *
                cross2 (T.groundedKnot i₁) (T.groundedKnot i₂)
                  (mkPt (c 0) (T.edgeLinear km1 (c 0))) := mul_pos h1 hcTop_pos
            linarith [haff]
          exact pos_of_mul_pos_right hprod h2.le
        -- Compute `xHit - c 0 > 0` directly from `haff`!
        set c1 := cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex km1.castSucc)
        set c2 := cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.upperVertex k)
        have hden : 0 < c1 - c2 := by linarith
        have hxHit_eq : (rayEdgeHit (T.groundedKnot i₁) (T.groundedKnot i₂)
            (T.upperVertex ⟨k.val - 1, by omega⟩) (T.upperVertex k)) 0 =
            T.xs km1.castSucc + (c1 / (c1 - c2)) * (T.xs k - T.xs km1.castSucc) := rfl
        rw [hxHit_eq]
        have hmul : (c1 - c2) * (T.xs km1.castSucc + (c1 / (c1 - c2)) *
            (T.xs k - T.xs km1.castSucc) - c 0) =
            (T.xs k - c 0) * c1 + (c 0 - T.xs km1.castSucc) * c2 := by
          field_simp [hden.ne']; ring
        have hpos_rhs : 0 < (T.xs k - c 0) * c1 + (c 0 - T.xs km1.castSucc) * c2 := by
          rw [← haff]; exact mul_pos (sub_pos.mpr he_lt) hcTop_pos
        have hdiff_pos : 0 < T.xs km1.castSucc + (c1 / (c1 - c2)) *
            (T.xs k - T.xs km1.castSucc) - c 0 :=
          pos_of_mul_pos_right (by rw [hmul]; exact hpos_rhs) hden.le
        linarith
    · exact hc_lt_k
  · right
    exact ⟨j, hj, hu_eq, hw_eq, hc_xR⟩

end Papers.arxiv_2206_02396
