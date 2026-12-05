module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASPoly
public import Mathlib.Analysis.Convex.Function

import Papers.arxiv_2206_02396.TerrainLemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Vertical-Slice Area Theory for Convex Polygons in a 1.5D Terrain

This module establishes the vertical-slice integral representation of Shoelace polygon area
(`polyArea vs = ∫ x in xMin..xMax, (upperY K x - lowerY K x)`), exact area monotonicity under
convex-hull inclusion, and global `BddAbove` bounds for `maxKGonPerimeter` and `maxKGonArea`.

## Main definitions

* `Papers.arxiv_2206_02396.upperY` and `Papers.arxiv_2206_02396.lowerY`: upper and lower
  vertical envelopes of a planar set `K` at abscissa `x`.
* `Papers.arxiv_2206_02396.ccwRect`: CCW axis-aligned rectangle `[x0, x0 + w] × [y0, y0 + h]`.

## Main results

* `Papers.arxiv_2206_02396.polyArea_eq_integral_slice`: exact vertical-slice integral formula for
  every strictly CCW convex polygon (`3 ≤ vs.length`).
* `Papers.arxiv_2206_02396.polyArea_le_of_convexHull_subset`: exact monotonicity of `polyArea`
  under convex-hull inclusion.
* `Papers.arxiv_2206_02396.bddAbove_kGonPerimeter`, `Papers.arxiv_2206_02396.bddAbove_kGonArea`,
  `Papers.arxiv_2206_02396.polyPerimeter_le_maxKGon`, and
  `Papers.arxiv_2206_02396.polyArea_le_maxKGon`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set MeasureTheory

/-! ## Section 1: Fan Identity, Trapezoid Shoelace Identity, and Rotation Invariance -/

private def cyclicNextEquiv (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext; dsimp
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt : i.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : i.val + 1 + n - 1 = i.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext; dsimp
    by_cases h0 : i.val = 0
    · have hm : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h0, zero_add, hm]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1, Nat.mod_self]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        have he : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : i.val - 1 + 1 = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt i.isLt]

/-- Fan triangulation identity for `polySignedArea2`: for `3 ≤ vs.length`,
`polySignedArea2 vs = ∑_{j=0}^{m-3} cross2 v_0 v_{j+1} v_{j+2}`. -/
theorem polySignedArea2_eq_fan {vs : List Point} (h3 : 3 ≤ vs.length) :
    polySignedArea2 vs = ∑ j : Fin (vs.length - 2),
      cross2 (vs.get ⟨0, by omega⟩) (vs.get ⟨j.val + 1, by omega⟩)
        (vs.get ⟨j.val + 2, by omega⟩) := by
  have h2 : 2 ≤ vs.length := by omega
  rw [polySignedArea2_of_two_le h2]
  let det2 : Point → Point → ℝ := fun p q ↦ p 0 * q 1 - q 0 * p 1
  let v : ℕ → Point := fun k ↦ vs.get ⟨k % vs.length, Nat.mod_lt _ (by omega)⟩
  have hv_lt : ∀ (k : ℕ) (hk : k < vs.length), v k = vs.get ⟨k, hk⟩ := fun k hk ↦ by
    dsimp only [v]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hk)
  have hcross : ∀ o p q : Point, cross2 o p q = det2 p q + (det2 o p - det2 o q) := by
    intro o p q; simp only [cross2_eq_det, det2]; ring
  have hrhs : (∑ j : Fin (vs.length - 2),
      cross2 (vs.get ⟨0, by omega⟩) (vs.get ⟨j.val + 1, by omega⟩)
        (vs.get ⟨j.val + 2, by omega⟩)) =
      (∑ j ∈ Finset.range (vs.length - 2), det2 (v (j + 1)) (v (j + 2))) +
      (det2 (v 0) (v 1) - det2 (v 0) (v (vs.length - 1))) := by
    have h1 : (∑ j : Fin (vs.length - 2),
        cross2 (vs.get ⟨0, by omega⟩) (vs.get ⟨j.val + 1, by omega⟩)
          (vs.get ⟨j.val + 2, by omega⟩)) =
        ∑ j ∈ Finset.range (vs.length - 2),
          (det2 (v (j + 1)) (v (j + 2)) + (det2 (v 0) (v (j + 1)) - det2 (v 0) (v (j + 2)))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hv_lt 0 (by omega), ← hv_lt (j.val + 1) (by omega), ← hv_lt (j.val + 2) (by omega)]
      exact hcross _ _ _
    rw [h1, Finset.sum_add_distrib]
    congr 1
    have htele : ∀ n, ∑ j ∈ Finset.range n, (det2 (v 0) (v (j + 1)) - det2 (v 0) (v (j + 2))) =
        det2 (v 0) (v 1) - det2 (v 0) (v (n + 1)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele (vs.length - 2)]
    have hlen : vs.length - 2 + 1 = vs.length - 1 := by omega
    rw [hlen]
  have hlhs : (∑ i : Fin vs.length,
      ((vs.get i) 0 * (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 -
       (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 0 * (vs.get i) 1)) =
      ∑ k ∈ Finset.range vs.length, det2 (v k) (v (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hv_lt i.val i.isLt]
  rw [hlhs, hrhs]
  have hsplit1 : ∑ k ∈ Finset.range vs.length, det2 (v k) (v (k + 1)) =
      (∑ k ∈ Finset.range (vs.length - 1), det2 (v k) (v (k + 1))) +
        det2 (v (vs.length - 1)) (v vs.length) := by
    have he : vs.length = (vs.length - 1) + 1 := by omega
    conv_lhs => rw [he]
    rw [Finset.sum_range_succ, ← he]
  have hsplit2 : ∑ k ∈ Finset.range (vs.length - 1), det2 (v k) (v (k + 1)) =
      det2 (v 0) (v 1) + ∑ j ∈ Finset.range (vs.length - 2), det2 (v (j + 1)) (v (j + 2)) := by
    have he : vs.length - 1 = (vs.length - 2) + 1 := by omega
    rw [he, Finset.sum_range_succ']
    ring
  have hvm : v vs.length = v 0 := by
    dsimp only [v]; congr 1; apply Fin.ext; simp
  have hanti : det2 (v (vs.length - 1)) (v 0) = -det2 (v 0) (v (vs.length - 1)) := by
    dsimp only [det2]; ring
  rw [hsplit1, hsplit2, hvm, hanti]; ring

/-- Every strictly CCW convex polygon (`3 ≤ vs.length`) has strictly positive signed Shoelace area.
-/
theorem polySignedArea2_pos_of_ccw {vs : List Point} (hccw : IsCCWConvex vs) (h3 : 3 ≤ vs.length) :
    0 < polySignedArea2 vs := by
  rcases hccw with hle | ⟨_, htri⟩
  · omega
  · rw [polySignedArea2_eq_fan h3]
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact htri ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))

/-- Trapezoid Shoelace identity: `polySignedArea2 vs = - ∑_i (x_{i+1} - x_i) (y_i + y_{i+1})`. -/
theorem polySignedArea2_eq_neg_trap_sum {vs : List Point} (h2 : 2 ≤ vs.length) :
    polySignedArea2 vs = - ∑ i : Fin vs.length,
      let p := vs.get i
      let q := vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩
      (q 0 - p 0) * (p 1 + q 1) := by
  rw [polySignedArea2_of_two_le h2]
  have htele : ∑ i : Fin vs.length,
      ((vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 0 *
        (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 -
       (vs.get i) 0 * (vs.get i) 1) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (cyclicNextEquiv vs.length (by omega)) _ _ (fun _ ↦ rfl)
  have hsplit : ∑ i : Fin vs.length,
      ((vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 0 - (vs.get i) 0) *
      ((vs.get i) 1 + (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1) =
      (∑ i : Fin vs.length,
        ((vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 0 *
          (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 -
         (vs.get i) 0 * (vs.get i) 1)) -
      (∑ i : Fin vs.length,
        ((vs.get i) 0 * (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 1 -
         (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) 0 * (vs.get i) 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, htele, zero_sub, neg_neg]

/-- Cyclic rotation preserves the vertex set (and hence `convexHull`). -/
theorem mem_rotateList_iff (vs : List Point) (k : ℕ) (p : Point) :
    p ∈ rotateList vs k ↔ p ∈ vs := by
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
    rw [← hi, rotateList_get]
    exact List.get_mem vs _
  · intro hp
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    have hpos : 0 < vs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    let idx : Fin (rotateList vs k).length :=
      ⟨(j.val + vs.length - k % vs.length) % vs.length,
        by rw [rotateList_length]; exact Nat.mod_lt _ hpos⟩
    have hget : (rotateList vs k).get idx = p := by
      rw [rotateList_get, ← hj]
      congr 1; apply Fin.ext; dsimp [idx]
      have hk : k % vs.length < vs.length := Nat.mod_lt _ hpos
      have hm : ((j.val + vs.length - k % vs.length) % vs.length + k) % vs.length =
          ((j.val + vs.length - k % vs.length) + k % vs.length) % vs.length := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hm]
      have he : j.val + vs.length - k % vs.length + k % vs.length = j.val + vs.length := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [← hget]
    exact List.get_mem _ idx

/-- Cyclic rotation preserves `polySignedArea2` and `polyArea`. -/
theorem polySignedArea2_rotateList (vs : List Point) (k : ℕ) :
    polySignedArea2 (rotateList vs k) = polySignedArea2 vs := by
  by_cases h2 : 2 ≤ vs.length
  · have h2' : 2 ≤ (rotateList vs k).length := by rw [rotateList_length]; exact h2
    rw [polySignedArea2_of_two_le h2', polySignedArea2_of_two_le h2]
    have hpos : 0 < vs.length := by omega
    have hlen : (rotateList vs k).length = vs.length := rotateList_length vs k
    let e : Fin (rotateList vs k).length ≃ Fin vs.length :=
      { toFun := fun i ↦ ⟨(i.val + k) % vs.length, Nat.mod_lt _ hpos⟩
        invFun := fun j ↦ ⟨(j.val + vs.length - k % vs.length) % vs.length,
          by rw [hlen]; exact Nat.mod_lt _ hpos⟩
        left_inv := fun i ↦ by
          apply Fin.ext; dsimp
          have hi : i.val < vs.length := by rw [← hlen]; exact i.isLt
          have hk : k % vs.length < vs.length := Nat.mod_lt _ hpos
          have hm : ((i.val + k) % vs.length + vs.length - k % vs.length) % vs.length =
              i.val := by
            have h1 : (i.val + k) % vs.length = (i.val + k % vs.length) % vs.length := by
              rw [Nat.add_mod_mod]
            rw [h1]
            by_cases hlt : i.val + k % vs.length < vs.length
            · rw [Nat.mod_eq_of_lt hlt]
              have he : i.val + k % vs.length + vs.length - k % vs.length = i.val + vs.length := by
                omega
              rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hge : vs.length ≤ i.val + k % vs.length := by omega
              have hlt2 : i.val + k % vs.length - vs.length < vs.length := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
              have he : i.val + k % vs.length - vs.length + vs.length - k % vs.length = i.val := by
                omega
              rw [he, Nat.mod_eq_of_lt hi]
          exact hm
        right_inv := fun j ↦ by
          apply Fin.ext; dsimp
          have hk : k % vs.length < vs.length := Nat.mod_lt _ hpos
          have hm : ((j.val + vs.length - k % vs.length) % vs.length + k) % vs.length =
              ((j.val + vs.length - k % vs.length) + k % vs.length) % vs.length := by
            simp only [Nat.add_mod, Nat.mod_mod]
          rw [hm]
          have he : j.val + vs.length - k % vs.length + k % vs.length = j.val + vs.length := by
            omega
          rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    rw [rotateList_get vs k i,
      rotateList_get vs k ⟨(i.val + 1) % (rotateList vs k).length, Nat.mod_lt _ (by omega)⟩]
    have hidx : (⟨((i.val + 1) % (rotateList vs k).length + k) % vs.length,
        Nat.mod_lt _ hpos⟩ : Fin vs.length) =
        ⟨((e i).val + 1) % vs.length, Nat.mod_lt _ hpos⟩ := by
      apply Fin.ext; dsimp [e]
      have hm1 : (i.val + 1) % (rotateList vs k).length = (i.val + 1) % vs.length :=
        congrArg ((i.val + 1) % ·) hlen
      rw [hm1, Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; ring
    have hidx2 : (⟨(i.val + k) % vs.length, Nat.mod_lt _ hpos⟩ : Fin vs.length) = e i := rfl
    simp only [hidx, hidx2]
  · have h2' : (rotateList vs k).length < 2 := by rw [rotateList_length]; omega
    rw [polySignedArea2_of_length_lt_two h2', polySignedArea2_of_length_lt_two (by omega)]

theorem polyArea_rotateList (vs : List Point) (k : ℕ) :
    polyArea (rotateList vs k) = polyArea vs := by
  rw [polyArea_eq_half_abs, polyArea_eq_half_abs, polySignedArea2_rotateList]

/-! ## Section 2: Upper and Lower Vertical Envelopes (`upperY`, `lowerY`) -/

/-- Upper vertical envelope `sup {y | (x, y) ∈ K}` of a planar set `K`. -/
@[expose] noncomputable def upperY (K : Set Point) (x : ℝ) : ℝ :=
  sSup {y : ℝ | mkPt x y ∈ K}

/-- Lower vertical envelope `inf {y | (x, y) ∈ K}` of a planar set `K`. -/
@[expose] noncomputable def lowerY (K : Set Point) (x : ℝ) : ℝ :=
  sInf {y : ℝ | mkPt x y ∈ K}

/-- Bounding box containment for `convexHull ℝ {p | p ∈ vs}`. -/
theorem mem_convexHull_coord_bounds {vs : List Point} (hpos : 0 < vs.length)
    {p : Point} (hp : p ∈ convexHull ℝ {q | q ∈ vs}) :
    Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0) ≤ p 0 ∧
    p 0 ≤ Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0) ∧
    Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 1) ≤ p 1 ∧
    p 1 ≤ Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 1) := by
  set xMin := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ (vs.get i) 0)
  set xMax := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ (vs.get i) 0)
  set yMin := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ (vs.get i) 1)
  set yMax := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ (vs.get i) 1)
  have hconv : Convex ℝ {q : Point | xMin ≤ q 0 ∧ q 0 ≤ xMax ∧ yMin ≤ q 1 ∧ q 1 ≤ yMax} := by
    intro a ha b hb u v hu hv huv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    rcases ha with ⟨ha1, ha2, ha3, ha4⟩
    rcases hb with ⟨hb1, hb2, hb3, hb4⟩
    have hxMin : u * xMin + v * xMin = xMin := by rw [← add_mul, huv, one_mul]
    have hxMax : u * xMax + v * xMax = xMax := by rw [← add_mul, huv, one_mul]
    have hyMin : u * yMin + v * yMin = yMin := by rw [← add_mul, huv, one_mul]
    have hyMax : u * yMax + v * yMax = yMax := by rw [← add_mul, huv, one_mul]
    refine ⟨by linarith [mul_le_mul_of_nonneg_left ha1 hu, mul_le_mul_of_nonneg_left hb1 hv],
      by linarith [mul_le_mul_of_nonneg_left ha2 hu, mul_le_mul_of_nonneg_left hb2 hv],
      by linarith [mul_le_mul_of_nonneg_left ha3 hu, mul_le_mul_of_nonneg_left hb3 hv],
      by linarith [mul_le_mul_of_nonneg_left ha4 hu, mul_le_mul_of_nonneg_left hb4 hv]⟩
  have hsub : {q : Point | q ∈ vs} ⊆
      {q : Point | xMin ≤ q 0 ∧ q 0 ≤ xMax ∧ yMin ≤ q 1 ∧ q 1 ≤ yMax} := by
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ i),
      Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ i),
      Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 1) (Finset.mem_univ i),
      Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 1) (Finset.mem_univ i)⟩
  exact convexHull_min hsub hconv hp

/-- Every `x ∈ [xMin, xMax]` hits a nonempty vertical slice of `convexHull ℝ {p | p ∈ vs}`. -/
theorem slice_nonempty_of_mem_Icc {vs : List Point} (hpos : 0 < vs.length)
    {x : ℝ}
    (hx1 : Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0) ≤ x)
    (hx2 : x ≤ Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)) :
    {y : ℝ | mkPt x y ∈ convexHull ℝ {q | q ∈ vs}}.Nonempty := by
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  have hL : (vs.get iMin) 0 ≤ x := by
    refine le_trans ?_ hx1
    exact Finset.le_inf' _ _ fun j _ ↦ hiMin j (Finset.mem_univ _)
  have hR : x ≤ (vs.get iMax) 0 := by
    refine le_trans hx2 ?_
    exact Finset.sup'_le _ _ fun j _ ↦ hiMax j (Finset.mem_univ _)
  by_cases heq : (vs.get iMin) 0 = (vs.get iMax) 0
  · have hx_eq : x = (vs.get iMin) 0 := le_antisymm (hR.trans heq.symm.le) hL
    refine ⟨(vs.get iMin) 1, ?_⟩
    have hpt : mkPt x ((vs.get iMin) 1) = vs.get iMin := point_ext hx_eq rfl
    change mkPt x ((vs.get iMin) 1) ∈ convexHull ℝ {q | q ∈ vs}
    rw [hpt]; exact subset_convexHull ℝ _ (List.get_mem vs iMin)
  · have hlt : (vs.get iMin) 0 < (vs.get iMax) 0 := lt_of_le_of_ne (hL.trans hR) heq
    have hseg : mkPt x (lineY (vs.get iMin) (vs.get iMax) x) ∈
        segment ℝ (vs.get iMin) (vs.get iMax) :=
      mkPt_lineY_mem_segment hlt hL hR
    have hsub : segment ℝ (vs.get iMin) (vs.get iMax) ⊆ convexHull ℝ {q | q ∈ vs} := by
      rw [← convexHull_pair]
      exact convexHull_mono (by
        intro p hp; rcases hp with rfl | rfl
        · exact List.get_mem vs iMin
        · exact List.get_mem vs iMax)
    exact ⟨lineY (vs.get iMin) (vs.get iMax) x, hsub hseg⟩

theorem slice_bddAbove {vs : List Point} (hpos : 0 < vs.length) (x : ℝ) :
    BddAbove {y : ℝ | mkPt x y ∈ convexHull ℝ {q | q ∈ vs}} :=
  ⟨Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ (vs.get i) 1),
    fun _ hy ↦ (mem_convexHull_coord_bounds hpos hy).2.2.2⟩

theorem slice_bddBelow {vs : List Point} (hpos : 0 < vs.length) (x : ℝ) :
    BddBelow {y : ℝ | mkPt x y ∈ convexHull ℝ {q | q ∈ vs}} :=
  ⟨Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (fun i : Fin vs.length ↦ (vs.get i) 1),
    fun _ hy ↦ (mem_convexHull_coord_bounds hpos hy).2.2.1⟩

/-- `upperY (convexHull vs)` is concave on `[xMin, xMax]`. -/
theorem concaveOn_upperY {vs : List Point} (hpos : 0 < vs.length) :
    let xMin := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    let xMax := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    ConcaveOn ℝ (Icc xMin xMax) (upperY (convexHull ℝ {q | q ∈ vs})) := by
  intro xMin xMax
  refine ⟨convex_Icc xMin xMax, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hne1 := slice_nonempty_of_mem_Icc hpos hx₁.1 hx₁.2
  have hne2 := slice_nonempty_of_mem_Icc hpos hx₂.1 hx₂.2
  have hbd := slice_bddAbove hpos (a * x₁ + b * x₂)
  simp only [smul_eq_mul]
  have hle_pt : ∀ y₁ ∈ {y : ℝ | mkPt x₁ y ∈ convexHull ℝ {q | q ∈ vs}},
      ∀ y₂ ∈ {y : ℝ | mkPt x₂ y ∈ convexHull ℝ {q | q ∈ vs}},
        a * y₁ + b * y₂ ≤ upperY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) := by
    intro y₁ hy₁ y₂ hy₂
    have hmem : a • mkPt x₁ y₁ + b • mkPt x₂ y₂ ∈ convexHull ℝ {q | q ∈ vs} :=
      convex_convexHull ℝ _ hy₁ hy₂ ha hb hab
    have hEq : a • mkPt x₁ y₁ + b • mkPt x₂ y₂ = mkPt (a * x₁ + b * x₂) (a * y₁ + b * y₂) := by
      apply point_ext <;> simp
    rw [hEq] at hmem
    exact le_csSup hbd hmem
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_mul, one_mul, zero_add]
    exact le_refl _
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_mul, one_mul, add_zero]
      exact le_refl _
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : ∀ y₂ ∈ {y : ℝ | mkPt x₂ y ∈ convexHull ℝ {q | q ∈ vs}},
          a * upperY (convexHull ℝ {q | q ∈ vs}) x₁ + b * y₂ ≤
            upperY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) := by
        intro y₂ hy₂
        have hsup : upperY (convexHull ℝ {q | q ∈ vs}) x₁ ≤
            (upperY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) - b * y₂) / a :=
          csSup_le hne1 fun y₁ hy₁ ↦ (le_div_iff₀ ha_pos).mpr (by linarith [hle_pt y₁ hy₁ y₂ hy₂])
        have := (le_div_iff₀ ha_pos).mp hsup
        linarith
      have hsup2 : upperY (convexHull ℝ {q | q ∈ vs}) x₂ ≤
          (upperY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) -
            a * upperY (convexHull ℝ {q | q ∈ vs}) x₁) / b :=
        csSup_le hne2 fun y₂ hy₂ ↦ (le_div_iff₀ hb_pos).mpr (by linarith [h1 y₂ hy₂])
      have := (le_div_iff₀ hb_pos).mp hsup2
      linarith

/-- `lowerY (convexHull vs)` is convex on `[xMin, xMax]`. -/
theorem convexOn_lowerY {vs : List Point} (hpos : 0 < vs.length) :
    let xMin := Finset.univ.inf' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    let xMax := Finset.univ.sup' ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    ConvexOn ℝ (Icc xMin xMax) (lowerY (convexHull ℝ {q | q ∈ vs})) := by
  intro xMin xMax
  refine ⟨convex_Icc xMin xMax, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hne1 := slice_nonempty_of_mem_Icc hpos hx₁.1 hx₁.2
  have hne2 := slice_nonempty_of_mem_Icc hpos hx₂.1 hx₂.2
  have hbd := slice_bddBelow hpos (a * x₁ + b * x₂)
  simp only [smul_eq_mul]
  have hge_pt : ∀ y₁ ∈ {y : ℝ | mkPt x₁ y ∈ convexHull ℝ {q | q ∈ vs}},
      ∀ y₂ ∈ {y : ℝ | mkPt x₂ y ∈ convexHull ℝ {q | q ∈ vs}},
        lowerY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) ≤ a * y₁ + b * y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have hmem : a • mkPt x₁ y₁ + b • mkPt x₂ y₂ ∈ convexHull ℝ {q | q ∈ vs} :=
      convex_convexHull ℝ _ hy₁ hy₂ ha hb hab
    have hEq : a • mkPt x₁ y₁ + b • mkPt x₂ y₂ = mkPt (a * x₁ + b * x₂) (a * y₁ + b * y₂) := by
      apply point_ext <;> simp
    rw [hEq] at hmem
    exact csInf_le hbd hmem
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_mul, one_mul, zero_add]
    exact le_refl _
  · by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1
      simp only [zero_mul, one_mul, add_zero]
      exact le_refl _
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have h1 : ∀ y₂ ∈ {y : ℝ | mkPt x₂ y ∈ convexHull ℝ {q | q ∈ vs}},
          lowerY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) ≤
            a * lowerY (convexHull ℝ {q | q ∈ vs}) x₁ + b * y₂ := by
        intro y₂ hy₂
        have hinf : (lowerY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) - b * y₂) / a ≤
            lowerY (convexHull ℝ {q | q ∈ vs}) x₁ :=
          le_csInf hne1 fun y₁ hy₁ ↦ (div_le_iff₀ ha_pos).mpr (by linarith [hge_pt y₁ hy₁ y₂ hy₂])
        have := (div_le_iff₀ ha_pos).mp hinf
        linarith
      have hinf2 : (lowerY (convexHull ℝ {q | q ∈ vs}) (a * x₁ + b * x₂) -
            a * lowerY (convexHull ℝ {q | q ∈ vs}) x₁) / b ≤
          lowerY (convexHull ℝ {q | q ∈ vs}) x₂ :=
        le_csInf hne2 fun y₂ hy₂ ↦ (div_le_iff₀ hb_pos).mpr (by linarith [h1 y₂ hy₂])
      have := (div_le_iff₀ hb_pos).mp hinf2
      linarith

/-! ## Section 3: Exact Vertical-Slice Integral Formula for `polyArea` -/

/-- Every point of `convexHull ℝ {p | p ∈ vs}` lies on or to the left of every cyclic edge of a
CCW convex polygon `vs` (`3 ≤ vs.length`). -/
theorem ccw_edge_cross2_nonneg {vs : List Point} (hccw : IsCCWConvex vs) (h3 : 3 ≤ vs.length)
    (i : Fin vs.length) {p : Point} (hp : p ∈ convexHull ℝ {q | q ∈ vs}) :
    0 ≤ cross2 (vs.get i) (vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩) p := by
  rcases hccw with hle | ⟨_, htri⟩
  · omega
  · set a := vs.get i
    set b := vs.get ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩
    have hconv : Convex ℝ {q : Point | 0 ≤ cross2 a b q} := by
      intro p₁ hp₁ p₂ hp₂ u v hu hv huv
      simp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
      have hlin : cross2 a b (u • p₁ + v • p₂) = u * cross2 a b p₁ + v * cross2 a b p₂ := by
        have hsub : u + v - 1 = 0 := sub_eq_zero.mpr huv
        simp only [cross2_eq_det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hsub
      rw [hlin]; nlinarith
    have hsub : {q : Point | q ∈ vs} ⊆ {q : Point | 0 ≤ cross2 a b q} := by
      intro q hq
      obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hq
      by_cases hri : r = i
      · subst hri; exact (cross2_self_ends _ _).ge
      · by_cases hri1 : r = ⟨(i.val + 1) % vs.length, Nat.mod_lt _ (by omega)⟩
        · rw [hri1]; exact (cross2_self_right _ _).ge
        · by_cases hlast : i.val + 1 = vs.length
          · have hmod : (i.val + 1) % vs.length = 0 := by rw [hlast, Nat.mod_self]
            have hb_eq : b = vs.get ⟨0, by omega⟩ := congrArg vs.get (Fin.ext hmod)
            have hr_pos : 0 < r.val := by
              by_contra h; exact hri1 (Fin.ext (by dsimp; rw [hmod]; omega))
            have hr_lt : r.val < i.val := by
              have := r.isLt; have : r.val ≠ i.val := fun h ↦ hri (Fin.ext h); omega
            change 0 ≤ cross2 a b (vs.get r)
            rw [hb_eq, ← cross2_cycle]
            exact (htri ⟨0, by omega⟩ r i (Fin.lt_def.mpr hr_pos)
              (Fin.lt_def.mpr hr_lt)).le
          · have hmod : (i.val + 1) % vs.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hb_eq : b = vs.get ⟨i.val + 1, by omega⟩ := congrArg vs.get (Fin.ext hmod)
            change 0 ≤ cross2 a b (vs.get r)
            rw [hb_eq]
            have hne1 : r.val ≠ i.val := fun h ↦ hri (Fin.ext h)
            have hne2 : r.val ≠ i.val + 1 := fun h ↦ hri1 (Fin.ext (by dsimp; omega))
            by_cases hlt : r.val < i.val
            · rw [cross2_cycle]
              exact (htri r i ⟨i.val + 1, by omega⟩ (Fin.lt_def.mpr hlt)
                (Fin.lt_def.mpr (by dsimp; omega))).le
            · exact (htri i ⟨i.val + 1, by omega⟩ r (Fin.lt_def.mpr (by dsimp; omega))
                (Fin.lt_def.mpr (by dsimp; omega))).le
    exact convexHull_min hsub hconv hp

/-- Elementary interval integral of an affine function `lineY a b` on `[a 0, b 0]`. -/
private theorem integral_lineY (a b : Point) (hab : a 0 < b 0) :
    (∫ x in (a 0)..(b 0), lineY a b x) = (b 0 - a 0) * (a 1 + b 1) / 2 := by
  set dx : ℝ := b 0 - a 0
  have hdx : 0 < dx := sub_pos.mpr hab
  have hline : (fun x : ℝ ↦ lineY a b x) =
      fun x : ℝ ↦ (a 1 - (b 1 - a 1) / dx * a 0) + ((b 1 - a 1) / dx) * x := by
    ext x; simp only [lineY_eq_formula]; dsimp only [dx]; field_simp [hdx.ne']; ring
  change (∫ x : ℝ in (a 0 : ℝ)..(b 0 : ℝ), lineY a b x) = dx * (a 1 + b 1) / 2
  have hmul_int : IntervalIntegrable (fun x : ℝ ↦ ((b 1 - a 1) / dx) * x) volume (a 0) (b 0) :=
    (continuous_id.const_mul ((b 1 - a 1) / dx)).intervalIntegrable _ _
  rw [hline, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hmul_int,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  dsimp only [dx]; field_simp [hdx.ne']; ring

/-- **Vertical-Slice Integral Formula for `polyArea`**: for any strictly CCW convex polygon `vs`
(`3 ≤ vs.length`) with convex hull `K = convexHull ℝ {p | p ∈ vs}`, `upperY K` and `lowerY K` are
interval integrable on `[xMin, xMax]` and
`polyArea vs = ∫ x in xMin..xMax, (upperY K x - lowerY K x)`. -/
theorem polyArea_eq_integral_slice {vs : List Point} (hccw : IsCCWConvex vs) (h3 : 3 ≤ vs.length) :
    let K := convexHull ℝ {p | p ∈ vs}
    let xMin := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    let xMax := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    IntervalIntegrable (upperY K) volume xMin xMax ∧
    IntervalIntegrable (lowerY K) volume xMin xMax ∧
    polyArea vs = ∫ x in xMin..xMax, (upperY K x - lowerY K x) := by
  intro K xMin xMax
  have hpos : 0 < vs.length := by omega
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let ws := rotateList vs iMin.val
  have hlen : ws.length = vs.length := rotateList_length vs iMin.val
  have hccw_w : IsCCWConvex ws := isCCWConvex_rotateList hccw iMin.val
  have hK_eq : convexHull ℝ {p | p ∈ ws} = K := by
    congr 1; ext p; exact mem_rotateList_iff vs iMin.val p
  have hmin_w : ∀ i : Fin ws.length, dirProj 0 (ws.get ⟨0, by omega⟩) ≤ dirProj 0 (ws.get i) := by
    intro i
    simp only [dirProj_zero]
    have hpos_w : 0 < (rotateList vs iMin.val).length := by rw [rotateList_length]; exact hpos
    rw [rotateList_get vs iMin.val ⟨0, hpos_w⟩, rotateList_get vs iMin.val i]
    have h0 : (⟨(0 + iMin.val) % vs.length, Nat.mod_lt _ hpos⟩ : Fin vs.length) = iMin := by
      apply Fin.ext; dsimp; rw [zero_add, Nat.mod_eq_of_lt iMin.isLt]
    rw [h0]; exact hiMin _ (Finset.mem_univ _)
  obtain ⟨s, _, hs_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin ws.length ↦ dirProj 0 (ws.get i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax_w : ∀ i : Fin ws.length, dirProj 0 (ws.get i) ≤ dirProj 0 (ws.get s) :=
    fun i ↦ hs_max i (Finset.mem_univ _)
  obtain ⟨hinc, hdec⟩ := ccw_dirProj_unimodal hccw_w (by omega) 0 hmin_w hmax_w
  have hx0_eq : (ws.get ⟨0, by omega⟩) 0 = xMin := by
    refine le_antisymm ?_ ?_
    · rw [rotateList_get]; exact Finset.le_inf' _ _ fun j _ ↦ by
        have h0 : (⟨(0 + iMin.val) % vs.length, Nat.mod_lt _ hpos⟩ : Fin vs.length) = iMin := by
          apply Fin.ext; dsimp; rw [zero_add, Nat.mod_eq_of_lt iMin.isLt]
        rw [h0]; exact hiMin j (Finset.mem_univ _)
    · rw [rotateList_get]; exact Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0)
        (Finset.mem_univ _)
  have hxs_eq : (ws.get s) 0 = xMax := by
    refine le_antisymm ?_ ?_
    · rw [rotateList_get]; exact Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0)
        (Finset.mem_univ _)
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hmem : vs.get j ∈ ws := (mem_rotateList_iff vs iMin.val _).mpr (List.get_mem vs j)
      obtain ⟨r, hr⟩ := List.mem_iff_get.mp hmem
      have h := hmax_w r
      simp only [dirProj_zero, hr] at h
      exact h
  -- Lower edge `(ws[i], ws[i+1])` integral for `i < s`:
  have hlow_edge : ∀ i : ℕ, (hi : i + 1 ≤ s.val) →
      let a := ws.get ⟨i, by omega⟩
      let b := ws.get ⟨i + 1, by omega⟩
      IntervalIntegrable (lowerY K) volume (a 0) (b 0) ∧
      (∫ x in (a 0)..(b 0), lowerY K x) = (b 0 - a 0) * (a 1 + b 1) / 2 := by
    intro i hi a b
    have hab_le : a 0 ≤ b 0 := by
      have h := hinc i hi
      simpa only [dirProj_zero] using h
    rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
    · rw [hab_eq]; simp
    · have hae : ∀ x ∈ Ioo (a 0) (b 0), lowerY K x = lineY a b x := by
        intro x hx
        have haK : a ∈ K := by
          rw [← hK_eq]; exact subset_convexHull ℝ _ (List.get_mem ws ⟨i, by omega⟩)
        have hbK : b ∈ K := by
          rw [← hK_eq]; exact subset_convexHull ℝ _ (List.get_mem ws ⟨i + 1, by omega⟩)
        have hx_min : xMin ≤ x := (mem_convexHull_coord_bounds hpos haK).1.trans hx.1.le
        have hx_max : x ≤ xMax := hx.2.le.trans (mem_convexHull_coord_bounds hpos hbK).2.1
        refine le_antisymm ?_ ?_
        · have hseg : mkPt x (lineY a b x) ∈ K := by
            rw [← hK_eq]
            have hs : segment ℝ a b ⊆ convexHull ℝ {p | p ∈ ws} := by
              rw [← convexHull_pair]
              exact convexHull_mono (by
                intro p hp; rcases hp with rfl | rfl <;> exact List.get_mem ws _)
            exact hs (mkPt_lineY_mem_segment hab_lt hx.1.le hx.2.le)
          exact csInf_le (slice_bddBelow hpos x) hseg
        · refine le_csInf (slice_nonempty_of_mem_Icc hpos hx_min hx_max) fun y hy ↦ ?_
          have hcr := ccw_edge_cross2_nonneg hccw_w (by omega) ⟨i, by omega⟩ (hK_eq.symm ▸ hy)
          have hmod : (i + 1) % ws.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          have hb' : ws.get ⟨(i + 1) % ws.length, Nat.mod_lt _ (by omega)⟩ = b :=
            congrArg ws.get (Fin.ext hmod)
          rw [hb'] at hcr
          change 0 ≤ cross2 a b (mkPt x y) at hcr
          simp only [cross2_eq_det] at hcr; simp only [lineY_eq_formula]
          have hdx : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
          simp only [mkPt_zero, mkPt_one] at hcr
          have hgoal : (b 1 - a 1) * (x - a 0) ≤ (y - a 1) * (b 0 - a 0) := by linarith
          have := (div_le_iff₀ hdx).mpr hgoal
          linarith [mul_div_assoc (b 1 - a 1) (x - a 0) (b 0 - a 0)]
      have hcont : Continuous (lineY a b) := by
        change Continuous (fun x ↦ lineY a b x); simp only [lineY_eq_formula]; fun_prop
      have hne : ∀ᵐ x ∂volume, x ≠ b 0 := by rw [ae_iff]; simp
      have hae_res : lineY a b =ᵐ[volume.restrict (uIoc (a 0) (b 0))] lowerY K := by
        filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with x hxb hx
        rw [uIoc_of_le hab_lt.le] at hx
        exact (hae x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm
      have hint_low : IntervalIntegrable (lowerY K) volume (a 0) (b 0) :=
        (hcont.intervalIntegrable (a 0) (b 0)).congr_ae hae_res
      have heq_int : (∫ x in (a 0)..(b 0), lowerY K x) = ∫ x in (a 0)..(b 0), lineY a b x :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hne] with x hxb hx
          rw [uIoc_of_le hab_lt.le] at hx
          exact hae x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩)
      exact ⟨hint_low, heq_int.trans (integral_lineY a b hab_lt)⟩
  -- Upper edge `(ws[i], ws[(i+1)%m])` integral for `s ≤ i < m`:
  have hup_edge : ∀ i : ℕ, s.val ≤ i → (hi : i < ws.length) →
      let a := ws.get ⟨(i + 1) % ws.length, Nat.mod_lt _ (by omega)⟩
      let b := ws.get ⟨i, hi⟩
      IntervalIntegrable (upperY K) volume (a 0) (b 0) ∧
      (∫ x in (a 0)..(b 0), upperY K x) = (b 0 - a 0) * (a 1 + b 1) / 2 := by
    intro i hsi hi a b
    have hab_le : a 0 ≤ b 0 := by
      have h := hdec i hsi hi
      simpa only [dirProj_zero] using h
    rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
    · rw [hab_eq]; simp
    · have hae : ∀ x ∈ Ioo (a 0) (b 0), upperY K x = lineY a b x := by
        intro x hx
        have haK : a ∈ K := by
          rw [← hK_eq]; exact subset_convexHull ℝ _ (List.get_mem ws _)
        have hbK : b ∈ K := by
          rw [← hK_eq]; exact subset_convexHull ℝ _ (List.get_mem ws ⟨i, hi⟩)
        have hx_min : xMin ≤ x := (mem_convexHull_coord_bounds hpos haK).1.trans hx.1.le
        have hx_max : x ≤ xMax := hx.2.le.trans (mem_convexHull_coord_bounds hpos hbK).2.1
        refine le_antisymm ?_ ?_
        · refine csSup_le (slice_nonempty_of_mem_Icc hpos hx_min hx_max) fun y hy ↦ ?_
          have hcr := ccw_edge_cross2_nonneg hccw_w (by omega) ⟨i, hi⟩ (hK_eq.symm ▸ hy)
          change 0 ≤ cross2 b a (mkPt x y) at hcr
          simp only [cross2_eq_det] at hcr; simp only [lineY_eq_formula]
          have hdx : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
          simp only [mkPt_zero, mkPt_one] at hcr
          have hgoal : (y - a 1) * (b 0 - a 0) ≤ (b 1 - a 1) * (x - a 0) := by linarith
          have := (le_div_iff₀ hdx).mpr hgoal
          linarith [mul_div_assoc (b 1 - a 1) (x - a 0) (b 0 - a 0)]
        · have hseg : mkPt x (lineY a b x) ∈ K := by
            rw [← hK_eq]
            have hs : segment ℝ a b ⊆ convexHull ℝ {p | p ∈ ws} := by
              rw [← convexHull_pair]
              exact convexHull_mono (by
                intro p hp; rcases hp with rfl | rfl <;> exact List.get_mem ws _)
            exact hs (mkPt_lineY_mem_segment hab_lt hx.1.le hx.2.le)
          exact le_csSup (slice_bddAbove hpos x) hseg
      have hcont : Continuous (lineY a b) := by
        change Continuous (fun x ↦ lineY a b x); simp only [lineY_eq_formula]; fun_prop
      have hne : ∀ᵐ x ∂volume, x ≠ b 0 := by rw [ae_iff]; simp
      have hae_res : lineY a b =ᵐ[volume.restrict (uIoc (a 0) (b 0))] upperY K := by
        filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with x hxb hx
        rw [uIoc_of_le hab_lt.le] at hx
        exact (hae x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩).symm
      have hint_up : IntervalIntegrable (upperY K) volume (a 0) (b 0) :=
        (hcont.intervalIntegrable (a 0) (b 0)).congr_ae hae_res
      have heq_int : (∫ x in (a 0)..(b 0), upperY K x) = ∫ x in (a 0)..(b 0), lineY a b x :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hne] with x hxb hx
          rw [uIoc_of_le hab_lt.le] at hx
          exact hae x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩)
      exact ⟨hint_up, heq_int.trans (integral_lineY a b hab_lt)⟩
  -- Telescoping lower chain `0..s`:
  let g : ℕ → Point := fun k ↦ ws.get ⟨k % ws.length, Nat.mod_lt _ (by omega)⟩
  have hlow_sum : ∀ n, n ≤ s.val →
      IntervalIntegrable (lowerY K) volume ((g 0) 0) ((g n) 0) ∧
      (∫ x in ((g 0) 0)..((g n) 0), lowerY K x) =
        ∑ k ∈ Finset.range n, ((g (k + 1)) 0 - (g k) 0) * ((g k) 1 + (g (k + 1)) 1) / 2 := by
    intro n; induction n with
    | zero => intro _; exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨hi1, he1⟩ := ih (by omega)
      obtain ⟨hi2, he2⟩ := hlow_edge n hn
      have hg_n : g n = ws.get ⟨n, by omega⟩ := by
        dsimp only [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hg_n1 : g (n + 1) = ws.get ⟨n + 1, by omega⟩ := by
        dsimp only [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [← hg_n, ← hg_n1] at hi2 he2
      refine ⟨hi1.trans hi2, ?_⟩
      rw [Finset.sum_range_succ, ← he1, ← he2,
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hup_sum : ∀ n, s.val ≤ n → n ≤ ws.length →
      IntervalIntegrable (upperY K) volume ((g n) 0) ((g s.val) 0) ∧
      (∫ x in ((g n) 0)..((g s.val) 0), upperY K x) =
        ∑ k ∈ Finset.Ico s.val n, ((g k) 0 - (g (k + 1)) 0) * ((g (k + 1)) 1 + (g k) 1) / 2 := by
    intro n; induction n with
    | zero =>
      intro h1 _
      have hs0 : s.val = 0 := by omega
      rw [hs0]; exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ n ih =>
      intro h1 h2
      by_cases heq : s.val = n + 1
      · rw [heq]; exact ⟨IntervalIntegrable.refl, by simp⟩
      · obtain ⟨hi1, he1⟩ := ih (by omega) (by omega)
        obtain ⟨hi2, he2⟩ := hup_edge n (by omega) (by omega)
        have hg_n : g n = ws.get ⟨n, by omega⟩ := by
          dsimp only [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
        have hg_n1 : g (n + 1) = ws.get ⟨(n + 1) % ws.length, Nat.mod_lt _ (by omega)⟩ := rfl
        rw [← hg_n, ← hg_n1] at hi2 he2
        refine ⟨hi2.trans hi1, ?_⟩
        rw [Finset.sum_Ico_succ_top (by omega), ← he1, ← he2,
          ← intervalIntegral.integral_add_adjacent_intervals hi2 hi1]
        ring
  obtain ⟨hi_low, he_low⟩ := hlow_sum s.val (le_refl _)
  obtain ⟨hi_up, he_up⟩ := hup_sum ws.length s.isLt.le (le_refl _)
  have hg0 : (g 0) 0 = xMin := by
    dsimp only [g]
    have hm : 0 % ws.length = 0 := Nat.zero_mod _
    rw [show (⟨0 % ws.length, Nat.mod_lt _ (by omega)⟩ : Fin ws.length) = ⟨0, by omega⟩ from
      Fin.ext hm]
    exact hx0_eq
  have hgm : (g ws.length) 0 = xMin := by
    dsimp only [g]
    have hm : ws.length % ws.length = 0 := Nat.mod_self _
    rw [show (⟨ws.length % ws.length, Nat.mod_lt _ (by omega)⟩ : Fin ws.length) = ⟨0, by omega⟩ from
      Fin.ext hm]
    exact hx0_eq
  have hgs : (g s.val) 0 = xMax := by
    dsimp only [g]
    rw [show (⟨s.val % ws.length, Nat.mod_lt _ (by omega)⟩ : Fin ws.length) = s from
      Fin.ext (Nat.mod_eq_of_lt s.isLt)]
    exact hxs_eq
  rw [hg0, hgs] at hi_low he_low
  rw [hgm, hgs] at hi_up he_up
  refine ⟨hi_up, hi_low, ?_⟩
  rw [intervalIntegral.integral_sub hi_up hi_low, he_up, he_low]
  have harea_w : polyArea vs = polySignedArea2 ws / 2 := by
    rw [← polyArea_rotateList vs iMin.val, polyArea_eq_half_abs]
    rw [abs_of_pos (polySignedArea2_pos_of_ccw hccw_w (by omega))]
  rw [harea_w, polySignedArea2_eq_neg_trap_sum (by omega)]
  have hsum_all : (∑ i : Fin ws.length,
      ((ws.get ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩) 0 - (ws.get i) 0) *
      ((ws.get i) 1 + (ws.get ⟨(i.val + 1) % ws.length, Nat.mod_lt _ (by omega)⟩) 1)) =
      (∑ k ∈ Finset.range s.val, ((g (k + 1)) 0 - (g k) 0) * ((g k) 1 + (g (k + 1)) 1)) +
      (∑ k ∈ Finset.Ico s.val ws.length,
        ((g (k + 1)) 0 - (g k) 0) * ((g k) 1 + (g (k + 1)) 1)) := by
    have hdisj : Disjoint (Finset.range s.val) (Finset.Ico s.val ws.length) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    have hunion : Finset.range s.val ∪ Finset.Ico s.val ws.length = Finset.range ws.length := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_union hdisj, hunion, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : i.val % ws.length = i.val := Nat.mod_eq_of_lt i.isLt
    dsimp only [g]; simp only [hm]
  dsimp only
  rw [hsum_all]
  have h1 : (∑ k ∈ Finset.Ico s.val ws.length,
      ((g k) 0 - (g (k + 1)) 0) * ((g (k + 1)) 1 + (g k) 1) / 2) =
      -(∑ k ∈ Finset.Ico s.val ws.length,
        ((g (k + 1)) 0 - (g k) 0) * ((g k) 1 + (g (k + 1)) 1)) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ k ∈ Finset.range s.val,
      ((g (k + 1)) 0 - (g k) 0) * ((g k) 1 + (g (k + 1)) 1) / 2) =
      (∑ k ∈ Finset.range s.val, ((g (k + 1)) 0 - (g k) 0) * ((g k) 1 + (g (k + 1)) 1)) / 2 := by
    rw [← Finset.sum_div]
  rw [h1, h2]; ring

/-! ## Section 4: Area Monotonicity and Minkowski Box Padding -/

/-- **Exact Area Monotonicity**: if `convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ ws}` for
two `IsCCWConvex` polygons, then `polyArea vs ≤ polyArea ws`. -/
theorem polyArea_le_of_convexHull_subset {vs ws : List Point}
    (hvs : IsCCWConvex vs) (hws : IsCCWConvex ws)
    (hsub : convexHull ℝ {p | p ∈ vs} ⊆ convexHull ℝ {q | q ∈ ws}) :
    polyArea vs ≤ polyArea ws := by
  by_cases hv3 : 3 ≤ vs.length
  · have hpos_v : 0 < vs.length := by omega
    by_cases hw3 : 3 ≤ ws.length
    · have hpos_w : 0 < ws.length := by omega
      set Kv := convexHull ℝ {p | p ∈ vs}
      set Kw := convexHull ℝ {q | q ∈ ws}
      set aV := Finset.univ.inf' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
        (fun i : Fin vs.length ↦ (vs.get i) 0)
      set bV := Finset.univ.sup' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
        (fun i : Fin vs.length ↦ (vs.get i) 0)
      set aW := Finset.univ.inf' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
        (fun i : Fin ws.length ↦ (ws.get i) 0)
      set bW := Finset.univ.sup' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
        (fun i : Fin ws.length ↦ (ws.get i) 0)
      obtain ⟨huV, hlV, hAV⟩ := polyArea_eq_integral_slice hvs hv3
      obtain ⟨huW, hlW, hAW⟩ := polyArea_eq_integral_slice hws hw3
      have ha_le : aW ≤ aV := Finset.le_inf' _ _ fun i _ ↦
        (mem_convexHull_coord_bounds hpos_w (hsub (subset_convexHull ℝ _ (List.get_mem vs i)))).1
      have hb_le : bV ≤ bW := Finset.sup'_le _ _ fun i _ ↦
        (mem_convexHull_coord_bounds hpos_w (hsub (subset_convexHull ℝ _ (List.get_mem vs i)))).2.1
      have habV : aV ≤ bV :=
        (Finset.inf'_le (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos_v⟩)).trans
          (Finset.le_sup' (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos_v⟩))
      have hdiff_nn : ∀ x ∈ Icc aW bW, 0 ≤ upperY Kw x - lowerY Kw x := by
        intro x hx
        obtain ⟨y0, hy0⟩ := slice_nonempty_of_mem_Icc hpos_w hx.1 hx.2
        have h1 : lowerY Kw x ≤ y0 := csInf_le (slice_bddBelow hpos_w x) hy0
        have h2 : y0 ≤ upperY Kw x := le_csSup (slice_bddAbove hpos_w x) hy0
        linarith
      have hdiff_le : ∀ x ∈ Icc aV bV, upperY Kv x - lowerY Kv x ≤ upperY Kw x - lowerY Kw x := by
        intro x hx
        have hneV := slice_nonempty_of_mem_Icc hpos_v hx.1 hx.2
        have hup : upperY Kv x ≤ upperY Kw x :=
          csSup_le_csSup (slice_bddAbove hpos_w x) hneV fun y hy ↦ hsub hy
        have hlo : lowerY Kw x ≤ lowerY Kv x :=
          csInf_le_csInf (slice_bddBelow hpos_w x) hneV fun y hy ↦ hsub hy
        linarith
      have hsub_i1 : IntervalIntegrable (fun x ↦ upperY Kw x - lowerY Kw x) volume aW aV :=
        (huW.sub hlW).mono_set (uIcc_subset_uIcc (left_mem_uIcc)
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_le, habV.trans hb_le⟩)))
      have hsub_i2 : IntervalIntegrable (fun x ↦ upperY Kw x - lowerY Kw x) volume aV bV :=
        (huW.sub hlW).mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_le, habV.trans hb_le⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_le.trans habV, hb_le⟩)))
      have hsub_i3 : IntervalIntegrable (fun x ↦ upperY Kw x - lowerY Kw x) volume bV bW :=
        (huW.sub hlW).mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_le.trans habV, hb_le⟩)) right_mem_uIcc)
      have hI1_nn : 0 ≤ ∫ x in aW..aV, (upperY Kw x - lowerY Kw x) :=
        intervalIntegral.integral_nonneg ha_le fun x hx ↦
          hdiff_nn x ⟨hx.1, hx.2.trans (habV.trans hb_le)⟩
      have hI3_nn : 0 ≤ ∫ x in bV..bW, (upperY Kw x - lowerY Kw x) :=
        intervalIntegral.integral_nonneg hb_le fun x hx ↦
          hdiff_nn x ⟨(ha_le.trans habV).trans hx.1, hx.2⟩
      have hI2_le : (∫ x in aV..bV, (upperY Kv x - lowerY Kv x)) ≤
          ∫ x in aV..bV, (upperY Kw x - lowerY Kw x) :=
        intervalIntegral.integral_mono_on habV (huV.sub hlV) hsub_i2 hdiff_le
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hsub_i1 hsub_i2
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hsub_i1.trans hsub_i2) hsub_i3
      rw [hAV, hAW]; linarith
    · -- `ws.length ≤ 2` means `Kw` lies on a single line, contradicting `3 ≤ vs.length`:
      exfalso
      rcases hvs with hle | ⟨_, htri⟩
      · omega
      · have hpos_cr :
            0 < cross2 (vs.get ⟨0, by omega⟩) (vs.get ⟨1, by omega⟩) (vs.get ⟨2, by omega⟩) :=
          htri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        have hmem0 : vs.get ⟨0, by omega⟩ ∈ convexHull ℝ {q | q ∈ ws} :=
          hsub (subset_convexHull ℝ _ (List.get_mem vs ⟨0, by omega⟩))
        have hmem1 : vs.get ⟨1, by omega⟩ ∈ convexHull ℝ {q | q ∈ ws} :=
          hsub (subset_convexHull ℝ _ (List.get_mem vs ⟨1, by omega⟩))
        have hmem2 : vs.get ⟨2, by omega⟩ ∈ convexHull ℝ {q | q ∈ ws} :=
          hsub (subset_convexHull ℝ _ (List.get_mem vs ⟨2, by omega⟩))
        have hw_le2 : ws.length ≤ 2 := by omega
        rcases Nat.le_succ_iff.mp hw_le2 with hw_le1 | hw2
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw_le1 with hw0 | hw1
          · have : ws = [] := List.eq_nil_of_length_eq_zero hw0
            rw [this] at hmem0; simp at hmem0
          · rcases List.length_eq_one_iff.mp hw1 with ⟨a, rfl⟩
            have hset : ({q | q ∈ ([a] : List Point)} : Set Point) = {a} := by ext q; simp
            rw [hset, convexHull_singleton] at hmem0 hmem1
            rw [Set.mem_singleton_iff] at hmem0 hmem1
            rw [hmem0, hmem1] at hpos_cr; simp [cross2_eq_det] at hpos_cr
        · rcases List.length_eq_two.mp hw2 with ⟨a, b, rfl⟩
          have hset : ({q | q ∈ ([a, b] : List Point)} : Set Point) = {a, b} := by
            ext q; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
          rw [hset, convexHull_pair] at hmem0 hmem1 hmem2
          obtain ⟨t0, _, hx0, hy0⟩ := mem_segment_iff_exists_t.mp hmem0
          obtain ⟨t1, _, hx1, hy1⟩ := mem_segment_iff_exists_t.mp hmem1
          obtain ⟨t2, _, hx2, hy2⟩ := mem_segment_iff_exists_t.mp hmem2
          have hzero :
              cross2 (vs.get ⟨0, by omega⟩) (vs.get ⟨1, by omega⟩) (vs.get ⟨2, by omega⟩) = 0 := by
            simp only [cross2_eq_det]; rw [hx0, hy0, hx1, hy1, hx2, hy2]; ring
          linarith
  · -- `vs.length ≤ 2` gives `polyArea vs = 0 ≤ polyArea ws`!
    have h0 : polyArea vs = 0 := by
      have hle2 : vs.length ≤ 2 := by omega
      rcases Nat.lt_or_eq_of_le hle2 with hlt | h2
      · exact polyArea_of_length_lt_two hlt
      · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩
        exact polyArea_two a b
    rw [h0]; exact polyArea_nonneg ws

/-! ## Section 5: Global Terrain Bounds and `BddAbove` for `maxKGonPerimeter` / `maxKGonArea` -/

/-- The 4-vertex CCW axis-aligned rectangle `[x0, x0 + w] × [y0, y0 + h]`. -/
@[expose] def ccwRect (x0 y0 w h : ℝ) : List Point :=
  [mkPt x0 y0, mkPt (x0 + w) y0, mkPt (x0 + w) (y0 + h), mkPt x0 (y0 + h)]

@[simp] theorem mem_ccwRect_bl (x0 y0 w h : ℝ) : mkPt x0 y0 ∈ ccwRect x0 y0 w h := by simp [ccwRect]
@[simp] theorem mem_ccwRect_br (x0 y0 w h : ℝ) :
    mkPt (x0 + w) y0 ∈ ccwRect x0 y0 w h := by simp [ccwRect]
@[simp] theorem mem_ccwRect_tr (x0 y0 w h : ℝ) :
    mkPt (x0 + w) (y0 + h) ∈ ccwRect x0 y0 w h := by simp [ccwRect]
@[simp] theorem mem_ccwRect_tl (x0 y0 w h : ℝ) :
    mkPt x0 (y0 + h) ∈ ccwRect x0 y0 w h := by simp [ccwRect]

theorem isCCWConvex_ccwRect {x0 y0 w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    IsCCWConvex (ccwRect x0 y0 w h) := by
  refine Or.inr ⟨by simp [ccwRect], fun i j l hij hjl ↦ ?_⟩
  have hi : i.val < 4 := i.isLt
  have hj : j.val < 4 := j.isLt
  have hl : l.val < 4 := l.isLt
  have hcases : (i.val = 0 ∧ j.val = 1 ∧ l.val = 2) ∨ (i.val = 0 ∧ j.val = 1 ∧ l.val = 3) ∨
      (i.val = 0 ∧ j.val = 2 ∧ l.val = 3) ∨ (i.val = 1 ∧ j.val = 2 ∧ l.val = 3) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have : i = ⟨0, by simp [ccwRect]⟩ := Fin.ext h0
    have : j = ⟨1, by simp [ccwRect]⟩ := Fin.ext h1
    have : l = ⟨2, by simp [ccwRect]⟩ := Fin.ext h2
    subst_vars
    simp only [ccwRect, cross2_eq_det, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, mkPt_zero, mkPt_one]; nlinarith
  · have : i = ⟨0, by simp [ccwRect]⟩ := Fin.ext h0
    have : j = ⟨1, by simp [ccwRect]⟩ := Fin.ext h1
    have : l = ⟨3, by simp [ccwRect]⟩ := Fin.ext h2
    subst_vars
    simp only [ccwRect, cross2_eq_det, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, mkPt_zero, mkPt_one]; nlinarith
  · have : i = ⟨0, by simp [ccwRect]⟩ := Fin.ext h0
    have : j = ⟨2, by simp [ccwRect]⟩ := Fin.ext h1
    have : l = ⟨3, by simp [ccwRect]⟩ := Fin.ext h2
    subst_vars
    simp only [ccwRect, cross2_eq_det, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, mkPt_zero, mkPt_one]; nlinarith
  · have : i = ⟨1, by simp [ccwRect]⟩ := Fin.ext h0
    have : j = ⟨2, by simp [ccwRect]⟩ := Fin.ext h1
    have : l = ⟨3, by simp [ccwRect]⟩ := Fin.ext h2
    subst_vars
    simp only [ccwRect, cross2_eq_det, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ, mkPt_zero, mkPt_one]; nlinarith

theorem polyPerimeter_ccwRect {x0 y0 w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    polyPerimeter (ccwRect x0 y0 w h) = 2 * w + 2 * h := by
  rw [polyPerimeter_of_two_le (by simp [ccwRect])]
  unfold ccwRect
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_four]
  have hd1 : dist (mkPt x0 y0) (mkPt (x0 + w) y0) = w := by
    rw [dist_mkPt]; simp only [sub_add_cancel_left, neg_sq, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq hw]
  have hd2 : dist (mkPt (x0 + w) y0) (mkPt (x0 + w) (y0 + h)) = h := by
    rw [dist_mkPt]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_add_cancel_left, neg_sq, zero_add, Real.sqrt_sq hh]
  have hd3 : dist (mkPt (x0 + w) (y0 + h)) (mkPt x0 (y0 + h)) = w := by
    rw [dist_mkPt]; simp only [add_sub_cancel_left, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq hw]
  have hd4 : dist (mkPt x0 (y0 + h)) (mkPt x0 y0) = h := by
    rw [dist_mkPt]; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_sub_cancel_left, zero_add, Real.sqrt_sq hh]
  change dist (mkPt x0 y0) (mkPt (x0 + w) y0) +
    dist (mkPt (x0 + w) y0) (mkPt (x0 + w) (y0 + h)) +
    dist (mkPt (x0 + w) (y0 + h)) (mkPt x0 (y0 + h)) +
    dist (mkPt x0 (y0 + h)) (mkPt x0 y0) = 2 * w + 2 * h
  rw [hd1, hd2, hd3, hd4]; ring

theorem polyArea_ccwRect {x0 y0 w h : ℝ} (hw : 0 ≤ w) (hh : 0 ≤ h) :
    polyArea (ccwRect x0 y0 w h) = w * h := by
  rw [polyArea_eq_half_abs, polySignedArea2_of_two_le (by simp [ccwRect])]
  unfold ccwRect
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_four]
  have hEq :
      (x0 * y0 - (x0 + w) * y0) +
      ((x0 + w) * (y0 + h) - (x0 + w) * y0) +
      ((x0 + w) * (y0 + h) - x0 * (y0 + h)) +
      (x0 * y0 - x0 * (y0 + h)) = 2 * (w * h) := by ring
  change |(x0 * y0 - (x0 + w) * y0) + ((x0 + w) * (y0 + h) - (x0 + w) * y0) +
    ((x0 + w) * (y0 + h) - x0 * (y0 + h)) + (x0 * y0 - x0 * (y0 + h))| / 2 = w * h
  rw [hEq, abs_of_nonneg (by positivity)]; ring

private theorem bigCell_subset_convexHull_ccwRect {x0 y0 s : ℝ} (hs : 0 < s) :
    bigCell x0 y0 s ⊆ convexHull ℝ {p | p ∈ ccwRect x0 y0 s s} := by
  intro p ⟨hx1, hx2, hy1, hy2⟩
  set tx := (p 0 - x0) / s
  set ty := (p 1 - y0) / s
  have htx0 : 0 ≤ tx := div_nonneg (sub_nonneg.mpr hx1) hs.le
  have htx1 : tx ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hty0 : 0 ≤ ty := div_nonneg (sub_nonneg.mpr hy1) hs.le
  have hty1 : ty ≤ 1 := (div_le_one hs).mpr (by linarith)
  let c0 := mkPt x0 y0
  let c1 := mkPt (x0 + s) y0
  let c2 := mkPt (x0 + s) (y0 + s)
  let c3 := mkPt x0 (y0 + s)
  have hmem : ∀ c ∈ [c0, c1, c2, c3], c ∈ convexHull ℝ {q | q ∈ ccwRect x0 y0 s s} :=
    fun c hc ↦ subset_convexHull ℝ _ hc
  have hbot : (1 - tx) • c0 + tx • c1 ∈ convexHull ℝ {q | q ∈ ccwRect x0 y0 s s} :=
    convex_convexHull ℝ _ (hmem c0 (by simp)) (hmem c1 (by simp))
      (sub_nonneg.mpr htx1) htx0 (by ring)
  have htop : (1 - tx) • c3 + tx • c2 ∈ convexHull ℝ {q | q ∈ ccwRect x0 y0 s s} :=
    convex_convexHull ℝ _ (hmem c3 (by simp)) (hmem c2 (by simp))
      (sub_nonneg.mpr htx1) htx0 (by ring)
  have hp_eq : p = (1 - ty) • ((1 - tx) • c0 + tx • c1) + ty • ((1 - tx) • c3 + tx • c2) := by
    apply point_ext
    · simp only [c0, c1, c2, c3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]
      dsimp only [tx, ty]; field_simp [hs.ne']; ring
    · simp only [c0, c1, c2, c3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]
      dsimp only [tx, ty]; field_simp [hs.ne']; ring
  rw [hp_eq]
  exact convex_convexHull ℝ _ hbot htop (sub_nonneg.mpr hty1) hty0 (by ring)

theorem polyPerimeter_le_four_mul_diameter {T : Terrain} {k : ℕ} {vs : List Point}
    (h : IsConvexPolygonInTerrain T k vs) : polyPerimeter vs ≤ 4 * terrainDiameter T := by
  have hD : 0 < terrainDiameter T := terrainDiameter_pos T
  have hsub : convexHull ℝ {p | p ∈ vs} ⊆
      convexHull ℝ {q | q ∈ ccwRect T.leftX 0 (terrainDiameter T) (terrainDiameter T)} :=
    h.2.2.trans ((region_subset_diameter_box T).trans (bigCell_subset_convexHull_ccwRect hD))
  have hle := polyPerimeter_le_of_convexHull_subset h.2.1 (isCCWConvex_ccwRect hD hD) hsub
  rw [polyPerimeter_ccwRect hD.le hD.le] at hle; linarith

theorem polyArea_le_diameter_sq {T : Terrain} {k : ℕ} {vs : List Point}
    (h : IsConvexPolygonInTerrain T k vs) : polyArea vs ≤ (terrainDiameter T) ^ 2 := by
  have hD : 0 < terrainDiameter T := terrainDiameter_pos T
  have hsub : convexHull ℝ {p | p ∈ vs} ⊆
      convexHull ℝ {q | q ∈ ccwRect T.leftX 0 (terrainDiameter T) (terrainDiameter T)} :=
    h.2.2.trans ((region_subset_diameter_box T).trans (bigCell_subset_convexHull_ccwRect hD))
  have hle := polyArea_le_of_convexHull_subset h.2.1 (isCCWConvex_ccwRect hD hD) hsub
  rw [polyArea_ccwRect hD.le hD.le] at hle; nlinarith

theorem bddAbove_kGonPerimeter (T : Terrain) (k : ℕ) :
    BddAbove {P : ℝ | ∃ vs, IsConvexPolygonInTerrain T k vs ∧ P = polyPerimeter vs} :=
  ⟨4 * terrainDiameter T, by rintro P ⟨vs, hvs, rfl⟩; exact polyPerimeter_le_four_mul_diameter hvs⟩

theorem bddAbove_kGonArea (T : Terrain) (k : ℕ) :
    BddAbove {A : ℝ | ∃ vs, IsConvexPolygonInTerrain T k vs ∧ A = polyArea vs} :=
  ⟨(terrainDiameter T) ^ 2, by rintro A ⟨vs, hvs, rfl⟩; exact polyArea_le_diameter_sq hvs⟩

theorem polyPerimeter_le_maxKGon {T : Terrain} {k : ℕ} {vs : List Point}
    (h : IsConvexPolygonInTerrain T k vs) : polyPerimeter vs ≤ maxKGonPerimeter T k :=
  le_csSup (bddAbove_kGonPerimeter T k) ⟨vs, h, rfl⟩

theorem polyArea_le_maxKGon {T : Terrain} {k : ℕ} {vs : List Point}
    (h : IsConvexPolygonInTerrain T k vs) : polyArea vs ≤ maxKGonArea T k :=
  le_csSup (bddAbove_kGonArea T k) ⟨vs, h, rfl⟩

end Papers.arxiv_2206_02396

