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
public import Papers.arxiv_2206_02396.RealRAM
public import Papers.arxiv_2206_02396.TriangleStructure

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn

/-!
# Case (i) Geometry and Monotone-Stack Blocker Partitions for Theorem 1

This module proves the exact geometric foundation for Case (i) (`c ∈ T.boundary`) of **Theorem 1**
(`thm:exacttri`, `main.tex:342-345`) in Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"*
(`arXiv:2206.02396`):

* Expanding the base interval `[a 0, b 0]` outward on `ℬ` can only increase `trianglePerimeter`.
* Continuity of `blockerBaseX` and `blockedTriPerim` on any segment avoiding the blocker height
  (or whenever the blocker lies on `ℬ`).
* Exact algebraic comparison and popped-vertex elimination showing that the leftmost visible base
  point `a*(c)` for every `c` on an upper edge `e_k` or the right wall is determined by the
  lower-convex-hull monotone stack `runMonotoneStack T`.
* Exact `O(m)` partition of `T.upperBoundary` into `≤ 2 * T.m` left-blocker sub-segments (in
  already-sorted `x`-order), plus exact vertex blockers `a*(v_k)` and right-wall partition.

## Main definitions

* `Papers.arxiv_2206_02396.vertexLeftBlocker`: exact left-blocker knot index for every upper
  vertex `T.upperVertex k`.

## Main results

* `Papers.arxiv_2206_02396.trianglePerimeter_base_expand`: outward expansion of base endpoints
  on `ℬ` never decreases triangle perimeter.
* `Papers.arxiv_2206_02396.blockedTriPerim_continuousOn`: continuity criterion for `segOptPoint`.
* `Papers.arxiv_2206_02396.vertex_left_blocker_spec`: exact leftmost visible base point for every
  upper vertex `T.upperVertex k`.
* `Papers.arxiv_2206_02396.rightWall_stack_partition`: exact `O(m)` left-blocker partition of
  `T.rightWall` from the final monotone stack. -/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Base Expansion, Continuity, and Blocker Comparison -/

/-- Expanding the base endpoints `[x₂, x₃]` outward to `[x₁, x₄]` on `y = 0` never decreases
triangle perimeter for any apex `c`. -/
theorem trianglePerimeter_base_expand {x₁ x₂ x₃ x₄ : ℝ} (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃)
    (h34 : x₃ ≤ x₄) (c : Point) :
    trianglePerimeter (mkPt x₂ 0) (mkPt x₃ 0) c ≤
      trianglePerimeter (mkPt x₁ 0) (mkPt x₄ 0) c := by
  simp only [trianglePerimeter_eq_sum]
  have hd23 : dist (mkPt x₂ 0) (mkPt x₃ 0) = x₃ - x₂ := dist_of_y_zero rfl rfl h23
  have hd14 : dist (mkPt x₁ 0) (mkPt x₄ 0) = x₄ - x₁ :=
    dist_of_y_zero rfl rfl (h12.trans (h23.trans h34))
  have hd12 : dist (mkPt x₁ 0) (mkPt x₂ 0) = x₂ - x₁ := dist_of_y_zero rfl rfl h12
  have hd34 : dist (mkPt x₃ 0) (mkPt x₄ 0) = x₄ - x₃ := dist_of_y_zero rfl rfl h34
  have htL : dist c (mkPt x₂ 0) ≤ dist c (mkPt x₁ 0) + dist (mkPt x₁ 0) (mkPt x₂ 0) :=
    dist_triangle c (mkPt x₁ 0) (mkPt x₂ 0)
  have htR : dist (mkPt x₃ 0) c ≤ dist (mkPt x₃ 0) (mkPt x₄ 0) + dist (mkPt x₄ 0) c :=
    dist_triangle (mkPt x₃ 0) (mkPt x₄ 0) c
  linarith

/-- Any triangle with all three vertices on `T.base` has perimeter at most
`2 * (T.rightX - T.leftX)`. -/
theorem trianglePerimeter_le_of_all_base {T : Terrain} {a b c : Point}
    (ha : a ∈ T.base) (hb : b ∈ T.base) (hc : c ∈ T.base) :
    trianglePerimeter a b c ≤ 2 * (T.rightX - T.leftX) := by
  have hd : ∀ p q : Point, p ∈ T.base → q ∈ T.base → dist p q = |q 0 - p 0| := fun p q hp hq ↦ by
    rcases le_total (p 0) (q 0) with h | h
    · rw [dist_of_y_zero hp.2.2 hq.2.2 h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [dist_comm, dist_of_y_zero hq.2.2 hp.2.2 h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
  simp only [trianglePerimeter_eq_sum]
  rw [hd a b ha hb, hd b c hb hc, hd c a hc ha]
  have h1 : |b 0 - a 0| + |c 0 - b 0| + |a 0 - c 0| ≤ 2 * (T.rightX - T.leftX) := by
    have ha1 := ha.1; have ha2 := ha.2.1
    have hb1 := hb.1; have hb2 := hb.2.1
    have hc1 := hc.1; have hc2 := hc.2.1
    rcases le_total (a 0) (b 0) with hab | hba <;>
    rcases le_total (b 0) (c 0) with hbc | hcb <;>
    rcases le_total (a 0) (c 0) with hac | hca
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
  exact h1

/-- Continuity of `blockerBaseX · u` along `segment ℝ p₁ p₂` whenever `u 1 = 0` or `u 1` is
strictly below both `p₁ 1` and `p₂ 1`. -/
theorem blockerBaseX_continuousOn {p₁ p₂ u : Point}
    (hu : u 1 = 0 ∨ (u 1 < p₁ 1 ∧ u 1 < p₂ 1)) :
    ContinuousOn (fun s : ℝ ↦ blockerBaseX ((1 - s) • p₁ + s • p₂) u) (Icc (0 : ℝ) 1) := by
  rcases hu with hu0 | ⟨h1, h2⟩
  · have hEq : (fun s : ℝ ↦ blockerBaseX ((1 - s) • p₁ + s • p₂) u) = fun _ ↦ u 0 := by
      funext s; simp [hu0]
    rw [hEq]; exact continuousOn_const
  · have hne : u 1 ≠ 0 ∨ u 1 = 0 := ne_or_eq _ _
    by_cases hu0 : u 1 = 0
    · have hEq : (fun s : ℝ ↦ blockerBaseX ((1 - s) • p₁ + s • p₂) u) = fun _ ↦ u 0 := by
        funext s; simp [hu0]
      rw [hEq]; exact continuousOn_const
    · have hEq : (fun s : ℝ ↦ blockerBaseX ((1 - s) • p₁ + s • p₂) u) =
          fun s : ℝ ↦
            ((1 - s) * p₁ 0 + s * p₂ 0) -
              ((1 - s) * p₁ 1 + s * p₂ 1) *
                (((1 - s) * p₁ 0 + s * p₂ 0 - u 0) /
                  ((1 - s) * p₁ 1 + s * p₂ 1 - u 1)) := by
        funext s; simp [blockerBaseX_of_y_ne_zero hu0]
      rw [hEq]
      have hx : ContinuousOn (fun s : ℝ ↦ (1 - s) * p₁ 0 + s * p₂ 0) (Icc 0 1) :=
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const))
      have hy : ContinuousOn (fun s : ℝ ↦ (1 - s) * p₁ 1 + s * p₂ 1) (Icc 0 1) :=
        (((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const))
      have hden_ne : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * p₁ 1 + s * p₂ 1 - u 1 ≠ 0 := fun s hs ↦ by
        have hpos : 0 < (1 - s) * (p₁ 1 - u 1) + s * (p₂ 1 - u 1) := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · linarith
          · have h_a : 0 ≤ (1 - s) * (p₁ 1 - u 1) :=
              mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr h1).le
            have h_b : 0 < s * (p₂ 1 - u 1) := mul_pos hs0 (sub_pos.mpr h2)
            linarith
        linarith
      exact hx.sub (hy.mul ((hx.sub continuousOn_const).div (hy.sub continuousOn_const) hden_ne))

/-- Continuity of `blockedTriPerim · uL uR` along `segment ℝ p₁ p₂` whenever each blocker either
lies on `ℬ` or has height strictly below both endpoints. -/
theorem blockedTriPerim_continuousOn {p₁ p₂ uL uR : Point}
    (hL : uL 1 = 0 ∨ (uL 1 < p₁ 1 ∧ uL 1 < p₂ 1))
    (hR : uR 1 = 0 ∨ (uR 1 < p₁ 1 ∧ uR 1 < p₂ 1)) :
    ContinuousOn (fun s : ℝ ↦ blockedTriPerim ((1 - s) • p₁ + s • p₂) uL uR) (Icc (0 : ℝ) 1) := by
  have hmk : Continuous (fun x : ℝ ↦ mkPt x 0) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total x y with h | h
      · rw [dist_of_y_zero rfl rfl h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; simp
      · rw [dist_comm, dist_of_y_zero rfl rfl h, abs_of_nonneg (sub_nonneg.mpr h)]; simp).continuous
  have hcL : ContinuousOn (fun s : ℝ ↦ mkPt (blockerBaseX ((1 - s) • p₁ + s • p₂) uL) 0)
      (Icc 0 1) := hmk.comp_continuousOn (blockerBaseX_continuousOn hL)
  have hcR : ContinuousOn (fun s : ℝ ↦ mkPt (blockerBaseX ((1 - s) • p₁ + s • p₂) uR) 0)
      (Icc 0 1) := hmk.comp_continuousOn (blockerBaseX_continuousOn hR)
  have hcp : ContinuousOn (fun s : ℝ ↦ (1 - s) • p₁ + s • p₂) (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
      (continuousOn_id.smul continuousOn_const)
  rw [show (fun s : ℝ ↦ blockedTriPerim ((1 - s) • p₁ + s • p₂) uL uR) =
      fun s : ℝ ↦
        dist (mkPt (blockerBaseX ((1 - s) • p₁ + s • p₂) uL) 0)
            (mkPt (blockerBaseX ((1 - s) • p₁ + s • p₂) uR) 0) +
          dist (mkPt (blockerBaseX ((1 - s) • p₁ + s • p₂) uR) 0) ((1 - s) • p₁ + s • p₂) +
          dist ((1 - s) • p₁ + s • p₂) (mkPt (blockerBaseX ((1 - s) • p₁ + s • p₂) uL) 0) from
    funext fun _ ↦ blockedTriPerim_eq_dist_sum _ _ _]
  exact ((continuous_dist.comp_continuousOn (hcL.prodMk hcR)).add
    (continuous_dist.comp_continuousOn (hcR.prodMk hcp))).add
    (continuous_dist.comp_continuousOn (hcp.prodMk hcL))

/-- Under reflection `reflectX`, `blockerBaseX` negates cleanly. -/
theorem blockerBaseX_reflectX (t u : Point) :
    blockerBaseX (reflectX t) (reflectX u) = -(blockerBaseX t u) :=
  blockerBaseX_reflectX_eq t u

/-- When `u 1 < t 1`, `blockerBaseX t u` agrees with `rayBaseX u t`! -/
theorem blockerBaseX_eq_rayBaseX {t u : Point} (huy : u 1 < t 1) :
    blockerBaseX t u = rayBaseX u t := by
  by_cases h0 : u 1 = 0
  · simp [h0, rayBaseX_eq_formula]
  · rw [blockerBaseX_of_y_ne_zero h0]
    simp only [rayBaseX_eq_formula]
    have hne : t 1 - u 1 ≠ 0 := (sub_pos.mpr huy).ne'
    field_simp [hne]; ring

/-- If `u 0 < c 0`, `u 1 < c 1`, and `0 ≤ u 1`, then `blockerBaseX c u ≤ u 0 < c 0` and
`lineY (mkPt (blockerBaseX c u) 0) c x = lineY u c x`. -/
theorem blockerBaseX_lineY_eq {u c : Point} (hx : u 0 < c 0) (hy : u 1 < c 1) (hu0 : 0 ≤ u 1) :
    blockerBaseX c u ≤ u 0 ∧ blockerBaseX c u < c 0 ∧
      ∀ x : ℝ, lineY (mkPt (blockerBaseX c u) 0) c x = lineY u c x := by
  rw [blockerBaseX_eq_rayBaseX hy]
  have hle : rayBaseX u c ≤ u 0 := by
    simp only [rayBaseX_eq_formula]
    have hnn : 0 ≤ u 1 * (c 0 - u 0) / (c 1 - u 1) :=
      div_nonneg (mul_nonneg hu0 (sub_pos.mpr hx).le) (sub_pos.mpr hy).le
    linarith
  have hlt : rayBaseX u c < c 0 := hle.trans_lt hx
  refine ⟨hle, hlt, fun x ↦ ?_⟩
  have h1 : c 0 - u 0 ≠ 0 := (sub_pos.mpr hx).ne'
  have h2 : c 1 - u 1 ≠ 0 := (sub_pos.mpr hy).ne'
  have hcy : c 1 ≠ 0 := by linarith
  have hden3 : c 0 - rayBaseX u c = (c 0 - u 0) * c 1 / (c 1 - u 1) := by
    simp only [rayBaseX_eq_formula]; field_simp [h2]; ring
  simp only [lineY_eq_formula, mkPt_zero, mkPt_one]
  rw [hden3]
  simp only [rayBaseX_eq_formula]
  field_simp [h1, h2, hcy]; ring

/-- Exact visibility characterization for a single knot `u` (`u 1 < c 1`):
`lineY (mkPt ax 0) c (u 0) ≤ u 1 ↔ rayBaseX u c ≤ ax`. -/
theorem lineY_base_le_iff_rayBaseX_le {ax : ℝ} {u c : Point}
    (hax : ax < c 0) (huy : u 1 < c 1) :
    lineY (mkPt ax 0) c (u 0) ≤ u 1 ↔ rayBaseX u c ≤ ax := by
  have h1 : 0 < c 0 - ax := sub_pos.mpr hax
  have h2 : 0 < c 1 - u 1 := sub_pos.mpr huy
  simp only [lineY_eq_formula, mkPt_zero, mkPt_one, rayBaseX_eq_formula, zero_add, sub_zero]
  rw [← mul_div_assoc, div_le_iff₀ h1, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h2]
  constructor <;> intro h <;> nlinarith

/-- If `a ∈ T.base`, `T.Visible a c`, `u ∈ T.region` with `u 1 = T.ys i` (`u 0 = T.xs i < c 0`),
and `u 1 < c 1`, then `blockerBaseX c u ≤ a 0`! -/
theorem blockerBaseX_le_of_visible {T : Terrain} {a c : Point} {i : Fin (T.m + 1)}
    (ha : a ∈ T.base) (hc : c ∈ T.region) (hvis : T.Visible a c)
    (hi_lt : T.xs i < c 0) (hi_y : (T.groundedKnot i) 1 < c 1) :
    blockerBaseX c (T.groundedKnot i) ≤ a 0 := by
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    simp only [Terrain.groundedKnot_eq_ite, Fin.val_zero, ↓reduceIte,
      blockerBaseX_of_y_eq_zero (show T.leftBase 1 = 0 from rfl),
      Terrain.leftBase_zero]
    exact ha.1
  · rw [blockerBaseX_eq_rayBaseX hi_y]
    rcases le_or_gt (T.xs i) (a 0) with hle | hlt
    · have hu_le : rayBaseX (T.groundedKnot i) c ≤ (T.groundedKnot i) 0 := by
        simp only [rayBaseX_eq_formula]
        have h1 : 0 ≤ (T.groundedKnot i) 1 := (T.groundedKnot_mem_region i).2.2.1
        have h2 : 0 < c 0 - (T.groundedKnot i) 0 := by
          rw [Terrain.groundedKnot_zero_x]; exact sub_pos.mpr hi_lt
        have h3 : 0 < c 1 - (T.groundedKnot i) 1 := sub_pos.mpr hi_y
        have hnn : 0 ≤ (T.groundedKnot i) 1 * (c 0 - (T.groundedKnot i) 0) /
            (c 1 - (T.groundedKnot i) 1) := div_nonneg (mul_nonneg h1 h2.le) h3.le
        linarith
      rw [Terrain.groundedKnot_zero_x] at hu_le
      exact hu_le.trans hle
    · have hac : a 0 < c 0 := hlt.trans hi_lt
      have hknot := (T.visible_iff_knots (T.base_subset_region ha) hc hac).mp hvis i hlt hi_lt
      have ha_eq : mkPt (a 0) 0 = a := point_ext rfl ha.2.2.symm
      rw [← ha_eq] at hknot
      have hgi : T.groundedKnot i = T.upperVertex i := T.groundedKnot_eq_upperVertex (by omega)
      rw [hgi] at hi_y ⊢
      exact (lineY_base_le_iff_rayBaseX_le hac hi_y).mp
        (by simpa using hknot)

/-- Exact blocker comparison identity: if `u₁ 0 < u₂ 0 < c 0`, `u₁ 1 < c 1`, `u₂ 1 < c 1`, then
`rayBaseX u₁ c ≤ rayBaseX u₂ c ↔ 0 ≤ cross2 u₁ u₂ c`. -/
theorem rayBaseX_le_iff_cross2_nonneg {u₁ u₂ c : Point}
    (hy1 : u₁ 1 < c 1) (hy2 : u₂ 1 < c 1) (hcy : 0 < c 1) :
    rayBaseX u₁ c ≤ rayBaseX u₂ c ↔ 0 ≤ cross2 u₁ u₂ c := by
  have hd1 : 0 < c 1 - u₁ 1 := sub_pos.mpr hy1
  have hd2 : 0 < c 1 - u₂ 1 := sub_pos.mpr hy2
  have hprod : 0 < (c 1 - u₁ 1) * (c 1 - u₂ 1) := mul_pos hd1 hd2
  have hid : (rayBaseX u₂ c - rayBaseX u₁ c) * ((c 1 - u₁ 1) * (c 1 - u₂ 1)) =
      c 1 * cross2 u₁ u₂ c := by
    simp only [rayBaseX_eq_formula, cross2_eq_det]
    field_simp [hd1.ne', hd2.ne']; ring
  rw [← sub_nonneg, ← mul_nonneg_iff_left_nonneg_of_pos hprod, hid]
  exact mul_nonneg_iff_right_nonneg_of_pos hcy

/-! ## Stack Monotonicity Properties on `runMonotoneStack` -/

/-- Every edge of a lower-convex-hull stack starting at `0` (`(Q 0) 1 = 0`) has nonnegative
`y`-step, and every edge above the bottom-most has strictly positive `y`-step. -/
theorem stack_y_mono {T : Terrain} {st : List (Fin (T.m + 1))}
    (hne : st ≠ []) (hlast0 : st.getLast hne = 0)
    (hstr : ∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega)))
    (hconv : ∀ j, (hj : j + 2 < st.length) →
      0 < cross2 (T.groundedKnot (st[j + 2]'hj)) (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega)))) :
    (∀ j, (hj : j + 1 < st.length) →
      (T.groundedKnot (st[j + 1]'hj)) 1 ≤ (T.groundedKnot (st[j]'(by omega))) 1) ∧
    (∀ j, (hj : j + 2 < st.length) →
      (T.groundedKnot (st[j + 1]'(by omega))) 1 < (T.groundedKnot (st[j]'(by omega))) 1) := by
  have hbase : ∀ d, (hd : d + 1 < st.length) →
      (T.groundedKnot (st[st.length - 1 - d]'(by omega))) 1 ≤
        (T.groundedKnot (st[st.length - 2 - d]'(by omega))) 1 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have h0 : st[st.length - 1]'(by omega) = 0 := by
        simpa [List.getLast_eq_getElem] using hlast0
      have hy0 : (T.groundedKnot (st[st.length - 1 - 0]'(by omega))) 1 = 0 := by
        simp [h0]
      rw [hy0]
      exact (T.groundedKnot_mem_region _).2.2.1
    | succ d' ih =>
      intro hd
      have hprev := ih (by omega)
      let j := st.length - 3 - d'
      have hj2 : j + 2 < st.length := by omega
      have hc := hconv j hj2
      have h1 : st[j + 2]'hj2 < st[j + 1]'(by omega) := hstr (j + 1) hj2
      have h2 : st[j + 1]'(by omega) < st[j]'(by omega) := hstr j (by omega)
      have hx1 : 0 < T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj2) := sub_pos.mpr (T.hxs h1)
      have hx2 : 0 < T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)) := sub_pos.mpr (T.hxs h2)
      have hprev' : (T.groundedKnot (st[j + 2]'hj2)) 1 ≤
          (T.groundedKnot (st[j + 1]'(by omega))) 1 := by
        have e1 : st[j + 2]'hj2 = st[st.length - 1 - d']'(by omega) := by congr 1; omega
        have e2 : st[j + 1]'(by omega) = st[st.length - 2 - d']'(by omega) := by congr 1; omega
        rw [e1, e2]; exact hprev
      have hlt : (T.groundedKnot (st[j + 1]'(by omega))) 1 <
          (T.groundedKnot (st[j]'(by omega))) 1 := by
        simp only [cross2_eq_det, Terrain.groundedKnot_zero_x] at hc
        nlinarith
      have e3 : st[j + 1]'(by omega) = st[st.length - 1 - (d' + 1)]'(by omega) := by congr 1; omega
      have e4 : st[j]'(by omega) = st[st.length - 2 - (d' + 1)]'(by omega) := by congr 1; omega
      rw [← e3, ← e4]; exact hlt.le
  have hle : ∀ j, (hj : j + 1 < st.length) →
      (T.groundedKnot (st[j + 1]'hj)) 1 ≤ (T.groundedKnot (st[j]'(by omega))) 1 := fun j hj ↦ by
    have h := hbase (st.length - 2 - j) (by omega)
    have e1 : st[st.length - 1 - (st.length - 2 - j)]'(by omega) = st[j + 1]'hj := by
      congr 1; omega
    have e2 : st[st.length - 2 - (st.length - 2 - j)]'(by omega) = st[j]'(by omega) := by
      congr 1; omega
    rwa [e1, e2] at h
  refine ⟨hle, fun j hj ↦ ?_⟩
  have hc := hconv j hj
  have h1 := hstr (j + 1) hj
  have h2 := hstr j (by omega)
  have hx1 : 0 < T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj) := sub_pos.mpr (T.hxs h1)
  have hx2 : 0 < T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)) := sub_pos.mpr (T.hxs h2)
  have hprev := hle (j + 1) hj
  simp only [cross2_eq_det, Terrain.groundedKnot_zero_x] at hc
  nlinarith

/-- If `u₁, u₂` satisfy `0 ≤ cross2 u₁ u₂ c`, `u₁ 0 < u₂ 0 < c 0`, `u₁ 1 ≤ u₂ 1`, and
`0 ≤ u₁ 1`, then `u₂ 1 < c 1` whenever either `0 < cross2 u₁ u₂ c` or `u₁ 1 < u₂ 1`. -/
theorem blocker_y_lt_of_cross2 {u₁ u₂ c : Point} (hx12 : u₁ 0 < u₂ 0) (hx2c : u₂ 0 < c 0)
    (hy12 : u₁ 1 ≤ u₂ 1) (hcr : 0 ≤ cross2 u₁ u₂ c)
    (hstrict : 0 < cross2 u₁ u₂ c ∨ u₁ 1 < u₂ 1) : u₂ 1 < c 1 := by
  simp only [cross2_eq_det] at hcr hstrict
  rcases hstrict with hpos | hlt <;> nlinarith

/-- If `0 ≤ cross2 Q_0 u c` and `u 1 < c 1`, then `T.leftX ≤ rayBaseX u c`. -/
theorem leftX_le_rayBaseX_of_cross2_zero {T : Terrain} {u c : Point}
    (huy : u 1 < c 1)
    (hcr : 0 ≤ cross2 T.leftBase u c) : T.leftX ≤ rayBaseX u c := by
  simp only [rayBaseX_eq_formula, cross2_eq_det, Terrain.leftBase_zero, Terrain.leftBase_one,
    sub_zero] at hcr ⊢
  have hden : 0 < c 1 - u 1 := sub_pos.mpr huy
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hden]
  nlinarith

/-- Exact left-visibility soundness for any point `c ∈ T.region` and any blocker `u ∈ T.region`
with `u 0 < c 0`, `u 1 < c 1`, `T.leftX ≤ rayBaseX u c`, and `0 ≤ cross2 u c (Q r)` for all
`r` with `T.xs r < c 0`: `(blockerBaseX c u,
  0) ∈ T.base` and `T.Visible (mkPt (blockerBaseX c u) 0) c`. -/
theorem visible_blocker_of_knots_above {T : Terrain} {u c : Point}
    (hc_reg : c ∈ T.region) (hu_reg : u ∈ T.region)
    (hux : u 0 < c 0) (huy : u 1 < c 1)
    (hbase : T.leftX ≤ rayBaseX u c)
    (hknots : ∀ r : Fin (T.m + 1), T.xs r < c 0 → 0 ≤ cross2 u c (T.groundedKnot r)) :
    let a := mkPt (blockerBaseX c u) 0
    a ∈ T.base ∧ a 0 < c 0 ∧ T.Visible a c := by
  intro a
  obtain ⟨hle_u, hlt_c, hline⟩ := blockerBaseX_lineY_eq hux huy hu_reg.2.2.1
  have ha_ge : T.leftX ≤ a 0 := by
    simp only [a, mkPt_zero, blockerBaseX_eq_rayBaseX huy]; exact hbase
  have ha_base : a ∈ T.base := ⟨ha_ge, hlt_c.le.trans hc_reg.2.1, rfl⟩
  refine ⟨ha_base, hlt_c, ?_⟩
  rw [T.visible_iff_knots (T.base_subset_region ha_base) hc_reg hlt_c]
  intro r hr1 hr2
  rw [hline (T.xs r)]
  have hcr := hknots r hr2
  have hpos : 0 < c 0 - u 0 := sub_pos.mpr hux
  have hle_g : lineY u c (T.xs r) ≤ (T.groundedKnot r) 1 := by
    simp only [lineY_eq_formula, cross2_eq_det, Terrain.groundedKnot_zero_x] at hcr ⊢
    rw [← sub_nonneg]
    have hEq : (T.groundedKnot r) 1 - (u 1 + (c 1 - u 1) * ((T.xs r - u 0) / (c 0 - u 0))) =
        ((c 0 - u 0) * ((T.groundedKnot r) 1 - u 1) - (c 1 - u 1) * (T.xs r - u 0)) / (c 0 - u 0)
      := by field_simp [hpos.ne']; ring
    rw [hEq]
    exact div_nonneg hcr hpos.le
  exact hle_g.trans (T.groundedKnot_y_le_ys r)

/-- Special case `u = T.leftBase` (`u 1 = 0`): if every knot `r` with `T.xs r < c 0` has
`0 ≤ cross2 T.leftBase c (Q r)`, then `T.Visible T.leftBase c`. -/
theorem visible_leftBase_of_knots_above {T : Terrain} {c : Point}
    (hc_reg : c ∈ T.region)
    (hknots : ∀ r : Fin (T.m + 1), T.xs r < c 0 → 0 ≤ cross2 T.leftBase c (T.groundedKnot r)) :
    T.Visible T.leftBase c := by
  rcases eq_or_lt_of_le hc_reg.1 with hcx | hcx
  · intro p hp
    obtain ⟨t, ⟨ht0, ht1⟩, hpx, hpy⟩ := mem_segment_iff_exists_t.mp hp
    have hpx_eq : p 0 = T.leftX := by
      simp only [Terrain.leftBase_zero] at hpx; rw [← hcx] at hpx; linarith
    refine ⟨hpx_eq.ge, hpx_eq.le.trans T.leftX_lt_rightX.le, ?_, ?_⟩
    · simp only [Terrain.leftBase_one] at hpy; nlinarith [hc_reg.2.2.1]
    · rw [hpx_eq, hcx]
      have h1 : p 1 ≤ c 1 := by
        simp only [Terrain.leftBase_one] at hpy; nlinarith [hc_reg.2.2.1]
      exact h1.trans hc_reg.2.2.2
  · rw [T.visible_iff_knots (T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩) hc_reg
      (by simpa using hcx)]
    intro r hr1 hr2
    have hcr := hknots r hr2
    have hpos : 0 < c 0 - T.leftX := sub_pos.mpr hcx
    have hle_g : lineY T.leftBase c (T.xs r) ≤ (T.groundedKnot r) 1 := by
      simp only [lineY_eq_formula, cross2_eq_det, Terrain.leftBase_zero, Terrain.leftBase_one,
        Terrain.groundedKnot_zero_x] at hcr ⊢
      rw [← sub_nonneg]
      have hEq : (T.groundedKnot r) 1 - (0 + (c 1 - 0) * ((T.xs r - T.leftX) / (c 0 - T.leftX))) =
          ((c 0 - T.leftX) * ((T.groundedKnot r) 1 - 0) - (c 1 - 0) * (T.xs r - T.leftX)) /
            (c 0 - T.leftX) := by field_simp [hpos.ne']; ring
      rw [hEq]
      exact div_nonneg hcr hpos.le
    exact hle_g.trans (T.groundedKnot_y_le_ys r)

/-- Unified single-side pivot helper for `0 ≤ cross2 u c r` when `c` is sandwiched between rays
`p → u` and `u → q` and `r` lies on or above both rays. -/
theorem cross2_nonneg_of_ray_sandwich {u p q c r : Point}
    (hpq : p 0 < u 0) (huq : u 0 < q 0) (huc : u 0 < c 0)
    (habove_pu : 0 ≤ cross2 p u c) (hbelow_uq : cross2 u q c ≤ 0)
    (hr_pu : 0 ≤ cross2 p u r) (hr_uq : 0 ≤ cross2 u q r) :
    0 ≤ cross2 u c r := by
  rcases le_total (r 0) (u 0) with hru | hur
  · -- `r 0 ≤ u 0`: combine `cross2 p u c ≥ 0` and `cross2 p u r ≥ 0`.
    have hid : (u 0 - p 0) * cross2 u c r =
        (u 0 - r 0) * cross2 p u c + (c 0 - u 0) * cross2 p u r := by
      simp only [cross2_eq_det]; ring
    have hpos : 0 < u 0 - p 0 := sub_pos.mpr hpq
    nlinarith
  · -- `u 0 ≤ r 0`: combine `cross2 u q c ≤ 0` and `cross2 u q r ≥ 0`.
    have hid : (q 0 - u 0) * cross2 u c r =
        (c 0 - u 0) * cross2 u q r + (r 0 - u 0) * (-cross2 u q c) := by
      simp only [cross2_eq_det]; ring
    have hpos : 0 < q 0 - u 0 := sub_pos.mpr huq
    nlinarith

/-- Left-end version (when `u = Q_0`, no predecessor `p`): if `r 0 ≥ u 0`, `u 0 < q 0`, `u 0 < c 0`,
`cross2 u q c ≤ 0`, and `0 ≤ cross2 u q r`, then `0 ≤ cross2 u c r`. -/
theorem cross2_nonneg_of_ray_below {u q c r : Point}
    (huq : u 0 < q 0) (huc : u 0 < c 0) (hur : u 0 ≤ r 0)
    (hbelow_uq : cross2 u q c ≤ 0) (hr_uq : 0 ≤ cross2 u q r) :
    0 ≤ cross2 u c r := by
  have hid : (q 0 - u 0) * cross2 u c r =
      (c 0 - u 0) * cross2 u q r + (r 0 - u 0) * (-cross2 u q c) := by
    simp only [cross2_eq_det]; ring
  have hpos : 0 < q 0 - u 0 := sub_pos.mpr huq
  nlinarith

/-- Right-end version (when `u` is top of stack, no successor `q`, so `r 0 ≤ u 0`): if
`p 0 < u 0 < c 0`, `0 ≤ cross2 p u c`, `0 ≤ cross2 p u r`, and `r 0 ≤ u 0`, then
`0 ≤ cross2 u c r`. -/
theorem cross2_nonneg_of_ray_above {p u c r : Point}
    (hpq : p 0 < u 0) (huc : u 0 < c 0) (hru : r 0 ≤ u 0)
    (habove_pu : 0 ≤ cross2 p u c) (hr_pu : 0 ≤ cross2 p u r) :
    0 ≤ cross2 u c r := by
  have hid : (u 0 - p 0) * cross2 u c r =
      (u 0 - r 0) * cross2 p u c + (c 0 - u 0) * cross2 p u r := by
    simp only [cross2_eq_det]; ring
  have hpos : 0 < u 0 - p 0 := sub_pos.mpr hpq
  nlinarith

/-! ## Exact Vertex Blockers `a*(v_k)` -/

/-- Exact left blocker knot `u_L` for `T.upperVertex k` (`1 ≤ k ≤ m`): the top of the monotone
stack immediately after `popStack T k (runMonotoneStack T k _).1`. For `k = 0`, it is `0`. -/
@[expose] noncomputable def vertexLeftBlocker (T : Terrain) (k : Fin (T.m + 1)) : Fin (T.m + 1) :=
  if hk : k.val = 0 then 0
  else
    let prev := (runMonotoneStack T k.val (by omega)).1
    let pop := popStack T k prev
    have hne_prev : prev ≠ [] := (runMonotoneStack_invariant T k.val (by omega) (by omega)).1
    pop.1.head (popStack_fst_ne_nil T k prev hne_prev)

@[simp] theorem vertexLeftBlocker_zero (T : Terrain) : vertexLeftBlocker T 0 = 0 := rfl

/-- Characterization of `vertexLeftBlocker T k` for `k.val ≠ 0`. -/
theorem vertexLeftBlocker_of_pos (T : Terrain) {k : Fin (T.m + 1)} (hk : k.val ≠ 0) :
    vertexLeftBlocker T k =
      (popStack T k (runMonotoneStack T k.val (by omega)).1).1.head
        (popStack_fst_ne_nil T k _ (runMonotoneStack_invariant T k.val (by omega) (by omega)).1)
          := by
  simp [vertexLeftBlocker, hk]

/-- Exact characterization of `vertexLeftBlocker T k`:
1. `a*(v_k) = mkPt (blockerBaseX (T.upperVertex k) (T.groundedKnot u)) 0` lies in `T.base` and
   satisfies `a*(v_k) 0 ≤ T.xs k` and `T.Visible a*(v_k) (T.upperVertex k)`.
2. For EVERY `a ∈ T.base` with `T.Visible a (T.upperVertex k)`, `a*(v_k) 0 ≤ a 0`. -/
theorem vertex_left_blocker_spec (T : Terrain) (k : Fin (T.m + 1)) :
    let u := T.groundedKnot (vertexLeftBlocker T k)
    let v := T.upperVertex k
    let aStar := mkPt (blockerBaseX v u) 0
    (u 1 = 0 ∨ u 1 < v 1) ∧
    aStar ∈ T.base ∧ aStar 0 ≤ v 0 ∧ T.Visible aStar v ∧
    (∀ a ∈ T.base, T.Visible a v → aStar 0 ≤ a 0) := by
  intro u v aStar
  by_cases hk0 : k.val = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    have hu_eq : u = T.leftBase := by
      simp [u, vertexLeftBlocker]
    have ha_eq : aStar = T.leftBase :=
      point_ext (by simp [aStar, hu_eq, blockerBaseX_of_y_eq_zero (show T.leftBase 1 = 0 from rfl)])
        (by simp [aStar])
    refine ⟨Or.inl (by simp [hu_eq]),
      ha_eq ▸ ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩,
      by simp [ha_eq, v, Terrain.leftX_eq_xs_zero],
      ?_, fun a ha _ ↦ by simpa [ha_eq] using ha.1⟩
    rw [ha_eq]
    exact visible_leftBase_of_knots_above
      (T.vertices_subset_region (T.upperVertex_mem_vertices 0))
      (fun r hr ↦ (not_lt.mpr (T.hxs.monotone (Fin.zero_le r)) hr).elim)
  · have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
    have hinv := runMonotoneStack_invariant T k.val (by omega) hk_pos
    let prev := (runMonotoneStack T k.val (by omega)).1
    let pop := popStack T k prev
    have hne_prev : prev ≠ [] := hinv.1
    have hne_pop : pop.1 ≠ [] := popStack_fst_ne_nil T k prev hne_prev
    have hlast_prev : prev.getLast hne_prev = 0 := hinv.2.1
    have hhead_prev : prev.head hne_prev = ⟨k.val - 1, by omega⟩ := hinv.2.2.1
    have hgap : ∀ r : Fin (T.m + 1), prev.head hne_prev < r → r < k →
        0 ≤ cross2 (T.groundedKnot (prev.head hne_prev)) (T.groundedKnot k) (T.groundedKnot r) :=
      fun r hr1 hr2 ↦ by
        rw [hhead_prev] at hr1
        have h1 : k.val - 1 < r.val := hr1
        have h2 : r.val < k.val := hr2
        omega
    have hpop_inv := popStack_invariant T k prev hne_prev hlast_prev hinv.2.2.2.1
      (fun x hx ↦ Fin.mk_lt_mk.mpr (hinv.2.2.2.2.1 x hx))
      hinv.2.2.2.2.2.1
      (fun j hj r hr ↦ hinv.2.2.2.2.2.2.1 j hj r hr) hgap
    have hu_idx : vertexLeftBlocker T k = pop.1.head hne_pop := by
      simp [vertexLeftBlocker, hk0, pop, prev]
    have hu_lt_k : vertexLeftBlocker T k < k := by
      rw [hu_idx]; exact hpop_inv.2.2.2.1 _ (List.head_mem hne_pop)
    have hv_eq : v = T.groundedKnot k := (T.groundedKnot_eq_upperVertex hk_pos).symm
    have hknots : ∀ r : Fin (T.m + 1), T.xs r < v 0 → 0 ≤ cross2 u v (T.groundedKnot r) := by
      intro r hr
      have hrk : r < k := T.hxs.lt_iff_lt.mp hr
      have h := hpop_inv.2.2.2.2.2.2.1 r hrk
      simpa [u, hu_idx, hv_eq] using h
    by_cases hu0 : (vertexLeftBlocker T k).val = 0
    · have hu_zero : vertexLeftBlocker T k = 0 := Fin.ext hu0
      have hu_eq : u = T.leftBase := by simp [u, hu_zero]
      have ha_eq : aStar = T.leftBase :=
        point_ext
          (by simp [aStar, hu_eq, blockerBaseX_of_y_eq_zero (show T.leftBase 1 = 0 from rfl)])
          (by simp [aStar])
      refine ⟨Or.inl (by simp [hu_eq]),
        ha_eq ▸ ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩,
        by simp only [ha_eq, v, Terrain.leftBase_zero, Terrain.upperVertex_zero,
          Terrain.leftX_eq_xs_zero]
           exact T.hxs.monotone (Fin.zero_le k),
        ha_eq ▸ visible_leftBase_of_knots_above
          (T.vertices_subset_region (T.upperVertex_mem_vertices k)) (by simpa [hu_eq] using hknots),
        fun a ha _ ↦ by simpa [ha_eq] using ha.1⟩
    · have hlen2 : 2 ≤ pop.1.length := by
        cases hpl : pop.1 with
        | nil => exact (hne_pop hpl).elim
        | cons a tl =>
          cases tl with
          | nil =>
            have hlast : pop.1.getLast hne_pop = 0 := hpop_inv.2.1
            simp only [hpl, List.getLast_singleton] at hlast
            have hhd : pop.1.head hne_pop = a := by simp [hpl]
            rw [← hu_idx, hlast] at hhd
            exact (hu0 (congrArg Fin.val hhd)).elim
          | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      have hstop : ∀ st' : List (Fin (T.m + 1)), ∀ a b rest,
          (popStack T k st').1 = a :: b :: rest →
            0 < cross2 (T.groundedKnot b) (T.groundedKnot a) (T.groundedKnot k) := by
        intro st'
        induction st' with
        | nil => intro _ _ _ h; simp at h
        | cons w tl ihst =>
          cases tl with
          | nil => intro _ _ _ h; simp at h
          | cons p tl' =>
            intro a b rest h
            simp only [popStack_cons_cons] at h
            split_ifs at h with hle
            · exact ihst a b rest h
            · injection h with h1 h2; injection h2 with h3 _
              subst h1 h3; exact not_le.mp hle
      obtain ⟨a_hd, b_nx, rest, hpop_cons⟩ : ∃ a b rest, pop.1 = a :: b :: rest := by
        cases hpl : pop.1 with
        | nil => simp [hpl] at hlen2
        | cons a tl =>
          cases tl with
          | nil => simp [hpl] at hlen2
          | cons b rest => exact ⟨a, b, rest, rfl⟩
      have ha_eq_u : a_hd = vertexLeftBlocker T k := by
        rw [hu_idx]; simp [hpop_cons]
      have hpos_cr : 0 < cross2 (T.groundedKnot b_nx) u v := by
        dsimp only [u]; rw [hv_eq, ← ha_eq_u]
        exact hstop prev a_hd b_nx rest hpop_cons
      have hbu_lt : b_nx < vertexLeftBlocker T k := by
        have h := hpop_inv.2.2.1 0 (by dsimp only [pop] at hpop_cons; rw [hpop_cons]; simp)
        dsimp only [pop] at hpop_cons
        simpa [hpop_cons, ha_eq_u] using h
      have hbu_y : (T.groundedKnot b_nx) 1 ≤ u 1 := by
        have h := (stack_y_mono hne_pop hpop_inv.2.1 hpop_inv.2.2.1 hpop_inv.2.2.2.2.1).1 0
          (by rw [hpop_cons]; simp)
        dsimp only [u]
        simpa [hpop_cons, ha_eq_u] using h
      have hu_y_lt : u 1 < v 1 :=
        blocker_y_lt_of_cross2
          (by dsimp only [u]; rw [Terrain.groundedKnot_zero_x, Terrain.groundedKnot_zero_x]
              exact T.hxs hbu_lt)
          (by dsimp only [u, v]; rw [Terrain.groundedKnot_zero_x]; exact T.hxs hu_lt_k)
          hbu_y hpos_cr.le (Or.inl hpos_cr)
      have hcr0 : 0 ≤ cross2 T.leftBase u v := by
        have h0 := hknots 0 (T.hxs (Fin.pos_iff_ne_zero.mpr (fun h ↦ hk0 (by simp [h]))))
        have hsym : cross2 T.leftBase u v = cross2 u v T.leftBase := by
          simp only [cross2_eq_det]; ring
        rw [hsym]
        simpa using h0
      have hbase_ge : T.leftX ≤ rayBaseX u v :=
        leftX_le_rayBaseX_of_cross2_zero hu_y_lt hcr0
      obtain ⟨ha_b, ha_lt, hvis⟩ := visible_blocker_of_knots_above
        (T.vertices_subset_region (T.upperVertex_mem_vertices k))
        (T.groundedKnot_mem_region _)
        (by dsimp only [u, v]; rw [Terrain.groundedKnot_zero_x]; exact T.hxs hu_lt_k)
        hu_y_lt hbase_ge hknots
      refine ⟨Or.inr hu_y_lt, ha_b, ha_lt.le, hvis, fun a ha hvis_a ↦ ?_⟩
      exact blockerBaseX_le_of_visible ha (T.vertices_subset_region (T.upperVertex_mem_vertices k))
        hvis_a (T.hxs hu_lt_k) hu_y_lt

/-! ## Right-Wall Stack Partition -/

/-- Explicit stack-based right-wall blocker segments `(y₁, y₂, u)` for `T`, indexed top-down
by `i : Fin (st.length - 1)` from the final monotone stack `st`. -/
@[expose] noncomputable def rightWallSegs (T : Terrain) : List (ℝ × ℝ × Point) :=
  let st := (runMonotoneStack T (T.m + 1) (le_refl _)).1
  (List.finRange (st.length - 1)).map fun i ↦
    let hi := lineY (T.groundedKnot (st[i.val + 1]'(by omega)))
      (T.groundedKnot (st[i.val]'(by omega))) T.rightX
    let lo := if h : i.val + 2 < st.length then
      lineY (T.groundedKnot (st[i.val + 2]'h))
        (T.groundedKnot (st[i.val + 1]'(by omega))) T.rightX
      else 0
    (lo, hi, T.groundedKnot (st[i.val + 1]'(by omega)))

/-- Exact length of `rightWallSegs T` in terms of the final monotone stack. -/
theorem rightWallSegs_length (T : Terrain) :
    (rightWallSegs T).length = (runMonotoneStack T (T.m + 1) (le_refl _)).1.length - 1 := by
  simp [rightWallSegs]

/-- Element formula for `rightWallSegs T`. -/
theorem rightWallSegs_getElem (T : Terrain) (i : ℕ)
    (hi : i < (rightWallSegs T).length) :
    let st := (runMonotoneStack T (T.m + 1) (le_refl _)).1
    have hlt : i + 1 < st.length := by rw [rightWallSegs_length] at hi; dsimp only [st]; omega
    (rightWallSegs T)[i]'hi =
      (if h : i + 2 < st.length then
        lineY (T.groundedKnot (st[i + 2]'h)) (T.groundedKnot (st[i + 1]'hlt)) T.rightX
       else 0,
       lineY (T.groundedKnot (st[i + 1]'hlt)) (T.groundedKnot (st[i]'(by omega))) T.rightX,
       T.groundedKnot (st[i + 1]'hlt)) := by
  simp [rightWallSegs]

/-- **Right-wall stack partition** for Case (i) (`c ∈ T.rightWall`):
for `S_fin = [s_0, s_1, ..., s_r]` (`s_0 = m > s_1 > ... > s_r = 0`), `rightWallSegs T` covers the
right wall `{(T.rightX, y) | 0 ≤ y ≤ T.ys m}` with continuity, visibility soundness, and
left-blocker optimality. -/
theorem rightWallSegs_spec (T : Terrain) :
    (rightWallSegs T).length ≤ T.m ∧
    (∀ seg ∈ rightWallSegs T,
      let y₁ := seg.1; let y₂ := seg.2.1; let u := seg.2.2
      0 ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ T.ys (Fin.last T.m) ∧
      (u 1 = 0 ∨ (u 1 < y₁ ∧ u 1 < y₂)) ∧
      ∀ y ∈ Icc y₁ y₂,
        let c := mkPt T.rightX y
        let a := mkPt (blockerBaseX c u) 0
        a ∈ T.base ∧ a 0 ≤ c 0 ∧ T.Visible a c) ∧
    (∀ y ∈ Ioc (0 : ℝ) (T.ys (Fin.last T.m)),
      ∃ seg ∈ rightWallSegs T, y ∈ Icc seg.1 seg.2.1 ∧
        ∀ a ∈ T.base, T.Visible a (mkPt T.rightX y) →
          blockerBaseX (mkPt T.rightX y) seg.2.2 ≤ a 0) := by
  let st := (runMonotoneStack T (T.m + 1) (le_refl _)).1
  have hinv := runMonotoneStack_invariant T (T.m + 1) (le_refl _) (Nat.succ_pos _)
  have hne : st ≠ [] := hinv.1
  have hlast0 : st.getLast hne = 0 := hinv.2.1
  have hhead_m : st.head hne = Fin.last T.m := hinv.2.2.1.trans (Fin.ext (by simp))
  have hstr : ∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega)) := hinv.2.2.2.1
  have hconv : ∀ j, (hj : j + 2 < st.length) →
      0 < cross2 (T.groundedKnot (st[j + 2]'hj)) (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega))) := hinv.2.2.2.2.2.1
  have hlower : ∀ j, (hj : j + 1 < st.length) → ∀ r : Fin (T.m + 1),
      0 ≤ cross2 (T.groundedKnot (st[j + 1]'hj)) (T.groundedKnot (st[j]'(by omega)))
        (T.groundedKnot r) :=
    fun j hj r ↦ hinv.2.2.2.2.2.2.1 j hj r r.isLt
  have hlen2 : 2 ≤ st.length := by
    cases hst : st with
    | nil => exact (hne hst).elim
    | cons a tl =>
      cases tl with
      | nil =>
        have h1 : a = Fin.last T.m := by simpa [hst] using hhead_m
        have h2 : a = 0 := by simpa [hst] using hlast0
        have hm := T.hm
        have : T.m = 0 := by
          have := congrArg Fin.val (h1.symm.trans h2); simpa [Fin.last] using this
        omega
      | cons _ _ => simp
  have hlen_le : st.length ≤ T.m + 1 := by
    have hdec : ∀ j, (hj : j < st.length) → (st[j]'hj).val + j ≤ T.m := by
      intro j
      induction j with
      | zero => intro hj; have := (st[0]'hj).isLt; omega
      | succ j' ih =>
        intro hj
        have h1 : (st[j' + 1]'hj).val < (st[j']'(by omega)).val := hstr j' hj
        have h2 := ih (by omega)
        omega
    have h := hdec (st.length - 1) (by omega)
    omega
  have hy_mono := stack_y_mono hne hlast0 hstr hconv
  -- Define right-wall intercept `yHit j` for `j : Fin (st.length - 1)`:
  -- `yHit j = lineY (Q st[j+1]) (Q st[j]) T.rightX`.
  let yHit : ∀ j : ℕ, j + 1 < st.length → ℝ := fun j hj ↦
    lineY (T.groundedKnot (st[j + 1]'hj)) (T.groundedKnot (st[j]'(by omega))) T.rightX
  have hyHit_zero : yHit 0 (by omega) = T.ys (Fin.last T.m) := by
    have hs0 : st[0]'(by omega) = Fin.last T.m := by
      simpa [List.head_eq_getElem] using hhead_m
    have hxs0 : (T.groundedKnot (st[0]'(by omega))) 0 = T.rightX := by
      rw [hs0, Terrain.groundedKnot_zero_x]; rfl
    have hys0 : (T.groundedKnot (st[0]'(by omega))) 1 = T.ys (Fin.last T.m) := by
      rw [hs0, T.groundedKnot_eq_upperVertex (by simp only [Fin.val_last]; exact T.hm)]; rfl
    have hlt : (T.groundedKnot (st[1]'(by omega))) 0 < T.rightX := by
      rw [← hxs0]; simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr 0 (by omega))
    simp only [yHit, lineY_eq_formula, hxs0, hys0]
    have hne_x : T.rightX - (T.groundedKnot (st[1]'(by omega))) 0 ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp [hne_x]; ring
  have hyHit_nonneg : ∀ j (hj : j + 1 < st.length), 0 ≤ yHit j hj := fun j hj ↦ by
    have h1 := hy_mono.1 j hj
    have hx1 : (T.groundedKnot (st[j + 1]'hj)) 0 < (T.groundedKnot (st[j]'(by omega))) 0 := by
      simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr j hj)
    have hx2 : (T.groundedKnot (st[j + 1]'hj)) 0 ≤ T.rightX := by
      simp only [Terrain.groundedKnot_zero_x]; exact T.hxs.monotone (Fin.le_last _)
    simp only [yHit, lineY_eq_formula]
    have hnn : 0 ≤ (T.groundedKnot (st[j]'(by omega)) 1 - T.groundedKnot (st[j + 1]'hj) 1) *
        ((T.rightX - T.groundedKnot (st[j + 1]'hj) 0) /
          (T.groundedKnot (st[j]'(by omega)) 0 - T.groundedKnot (st[j + 1]'hj) 0)) :=
      mul_nonneg (sub_nonneg.mpr h1) (div_nonneg (sub_nonneg.mpr hx2) (sub_pos.mpr hx1).le)
    linarith [(T.groundedKnot_mem_region (st[j + 1]'hj)).2.2.1]
  have hyHit_strict : ∀ j (hj : j + 2 < st.length), yHit (j + 1) hj < yHit j (by omega) := by
    intro j hj
    have hc := hconv j hj
    have h1 : st[j + 2]'hj < st[j + 1]'(by omega) := hstr (j + 1) hj
    have h2 : st[j + 1]'(by omega) < st[j]'(by omega) := hstr j (by omega)
    have h3 : st[j]'(by omega) ≤ Fin.last T.m := Fin.le_last _
    have hx1 : 0 < T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj) := sub_pos.mpr (T.hxs h1)
    have hx2 : 0 < T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)) := sub_pos.mpr (T.hxs h2)
    have hx3 : T.xs (st[j]'(by omega)) ≤ T.rightX := T.hxs.monotone h3
    simp only [yHit, lineY_eq_formula, Terrain.groundedKnot_zero_x]
    simp only [cross2_eq_det, Terrain.groundedKnot_zero_x] at hc
    rw [← sub_pos]
    have hEq :
        (T.groundedKnot (st[j + 1]'(by omega)) 1 +
          (T.groundedKnot (st[j]'(by omega)) 1 - T.groundedKnot (st[j + 1]'(by omega)) 1) *
            ((T.rightX - T.xs (st[j + 1]'(by omega))) /
              (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega))))) -
        (T.groundedKnot (st[j + 2]'hj) 1 +
          (T.groundedKnot (st[j + 1]'(by omega)) 1 - T.groundedKnot (st[j + 2]'hj) 1) *
            ((T.rightX - T.xs (st[j + 2]'hj)) /
              (T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj)))) =
        (T.rightX - T.xs (st[j + 1]'(by omega))) *
          ((T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj)) *
            (T.groundedKnot (st[j]'(by omega)) 1 - T.groundedKnot (st[j + 1]'(by omega)) 1) -
           (T.groundedKnot (st[j + 1]'(by omega)) 1 - T.groundedKnot (st[j + 2]'hj) 1) *
            (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)))) /
          ((T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj)) *
            (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)))) := by
      field_simp [hx1.ne', hx2.ne']; ring
    rw [hEq]
    have hnum : 0 < (T.rightX - T.xs (st[j + 1]'(by omega))) *
        ((T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'hj)) *
          (T.groundedKnot (st[j]'(by omega)) 1 - T.groundedKnot (st[j + 1]'(by omega)) 1) -
         (T.groundedKnot (st[j + 1]'(by omega)) 1 - T.groundedKnot (st[j + 2]'hj) 1) *
          (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)))) :=
      mul_pos (by linarith) (by linarith)
    exact div_pos hnum (mul_pos hx1 hx2)
  have hyHit_le_top : ∀ j (hj : j + 1 < st.length), yHit j hj ≤ T.ys (Fin.last T.m) := by
    intro j
    induction j with
    | zero => intro _; rw [hyHit_zero]
    | succ j' ih => intro hj; exact (hyHit_strict j' hj).le.trans (ih (by omega))
  -- Build the `st.length - 1 ≤ T.m` segments:
  -- index `i : Fin (st.length - 1)` corresponds to stack blocker `st[i + 1]`:
  -- `lo = if h : i + 2 < st.length then yHit (i + 1) h else 0`, `hi = yHit i _`.
  let mkSeg : Fin (st.length - 1) → ℝ × ℝ × Point := fun i ↦
    let hi := yHit i.val (by omega)
    let lo := if h : i.val + 2 < st.length then yHit (i.val + 1) h else 0
    (lo, hi, T.groundedKnot (st[i.val + 1]'(by omega)))
  let segs : List (ℝ × ℝ × Point) := (List.finRange (st.length - 1)).map mkSeg
  have hsegs_eq : rightWallSegs T = segs := rfl
  rw [hsegs_eq]
  refine ⟨by simp [segs]; omega, ?_, ?_⟩
  · intro seg hseg
    simp only [segs, List.mem_map, List.mem_finRange, true_and] at hseg
    obtain ⟨i, rfl⟩ := hseg
    dsimp only [mkSeg]
    have hi_le : yHit i.val (by omega) ≤ T.ys (Fin.last T.m) := hyHit_le_top i.val (by omega)
    have hlo_nn : 0 ≤ (if h : i.val + 2 < st.length then yHit (i.val + 1) h else 0) := by
      split_ifs with h
      · exact hyHit_nonneg _ h
      · exact le_refl 0
    have hlo_le : (if h : i.val + 2 < st.length then yHit (i.val + 1) h else 0) ≤
        yHit i.val (by omega) := by
      split_ifs with h
      · exact (hyHit_strict i.val h).le
      · exact hyHit_nonneg _ (by omega)
    have hcont : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 = 0 ∨
        ((T.groundedKnot (st[i.val + 1]'(by omega))) 1 <
          (if h : i.val + 2 < st.length then yHit (i.val + 1) h else 0) ∧
         (T.groundedKnot (st[i.val + 1]'(by omega))) 1 < yHit i.val (by omega)) := by
      by_cases h2 : i.val + 2 < st.length
      · by_cases hy0 : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 = 0
        · exact Or.inl hy0
        · right
          have hlo_eq : (if h : i.val + 2 < st.length then yHit (i.val + 1) h else 0) =
              yHit (i.val + 1) h2 := by simp [h2]
          rw [hlo_eq]
          have hylt : (T.groundedKnot (st[i.val + 2]'h2)) 1 <
              (T.groundedKnot (st[i.val + 1]'(by omega))) 1 := by
            rcases eq_or_lt_of_le (hy_mono.1 (i.val + 1) h2) with heq | hlt
            · -- If `Q st[i+2] 1 = Q st[i+1] 1`, then `i+2` must be `st.length - 1` (`Q 0 1 = 0`)!
              by_cases h3 : i.val + 3 < st.length
              · exact (not_lt_of_ge heq.ge (hy_mono.2 (i.val + 1) h3)).elim
              · have hlast_eq : st[i.val + 2]'h2 = 0 := by
                  have e : i.val + 2 = st.length - 1 := by omega
                  simpa [e, List.getLast_eq_getElem] using hlast0
                have : (T.groundedKnot (st[i.val + 2]'h2)) 1 = 0 := by
                  simp [hlast_eq]
                exact (hy0 (heq.symm.trans this)).elim
            · exact hlt
          have hx1 : (T.groundedKnot (st[i.val + 2]'h2)) 0 <
              (T.groundedKnot (st[i.val + 1]'(by omega))) 0 := by
            simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr (i.val + 1) h2)
          have hx2 : (T.groundedKnot (st[i.val + 1]'(by omega))) 0 < T.rightX := by
            have hlt_m : st[i.val + 1]'(by omega) < Fin.last T.m := by
              have hs0 : st[0]'(by omega) = Fin.last T.m := by
                simpa [List.head_eq_getElem] using hhead_m
              have hdec : ∀ k (hk : k < st.length), k > 0 → st[k]'hk < st[0]'(by omega) := by
                intro k
                induction k with
                | zero => intro _ h; omega
                | succ k' ih =>
                  intro hk _
                  by_cases hk0 : k' = 0
                  · subst hk0; exact hstr 0 hk
                  · exact (hstr k' hk).trans (ih (by omega) (by omega))
              rw [← hs0]; exact hdec (i.val + 1) (by omega) (Nat.succ_pos _)
            simp only [Terrain.groundedKnot_zero_x]; exact T.hxs hlt_m
          have h1 : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 < yHit (i.val + 1) h2 := by
            simp only [yHit, lineY_eq_formula]
            have hden : 0 < (T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
                (T.groundedKnot (st[i.val + 2]'h2)) 0 := sub_pos.mpr hx1
            have hrat : 1 < (T.rightX - (T.groundedKnot (st[i.val + 2]'h2)) 0) /
                ((T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
                  (T.groundedKnot (st[i.val + 2]'h2)) 0) :=
              (one_lt_div hden).mpr (by linarith)
            nlinarith [sub_pos.mpr hylt]
          exact ⟨h1, h1.trans (hyHit_strict i.val h2)⟩
      · left
        have hlast_eq : st[i.val + 1]'(by omega) = 0 := by
          have e : i.val + 1 = st.length - 1 := by omega
          simpa [e, List.getLast_eq_getElem] using hlast0
        simp [hlast_eq]
    refine ⟨hlo_nn, hlo_le, hi_le, hcont, fun y hy ↦ ?_⟩
    have hc_reg : mkPt T.rightX y ∈ T.region :=
      ⟨T.leftX_lt_rightX.le, le_refl _, hlo_nn.trans hy.1,
        by simp only [mkPt_zero, mkPt_one, Terrain.rightX_eq_xs_last,
          T.upperEnv_knot]; exact hy.2.trans hi_le⟩
    -- Prove `cross2 (Q st[i+1]) c (Q r) ≥ 0` for all `r` with `T.xs r < T.rightX`.
    have hcr_above : ∀ r : Fin (T.m + 1), T.xs r < T.rightX →
        0 ≤ cross2 (T.groundedKnot (st[i.val + 1]'(by omega))) (mkPt T.rightX y)
          (T.groundedKnot r) := by
      intro r _
      have hi_lt : i.val + 1 < st.length := by have := i.isLt; omega
      have hu_lt_q : (T.groundedKnot (st[i.val + 1]'hi_lt)) 0 <
          (T.groundedKnot (st[i.val]'(by omega))) 0 := by
        simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr i.val hi_lt)
      have hu_lt_c : (T.groundedKnot (st[i.val + 1]'(by omega))) 0 < T.rightX :=
        hu_lt_q.trans_le (by
          rw [Terrain.groundedKnot_zero_x]; exact T.hxs.monotone (Fin.le_last _))
      have hbelow : cross2 (T.groundedKnot (st[i.val + 1]'(by omega)))
          (T.groundedKnot (st[i.val]'(by omega))) (mkPt T.rightX y) ≤ 0 := by
        have hy2 := hy.2
        simp only [yHit, lineY_eq_formula] at hy2
        simp only [cross2_eq_det, mkPt_zero, mkPt_one]
        have hpos : 0 < (T.groundedKnot (st[i.val]'(by omega))) 0 -
            (T.groundedKnot (st[i.val + 1]'(by omega))) 0 := sub_pos.mpr hu_lt_q
        rw [div_eq_mul_inv] at hy2
        have hmul := mul_le_mul_of_nonneg_left hy2 hpos.le
        have hsimpl : ((T.groundedKnot (st[i.val]'(by omega))) 0 -
            (T.groundedKnot (st[i.val + 1]'(by omega))) 0) *
            ((T.groundedKnot (st[i.val + 1]'(by omega))) 1 +
              ((T.groundedKnot (st[i.val]'(by omega))) 1 -
                (T.groundedKnot (st[i.val + 1]'(by omega))) 1) *
              ((T.rightX - (T.groundedKnot (st[i.val + 1]'(by omega))) 0) *
                ((T.groundedKnot (st[i.val]'(by omega))) 0 -
                  (T.groundedKnot (st[i.val + 1]'(by omega))) 0)⁻¹)) =
            ((T.groundedKnot (st[i.val]'(by omega))) 0 -
              (T.groundedKnot (st[i.val + 1]'(by omega))) 0) *
              (T.groundedKnot (st[i.val + 1]'(by omega))) 1 +
            ((T.groundedKnot (st[i.val]'(by omega))) 1 -
              (T.groundedKnot (st[i.val + 1]'(by omega))) 1) *
              (T.rightX - (T.groundedKnot (st[i.val + 1]'(by omega))) 0) := by
          field_simp [hpos.ne']
        linarith
      by_cases h2 : i.val + 2 < st.length
      · have hp_lt_u : (T.groundedKnot (st[i.val + 2]'h2)) 0 <
            (T.groundedKnot (st[i.val + 1]'(by omega))) 0 := by
          simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr (i.val + 1) h2)
        have habove : 0 ≤ cross2 (T.groundedKnot (st[i.val + 2]'h2))
            (T.groundedKnot (st[i.val + 1]'(by omega))) (mkPt T.rightX y) := by
          have hy1 : yHit (i.val + 1) h2 ≤ y := by simpa [h2] using hy.1
          simp only [yHit, lineY_eq_formula] at hy1
          simp only [cross2_eq_det, mkPt_zero, mkPt_one]
          have hpos : 0 < (T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
              (T.groundedKnot (st[i.val + 2]'h2)) 0 := sub_pos.mpr hp_lt_u
          rw [div_eq_mul_inv] at hy1
          have hmul := mul_le_mul_of_nonneg_left hy1 hpos.le
          have hsimpl : ((T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
              (T.groundedKnot (st[i.val + 2]'h2)) 0) *
              ((T.groundedKnot (st[i.val + 2]'h2)) 1 +
                ((T.groundedKnot (st[i.val + 1]'(by omega))) 1 -
                  (T.groundedKnot (st[i.val + 2]'h2)) 1) *
                ((T.rightX - (T.groundedKnot (st[i.val + 2]'h2)) 0) *
                  ((T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
                    (T.groundedKnot (st[i.val + 2]'h2)) 0)⁻¹)) =
              ((T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
                (T.groundedKnot (st[i.val + 2]'h2)) 0) * (T.groundedKnot (st[i.val + 2]'h2)) 1 +
              ((T.groundedKnot (st[i.val + 1]'(by omega))) 1 -
                (T.groundedKnot (st[i.val + 2]'h2)) 1) *
                (T.rightX - (T.groundedKnot (st[i.val + 2]'h2)) 0) := by
            field_simp [hpos.ne']
          linarith
        exact cross2_nonneg_of_ray_sandwich hp_lt_u hu_lt_q hu_lt_c habove hbelow
          (hlower (i.val + 1) h2 r) (hlower i.val (by omega) r)
      · have hlast_eq : st[i.val + 1]'(by omega) = 0 := by
          have e : i.val + 1 = st.length - 1 := by omega
          simpa [e, List.getLast_eq_getElem] using hlast0
        have hur : (T.groundedKnot (st[i.val + 1]'(by omega))) 0 ≤ (T.groundedKnot r) 0 := by
          simp only [hlast_eq, Terrain.groundedKnot_zero_x]; exact T.hxs.monotone (Fin.zero_le r)
        exact cross2_nonneg_of_ray_below hu_lt_q hu_lt_c hur hbelow (hlower i.val (by omega) r)
    rcases hcont with hy0 | ⟨h1, _⟩
    · have ha_eq : blockerBaseX (mkPt T.rightX y) (T.groundedKnot (st[i.val + 1]'(by omega))) =
          (T.groundedKnot (st[i.val + 1]'(by omega))) 0 := by
        simp [hy0]
      have hu_base : mkPt ((T.groundedKnot (st[i.val + 1]'(by omega))) 0) 0 =
          T.groundedKnot (st[i.val + 1]'(by omega)) := point_ext rfl hy0.symm
      have ha_base : mkPt (blockerBaseX (mkPt T.rightX y)
          (T.groundedKnot (st[i.val + 1]'(by omega)))) 0 ∈ T.base := by
        rw [ha_eq]; exact ⟨(T.groundedKnot_mem_region _).1, (T.groundedKnot_mem_region _).2.1, rfl⟩
      have hu_lt_R : (T.groundedKnot (st[i.val + 1]'(by omega))) 0 < T.rightX := by
        have hi_lt : i.val + 1 < st.length := by have := i.isLt; omega
        have h1 : st[i.val + 1]'hi_lt < st[i.val]'(by omega) := hstr i.val hi_lt
        simp only [Terrain.groundedKnot_zero_x]
        exact (T.hxs h1).trans_le (T.hxs.monotone (Fin.le_last _))
      refine ⟨ha_base, by simp only [ha_eq, mkPt_zero]; exact hu_lt_R.le, ?_⟩
      rw [ha_eq, hu_base]
      rw [T.visible_iff_knots (T.groundedKnot_mem_region _) hc_reg hu_lt_R]
      intro r hr1 hr2
      have hcr := hcr_above r hr2
      have hpos : 0 < T.rightX - T.xs (st[i.val + 1]'(by omega)) := by
        rw [← Terrain.groundedKnot_zero_x]; exact sub_pos.mpr hu_lt_R
      have hle_g : lineY (T.groundedKnot (st[i.val + 1]'(by omega))) (mkPt T.rightX y) (T.xs r) ≤
          (T.groundedKnot r) 1 := by
        simp only [lineY_eq_formula, cross2_eq_det, mkPt_zero, mkPt_one,
          Terrain.groundedKnot_zero_x] at hcr ⊢
        rw [← sub_nonneg]
        have hEq : (T.groundedKnot r) 1 -
            ((T.groundedKnot (st[i.val + 1]'(by omega))) 1 +
              (y - (T.groundedKnot (st[i.val + 1]'(by omega))) 1) *
                ((T.xs r - T.xs (st[i.val + 1]'(by omega))) /
                  (T.rightX - T.xs (st[i.val + 1]'(by omega))))) =
            ((T.rightX - T.xs (st[i.val + 1]'(by omega))) *
              ((T.groundedKnot r) 1 - (T.groundedKnot (st[i.val + 1]'(by omega))) 1) -
             (y - (T.groundedKnot (st[i.val + 1]'(by omega))) 1) *
              (T.xs r - T.xs (st[i.val + 1]'(by omega)))) /
              (T.rightX - T.xs (st[i.val + 1]'(by omega))) := by
          field_simp [hpos.ne']; ring
        rw [hEq]
        exact div_nonneg hcr hpos.le
      exact hle_g.trans (T.groundedKnot_y_le_ys r)
    · have huy_lt : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 < y := h1.trans_le hy.1
      have hi_lt : i.val + 1 < st.length := by have := i.isLt; omega
      have hu_lt_R : (T.groundedKnot (st[i.val + 1]'hi_lt)) 0 < T.rightX := by
        simp only [Terrain.groundedKnot_zero_x]
        exact (T.hxs (hstr i.val hi_lt)).trans_le (T.hxs.monotone (Fin.le_last _))
      have hcr0 : 0 ≤ cross2 T.leftBase (T.groundedKnot (st[i.val + 1]'(by omega)))
          (mkPt T.rightX y) := by
        have h0 := hcr_above 0 T.leftX_lt_rightX
        have hsym : cross2 T.leftBase (T.groundedKnot (st[i.val +
          1]'(by omega))) (mkPt T.rightX y) =
            cross2 (T.groundedKnot (st[i.val + 1]'(by omega))) (mkPt T.rightX y) T.leftBase := by
          simp only [cross2_eq_det]; ring
        rw [hsym]; simpa using h0
      have hbase_ge : T.leftX ≤ rayBaseX (T.groundedKnot (st[i.val + 1]'(by omega)))
          (mkPt T.rightX y) := leftX_le_rayBaseX_of_cross2_zero huy_lt hcr0
      obtain ⟨ha_b, ha_lt, hvis⟩ := visible_blocker_of_knots_above
        hc_reg (T.groundedKnot_mem_region _) hu_lt_R huy_lt hbase_ge hcr_above
      exact ⟨ha_b, ha_lt.le, hvis⟩
  · -- Coverage & optimality for every `y ∈ (0, T.ys m]`:
    intro y hy
    let S : Finset (Fin (st.length - 1)) :=
      Finset.univ.filter fun i ↦ y ≤ yHit i.val (by omega)
    have hSne : S.Nonempty := ⟨⟨0, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hyHit_zero] using hy.2⟩⟩
    let i := S.max' hSne
    have hi_mem := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hlo : (if h : i.val + 2 < st.length then yHit (i.val + 1) h else 0) ≤ y := by
      split_ifs with h2
      · by_contra hlt; push Not at hlt
        let i' : Fin (st.length - 1) := ⟨i.val + 1, by omega⟩
        have hi'S : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
        have := Finset.le_max' S i' hi'S
        exact not_lt_of_ge (show i'.val ≤ i.val from this) (Nat.lt_succ_self _)
      · exact hy.1.le
    refine ⟨mkSeg i, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, ⟨hlo, hi_mem⟩, ?_⟩
    intro a ha hvis
    dsimp only [mkSeg]
    have hi_lt : i.val + 1 < st.length := by have := i.isLt; omega
    have hc_reg : mkPt T.rightX y ∈ T.region :=
      ⟨T.leftX_lt_rightX.le, le_refl _, hy.1.le,
        by simp only [mkPt_zero, mkPt_one, Terrain.rightX_eq_xs_last, T.upperEnv_knot]; exact hy.2⟩
    have hu_lt_R : T.xs (st[i.val + 1]'hi_lt) < T.rightX :=
      (T.hxs (hstr i.val hi_lt)).trans_le (T.hxs.monotone (Fin.le_last _))
    by_cases huy0 : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 = 0
    · exact blockerBaseX_le_of_visible ha hc_reg hvis hu_lt_R (huy0 ▸ hy.1)
    · have h2 : i.val + 2 < st.length := by
        by_contra hge
        have hlast_eq : st[i.val + 1]'(by omega) = 0 := by
          have e : i.val + 1 = st.length - 1 := by omega
          simpa [e, List.getLast_eq_getElem] using hlast0
        exact huy0 (by simp [hlast_eq])
      have hylt_u : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 < y := by
        have hlo' : yHit (i.val + 1) h2 ≤ y := by simpa [h2] using hlo
        have hylt : (T.groundedKnot (st[i.val + 2]'h2)) 1 <
            (T.groundedKnot (st[i.val + 1]'(by omega))) 1 := by
          rcases eq_or_lt_of_le (hy_mono.1 (i.val + 1) h2) with heq | hlt
          · by_cases h3 : i.val + 3 < st.length
            · exact (not_lt_of_ge heq.ge (hy_mono.2 (i.val + 1) h3)).elim
            · have hlast_eq : st[i.val + 2]'h2 = 0 := by
                have e : i.val + 2 = st.length - 1 := by omega
                simpa [e, List.getLast_eq_getElem] using hlast0
              exact (huy0 (heq.symm.trans (by simp [hlast_eq]))).elim
          · exact hlt
        have hx1 : (T.groundedKnot (st[i.val + 2]'h2)) 0 <
            (T.groundedKnot (st[i.val + 1]'(by omega))) 0 := by
          simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr (i.val + 1) h2)
        have hden : 0 < (T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
            (T.groundedKnot (st[i.val + 2]'h2)) 0 := sub_pos.mpr hx1
        have hrat : 1 < (T.rightX - (T.groundedKnot (st[i.val + 2]'h2)) 0) /
            ((T.groundedKnot (st[i.val + 1]'(by omega))) 0 -
              (T.groundedKnot (st[i.val + 2]'h2)) 0) :=
          (one_lt_div hden).mpr (by simp only [Terrain.groundedKnot_zero_x] at hu_lt_R ⊢; linarith)
        have h1 : (T.groundedKnot (st[i.val + 1]'(by omega))) 1 < yHit (i.val + 1) h2 := by
          simp only [yHit, lineY_eq_formula]; nlinarith [sub_pos.mpr hylt]
        exact h1.trans_le hlo'
      exact blockerBaseX_le_of_visible ha hc_reg hvis hu_lt_R hylt_u

/-- Existential wrapper around `rightWallSegs_spec`. -/
theorem rightWall_stack_partition (T : Terrain) :
    ∃ segs : List (ℝ × ℝ × Point),
      segs.length ≤ T.m ∧
      (∀ seg ∈ segs,
        let y₁ := seg.1; let y₂ := seg.2.1; let u := seg.2.2
        0 ≤ y₁ ∧ y₁ ≤ y₂ ∧ y₂ ≤ T.ys (Fin.last T.m) ∧
        (u 1 = 0 ∨ (u 1 < y₁ ∧ u 1 < y₂)) ∧
        ∀ y ∈ Icc y₁ y₂,
          let c := mkPt T.rightX y
          let a := mkPt (blockerBaseX c u) 0
          a ∈ T.base ∧ a 0 ≤ c 0 ∧ T.Visible a c) ∧
      (∀ y ∈ Ioc (0 : ℝ) (T.ys (Fin.last T.m)),
        ∃ seg ∈ segs, y ∈ Icc seg.1 seg.2.1 ∧
          ∀ a ∈ T.base, T.Visible a (mkPt T.rightX y) →
            blockerBaseX (mkPt T.rightX y) seg.2.2 ≤ a 0) :=
  ⟨rightWallSegs T, rightWallSegs_spec T⟩

end Papers.arxiv_2206_02396
