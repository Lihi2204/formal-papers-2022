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
# Lower-Convex-Hull Monotone Stack and Exact SPT Characterization (`L` / `R`)

This module formalizes the exact left-to-right lower-convex-hull monotone-stack shortest-path-tree
characterization underlying **Theorem 2** (`thm:diameteroft`, `main.tex:438-446`) and **Theorem 1**
(`thm:exacttri`, `main.tex:342-345`) of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"*
(`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.Terrain.groundedKnot`: the `(m + 1)`-point sequence `Q 0 = leftBase`,
  `Q i = upperVertex i` (`1 ≤ i ≤ m`) used by the left-to-right monotone-stack SPT.
* `Papers.arxiv_2206_02396.rayBaseX` and `Papers.arxiv_2206_02396.rayEdgeHit`: exact base
  intercept and upper-chain exit point of a positive-slope ray through two knots.
* `Papers.arxiv_2206_02396.popStack` and `Papers.arxiv_2206_02396.runMonotoneStack`: pure
  functional model of the linear-time lower-convex-hull monotone stack.

## Main results

* `Papers.arxiv_2206_02396.grounded_chord_visible_of_pop`: visibility soundness of every popped
  grounded chord from `(rayBaseX u w, 0)` to `rayEdgeHit u w e₁ e₂`.
* `Papers.arxiv_2206_02396.runMonotoneStack_invariant`: full soundness invariant of the
  left-to-right monotone stack.
* `Papers.arxiv_2206_02396.monotoneStack_captures_pair`: exact completeness of the monotone stack
  for every positive-slope 2-vertex grounded chord.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Lower-Convex-Hull Monotone Stack and Exact SPT Characterization (`L` / `R`) -/

/-- The `(m + 1)`-point sequence `Q 0 = T.leftBase`, `Q i = T.upperVertex i` (`1 ≤ i ≤ m`)
having strictly increasing `x`-coordinates `T.xs i`, used by the left-to-right lower-convex-hull
monotone stack to enumerate all positive-slope 2-vertex grounded chords (`L`). -/
@[expose] def Terrain.groundedKnot (T : Terrain) (i : Fin (T.m + 1)) : Point :=
  if i.val = 0 then T.leftBase else T.upperVertex i

@[simp] theorem Terrain.groundedKnot_zero_x (T : Terrain) (i : Fin (T.m + 1)) :
    (T.groundedKnot i) 0 = T.xs i := by
  unfold groundedKnot
  split_ifs with h
  · have hi : i = 0 := Fin.ext h
    subst hi; rfl
  · rfl

theorem Terrain.groundedKnot_mem_region (T : Terrain) (i : Fin (T.m + 1)) :
    T.groundedKnot i ∈ T.region := by
  unfold groundedKnot
  split_ifs
  · exact T.base_subset_region ⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩
  · exact T.vertices_subset_region (T.upperVertex_mem_vertices i)

@[simp] theorem Terrain.groundedKnot_zero (T : Terrain) :
    T.groundedKnot 0 = T.leftBase := rfl

@[simp] theorem Terrain.groundedKnot_of_val_zero (T : Terrain) {i : Fin (T.m + 1)}
    (h : i.val = 0) : T.groundedKnot i = T.leftBase := by
  simp [groundedKnot, h]

@[simp] theorem Terrain.groundedKnot_of_val_ne_zero (T : Terrain) {i : Fin (T.m + 1)}
    (h : i.val ≠ 0) : T.groundedKnot i = T.upperVertex i := by
  simp [groundedKnot, h]

/-- Piecewise definition of `T.groundedKnot i` at `i.val = 0` vs `i.val ≠ 0`. -/
theorem Terrain.groundedKnot_eq_ite (T : Terrain) (i : Fin (T.m + 1)) :
    T.groundedKnot i = if i.val = 0 then T.leftBase else T.upperVertex i := rfl

theorem Terrain.groundedKnot_y_le_ys (T : Terrain) (i : Fin (T.m + 1)) :
    (T.groundedKnot i) 1 ≤ T.ys i := by
  unfold groundedKnot
  split_ifs with h
  · have hi : i = 0 := Fin.ext h
    subst hi; simp [T.hys_nonneg 0]
  · simp

theorem Terrain.groundedKnot_eq_upperVertex (T : Terrain) {i : Fin (T.m + 1)} (hi : 0 < i.val) :
    T.groundedKnot i = T.upperVertex i := by
  unfold groundedKnot
  have hne : i.val ≠ 0 := hi.ne'
  simp [hne]

/-- Base `x`-intercept of the supporting line through `u` and `w` (for `u 1 < w 1`). -/
@[expose] noncomputable def rayBaseX (u w : Point) : ℝ :=
  u 0 - u 1 * (w 0 - u 0) / (w 1 - u 1)

/-- Coordinate formula for `rayBaseX`. -/
theorem rayBaseX_eq_formula (u w : Point) :
    rayBaseX u w = u 0 - u 1 * (w 0 - u 0) / (w 1 - u 1) := rfl

/-- Intersection of the supporting line through `u, w` with the line through edge `(e₁, e₂)`. -/
@[expose] noncomputable def rayEdgeHit (u w e₁ e₂ : Point) : Point :=
  let c1 := cross2 u w e₁
  let c2 := cross2 u w e₂
  let t := c1 / (c1 - c2)
  mkPt (e₁ 0 + t * (e₂ 0 - e₁ 0)) (e₁ 1 + t * (e₂ 1 - e₁ 1))

/-- `x`-coordinate formula for `rayEdgeHit`. -/
theorem rayEdgeHit_zero (u w e₁ e₂ : Point) :
    (rayEdgeHit u w e₁ e₂) 0 =
      e₁ 0 + (cross2 u w e₁ / (cross2 u w e₁ - cross2 u w e₂)) * (e₂ 0 - e₁ 0) := rfl

/-- `y`-coordinate formula for `rayEdgeHit`. -/
theorem rayEdgeHit_one (u w e₁ e₂ : Point) :
    (rayEdgeHit u w e₁ e₂) 1 =
      e₁ 1 + (cross2 u w e₁ / (cross2 u w e₁ - cross2 u w e₂)) * (e₂ 1 - e₁ 1) := rfl

/-- If `e₁` lies on or above line `u–w` (`0 ≤ cross2 u w e₁`) and `e₂` lies strictly below line
`u–w` (`cross2 u w e₂ < 0`), then `rayEdgeHit u w e₁ e₂` lies on both `segment ℝ e₁ e₂` and line
`u–w`. -/
theorem rayEdgeHit_spec {u w e₁ e₂ : Point} (huw : u 0 < w 0) (he : e₁ 0 < e₂ 0)
    (h1 : 0 ≤ cross2 u w e₁) (h2 : cross2 u w e₂ < 0) :
    rayEdgeHit u w e₁ e₂ ∈ segment ℝ e₁ e₂ ∧
      e₁ 0 ≤ (rayEdgeHit u w e₁ e₂) 0 ∧ (rayEdgeHit u w e₁ e₂) 0 < e₂ 0 ∧
      (rayEdgeHit u w e₁ e₂) 1 = lineY u w ((rayEdgeHit u w e₁ e₂) 0) := by
  let c1 := cross2 u w e₁
  let c2 := cross2 u w e₂
  have hden : 0 < c1 - c2 := by linarith
  let t := c1 / (c1 - c2)
  have ht0 : 0 ≤ t := div_nonneg h1 hden.le
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_segment_iff_exists_t]
    refine ⟨t, ⟨ht0, ht1.le⟩, ?_, ?_⟩
    · simp only [rayEdgeHit, mkPt_zero, t, c1, c2]; ring
    · simp only [rayEdgeHit, mkPt_one, t, c1, c2]; ring
  · simp only [rayEdgeHit, mkPt_zero]
    have : 0 ≤ t * (e₂ 0 - e₁ 0) := mul_nonneg ht0 (sub_pos.mpr he).le
    linarith
  · simp only [rayEdgeHit, mkPt_zero]
    have : t * (e₂ 0 - e₁ 0) < e₂ 0 - e₁ 0 := by nlinarith [sub_pos.mpr he]
    linarith
  · have hcross0 : cross2 u w (rayEdgeHit u w e₁ e₂) = 0 := by
      have hEq : cross2 u w (rayEdgeHit u w e₁ e₂) = (1 - t) * c1 + t * c2 := by
        simp only [rayEdgeHit, cross2_eq_det, mkPt_zero, mkPt_one, t, c1, c2]
        field_simp [hden.ne']; ring
      rw [hEq]
      simp only [t]
      field_simp [hden.ne']; ring
    simp only [lineY_eq_formula]
    have hwu : w 0 - u 0 ≠ 0 := (sub_pos.mpr huw).ne'
    simp only [cross2_eq_det] at hcross0
    field_simp [hwu]
    linarith

/-- Whenever `u, w` (`u 0 < w 0`, `u 1 < w 1`) satisfy `T.leftX ≤ rayBaseX u w` and every
grounded knot `Q r` for `0 ≤ r ≤ k - 1` lies on or above line `u–w`, while `Q k` lies strictly
below line `u–w` (`1 ≤ k ≤ m`, `w 0 ≤ T.xs (k-1)`), the chord from `(rayBaseX u w, 0)` to
`rayEdgeHit u w (T.upperVertex (k-1)) (T.upperVertex k)` lies completely inside `T.region`! -/
theorem grounded_chord_visible_of_pop {T : Terrain} {u w : Point} {k : Fin (T.m + 1)}
    (hk1 : 1 ≤ k.val) (huw_x : u 0 < w 0) (huw_y : u 1 < w 1)
    (hu_r : u ∈ T.region) (hw_le : w 0 ≤ T.xs ⟨k.val - 1, by omega⟩)
    (hbase_ge : T.leftX ≤ rayBaseX u w)
    (habove : ∀ r : Fin (T.m + 1), r.val < k.val → 0 ≤ cross2 u w (T.groundedKnot r))
    (hbelow : cross2 u w (T.groundedKnot k) < 0) :
    let e₁ := T.upperVertex ⟨k.val - 1, by omega⟩
    let e₂ := T.upperVertex k
    let p := mkPt (rayBaseX u w) 0
    let q := rayEdgeHit u w e₁ e₂
    p ∈ T.base ∧ q ∈ T.upperBoundary ∧ T.Visible p q := by
  intro e₁ e₂ p q
  have hkm1_lt : (⟨k.val - 1, by omega⟩ : Fin (T.m + 1)) < k := Fin.mk_lt_mk.mpr (by omega)
  have he_lt : e₁ 0 < e₂ 0 := T.hxs hkm1_lt
  have h1_above : 0 ≤ cross2 u w e₁ := by
    have h0 := habove ⟨k.val - 1, by omega⟩ (by omega)
    by_cases hk2 : k.val = 1
    · have he1_y : (T.groundedKnot ⟨k.val - 1, by omega⟩) 1 ≤ e₁ 1 := by
        simpa [e₁] using T.groundedKnot_y_le_ys ⟨k.val - 1, by omega⟩
      have he1_gx : (T.groundedKnot ⟨k.val - 1, by omega⟩) 0 = e₁ 0 := by
        simp [e₁]
      simp only [cross2_eq_det] at h0 ⊢
      rw [he1_gx] at h0
      nlinarith [sub_pos.mpr huw_x]
    · have hkpos : 0 < (⟨k.val - 1, by omega⟩ : Fin (T.m + 1)).val := by dsimp; omega
      rwa [T.groundedKnot_eq_upperVertex hkpos] at h0
  have h2_below : cross2 u w e₂ < 0 := by
    rwa [T.groundedKnot_eq_upperVertex (by omega)] at hbelow
  obtain ⟨hq_seg, hq_ge, hq_lt, hq_line⟩ := rayEdgeHit_spec huw_x he_lt h1_above h2_below
  -- `p 0 ≤ u 0 < w 0 ≤ e₁ 0 ≤ q 0 < e₂ 0 ≤ T.rightX`.
  have hp_le_u : p 0 ≤ u 0 := by
    simp only [p, mkPt_zero, rayBaseX]
    have : 0 ≤ u 1 * (w 0 - u 0) / (w 1 - u 1) :=
      div_nonneg (mul_nonneg hu_r.2.2.1 (sub_pos.mpr huw_x).le) (sub_pos.mpr huw_y).le
    linarith
  have hp_lt_q : p 0 < q 0 := hp_le_u.trans_lt (huw_x.trans_le (hw_le.trans hq_ge))
  have hq_le_R : q 0 ≤ T.rightX := hq_lt.le.trans (T.hxs.monotone (Fin.le_last k))
  have hp_base : p ∈ T.base := ⟨hbase_ge, hp_lt_q.le.trans hq_le_R, rfl⟩
  have hq_up : q ∈ T.upperBoundary := by
    let j : Fin T.m := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hjc : j.castSucc = ⟨k.val - 1, by omega⟩ := Fin.ext rfl
    have hjs : j.succ = k := Fin.ext (by simp [j, Fin.succ]; omega)
    have hq_x1 : T.xs j.castSucc ≤ q 0 := by rw [hjc]; exact hq_ge
    have hq_x2 : q 0 ≤ T.xs j.succ := by rw [hjs]; exact hq_lt.le
    refine ⟨(T.hxs.monotone (Fin.zero_le _)).trans hq_x1, hq_le_R, ?_⟩
    rw [T.upperEnv_eq_edgeLinear j hq_x1 hq_x2, T.edgeLinear_eq_lineY, hjc, hjs]
    change q 1 = lineY e₁ e₂ (q 0)
    obtain ⟨t, ⟨ht0, ht1⟩, hqx, hqy⟩ := mem_segment_iff_exists_t.mp hq_seg
    simp only [lineY_eq_formula]
    have hden : e₂ 0 - e₁ 0 ≠ 0 := (sub_pos.mpr he_lt).ne'
    have htx : q 0 - e₁ 0 = t * (e₂ 0 - e₁ 0) := by linarith
    have hty : q 1 - e₁ 1 = t * (e₂ 1 - e₁ 1) := by linarith
    rw [htx]; field_simp [hden]; linarith
  refine ⟨hp_base, hq_up, ?_⟩
  rw [T.visible_iff_knots (T.base_subset_region hp_base) (T.upperBoundary_subset_region hq_up)
    hp_lt_q]
  intro i hi1 hi2
  have hik : i.val < k.val := by
    have : i < k := T.hxs.lt_iff_lt.mp (hi2.trans hq_lt)
    exact this
  have hcross_i := habove i hik
  -- `lineY p q` is IDENTICAL to `lineY u w`!
  have hp_line : lineY u w (p 0) = 0 := by
    simp only [lineY_eq_formula, p, mkPt_zero, rayBaseX]
    have h1 : w 0 - u 0 ≠ 0 := (sub_pos.mpr huw_x).ne'
    have h2 : w 1 - u 1 ≠ 0 := (sub_pos.mpr huw_y).ne'
    field_simp [h1, h2]; ring
  have hline_eq : lineY p q (T.xs i) = lineY u w (T.xs i) := by
    simp only [lineY_eq_formula] at hp_line hq_line ⊢
    have h1 : q 0 - p 0 ≠ 0 := (sub_pos.mpr hp_lt_q).ne'
    have h2 : w 0 - u 0 ≠ 0 := (sub_pos.mpr huw_x).ne'
    have hp1 : p 1 = 0 := rfl
    rw [hp1, hq_line]
    field_simp [h1, h2] at hp_line ⊢
    linear_combination (T.xs i - q 0) * hp_line
  rw [hline_eq]
  have hle_g : lineY u w (T.xs i) ≤ (T.groundedKnot i) 1 := by
    simp only [lineY_eq_formula]
    have hpos : 0 < w 0 - u 0 := sub_pos.mpr huw_x
    simp only [cross2_eq_det, T.groundedKnot_zero_x] at hcross_i
    rw [← sub_nonneg]
    have hEq : (T.groundedKnot i) 1 - (u 1 + (w 1 - u 1) * ((T.xs i - u 0) / (w 0 - u 0))) =
        ((w 0 - u 0) * ((T.groundedKnot i) 1 - u 1) - (w 1 - u 1) * (T.xs i - u 0)) /
          (w 0 - u 0) := by
      field_simp [hpos.ne']; ring
    rw [hEq]
    exact div_nonneg hcross_i hpos.le
  exact hle_g.trans (T.groundedKnot_y_le_ys i)

/-- Pure functional model of one left-to-right lower-convex-hull monotone-stack step (for proving
exact completeness and soundness of the Real-RAM monotone-stack algorithm). -/
@[expose] noncomputable def popStack (T : Terrain) (k : Fin (T.m + 1)) :
    List (Fin (T.m + 1)) → List (Fin (T.m + 1)) × List (Fin (T.m + 1) × Fin (T.m + 1))
  | w :: u :: rest =>
    if cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0 then
      let res := popStack T k (u :: rest)
      (res.1, (u, w) :: res.2)
    else (w :: u :: rest, [])
  | st => (st, [])

@[simp] theorem popStack_nil (T : Terrain) (k : Fin (T.m + 1)) :
    popStack T k [] = ([], []) := rfl

@[simp] theorem popStack_singleton (T : Terrain) (k u : Fin (T.m + 1)) :
    popStack T k [u] = ([u], []) := rfl

/-- Recursive step of `popStack` on a stack with at least two entries. -/
theorem popStack_cons_cons (T : Terrain) (k w u : Fin (T.m + 1)) (rest : List (Fin (T.m + 1))) :
    popStack T k (w :: u :: rest) =
      if cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0 then
        let res := popStack T k (u :: rest)
        (res.1, (u, w) :: res.2)
      else (w :: u :: rest, []) := rfl

/-- Functional trace of the left-to-right monotone stack through indices `0, 1, ..., n - 1`
(`1 ≤ n ≤ T.m + 1`), returning `(stack_top_first, popped_triples, pushed_pairs)`. -/
@[expose] noncomputable def runMonotoneStack (T : Terrain) :
    (n : ℕ) → n ≤ T.m + 1 →
      List (Fin (T.m + 1)) ×
        List (Fin (T.m + 1) × Fin (T.m + 1) × Fin (T.m + 1)) ×
        List (Fin (T.m + 1) × Fin (T.m + 1))
  | 0, _ => ([], [], [])
  | 1, _ => ([0], [], [])
  | n + 2, hn =>
    let k : Fin (T.m + 1) := ⟨n + 1, by omega⟩
    let prev := runMonotoneStack T (n + 1) (by omega)
    let popped := popStack T k prev.1
    let newPops := popped.2.map fun p ↦ (p.1, p.2, k)
    let newPush := match popped.1 with
      | u :: _ => [(u, k)]
      | [] => []
    (k :: popped.1, newPops ++ prev.2.1, newPush ++ prev.2.2)

@[simp] theorem runMonotoneStack_zero (T : Terrain) (h : 0 ≤ T.m + 1) :
    runMonotoneStack T 0 h = ([], [], []) := rfl

@[simp] theorem runMonotoneStack_one (T : Terrain) (h : 1 ≤ T.m + 1) :
    runMonotoneStack T 1 h = ([0], [], []) := rfl

/-- Step equation of `runMonotoneStack` at `n + 2`. -/
theorem runMonotoneStack_succ_succ (T : Terrain) (n : ℕ) (hn : n + 2 ≤ T.m + 1) :
    runMonotoneStack T (n + 2) hn =
      let k : Fin (T.m + 1) := ⟨n + 1, by omega⟩
      let prev := runMonotoneStack T (n + 1) (by omega)
      let popped := popStack T k prev.1
      let newPops := popped.2.map fun p ↦ (p.1, p.2, k)
      let newPush := match popped.1 with
        | u :: _ => [(u, k)]
        | [] => []
      (k :: popped.1, newPops ++ prev.2.1, newPush ++ prev.2.2) := rfl

/-- Four exact planar determinant identities for `cross2` used in the monotone-stack proof. -/
private theorem cross2_id_left (u w k r : Point) :
    (w 0 - u 0) * cross2 u k r =
      (k 0 - u 0) * cross2 u w r - (r 0 - u 0) * cross2 u w k := by
  simp only [cross2_eq_det]; ring

private theorem cross2_id_right (u w k r : Point) :
    (k 0 - w 0) * cross2 u k r =
      (k 0 - u 0) * cross2 w k r - (k 0 - r 0) * cross2 u w k := by
  simp only [cross2_eq_det]; ring

private theorem cross2_id_before (u w k r : Point) :
    (w 0 - u 0) * cross2 w k r =
      (k 0 - w 0) * cross2 u w r + (w 0 - r 0) * cross2 u w k := by
  simp only [cross2_eq_det]; ring

private theorem cross2_id_convex (a b c k : Point) :
    (c 0 - b 0) * cross2 a b k =
      (k 0 - b 0) * cross2 a b c + (b 0 - a 0) * cross2 b c k := by
  simp only [cross2_eq_det]; ring

private theorem cross2_id_pivot (p u w z : Point) :
    (w 0 - u 0) * cross2 p u z =
      (u 0 - p 0) * cross2 u w z + (z 0 - u 0) * cross2 u w p := by
  simp only [cross2_eq_det]; ring

/-- Nonemptiness of the stack returned by `popStack`. -/
theorem popStack_fst_ne_nil (T : Terrain) (k : Fin (T.m + 1)) :
    ∀ st : List (Fin (T.m + 1)), st ≠ [] → (popStack T k st).1 ≠ []
  | [], h => (h rfl).elim
  | [_], _ => by simp [popStack]
  | w :: u :: rest, _ => by
    simp only [popStack]
    split_ifs
    · exact popStack_fst_ne_nil T k (u :: rest) (List.cons_ne_nil _ _)
    · exact List.cons_ne_nil _ _

/-- `popStack` preserves the bottom-most stack element `getLast`. -/
theorem popStack_getLast (T : Terrain) (k : Fin (T.m + 1)) :
    ∀ (st : List (Fin (T.m + 1))) (hne : st ≠ []),
      (popStack T k st).1.getLast (popStack_fst_ne_nil T k st hne) = st.getLast hne
  | [], h => (h rfl).elim
  | [_], _ => by simp [popStack]
  | w :: u :: rest, _ => by
    simp only [popStack]
    split_ifs
    · exact (popStack_getLast T k (u :: rest) (List.cons_ne_nil _ _)).trans rfl
    · rfl

/-- Core inductive invariant of `popStack`: popping while `cross2 u w k ≤ 0` preserves strict
index order, strict convexity, global lower-hull property for `r < k`, and yields a new top
element `u*` such that `∀ r < k, 0 ≤ cross2 (Q u*) (Q k) (Q r)` while every popped pair `(u, w)`
satisfies the global lower-hull property for `r < k` and `cross2 u w k ≤ 0`. -/
theorem popStack_invariant (T : Terrain) (k : Fin (T.m + 1)) (st : List (Fin (T.m + 1)))
    (hnonempty : st ≠ []) (hlast0 : st.getLast hnonempty = 0)
    (hstrict : ∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega)))
    (hlt_k : ∀ x ∈ st, x < k)
    (hconv : ∀ j, (hj : j + 2 < st.length) →
      0 < cross2 (T.groundedKnot (st[j + 2]'hj)) (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega))))
    (hlower : ∀ j, (hj : j + 1 < st.length) → ∀ r : Fin (T.m + 1), r < k →
      0 ≤ cross2 (T.groundedKnot (st[j + 1]'hj)) (T.groundedKnot (st[j]'(by omega)))
        (T.groundedKnot r))
    (hgap : ∀ r : Fin (T.m + 1), (st.head hnonempty) < r → r < k →
      0 ≤ cross2 (T.groundedKnot (st.head hnonempty)) (T.groundedKnot k) (T.groundedKnot r)) :
    let res := popStack T k st
    have hne : res.1 ≠ [] := popStack_fst_ne_nil T k st hnonempty
    (res.1.length + res.2.length = st.length) ∧
    (res.1.getLast hne = 0) ∧
    (∀ j, (hj : j + 1 < res.1.length) → (res.1[j + 1]'hj) < (res.1[j]'(by omega))) ∧
    (∀ x ∈ res.1, x < k) ∧
    (∀ j, (hj : j + 2 < res.1.length) →
      0 < cross2 (T.groundedKnot (res.1[j + 2]'hj)) (T.groundedKnot (res.1[j + 1]'(by omega)))
        (T.groundedKnot (res.1[j]'(by omega)))) ∧
    (∀ j, (hj : j + 1 < res.1.length) → ∀ r : Fin (T.m + 1), r ≤ k →
      0 ≤ cross2 (T.groundedKnot (res.1[j + 1]'hj)) (T.groundedKnot (res.1[j]'(by omega)))
        (T.groundedKnot r)) ∧
    (∀ r : Fin (T.m + 1), r < k →
      0 ≤ cross2 (T.groundedKnot (res.1.head hne)) (T.groundedKnot k) (T.groundedKnot r)) ∧
    (∀ (u w : Fin (T.m + 1)), (u, w) ∈ res.2 →
      u < w ∧ w < k ∧
      cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0 ∧
      ∀ r : Fin (T.m + 1), r < k →
        0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) := by
  induction st with
  | nil => contradiction
  | cons w tail ih =>
    cases tail with
    | nil =>
      have hw0 : w = 0 := by simpa using hlast0
      refine ⟨by simp [popStack], by simp [popStack, hw0], fun j hj ↦ by simp [popStack] at hj,
        by simpa [popStack] using hlt_k, fun j hj ↦ by simp [popStack] at hj,
        fun j hj ↦ by simp [popStack] at hj, fun r hr ↦ ?_,
        fun _ _ hmem ↦ by simp [popStack] at hmem⟩
      simp only [popStack, List.head_cons]
      rcases eq_or_lt_of_le (Fin.zero_le r) with hr0 | hrpos
      · rw [hw0, ← hr0]; exact (cross2_self_ends _ _).ge
      · have h1 := hgap r (by simpa [hw0] using hrpos) hr
        simpa [hw0] using h1
    | cons u rest =>
      simp only [popStack]
      split_ifs with hpop
      · -- Pop `w` and recurse on `u :: rest`.
        have huw : u < w := hstrict 0 (by simp)
        have hwk : w < k := hlt_k w (by simp)
        have hgap' : ∀ r : Fin (T.m + 1), u < r → r < k →
            0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot k) (T.groundedKnot r) := by
          intro r hur hrk
          rcases lt_trichotomy r w with hrw | rfl | hwr
          · have h1 : 0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r) := by
              simpa using hlower 0 (by simp) r hrk
            have hid := cross2_id_left (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k)
              (T.groundedKnot r)
            simp only [Terrain.groundedKnot_zero_x] at hid
            have hwu_x : 0 < T.xs w - T.xs u := sub_pos.mpr (T.hxs huw)
            have hku_x : 0 < T.xs k - T.xs u := sub_pos.mpr (T.hxs (huw.trans hwk))
            have hru_x : 0 < T.xs r - T.xs u := sub_pos.mpr (T.hxs hur)
            nlinarith
          · rw [cross2_swap_bc]; linarith
          · have h1 : 0 ≤ cross2 (T.groundedKnot w) (T.groundedKnot k) (T.groundedKnot r) := by
              simpa using hgap r hwr hrk
            have hid := cross2_id_right (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k)
              (T.groundedKnot r)
            simp only [Terrain.groundedKnot_zero_x] at hid
            have hkw_x : 0 < T.xs k - T.xs w := sub_pos.mpr (T.hxs hwk)
            have hku_x : 0 < T.xs k - T.xs u := sub_pos.mpr (T.hxs (huw.trans hwk))
            have hkr_x : 0 < T.xs k - T.xs r := sub_pos.mpr (T.hxs hrk)
            nlinarith
        have hrec := ih (List.cons_ne_nil u rest) (by simpa using hlast0)
          (fun j hj ↦ hstrict (j + 1) (by simpa using hj))
          (fun x hx ↦ hlt_k x (List.mem_cons_of_mem w hx))
          (fun j hj ↦ hconv (j + 1) (by simpa using hj))
          (fun j hj r hr ↦ hlower (j + 1) (by simpa using hj) r hr)
          hgap'
        refine ⟨by have hlen := hrec.1; simp only [List.length_cons] at hlen ⊢; omega,
          hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1,
          hrec.2.2.2.2.2.1, hrec.2.2.2.2.2.2.1, fun a b hab ↦ ?_⟩
        simp only [List.mem_cons] at hab
        rcases hab with hpair | hrest
        · injection hpair with ha hb; subst ha hb
          exact ⟨huw, hwk, hpop, fun r hr ↦ hlower 0 (by simp) r hr⟩
        · exact hrec.2.2.2.2.2.2.2 a b hrest
      · -- Stop popping: `0 < cross2 (Q u) (Q w) (Q k)`.
        push Not at hpop
        have huw : u < w := hstrict 0 (by simp)
        have hwk : w < k := hlt_k w (by simp)
        -- `Q k` lies strictly above EVERY edge `(st[j+1], st[j])` on the stack!
        have hk_above : ∀ j, (hj : j + 1 < (w :: u :: rest).length) →
            0 < cross2 (T.groundedKnot ((w :: u :: rest)[j + 1]'hj))
              (T.groundedKnot ((w :: u :: rest)[j]'(by omega))) (T.groundedKnot k) := by
          intro j
          induction j with
          | zero => intro _; exact hpop
          | succ j ihj =>
            intro hj
            have hprev := ihj (by omega)
            have hc := hconv j hj
            have hba : (w :: u :: rest)[j + 2]'hj < (w :: u :: rest)[j + 1]'(by omega) :=
              hstrict (j + 1) hj
            have hcb : (w :: u :: rest)[j + 1]'(by omega) < (w :: u :: rest)[j]'(by omega) :=
              hstrict j (by omega)
            have hbk : (w :: u :: rest)[j + 1]'(by omega) < k :=
              hlt_k _ (List.getElem_mem _)
            have hid := cross2_id_convex
              (T.groundedKnot ((w :: u :: rest)[j + 2]'hj))
              (T.groundedKnot ((w :: u :: rest)[j + 1]'(by omega)))
              (T.groundedKnot ((w :: u :: rest)[j]'(by omega)))
              (T.groundedKnot k)
            simp only [Terrain.groundedKnot_zero_x] at hid
            have hx1 : 0 < T.xs ((w :: u :: rest)[j]'(by omega)) -
                T.xs ((w :: u :: rest)[j + 1]'(by omega)) := sub_pos.mpr (T.hxs hcb)
            have hx2 : 0 < T.xs k - T.xs ((w :: u :: rest)[j + 1]'(by omega)) :=
              sub_pos.mpr (T.hxs hbk)
            have hx3 : 0 < T.xs ((w :: u :: rest)[j + 1]'(by omega)) -
                T.xs ((w :: u :: rest)[j + 2]'hj) := sub_pos.mpr (T.hxs hba)
            nlinarith
        refine ⟨by simp, hlast0, hstrict, hlt_k, hconv, fun j hj r hr ↦ ?_, fun r hr ↦ ?_,
          fun _ _ hmem ↦ by simp at hmem⟩
        · rcases eq_or_lt_of_le hr with rfl | hrlt
          · exact (hk_above j hj).le
          · exact hlower j hj r hrlt
        · simp only [List.head_cons]
          rcases lt_trichotomy r w with hrw | rfl | hwr
          · have h1 : 0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r) := by
              simpa using hlower 0 (by simp) r hr
            have hid := cross2_id_before (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k)
              (T.groundedKnot r)
            simp only [Terrain.groundedKnot_zero_x] at hid
            have hwu_x : 0 < T.xs w - T.xs u := sub_pos.mpr (T.hxs huw)
            have hkw_x : 0 < T.xs k - T.xs w := sub_pos.mpr (T.hxs hwk)
            have hwr_x : 0 < T.xs w - T.xs r := sub_pos.mpr (T.hxs hrw)
            nlinarith
          · exact (cross2_self_ends _ _).ge
          · exact hgap r hwr hr

/-- Global soundness invariant of `runMonotoneStack T n hn` for `1 ≤ n ≤ T.m + 1`. -/
theorem runMonotoneStack_invariant (T : Terrain) :
    ∀ (n : ℕ) (hn : n ≤ T.m + 1), 1 ≤ n →
      let res := runMonotoneStack T n hn
      ∃ (hne : res.1 ≠ []),
        (res.1.getLast hne = 0) ∧
        (res.1.head hne = ⟨n - 1, by omega⟩) ∧
        (∀ j, (hj : j + 1 < res.1.length) → (res.1[j + 1]'hj) < (res.1[j]'(by omega))) ∧
        (∀ x ∈ res.1, x.val < n) ∧
        (∀ j, (hj : j + 2 < res.1.length) →
          0 < cross2 (T.groundedKnot (res.1[j + 2]'hj)) (T.groundedKnot (res.1[j + 1]'(by omega)))
            (T.groundedKnot (res.1[j]'(by omega)))) ∧
        (∀ j, (hj : j + 1 < res.1.length) → ∀ r : Fin (T.m + 1), r.val < n →
          0 ≤ cross2 (T.groundedKnot (res.1[j + 1]'hj)) (T.groundedKnot (res.1[j]'(by omega)))
            (T.groundedKnot r)) ∧
        (∀ (u w k : Fin (T.m + 1)), (u, w, k) ∈ res.2.1 →
          u < w ∧ w < k ∧ k.val < n ∧
          cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot k) ≤ 0 ∧
          ∀ r : Fin (T.m + 1), r < k →
            0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot w) (T.groundedKnot r)) ∧
        (∀ (u k : Fin (T.m + 1)), (u, k) ∈ res.2.2 →
          u < k ∧ k.val < n ∧
          ∀ r : Fin (T.m + 1), r < k →
            0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot k) (T.groundedKnot r)) := by
  intro n
  induction n with
  | zero => intro _ h1; omega
  | succ n' ih =>
    cases n' with
    | zero =>
      intro hn _
      refine ⟨List.cons_ne_nil _ _, rfl, rfl, fun j hj ↦ by simp [runMonotoneStack] at hj,
        fun x hx ↦ by
          simp only [runMonotoneStack, List.mem_singleton] at hx
          subst hx; exact Nat.zero_lt_one,
        fun j hj ↦ by simp [runMonotoneStack] at hj,
        fun j hj ↦ by simp [runMonotoneStack] at hj,
        fun _ _ _ hm ↦ by simp [runMonotoneStack] at hm,
        fun _ _ hm ↦ by simp [runMonotoneStack] at hm⟩
    | succ n'' =>
      intro hn _
      obtain ⟨hne_p, hlast_p, hhead_p, hstrict_p, hlt_p, hconv_p, hlower_p, hpops_p, hpush_p⟩ :=
        ih (by omega) (by omega)
      let k : Fin (T.m + 1) := ⟨n'' + 1, by omega⟩
      have hgap0 : ∀ r : Fin (T.m + 1),
          ((runMonotoneStack T (n'' + 1) (by omega)).1.head hne_p) < r → r < k →
          0 ≤ cross2 (T.groundedKnot ((runMonotoneStack T (n'' + 1) (by omega)).1.head hne_p))
            (T.groundedKnot k) (T.groundedKnot r) := by
        intro r h1 h2
        rw [hhead_p] at h1
        change n'' < r.val at h1
        change r.val < n'' + 1 at h2
        omega
      have hpop := popStack_invariant T k (runMonotoneStack T (n'' + 1) (by omega)).1 hne_p
        hlast_p hstrict_p (fun x hx ↦ by
          change x.val < n'' + 1; exact hlt_p x hx)
        hconv_p (fun j hj r hr ↦ hlower_p j hj r hr) hgap0
      set pop := popStack T k (runMonotoneStack T (n'' + 1) (by omega)).1
      have hpop_ne : pop.1 ≠ [] := popStack_fst_ne_nil T k _ hne_p
      refine ⟨List.cons_ne_nil _ _, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (k :: pop.1).getLast _ = 0
        rw [List.getLast_cons hpop_ne]
        exact hpop.2.1
      · intro j hj
        cases j with
        | zero =>
          simp only [runMonotoneStack, List.getElem_cons_succ, List.getElem_cons_zero]
          exact hpop.2.2.2.1 (pop.1[0]'(List.length_pos_iff.mpr hpop_ne)) (List.getElem_mem _)
        | succ j' =>
          simp only [runMonotoneStack, List.getElem_cons_succ]
          exact hpop.2.2.1 j' (by
            change j' + 1 + 1 < (k :: pop.1).length at hj
            rw [List.length_cons] at hj
            change j' + 1 < pop.1.length; omega)
      · intro x hx
        simp only [runMonotoneStack, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Nat.lt_succ_self _
        · exact Nat.lt_trans (hpop.2.2.2.1 x hx') (Nat.lt_succ_self _)
      · intro j hj
        cases j with
        | zero =>
          simp only [runMonotoneStack, List.getElem_cons_succ, List.getElem_cons_zero]
          -- `pop.1` has length ≥ 2, and `popStack` stopped so `0 < cross2 pop.1[1] pop.1[0] k`!
          have hlen2 : 1 < pop.1.length := by
            change 0 + 2 < (k :: pop.1).length at hj
            rw [List.length_cons] at hj; omega
          have hstop : ∀ st : List (Fin (T.m + 1)),
              ∀ a b rest, (popStack T k st).1 = a :: b :: rest →
                0 < cross2 (T.groundedKnot b) (T.groundedKnot a) (T.groundedKnot k) := by
            intro st
            induction st with
            | nil => intro _ _ _ h; simp [popStack] at h
            | cons w tl ihst =>
              cases tl with
              | nil => intro _ _ _ h; simp [popStack] at h
              | cons u tl' =>
                intro a b rest h
                simp only [popStack] at h
                split_ifs at h with hle
                · exact ihst a b rest h
                · injection h with h1 h2; injection h2 with h3 _
                  subst h1 h3; exact not_le.mp hle
          have h1 : ∃ a b rest, pop.1 = a :: b :: rest := by
            rcases hst : pop.1 with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp [hst] at hlen2
            · simp [hst] at hlen2
            · exact ⟨a, b, rest, rfl⟩
          obtain ⟨a, b, rest, hst⟩ := h1
          have ha : pop.1[0]'(by omega) = a := by simp [hst]
          have hb : pop.1[1]'hlen2 = b := by simp [hst]
          change (0 : ℝ) < cross2 (T.groundedKnot (pop.1[1]'hlen2))
            (T.groundedKnot (pop.1[0]'(by omega))) (T.groundedKnot k)
          rw [ha, hb]
          exact hstop _ _ _ _ hst
        | succ j' =>
          simp only [runMonotoneStack, List.getElem_cons_succ]
          exact hpop.2.2.2.2.1 j' (by
            change j' + 1 + 2 < (k :: pop.1).length at hj
            rw [List.length_cons] at hj
            change j' + 2 < pop.1.length; omega)
      · intro j hj r hr
        cases j with
        | zero =>
          simp only [runMonotoneStack, List.getElem_cons_succ, List.getElem_cons_zero]
          have hhead_eq : pop.1[0]'(by
              change 0 + 1 < (k :: pop.1).length at hj
              rw [List.length_cons] at hj; omega) = pop.1.head hpop_ne :=
            (List.head_eq_getElem_zero hpop_ne).symm
          rw [hhead_eq]
          have hrle : r ≤ k := Nat.le_of_lt_succ hr
          rcases eq_or_lt_of_le hrle with rfl | hrlt
          · exact (cross2_self_right _ _).ge
          · exact hpop.2.2.2.2.2.2.1 r hrlt
        | succ j' =>
          simp only [runMonotoneStack, List.getElem_cons_succ]
          exact hpop.2.2.2.2.2.1 j' (by
            change j' + 1 + 1 < (k :: pop.1).length at hj
            rw [List.length_cons] at hj
            change j' + 1 < pop.1.length; omega) r (Nat.le_of_lt_succ hr)
      · intro a b c habc
        simp only [runMonotoneStack, List.mem_append, List.mem_map] at habc
        rcases habc with ⟨⟨a', b'⟩, hmem, hEq⟩ | hold
        · rcases hEq with ⟨rfl, rfl, rfl⟩
          obtain ⟨hab, hbk, hle, hlow⟩ := hpop.2.2.2.2.2.2.2 a' b' hmem
          exact ⟨hab, hbk, Nat.lt_succ_self _, hle, hlow⟩
        · obtain ⟨hab, hbc, hcn, hle, hlow⟩ := hpops_p a b c hold
          exact ⟨hab, hbc, Nat.lt_trans hcn (Nat.lt_succ_self _), hle, hlow⟩
      · intro a c hac
        simp only [runMonotoneStack, List.mem_append] at hac
        rcases hac with hnew | hold
        · change (a, c) ∈ (match pop.1 with | u :: _ => [(u, k)] | [] => []) at hnew
          cases hst : pop.1 with
          | nil => exact (hpop_ne hst).elim
          | cons u rest =>
            simp only [hst, List.mem_singleton] at hnew
            injection hnew with h1 h2
            subst a; subst c
            have hpop1 : (popStack T k (runMonotoneStack T (n'' + 1) (by omega)).1).1 =
                u :: rest := hst
            refine ⟨hpop.2.2.2.1 u (by rw [hpop1]; exact List.mem_cons_self),
              Nat.lt_succ_self _, fun r hr ↦ ?_⟩
            have h1 := hpop.2.2.2.2.2.2.1 r hr
            have hhead : (popStack T k (runMonotoneStack T (n'' + 1) (by omega)).1).1.head hpop_ne =
                u := by
              simp [hpop1]
            rwa [hhead] at h1
        · obtain ⟨hac', hcn, hlow⟩ := hpush_p a c hold
          exact ⟨hac', Nat.lt_trans hcn (Nat.lt_succ_self _), hlow⟩

/-- **Exact completeness of the left-to-right monotone stack (`thm:diameteroft` / `L`)**:
for any two grounded knots `i₁ < i₂` forming a positive-slope supporting line such that every
knot `r < i₁` lies strictly above `line(Q i₁, Q i₂)` and every knot `i₁ < r ≤ lim` lies on or
above `line(Q i₁, Q i₂)` (with strict inequality for `i₂ < r ≤ lim`), the pair `(i₁, i₂)` is
pushed onto the stack at step `i₂ + 1` AND either:
1. `(i₁, i₂)` lies in `pushed_pairs` (covering `q = Q i₂`),
2. there is a first `k > i₂` with `cross2 (Q i₁) (Q i₂) (Q k) < 0` and `(i₁, i₂, k)` is emitted
   in `popped_triples` (capturing the exact exit edge `(k - 1, k)`), or
3. every `k > i₂` has `0 < cross2 (Q i₁) (Q i₂) (Q k)` and `(i₁, i₂)` remains an adjacent pair on
   the final stack (capturing exit on the right vertical wall `x = T.rightX`). -/
theorem monotoneStack_captures_pair (T : Terrain) {i₁ i₂ : Fin (T.m + 1)} (hi : i₁ < i₂)
    (hleft : ∀ r : Fin (T.m + 1), r < i₁ →
      0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r))
    (hmid : ∀ r : Fin (T.m + 1), i₁ < r → r < i₂ →
      0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r)) :
    let res := runMonotoneStack T (T.m + 1) (le_refl _)
    (i₁, i₂) ∈ res.2.2 ∧
    ((∃ k : Fin (T.m + 1), i₂ < k ∧
        cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) ≤ 0 ∧
        (∀ r : Fin (T.m + 1), i₂ < r → r < k →
          0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r)) ∧
        (i₁, i₂, k) ∈ res.2.1) ∨
     ((∀ r : Fin (T.m + 1), i₂ < r →
        0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r)) ∧
      ∃ j, ∃ hj : j + 1 < res.1.length, res.1[j + 1]'hj = i₁ ∧ res.1[j]'(by omega) = i₂)) := by
  -- Helper: any element `x` in `st` with `i₁ ∈ st` cannot be popped by `k` if `x = i₁` and
  -- `0 ≤ cross2 (Q i₁) (Q i₂) (Q k)` (for `i₁ < k`).
  have hpop_preserves_i1 : ∀ (k : Fin (T.m + 1)) (st : List (Fin (T.m + 1))),
      i₁ < k → 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) →
      (∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega))) →
      i₁ ∈ st → i₁ ∈ (popStack T k st).1 := by
    intro k st hik hck hstr hmem
    induction st with
    | nil => simp at hmem
    | cons w tl ih =>
      cases tl with
      | nil => simpa [popStack] using hmem
      | cons u rest =>
        simp only [popStack]
        split_ifs with hpop
        · by_cases hw : w = i₁
          · exfalso
            subst w
            have hui : u < i₁ := hstr 0 (by simp)
            have h1 := hleft u hui
            have hid := cross2_id_pivot (T.groundedKnot u) (T.groundedKnot i₁)
              (T.groundedKnot i₂) (T.groundedKnot k)
            simp only [Terrain.groundedKnot_zero_x] at hid
            have h21 : 0 < T.xs i₂ - T.xs i₁ := sub_pos.mpr (T.hxs hi)
            have hiu : 0 < T.xs i₁ - T.xs u := sub_pos.mpr (T.hxs hui)
            have hki : 0 < T.xs k - T.xs i₁ := sub_pos.mpr (T.hxs hik)
            nlinarith
          · exact ih (fun j hj ↦ hstr (j + 1) (by simpa using hj))
              ((List.mem_cons.mp hmem).resolve_left (Ne.symm hw))
        · exact hmem
  -- Step 1: `i₁ ∈ (runMonotoneStack T n hn).1` for all `i₁.val + 1 ≤ n ≤ i₂.val + 1`.
  have hi1_in : ∀ (n : ℕ) (hn : n ≤ T.m + 1), i₁.val + 1 ≤ n → n ≤ i₂.val + 1 →
      i₁ ∈ (runMonotoneStack T n hn).1 := by
    intro n
    induction n with
    | zero => intro _ h1 _; omega
    | succ n' ih =>
      intro hn hlo hhi
      by_cases hbase : n' = i₁.val
      · obtain ⟨hne, _, hhead, _⟩ := runMonotoneStack_invariant T (n' + 1) hn (by omega)
        have hEq : (⟨n' + 1 - 1, by have := i₁.isLt; omega⟩ : Fin (T.m + 1)) = i₁ :=
          Fin.ext (by simp [hbase])
        rw [← hEq, ← hhead]
        exact List.head_mem hne
      · have hn'_ge : i₁.val + 1 ≤ n' := by omega
        cases n' with
        | zero => omega
        | succ n'' =>
          have hmem_prev := ih (by omega) hn'_ge (by omega)
          obtain ⟨_, _, _, hstr_p, _⟩ :=
            runMonotoneStack_invariant T (n'' + 1) (by omega) (by omega)
          let k : Fin (T.m + 1) := ⟨n'' + 1, by omega⟩
          have hik : i₁ < k := Fin.mk_lt_mk.mpr (by omega)
          have hck : 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) := by
            rcases eq_or_lt_of_le (show k ≤ i₂ from Fin.mk_le_mk.mpr (by omega)) with hk_eq | hlt
            · rw [hk_eq]; exact (cross2_self_right _ _).ge
            · exact hmid k hik hlt
          simp only [runMonotoneStack]
          exact List.mem_cons_of_mem k (hpop_preserves_i1 k _ hik hck hstr_p hmem_prev)
  -- Step 2: At step `n = i₂.val + 1`, `popStack` reduces the top of stack right down to `i₁`, so
  -- `(i₁, i₂)` is pushed and becomes the top adjacent pair `(st[1] = i₁, st[0] = i₂)`!
  have hi2_top : ∃ rest,
      (runMonotoneStack T (i₂.val + 1) (by omega)).1 = i₂ :: i₁ :: rest ∧
      (i₁, i₂) ∈ (runMonotoneStack T (i₂.val + 1) (by omega)).2.2 := by
    have hi2_pos : 1 ≤ i₂.val := by have : i₁.val < i₂.val := hi; omega
    obtain ⟨n'', hn''⟩ : ∃ n'', i₂.val = n'' + 1 := ⟨i₂.val - 1, by omega⟩
    have hn_eq : i₂.val + 1 = n'' + 2 := by omega
    have hi2_fin : (⟨n'' + 1, by have := i₂.isLt; omega⟩ : Fin (T.m + 1)) = i₂ :=
      Fin.ext (by simp [hn''])
    have hi1_mem_prev : i₁ ∈ (runMonotoneStack T (n'' + 1) (by omega)).1 :=
      hi1_in (n'' + 1) (by omega) (by have : i₁.val < i₂.val := hi; omega) (by omega)
    obtain ⟨hne_p, hlast_p, hhead_p, hstr_p, hlt_p, hconv_p, hlow_p, _, _⟩ :=
      runMonotoneStack_invariant T (n'' + 1) (by omega) (by omega)
    set pop := popStack T i₂ (runMonotoneStack T (n'' + 1) (by omega)).1
    have hi1_pop : i₁ ∈ pop.1 :=
      hpop_preserves_i1 i₂ _ hi (cross2_self_right _ _).ge hstr_p hi1_mem_prev
    have hpop_ne : pop.1 ≠ [] := popStack_fst_ne_nil T i₂ _ hne_p
    have hpop_inv := popStack_invariant T i₂ _ hne_p hlast_p hstr_p
      (fun x hx ↦ by change x.val < i₂.val; rw [hn'']; exact hlt_p x hx)
      hconv_p (fun j hj r hr ↦ hlow_p j hj r (by rw [← hn'']; exact hr))
      (fun r h1 h2 ↦ by
        rw [hhead_p] at h1; change n'' < r.val at h1; change r.val < i₂.val at h2; omega)
    cases hst : pop.1 with
    | nil => exact (hpop_ne hst).elim
    | cons u rest =>
      have hpop1_eq : (popStack T i₂ (runMonotoneStack T (n'' + 1) (by omega)).1).1 = u :: rest :=
        hst
      have hu_eq : u = i₁ := by
        by_contra hne
        have hi1_rest : i₁ ∈ rest := (List.mem_cons.mp (hst ▸ hi1_pop)).resolve_left (Ne.symm hne)
        -- Since `pop.1` is strictly decreasing and `i₁ ∈ rest`, we have `i₁ < u < i₂`.
        have hu_lt : u < i₂ := hpop_inv.2.2.2.1 u (by rw [hpop1_eq]; exact List.mem_cons_self)
        have hi1_lt_u : i₁ < u := by
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hi1_rest
          have hdec : ∀ d, (hd : d < pop.1.length) → d ≠ 0 → pop.1[d]'hd < pop.1[0]'(by omega) := by
            intro d
            induction d with
            | zero => intro _ h0; exact (h0 rfl).elim
            | succ d' ihd =>
              intro hd _
              cases d' with
              | zero => exact hpop_inv.2.2.1 0 hd
              | succ d'' =>
                exact (hpop_inv.2.2.1 (d'' + 1) hd).trans (ihd (by omega) (Nat.succ_ne_zero _))
          have := hdec (j + 1) (by simp [hst]; omega) (Nat.succ_ne_zero _)
          simpa [hst, hget] using this
        cases hrest : rest with
        | nil => simp [hrest] at hi1_rest
        | cons b rest' =>
          have hpop1_eq2 :
              (popStack T i₂ (runMonotoneStack T (n'' + 1) (by omega)).1).1 = u :: b :: rest' := by
            rw [hpop1_eq, hrest]
          have hstop : ∀ st' : List (Fin (T.m + 1)),
              (popStack T i₂ st').1 = u :: b :: rest' →
                0 < cross2 (T.groundedKnot b) (T.groundedKnot u) (T.groundedKnot i₂) := by
            intro st'
            induction st' with
            | nil => intro h; simp [popStack] at h
            | cons w tl ihst =>
              cases tl with
              | nil => intro h; simp [popStack] at h
              | cons u' tl' =>
                intro h; simp only [popStack] at h
                split_ifs at h with hle
                · exact ihst h
                · injection h with h1 h2; injection h2 with h3 _
                  subst h1 h3; exact not_le.mp hle
          have hpos_bui := hstop _ hpop1_eq2
          have hbu : b < u := by
            have h1 := hpop_inv.2.2.1 0 (by rw [hpop1_eq2]; simp)
            simpa [hpop1_eq2] using h1
          have hi1_le_b : i₁ ≤ b := by
            simp only [hrest, List.mem_cons] at hi1_rest
            rcases hi1_rest with rfl | hmem'
            · exact le_refl _
            · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem'
              have hdec : ∀ d, (hd : d + 2 < pop.1.length) →
                  pop.1[d + 2]'hd < pop.1[1]'(by omega) := by
                intro d
                induction d with
                | zero => intro hd; exact hpop_inv.2.2.1 1 hd
                | succ d' ihd => intro hd; exact (hpop_inv.2.2.1 (d' + 2) hd).trans (ihd (by omega))
              have := hdec j (by simp [hst, hrest]; omega)
              simpa [hst, hrest, hget] using this.le
          have hcu : 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot u) :=
            hmid u hi1_lt_u hu_lt
          have hcu' : 0 ≤ cross2 (T.groundedKnot u) (T.groundedKnot i₂) (T.groundedKnot i₁) := by
            have h1 := hpop_inv.2.2.2.2.2.2.1 i₁ hi
            have hhead : (popStack T i₂ (runMonotoneStack T (n'' + 1) (by omega)).1).1.head
                hpop_ne = u := by
              simp [hpop1_eq]
            rwa [hhead] at h1
          have hcu0 : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot u) = 0 := by
            have hsym : cross2 (T.groundedKnot u) (T.groundedKnot i₂) (T.groundedKnot i₁) =
                -cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot u) := by
              simp only [cross2_eq_det]; ring
            linarith
          have hcb : 0 ≤ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot b) := by
            rcases eq_or_lt_of_le hi1_le_b with rfl | hlt
            · exact (cross2_self_ends _ _).ge
            · exact hmid b hlt (hbu.trans hu_lt)
          have hid2 : (T.xs i₂ - T.xs i₁) *
              cross2 (T.groundedKnot b) (T.groundedKnot u) (T.groundedKnot i₂) =
              (T.xs i₂ - T.xs u) *
                cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot b) -
              (T.xs i₂ - T.xs b) *
                cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot u) := by
            simp only [cross2_eq_det, Terrain.groundedKnot_zero_x]; ring
          have hlow_i1 : 0 ≤ cross2 (T.groundedKnot b) (T.groundedKnot u) (T.groundedKnot i₁) := by
            have h1 := hpop_inv.2.2.2.2.2.1 0 (by rw [hpop1_eq2]; simp) i₁ hi.le
            simpa [hpop1_eq2] using h1
          have hid3 : (T.xs i₂ - T.xs i₁) *
              cross2 (T.groundedKnot b) (T.groundedKnot u) (T.groundedKnot i₁) =
              -(T.xs u - T.xs i₁) *
                cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot b) +
              (T.xs b - T.xs i₁) *
                cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot u) := by
            simp only [cross2_eq_det, Terrain.groundedKnot_zero_x]; ring
          have h21 : 0 < T.xs i₂ - T.xs i₁ := sub_pos.mpr (T.hxs hi)
          have hu1 : 0 < T.xs u - T.xs i₁ := sub_pos.mpr (T.hxs hi1_lt_u)
          rw [hcu0, mul_zero, add_zero] at hid3
          have hcb0 : cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot b) = 0 := by
            nlinarith
          rw [hcu0, hcb0, mul_zero, mul_zero, sub_zero] at hid2
          have : cross2 (T.groundedKnot b) (T.groundedKnot u) (T.groundedKnot i₂) = 0 := by
            nlinarith
          linarith
      subst hu_eq
      refine ⟨rest, ?_, ?_⟩
      · have hrun : runMonotoneStack T (i₂.val + 1) (by omega) =
            runMonotoneStack T (n'' + 2) (by omega) := by
          congr 1
        rw [hrun]
        simp only [runMonotoneStack]
        rw [hi2_fin, hpop1_eq]
      · have hrun : runMonotoneStack T (i₂.val + 1) (by omega) =
            runMonotoneStack T (n'' + 2) (by omega) := by
          congr 1
        rw [hrun]
        simp only [runMonotoneStack]
        rw [hi2_fin, hpop1_eq]
        simp
  -- Step 3: Monotonicity of `pushed_pairs` and `popped_triples` across remaining steps `n ≥ i₂.val
  -- + 1`,
  -- and tracking adjacent pair `(i₁, i₂)` until either popped by the first `k > i₂` with
  -- `cross2 i₁ i₂ k ≤ 0` or surviving to the final stack!
  have hmono_push : ∀ (n₁ n₂ : ℕ) (h1 : n₁ ≤ T.m + 1) (h2 : n₂ ≤ T.m + 1), n₁ ≤ n₂ →
      ∀ p, p ∈ (runMonotoneStack T n₁ h1).2.2 → p ∈ (runMonotoneStack T n₂ h2).2.2 := by
    intro n₁ n₂ h1 h2 hle p hp
    induction hle with
    | refl => exact hp
    | @step m hm ih =>
      have hp' := ih (by omega)
      cases m with
      | zero => simp [runMonotoneStack] at hp'
      | succ m' =>
        simp only [runMonotoneStack, List.mem_append]
        exact Or.inr hp'
  have hmono_pop : ∀ (n₁ n₂ : ℕ) (h1 : n₁ ≤ T.m + 1) (h2 : n₂ ≤ T.m + 1), n₁ ≤ n₂ →
      ∀ p, p ∈ (runMonotoneStack T n₁ h1).2.1 → p ∈ (runMonotoneStack T n₂ h2).2.1 := by
    intro n₁ n₂ h1 h2 hle p hp
    induction hle with
    | refl => exact hp
    | @step m hm ih =>
      have hp' := ih (by omega)
      cases m with
      | zero => simp [runMonotoneStack] at hp'
      | succ m' =>
        simp only [runMonotoneStack, List.mem_append]
        exact Or.inr hp'
  obtain ⟨rest0, hst0, hpush0⟩ := hi2_top
  refine ⟨hmono_push (i₂.val + 1) (T.m + 1) (by omega) (le_refl _) (by omega) (i₁, i₂) hpush0, ?_⟩
  -- Helper: if `(i₁, i₂)` is adjacent in `st` (i.e., `st = pref ++ i₂ :: i₁ :: suff`) and
  -- `0 < cross2 i₁ i₂ k`, then `(i₁, i₂)` stays adjacent in `(popStack T k st).1`!
  -- And if `cross2 i₁ i₂ k ≤ 0` and every element of `pref` lies strictly above `i₁–i₂` (or is
  -- popped first), then `(i₁, i₂) ∈ (popStack T k st).2`!
  have hpop_keep_adj : ∀ (k : Fin (T.m + 1)) (pref suff : List (Fin (T.m + 1))),
      0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) →
      ∃ pref', (popStack T k (pref ++ i₂ :: i₁ :: suff)).1 = pref' ++ i₂ :: i₁ :: suff := by
    intro k pref suff hpos
    induction pref with
    | nil =>
      refine ⟨[], ?_⟩
      simp only [List.nil_append, popStack]
      have hnot : ¬ cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) ≤ 0 :=
        not_le.mpr hpos
      simp [hnot]
    | cons a tl ih =>
      cases tl with
      | nil =>
        by_cases hle : cross2 (T.groundedKnot i₂) (T.groundedKnot a) (T.groundedKnot k) ≤ 0
        · simp only [List.cons_append, List.nil_append, popStack, hle, ↓reduceIte]
          rw [← List.nil_append (i₂ :: i₁ :: suff)]
          exact ih
        · refine ⟨[a], ?_⟩
          simp only [List.cons_append, List.nil_append, popStack, hle, ↓reduceIte]
      | cons b tl' =>
        by_cases hle : cross2 (T.groundedKnot b) (T.groundedKnot a) (T.groundedKnot k) ≤ 0
        · simp only [List.cons_append, popStack, hle, ↓reduceIte]
          exact ih
        · refine ⟨a :: b :: tl', ?_⟩
          simp only [List.cons_append, popStack, hle, ↓reduceIte]
  have hpop_emit_adj : ∀ (k : Fin (T.m + 1)) (pref suff : List (Fin (T.m + 1))),
      i₂ < k →
      cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) ≤ 0 →
      (∀ j, (hj : j + 1 < (pref ++ i₂ :: i₁ :: suff).length) →
        ((pref ++ i₂ :: i₁ :: suff)[j + 1]'hj) < ((pref ++ i₂ :: i₁ :: suff)[j]'(by omega))) →
      (∀ x ∈ pref, x < k) →
      (∀ j, (hj : j + 2 < (pref ++ i₂ :: i₁ :: suff).length) →
        0 < cross2 (T.groundedKnot ((pref ++ i₂ :: i₁ :: suff)[j + 2]'hj))
          (T.groundedKnot ((pref ++ i₂ :: i₁ :: suff)[j + 1]'(by omega)))
          (T.groundedKnot ((pref ++ i₂ :: i₁ :: suff)[j]'(by omega)))) →
      (i₁, i₂) ∈ (popStack T k (pref ++ i₂ :: i₁ :: suff)).2 := by
    intro k pref suff hk hle hstr hlt hconv
    induction pref with
    | nil =>
      simp [List.nil_append, popStack, hle]
    | cons a tl ih =>
      have htop_pop : ∀ (b : Fin (T.m + 1)) (tail' : List (Fin (T.m + 1))),
          tl ++ i₂ :: i₁ :: suff = b :: tail' →
          cross2 (T.groundedKnot b) (T.groundedKnot a) (T.groundedKnot k) ≤ 0 := by
        intro b tail' htl
        let st := (a :: tl) ++ i₂ :: i₁ :: suff
        have hstep_down : ∀ d, (hd : d ≤ (a :: tl).length) →
            cross2 (T.groundedKnot (st[(a :: tl).length - d + 1]'(by simp [st]; omega)))
              (T.groundedKnot (st[(a :: tl).length - d]'(by simp [st]; omega)))
              (T.groundedKnot k) ≤ 0 := by
          intro d
          induction d with
          | zero =>
            intro _
            simp only [Nat.sub_zero]
            have h1 : st[(a :: tl).length + 1]'(by simp [st]) = i₁ := by
              simp [st, List.getElem_append_right]
            have h2 : st[(a :: tl).length]'(by simp [st]) = i₂ := by
              simp [st, List.getElem_append_right]
            rw [h1, h2]; exact hle
          | succ d' ihd =>
            intro hd
            have hprev := ihd (by omega)
            let p := (a :: tl).length - (d' + 1)
            have hp_eq : (a :: tl).length - d' = p + 1 := by omega
            have hst_len : st.length = (a :: tl).length + (i₂ :: i₁ :: suff).length :=
              List.length_append
            have hc := hconv p (by simp [p]; omega)
            have hba : st[p + 2]'(by simp [hst_len, p]; omega) <
                st[p + 1]'(by simp [hst_len, p]; omega) :=
              hstr (p + 1) (by simp [p]; omega)
            have hcb : st[p + 1]'(by simp [hst_len, p]; omega) <
                st[p]'(by simp [hst_len, p]; omega) :=
              hstr p (by simp [p]; omega)
            have hck_lt : st[p]'(by simp [hst_len, p]; omega) < k := by
              have hmem_p : st[p]'(by simp [hst_len, p]; omega) ∈ a :: tl := by
                have hp_lt : p < (a :: tl).length := by omega
                have hget : st[p]'(by simp [hst_len, p]; omega) = (a :: tl)[p]'hp_lt :=
                  List.getElem_append_left hp_lt
                rw [hget]; exact List.getElem_mem _
              exact hlt _ hmem_p
            have hid := cross2_id_convex
              (T.groundedKnot (st[p + 2]'(by simp [hst_len, p]; omega)))
              (T.groundedKnot (st[p + 1]'(by simp [hst_len, p]; omega)))
              (T.groundedKnot (st[p]'(by simp [hst_len, p]; omega)))
              (T.groundedKnot k)
            simp only [Terrain.groundedKnot_zero_x] at hid
            have hx1 : 0 < T.xs (st[p]'(by simp [hst_len, p]; omega)) -
                T.xs (st[p + 1]'(by simp [hst_len, p]; omega)) := sub_pos.mpr (T.hxs hcb)
            have hx2 : 0 < T.xs k - T.xs (st[p + 1]'(by simp [hst_len, p]; omega)) :=
              sub_pos.mpr (T.hxs (hcb.trans hck_lt))
            have hx3 : 0 < T.xs (st[p + 1]'(by simp [hst_len, p]; omega)) -
                T.xs (st[p + 2]'(by simp [hst_len, p]; omega)) := sub_pos.mpr (T.hxs hba)
            have hprev' : cross2 (T.groundedKnot (st[p + 2]'(by simp [hst_len, p]; omega)))
                (T.groundedKnot (st[p + 1]'(by simp [hst_len, p]; omega)))
                (T.groundedKnot k) ≤ 0 := by
              have hg1 : st[p + 2]'(by simp [hst_len, p]; omega) =
                  st[(a :: tl).length - d' + 1]'(by simp [st]; omega) := by
                congr 1; omega
              have hg2 : st[p + 1]'(by simp [hst_len, p]; omega) =
                  st[(a :: tl).length - d']'(by simp [st]; omega) := by
                congr 1; omega
              rw [hg1, hg2]; exact hprev
            nlinarith
        have h0 := hstep_down (a :: tl).length (le_refl _)
        have h1 : st[1]'(by simp [st]) = b := by
          have : st = a :: b :: tail' := by simp [st, htl]
          simp [this]
        have h2 : st[0]'(by simp [st]) = a := rfl
        simpa [h1, h2] using h0
      cases tl with
      | nil =>
        have hle_top := htop_pop i₂ (i₁ :: suff) rfl
        simp only [List.cons_append, List.nil_append, popStack, hle_top, ↓reduceIte,
          List.mem_cons]
        right
        exact ih (fun j hj ↦ hstr (j + 1) (by simpa using hj))
          (fun _ hx ↦ by simp at hx)
          (fun j hj ↦ hconv (j + 1) (by simpa using hj))
      | cons b tl' =>
        have hle_top := htop_pop b (tl' ++ i₂ :: i₁ :: suff) rfl
        simp only [List.cons_append, popStack, hle_top, ↓reduceIte, List.mem_cons]
        right
        exact ih (fun j hj ↦ hstr (j + 1) (by simpa using hj))
          (fun x hx ↦ hlt x (List.mem_cons_of_mem a hx))
          (fun j hj ↦ hconv (j + 1) (by simpa using hj))
  -- Now split on whether ANY `r > i₂` has `cross2 (Q i₁) (Q i₂) (Q r) ≤ 0`!
  have hadj_while : ∀ (n : ℕ) (hn : n ≤ T.m + 1), i₂.val + 1 ≤ n →
      (∀ r : Fin (T.m + 1), i₂ < r → r.val < n →
        0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r)) →
      ∃ pref suff, (runMonotoneStack T n hn).1 = pref ++ i₂ :: i₁ :: suff := by
    intro n
    induction n with
    | zero => intro _ h1 _; omega
    | succ n' ih =>
      intro hn hlo hall
      by_cases hbase : n' = i₂.val
      · subst hbase
        exact ⟨[], rest0, hst0⟩
      · cases n' with
        | zero => omega
        | succ n'' =>
          obtain ⟨pref, suff, hst_p⟩ := ih (by omega) (by omega)
            (fun r hr1 hr2 ↦ hall r hr1 (Nat.lt_trans hr2 (Nat.lt_succ_self _)))
          let k : Fin (T.m + 1) := ⟨n'' + 1, by omega⟩
          have hk_pos : 0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot k) :=
            hall k (Fin.mk_lt_mk.mpr (by omega)) (Nat.lt_succ_self _)
          obtain ⟨pref', hpop'⟩ := hpop_keep_adj k pref suff hk_pos
          refine ⟨k :: pref', suff, ?_⟩
          simp only [runMonotoneStack]
          rw [hst_p, hpop']
          rfl
  by_cases hex : ∃ r : Fin (T.m + 1), i₂ < r ∧
      cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) ≤ 0
  · left
    -- Pick the smallest `k` with `i₂ < k` and `cross2 i₁ i₂ k ≤ 0`.
    let S : Finset (Fin (T.m + 1)) :=
      Finset.univ.filter fun r ↦ i₂ < r ∧
        cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) ≤ 0
    have hSne : S.Nonempty := by
      obtain ⟨r, hr1, hr2⟩ := hex
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, hr2⟩⟩
    let k := S.min' hSne
    have hk_mem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hk_min : ∀ r : Fin (T.m + 1), i₂ < r → r < k →
        0 < cross2 (T.groundedKnot i₁) (T.groundedKnot i₂) (T.groundedKnot r) := by
      intro r hr1 hr2
      by_contra hle; push Not at hle
      have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, hle⟩
      exact not_le.mpr hr2 (Finset.min'_le S r hrS)
    have hk_pos : 1 ≤ k.val := by have : i₂.val < k.val := hk_mem.2.1; omega
    obtain ⟨n'', hn''⟩ : ∃ n'', k.val = n'' + 1 := ⟨k.val - 1, by omega⟩
    have hn''_lt : n'' + 2 ≤ T.m + 1 := by have := k.isLt; omega
    obtain ⟨pref, suff, hst_p⟩ := hadj_while (n'' + 1) (by omega)
      (by have : i₂.val < k.val := hk_mem.2.1; omega)
      (fun r hr1 hr2 ↦ hk_min r hr1 (show r.val < k.val by omega))
    obtain ⟨_, _, _, hstr_p, hlt_p, hconv_p, _, _, _⟩ :=
      runMonotoneStack_invariant T (n'' + 1) (by omega) (by omega)
    have hstr_eq : ∀ j, (hj : j + 1 < (pref ++ i₂ :: i₁ :: suff).length) →
        ((pref ++ i₂ :: i₁ :: suff)[j + 1]'hj) <
          ((pref ++ i₂ :: i₁ :: suff)[j]'(by omega)) := by
      intro j hj
      have hj' : j + 1 < (runMonotoneStack T (n'' + 1) (by omega)).1.length := by
        rw [hst_p]; exact hj
      have h := hstr_p j hj'
      have h1 : (runMonotoneStack T (n'' + 1) (by omega)).1[j + 1]'hj' =
          (pref ++ i₂ :: i₁ :: suff)[j + 1]'hj := by simp [hst_p]
      have h2 : (runMonotoneStack T (n'' + 1) (by omega)).1[j]'(by omega) =
          (pref ++ i₂ :: i₁ :: suff)[j]'(by omega) := by simp [hst_p]
      rwa [h1, h2] at h
    have hconv_eq : ∀ j, (hj : j + 2 < (pref ++ i₂ :: i₁ :: suff).length) →
        0 < cross2 (T.groundedKnot ((pref ++ i₂ :: i₁ :: suff)[j + 2]'hj))
          (T.groundedKnot ((pref ++ i₂ :: i₁ :: suff)[j + 1]'(by omega)))
          (T.groundedKnot ((pref ++ i₂ :: i₁ :: suff)[j]'(by omega))) := by
      intro j hj
      have hj' : j + 2 < (runMonotoneStack T (n'' + 1) (by omega)).1.length := by
        rw [hst_p]; exact hj
      have h := hconv_p j hj'
      have h1 : (runMonotoneStack T (n'' + 1) (by omega)).1[j + 2]'hj' =
          (pref ++ i₂ :: i₁ :: suff)[j + 2]'hj := by simp [hst_p]
      have h2 : (runMonotoneStack T (n'' + 1) (by omega)).1[j + 1]'(by omega) =
          (pref ++ i₂ :: i₁ :: suff)[j + 1]'(by omega) := by simp [hst_p]
      have h3 : (runMonotoneStack T (n'' + 1) (by omega)).1[j]'(by omega) =
          (pref ++ i₂ :: i₁ :: suff)[j]'(by omega) := by simp [hst_p]
      rwa [h1, h2, h3] at h
    have hemit := hpop_emit_adj k pref suff hk_mem.2.1 hk_mem.2.2
      hstr_eq
      (fun x hx ↦ by
        change x.val < k.val; rw [hn'']
        exact hlt_p x (hst_p.symm ▸ List.mem_append_left _ hx))
      hconv_eq
    have hmem_k : (i₁, i₂, k) ∈ (runMonotoneStack T (n'' + 2) hn''_lt).2.1 := by
      simp only [runMonotoneStack, List.mem_append, List.mem_map]
      left
      refine ⟨(i₁, i₂), ?_, ?_⟩
      · have hk_fin : (⟨n'' + 1, by omega⟩ : Fin (T.m + 1)) = k := Fin.ext (by simp [hn''])
        rw [hk_fin, hst_p]; exact hemit
      · simp [Fin.ext_iff, hn'']
    exact ⟨k, hk_mem.2.1, hk_mem.2.2, hk_min,
      hmono_pop (n'' + 2) (T.m + 1) hn''_lt (le_refl _) hn''_lt (i₁, i₂, k) hmem_k⟩
  · right
    push Not at hex
    obtain ⟨pref, suff, hst_fin⟩ := hadj_while (T.m + 1) (le_refl _) (by omega)
      (fun r hr _ ↦ hex r hr)
    refine ⟨hex, pref.length, by rw [hst_fin]; simp, ?_, ?_⟩
    · simp [hst_fin, List.getElem_append_right]
    · simp [hst_fin, List.getElem_append_right]

end Papers.arxiv_2206_02396
