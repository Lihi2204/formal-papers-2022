module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ArithCost
public import Papers.arxiv_2204_13143.EightApprox

/-!
# Real-RAM Polynomial Operation Count and Theorem 4 (`arXiv:2204.13143`)

Provides an explicit Real-RAM arithmetic cost model `ArithResult` counting every real arithmetic
operation (`+`, `-`, `*`, `/`, negation) and order/equality comparison (`<`, `≤`, `=`, `min`,
`max`), instruments the 8-approximation algorithm `eightApproxChains` into `eightApproxChainsCost`,
proves exact output agreement `(eightApproxChainsCost C).val = eightApproxChains C`, establishes
the polynomial Real-RAM operation bound `(eightApproxChainsCost C).ops ≤ 2000 * (n + 2) ^ 6`, and
packages **Theorem 4** (`eight_approx_point_guarding`, `main.tex:269-271`).

## Main definitions

* `Papers.arxiv_2204_13143.ArithResult`: value paired with exact Real-RAM arithmetic op count.
* `Papers.arxiv_2204_13143.eightApproxChainsCost`: instrumented Real-RAM 8-approximation.

## Main results

* `Papers.arxiv_2204_13143.eightApproxChainsCost_val`
* `Papers.arxiv_2204_13143.eightApproxChainsCost_ops_le`
* `Papers.arxiv_2204_13143.eight_approx_point_guarding` (Theorem 4)
-/

public section

namespace Papers.arxiv_2204_13143

/-! ### Real-RAM Arithmetic Cost Monad and List Combinators -/
open ArithResult

/-- Instrumented `edgeUpperLimit`. -/
noncomputable def edgeUpperLimitCost (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) (t : ℝ) :
    ArithResult ℝ :=
  seq (rLe t xp) fun hle ↦
  if hle then evalPLCost C.ceil xp
  else
    seq (edgeSlopeCost a b) fun m ↦
    seq (edgeInterceptCost a b) fun c ↦
    seq (evalPLCost C.ceil xp) fun init ↦
    foldl (fun acc u ↦
      seq (rLt xp u.1) fun h1 ↦
      seq (rLe u.1 a.1) fun h2 ↦
      if h1 && h2 then
        seq (rEq u.1 a.1) fun heq ↦
        if heq then
          seq (rMul m xp) fun mxp ↦
          seq (rAdd mxp c) fun y0 ↦
          rMin acc y0
        else
          seq (rMul m t) fun mt ↦
          seq (rAdd mt c) fun yt ↦
          seq (rayHeightAtCost xp (t, yt) u) fun rh ↦
          rMin acc rh
      else ret acc) C.ceil init

private theorem edgeUpperLimitCost_val (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) (t : ℝ) :
    (edgeUpperLimitCost C xp a b t).val = edgeUpperLimit C xp a b t := by
  unfold edgeUpperLimitCost; rw [edgeUpperLimit_eq]
  simp only [seq_val, val_ite, rLe_val, evalPLCost_val, edgeSlopeCost_val, edgeInterceptCost_val,
    foldl_val, decide_eq_true_eq]
  split_ifs
  · rfl
  · congr 1; funext acc u
    simp only [seq_val, val_ite, rLt_val, rEq_val, rMul_val, rAdd_val, rMin_val,
      ret_val, rayHeightAtCost_val, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> rfl

private theorem edgeUpperLimitCost_ops_le (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) (t : ℝ) :
    (edgeUpperLimitCost C xp a b t).ops ≤ 22 * (C.floor.length + C.ceil.length) := by
  set V := C.floor.length + C.ceil.length
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold edgeUpperLimitCost
  simp only [seq_ops, ops_ite, rLe_ops, edgeSlopeCost_ops, edgeInterceptCost_ops]
  split_ifs
  · have := evalPLCost_ops_le C.ceil xp; omega
  · have hstep : ∀ {x y : ℕ}, x ≤ 7 * C.ceil.length → y ≤ C.ceil.length * 12 →
        1 + (3 + (5 + (x + y))) ≤ 22 * V := by omega
    refine hstep (evalPLCost_ops_le C.ceil xp) (foldl_ops_le _ _ _ fun acc u _ ↦ ?_)
    simp only [seq_ops, ops_ite, rLt_ops, rLe_ops, rEq_ops, rMul_ops, rAdd_ops, rMin_ops,
      ret_ops, rayHeightAtCost_ops]
    split_ifs <;> omega

/-- Instrumented `edgeSplitPoints`. -/
noncomputable def edgeSplitPointsCost (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) : ArithResult (List ℝ) :=
  seq (rMax xp a.1) fun x0 ↦
  seq (edgeSlopeCost a b) fun m ↦
  seq (edgeInterceptCost a b) fun c ↦
  seq (flatMapList (fun g ↦
    seq (guardEdgeIntervalCost C g a b) fun iv ↦ ret [iv.1, iv.2]) S) fun ivPts ↦
  let flPts := C.floor.map Prod.fst
  seq (flatMapList (fun v ↦
    mapList (fun u ↦ lineCrossEdgeXCost v u m c) C.ceil) C.floor) fun crossVU ↦
  seq (evalPLCost C.ceil xp) fun yC ↦
  seq (mapList (fun v ↦ lineCrossEdgeXCost v (xp, yC) m c) C.floor) fun crossVC ↦
  seq (evalPLCost C.floor xp) fun yF ↦
  seq (mapList (fun u ↦ lineCrossEdgeXCost (xp, yF) u m c) C.ceil) fun crossFU ↦
  seq (filterList (fun t ↦
    seq (rLe x0 t) fun h1 ↦
    seq (rLe t b.1) fun h2 ↦ ret (h1 && h2))
    (ivPts ++ flPts ++ crossVU ++ crossVC ++ crossFU)) fun filt ↦
  sortRealListCost ([x0, b.1] ++ filt)

private theorem edgeSplitPointsCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) :
    (edgeSplitPointsCost C S xp a b).val = edgeSplitPoints C S xp a b := by
  unfold edgeSplitPointsCost; rw [edgeSplitPoints_eq]
  simp only [seq_val, rMax_val, edgeSlopeCost_val, edgeInterceptCost_val, ret_val,
    sortRealListCost_val, filterList_val, flatMapList_val, mapList_val, evalPLCost_val,
    guardEdgeIntervalCost_val, lineCrossEdgeXCost_val, rLe_val]
  congr 2

private theorem length_edgeSplitPoints_le (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (edgeSplitPoints C S xp a b).length ≤ 3 * (C.floor.length + C.ceil.length) ^ 2 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  rw [edgeSplitPoints_eq]
  rw [(sortRealList_perm _).length_eq, List.length_append]
  have hfilt := List.length_filter_le
    (fun t ↦ decide (max xp a.1 ≤ t ∧ t ≤ b.1))
    ((S.flatMap fun g ↦ [(guardEdgeInterval C g a b).1, (guardEdgeInterval C g a b).2]) ++
      (C.floor.map Prod.fst) ++
      (C.floor.flatMap fun v ↦ C.ceil.map fun u ↦
        lineCrossEdgeX v u (edgeSlope a b) (edgeIntercept a b)) ++
      (C.floor.map fun v ↦
        lineCrossEdgeX v (xp, C.ceilFun xp) (edgeSlope a b) (edgeIntercept a b)) ++
      (C.ceil.map fun u ↦
        lineCrossEdgeX (xp, C.floorFun xp) u (edgeSlope a b) (edgeIntercept a b)))
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_cons,
    List.length_nil] at hfilt ⊢
  rw [sum_map_const_nat S 2, sum_map_const_nat C.floor C.ceil.length] at hfilt
  have hfc : C.floor.length * C.ceil.length ≤ V ^ 2 := by nlinarith
  nlinarith

private theorem edgeSplitPointsCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (edgeSplitPointsCost C S xp a b).ops ≤ 30 * (C.floor.length + C.ceil.length) ^ 4 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have hV2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hV3 : V ^ 3 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  unfold edgeSplitPointsCost
  simp only [seq_ops, rMax_ops, edgeSlopeCost_ops, edgeInterceptCost_ops]
  have h1 : (flatMapList (fun g ↦ seq (guardEdgeIntervalCost C g a b) fun iv ↦ ret [iv.1, iv.2])
      S).ops ≤ S.length * (24 * V) :=
    flatMapList_ops_le _ S fun g _ ↦ by
      simp only [seq_ops, ret_ops, add_zero]
      simpa only [← hV] using guardEdgeIntervalCost_ops_le C g a b
  have h2 : (flatMapList (fun v ↦ mapList (fun u ↦ lineCrossEdgeXCost v u (edgeSlopeCost a b).val
      (edgeInterceptCost a b).val) C.ceil) C.floor).ops ≤ C.floor.length * (C.ceil.length * 11) :=
    flatMapList_ops_le _ C.floor fun v _ ↦ mapList_ops_le _ C.ceil fun u _ ↦ by simp
  have h3 := evalPLCost_ops_le C.ceil xp
  have h4 : (mapList (fun v ↦ lineCrossEdgeXCost v (xp, (evalPLCost C.ceil xp).val)
      (edgeSlopeCost a b).val (edgeInterceptCost a b).val) C.floor).ops ≤ C.floor.length * 11 :=
    mapList_ops_le _ C.floor fun v _ ↦ by simp
  have h5 := evalPLCost_ops_le C.floor xp
  have h6 : (mapList (fun u ↦ lineCrossEdgeXCost (xp, (evalPLCost C.floor xp).val) u
      (edgeSlopeCost a b).val (edgeInterceptCost a b).val) C.ceil).ops ≤ C.ceil.length * 11 :=
    mapList_ops_le _ C.ceil fun u _ ↦ by simp
  set rawL := (flatMapList (fun g ↦ seq (guardEdgeIntervalCost C g a b) fun iv ↦
      ret [iv.1, iv.2]) S).val ++ C.floor.map Prod.fst ++
      (flatMapList (fun v ↦ mapList (fun u ↦ lineCrossEdgeXCost v u (edgeSlopeCost a b).val
        (edgeInterceptCost a b).val) C.ceil) C.floor).val ++
      (mapList (fun v ↦ lineCrossEdgeXCost v (xp, (evalPLCost C.ceil xp).val)
        (edgeSlopeCost a b).val (edgeInterceptCost a b).val) C.floor).val ++
      (mapList (fun u ↦ lineCrossEdgeXCost (xp, (evalPLCost C.floor xp).val) u
        (edgeSlopeCost a b).val (edgeInterceptCost a b).val) C.ceil).val
  have hraw_len : rawL.length ≤ 3 * V ^ 2 - 2 := by
    dsimp only [rawL]
    simp only [flatMapList_val, mapList_val, seq_val, ret_val, List.length_append,
      List.length_flatMap, List.length_map, List.length_cons, List.length_nil]
    rw [sum_map_const_nat S 2, sum_map_const_nat C.floor C.ceil.length]
    have hfc : C.floor.length * C.ceil.length ≤ V ^ 2 := by nlinarith
    have hVsq : 2 + 5 * V ≤ 2 * V ^ 2 := by nlinarith
    omega
  set filtRes := filterList (fun t ↦ seq (rLe (rMax xp a.1).val t) fun h1 ↦
      seq (rLe t b.1) fun h2 ↦ ret (h1 && h2)) rawL
  have h7 : filtRes.ops ≤ (3 * V ^ 2 - 2) * 2 :=
    (filterList_ops_le _ rawL (M := 2) fun _ _ ↦ by simp).trans (Nat.mul_le_mul_right 2 hraw_len)
  have hfilt_len : filtRes.val.length ≤ 3 * V ^ 2 - 2 := by
    dsimp only [filtRes]; rw [filterList_val]
    exact (List.length_filter_le _ _).trans hraw_len
  have hsort_len : ([(rMax xp a.1).val, b.1] ++ filtRes.val).length ≤ 3 * V ^ 2 := by
    have h2_le : 2 ≤ 3 * V ^ 2 := by nlinarith
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h8 : (sortRealListCost ([(rMax xp a.1).val, b.1] ++ filtRes.val)).ops ≤ 9 * V ^ 4 := by
    refine (sortRealListCost_ops_le _).trans ?_
    calc ([(rMax xp a.1).val, b.1] ++ filtRes.val).length ^ 2 ≤ (3 * V ^ 2) ^ 2 :=
        Nat.pow_le_pow_left hsort_len 2
      _ = 9 * V ^ 4 := by ring
  have hfc : C.floor.length * (C.ceil.length * 11) ≤ 11 * V ^ 2 := by nlinarith
  have hS24 : S.length * (24 * V) ≤ 24 * V ^ 2 := by nlinarith
  have hV_le_V2 : V ≤ V ^ 2 := by nlinarith
  have hgoal : 1 + (3 + (5 + ((flatMapList (fun g ↦ seq (guardEdgeIntervalCost C g a b)
      fun iv ↦ ret [iv.1, iv.2]) S).ops +
      ((flatMapList (fun v ↦ mapList (fun u ↦ lineCrossEdgeXCost v u (edgeSlopeCost a b).val
        (edgeInterceptCost a b).val) C.ceil) C.floor).ops +
      ((evalPLCost C.ceil xp).ops +
      ((mapList (fun v ↦ lineCrossEdgeXCost v (xp, (evalPLCost C.ceil xp).val)
        (edgeSlopeCost a b).val (edgeInterceptCost a b).val) C.floor).ops +
      ((evalPLCost C.floor xp).ops +
      ((mapList (fun u ↦ lineCrossEdgeXCost (xp, (evalPLCost C.floor xp).val) u
        (edgeSlopeCost a b).val (edgeInterceptCost a b).val) C.ceil).ops +
      (filtRes.ops + (sortRealListCost ([(rMax xp a.1).val, b.1] ++ filtRes.val)).ops))))))))) ≤
      30 * V ^ 4 := by
    have h7b : filtRes.ops ≤ 6 * V ^ 2 := by omega
    have hV2_le : 70 * V ^ 2 ≤ 21 * V ^ 4 := by
      have : 16 * V ^ 2 ≤ V ^ 4 := by
        calc 16 * V ^ 2 = 4 ^ 2 * V ^ 2 := by ring
          _ ≤ V ^ 2 * V ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hV4 2)
          _ = V ^ 4 := by ring
      omega
    omega
  exact hgoal

/-- Instrumented `isUnseenOnEdge`. -/
noncomputable def isUnseenOnEdgeCost (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (a b : ℝ × ℝ) (x : ℝ) : ArithResult Bool :=
  allList (fun g ↦
    seq (guardEdgeIntervalCost C g a b) fun iv ↦
    seq (rLe iv.1 x) fun h1 ↦
    seq (rLe x iv.2) fun h2 ↦
    ret (!(h1 && h2))) S

private theorem isUnseenOnEdgeCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (a b : ℝ × ℝ) (x : ℝ) :
    (isUnseenOnEdgeCost C S a b x).val = isUnseenOnEdge C S a b x := by
  unfold isUnseenOnEdgeCost; rw [isUnseenOnEdge_eq]
  rw [allList_val]
  congr 1; funext g
  simp only [seq_val, rLe_val, ret_val, guardEdgeIntervalCost_val]
  by_cases h1 : (guardEdgeInterval C g a b).1 ≤ x <;>
    by_cases h2 : x ≤ (guardEdgeInterval C g a b).2 <;>
    simp [h1, h2]

private theorem isUnseenOnEdgeCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (a b : ℝ × ℝ) (x : ℝ) (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (isUnseenOnEdgeCost C S a b x).ops ≤ 26 * (C.floor.length + C.ceil.length) ^ 2 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold isUnseenOnEdgeCost
  refine (allList_ops_le _ S (M := 26 * V) fun g _ ↦ by
    have hg : (guardEdgeIntervalCost C g a b).ops ≤ 24 * V := by
      simpa only [← hV] using guardEdgeIntervalCost_ops_le C g a b
    simp only [seq_ops, rLe_ops, ret_ops]; omega).trans (by
    calc S.length * (26 * V) ≤ V * (26 * V) := Nat.mul_le_mul_right _ hS
      _ = 26 * V ^ 2 := by ring)

private noncomputable def edgeMinPtStepCost (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp m c : ℝ) (a b : ℝ × ℝ) (acc t : ℝ) : ArithResult ℝ :=
  seq (rLt xp t) fun h1 ↦
  seq (isUnseenOnEdgeCost C S a b t) fun h2 ↦
  seq (rMul m t) fun mt ↦
  seq (rAdd mt c) fun yt ↦
  seq (visLowerBoundCost C xp (t, yt)) fun lo ↦
  seq (visUpperBoundCost C xp (t, yt)) fun hi ↦
  seq (rLe lo hi) fun h3 ↦
  if h1 && h2 && h3 then rMin acc hi else ret acc

private theorem edgeMinPtStepCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp m c : ℝ) (a b : ℝ × ℝ) (acc t : ℝ) :
    (edgeMinPtStepCost C S xp m c a b acc t).val =
      if xp < t ∧ isUnseenOnEdge C S a b t = true ∧
          visLowerBound C xp (t, m * t + c) ≤ visUpperBound C xp (t, m * t + c) then
        min acc (visUpperBound C xp (t, m * t + c))
      else acc := by
  unfold edgeMinPtStepCost
  simp only [seq_val, val_ite, rLt_val, isUnseenOnEdgeCost_val, rMul_val, rAdd_val,
    visLowerBoundCost_val, visUpperBoundCost_val, rLe_val, rMin_val, ret_val,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem edgeMinPtStepCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp m c : ℝ) (a b : ℝ × ℝ) (acc t : ℝ)
    (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (edgeMinPtStepCost C S xp m c a b acc t).ops ≤ 40 * (C.floor.length + C.ceil.length) ^ 2 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold edgeMinPtStepCost
  simp only [seq_ops, ops_ite, rLt_ops, rMul_ops, rAdd_ops, rLe_ops, rMin_ops, ret_ops,
    rMul_val, rAdd_val]
  have hu : (isUnseenOnEdgeCost C S a b t).ops ≤ 26 * V ^ 2 := by
    simpa only [← hV] using isUnseenOnEdgeCost_ops_le C S a b t hS
  have hlo := visLowerBoundCost_ops_le C xp (t, m * t + c)
  have hhi := visUpperBoundCost_ops_le C xp (t, m * t + c)
  have hV_le : 16 * V + 6 ≤ 14 * V ^ 2 := by nlinarith
  split_ifs <;> omega

private noncomputable def edgeMinSegStepCost (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp m c : ℝ) (a b : ℝ × ℝ) (acc : ℝ) (seg : ℝ × ℝ) : ArithResult ℝ :=
  seq (rLt seg.1 seg.2) fun hlt ↦
  if hlt then
    seq (rAdd seg.1 seg.2) fun s12 ↦
    seq (rDiv s12 2) fun mid ↦
    seq (isUnseenOnEdgeCost C S a b mid) fun h1 ↦
    seq (rMul m mid) fun mmid ↦
    seq (rAdd mmid c) fun ymid ↦
    seq (visLowerBoundCost C xp (mid, ymid)) fun lo ↦
    seq (visUpperBoundCost C xp (mid, ymid)) fun hi ↦
    seq (rLe lo hi) fun h2 ↦
    if h1 && h2 then
      seq (edgeUpperLimitCost C xp a b seg.1) fun u1 ↦
      seq (edgeUpperLimitCost C xp a b seg.2) fun u2 ↦
      seq (rMin u1 u2) fun u12 ↦
      rMin acc u12
    else ret acc
  else ret acc

private theorem edgeMinSegStepCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp m c : ℝ) (a b : ℝ × ℝ) (acc : ℝ) (seg : ℝ × ℝ) :
    (edgeMinSegStepCost C S xp m c a b acc seg).val =
      if seg.1 < seg.2 then
        let mid := (seg.1 + seg.2) / 2
        if isUnseenOnEdge C S a b mid = true ∧
            visLowerBound C xp (mid, m * mid + c) ≤ visUpperBound C xp (mid, m * mid + c) then
          min acc (min (edgeUpperLimit C xp a b seg.1) (edgeUpperLimit C xp a b seg.2))
        else acc
      else acc := by
  unfold edgeMinSegStepCost
  simp only [seq_val, val_ite, rLt_val, rAdd_val, rDiv_val, isUnseenOnEdgeCost_val, rMul_val,
    visLowerBoundCost_val, visUpperBoundCost_val, rLe_val, edgeUpperLimitCost_val, rMin_val,
    ret_val, Bool.and_eq_true, decide_eq_true_eq]

private theorem edgeMinSegStepCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (xp m c : ℝ) (a b : ℝ × ℝ) (acc : ℝ) (seg : ℝ × ℝ)
    (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (edgeMinSegStepCost C S xp m c a b acc seg).ops ≤
      60 * (C.floor.length + C.ceil.length) ^ 2 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold edgeMinSegStepCost
  simp only [seq_ops, ops_ite, rLt_ops, rAdd_ops, rDiv_ops, rMul_ops, rLe_ops, rMin_ops,
    ret_ops, rAdd_val, rDiv_val, rMul_val]
  have hu : (isUnseenOnEdgeCost C S a b ((seg.1 + seg.2) / 2)).ops ≤ 26 * V ^ 2 := by
    simpa only [← hV] using isUnseenOnEdgeCost_ops_le C S a b ((seg.1 + seg.2) / 2) hS
  have hlo := visLowerBoundCost_ops_le C xp
    ((seg.1 + seg.2) / 2, m * ((seg.1 + seg.2) / 2) + c)
  have hhi := visUpperBoundCost_ops_le C xp
    ((seg.1 + seg.2) / 2, m * ((seg.1 + seg.2) / 2) + c)
  have he1 : (edgeUpperLimitCost C xp a b seg.1).ops ≤ 22 * V := by
    simpa only [← hV] using edgeUpperLimitCost_ops_le C xp a b seg.1
  have he2 : (edgeUpperLimitCost C xp a b seg.2).ops ≤ 22 * V := by
    simpa only [← hV] using edgeUpperLimitCost_ops_le C xp a b seg.2
  have hV_le : 60 * V + 10 ≤ 34 * V ^ 2 := by nlinarith
  split_ifs <;> omega

/-- Instrumented `edgeMinUpperBound`. -/
noncomputable def edgeMinUpperBoundCost (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) : ArithResult ℝ :=
  seq (rLe b.1 xp) fun hle ↦
  if hle then evalPLCost C.ceil xp
  else
    seq (edgeSplitPointsCost C S xp a b) fun pts ↦
    seq (edgeSlopeCost a b) fun m ↦
    seq (edgeInterceptCost a b) fun c ↦
    seq (evalPLCost C.ceil xp) fun init ↦
    seq (foldl (edgeMinPtStepCost C S xp m c a b) pts init) fun minPts ↦
    foldl (edgeMinSegStepCost C S xp m c a b) (pts.zip pts.tail) minPts

private theorem edgeMinUpperBoundCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) :
    (edgeMinUpperBoundCost C S xp a b).val = edgeMinUpperBound C S xp a b := by
  unfold edgeMinUpperBoundCost; rw [edgeMinUpperBound_eq]
  simp only [seq_val, val_ite, rLe_val, evalPLCost_val, edgeSplitPointsCost_val, edgeSlopeCost_val,
    edgeInterceptCost_val, foldl_val, decide_eq_true_eq]
  split_ifs
  · rfl
  · congr 1
    · funext acc seg; exact edgeMinSegStepCost_val C S xp _ _ a b acc seg
    · congr 1; funext acc t; exact edgeMinPtStepCost_val C S xp _ _ a b acc t

private theorem edgeMinUpperBoundCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (edgeMinUpperBoundCost C S xp a b).ops ≤ 350 * (C.floor.length + C.ceil.length) ^ 4 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have hV2 : V ^ 2 ≤ V ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hV_le : 7 * V + 9 ≤ 20 * V ^ 4 := by
    have : V ≤ V ^ 4 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ V) (by omega : 1 ≤ 4)
    have : 1 ≤ V ^ 4 := Nat.one_le_pow 4 V (by omega)
    omega
  unfold edgeMinUpperBoundCost
  simp only [seq_ops, ops_ite, rLe_ops, edgeSlopeCost_ops, edgeInterceptCost_ops]
  split_ifs
  · have := evalPLCost_ops_le C.ceil xp; omega
  · have hsp : (edgeSplitPointsCost C S xp a b).ops ≤ 30 * V ^ 4 := by
      simpa only [← hV] using edgeSplitPointsCost_ops_le C S xp a b hS
    have hpts_len : (edgeSplitPointsCost C S xp a b).val.length ≤ 3 * V ^ 2 := by
      rw [edgeSplitPointsCost_val]
      simpa only [← hV] using length_edgeSplitPoints_le C S xp a b hS
    have hzip_len : ((edgeSplitPointsCost C S xp a b).val.zip
        (edgeSplitPointsCost C S xp a b).val.tail).length ≤ 3 * V ^ 2 := by
      simp only [List.length_zip, List.length_tail]; omega
    have hev := evalPLCost_ops_le C.ceil xp
    have hf1 : (foldl (edgeMinPtStepCost C S xp (edgeSlopeCost a b).val
        (edgeInterceptCost a b).val a b)
        (edgeSplitPointsCost C S xp a b).val (evalPLCost C.ceil xp).val).ops ≤ 120 * V ^ 4 := by
      refine (foldl_ops_le _ _ _ (M := 40 * V ^ 2) fun acc t _ ↦ by
        simpa only [← hV] using edgeMinPtStepCost_ops_le C S xp _ _ a b acc t hS).trans ?_
      calc (edgeSplitPointsCost C S xp a b).val.length * (40 * V ^ 2)
          ≤ (3 * V ^ 2) * (40 * V ^ 2) := Nat.mul_le_mul_right _ hpts_len
        _ = 120 * V ^ 4 := by ring
    have hf2 : (foldl (edgeMinSegStepCost C S xp (edgeSlopeCost a b).val
        (edgeInterceptCost a b).val a b)
        ((edgeSplitPointsCost C S xp a b).val.zip (edgeSplitPointsCost C S xp a b).val.tail)
        (foldl (edgeMinPtStepCost C S xp (edgeSlopeCost a b).val (edgeInterceptCost a b).val a b)
          (edgeSplitPointsCost C S xp a b).val (evalPLCost C.ceil xp).val).val).ops ≤
        180 * V ^ 4 := by
      refine (foldl_ops_le _ _ _ (M := 60 * V ^ 2) fun acc seg _ ↦ by
        simpa only [← hV] using edgeMinSegStepCost_ops_le C S xp _ _ a b acc seg hS).trans ?_
      calc ((edgeSplitPointsCost C S xp a b).val.zip
            (edgeSplitPointsCost C S xp a b).val.tail).length * (60 * V ^ 2)
          ≤ (3 * V ^ 2) * (60 * V ^ 2) := Nat.mul_le_mul_right _ hzip_len
        _ = 180 * V ^ 4 := by ring
    omega

/-- Instrumented `nextGuardY`. -/
noncomputable def nextGuardYCost (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) :
    ArithResult ℝ :=
  seq (evalPLCost C.ceil xp) fun init ↦
    foldl (fun acc e ↦
      seq (edgeMinUpperBoundCost C S xp e.1 e.2) fun bnd ↦
      rMin acc bnd) (ceilEdges C) init

private theorem nextGuardYCost_val (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) :
    (nextGuardYCost C S xp).val = nextGuardY C S xp := by
  unfold nextGuardYCost; rw [nextGuardY_eq]
  simp only [seq_val, foldl_val, evalPLCost_val]
  congr 1; funext acc e
  simp only [rMin_val, edgeMinUpperBoundCost_val]

private theorem nextGuardYCost_ops_le (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (hS : S.length ≤ C.floor.length + C.ceil.length) :
    (nextGuardYCost C S xp).ops ≤ 360 * (C.floor.length + C.ceil.length) ^ 5 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have hV1 : V ≤ V ^ 5 := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ V) (by omega : 1 ≤ 5)
  have h14 : 1 ≤ V ^ 4 := Nat.one_le_pow 4 V (by omega)
  have he_le : (ceilEdges C).length ≤ V := by rw [length_ceilEdges]; omega
  unfold nextGuardYCost
  simp only [seq_ops]
  have hev := evalPLCost_ops_le C.ceil xp
  have hstep : ∀ {f : ℕ}, f ≤ (ceilEdges C).length * (351 * V ^ 4) →
      (evalPLCost C.ceil xp).ops + f ≤ 360 * V ^ 5 := by
    intro f hf
    have hf' : f ≤ 351 * V ^ 5 := hf.trans (by
      calc (ceilEdges C).length * (351 * V ^ 4) ≤ V * (351 * V ^ 4) := Nat.mul_le_mul_right _ he_le
        _ = 351 * V ^ 5 := by ring)
    omega
  refine hstep (foldl_ops_le _ (ceilEdges C) _ fun acc e _ ↦ by
    have hb : (edgeMinUpperBoundCost C S xp e.1 e.2).ops ≤ 350 * V ^ 4 := by
      simpa only [← hV] using edgeMinUpperBoundCost_ops_le C S xp e.1 e.2 hS
    simp only [seq_ops, rMin_ops]
    omega)

/-! ### Instrumented Algorithm 1, Floor Guarding, and Interior Completion -/

/-- Instrumented `ceilingGuardLoop`. -/
noncomputable def ceilingGuardLoopCost (C : XMonotoneChains) :
    ℕ → List (ℝ × ℝ) → ArithResult (List (ℝ × ℝ))
  | 0, S => ret S
  | k + 1, S =>
    seq (rightmostContigSeenCost C S) fun xp ↦
    seq (rLt xp C.xR) fun hlt ↦
    if hlt then
      seq (nextGuardYCost C S xp) fun y ↦
      ceilingGuardLoopCost C k (S ++ [(xp, y)])
    else ret S

private theorem ceilingGuardLoopCost_val (C : XMonotoneChains) (k : ℕ) (S : List (ℝ × ℝ)) :
    (ceilingGuardLoopCost C k S).val = ceilingGuardLoop C k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [ceilingGuardLoopCost, ceilingGuardLoop_succ, seq_val, val_ite, rLt_val, ret_val,
      rightmostContigSeenCost_val, nextGuardYCost_val, decide_eq_true_eq]
    split_ifs
    · exact ih _
    · rfl

private theorem ceilingGuardLoopCost_ops_le (C : XMonotoneChains) (k : ℕ) (S : List (ℝ × ℝ))
    (hSk : S.length + k ≤ C.floor.length + C.ceil.length) :
    (ceilingGuardLoopCost C k S).ops ≤ k * (400 * (C.floor.length + C.ceil.length) ^ 5) := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have hV3 : V ^ 3 ≤ V ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h15 : 1 ≤ V ^ 5 := Nat.one_le_pow 5 V (by omega)
  induction k generalizing S with
  | zero => simp [ceilingGuardLoopCost]
  | succ k ih =>
    have hS : S.length ≤ V := by omega
    simp only [ceilingGuardLoopCost, seq_ops, ops_ite, rLt_ops, ret_ops]
    have hrc : (rightmostContigSeenCost C S).ops ≤ 28 * V ^ 3 := by
      simpa only [← hV] using rightmostContigSeenCost_ops_le C S hS
    split_ifs
    · have hny : (nextGuardYCost C S (rightmostContigSeenCost C S).val).ops ≤ 360 * V ^ 5 := by
        simpa only [← hV] using nextGuardYCost_ops_le C S (rightmostContigSeenCost C S).val hS
      have hrec := ih (S ++ [((rightmostContigSeenCost C S).val,
        (nextGuardYCost C S (rightmostContigSeenCost C S).val).val)]) (by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      nlinarith
    · nlinarith

/-- Instrumented Algorithm 1 (`Ceiling Guard`) on `XMonotoneChains`. -/
noncomputable def ceilingGuardChainsCost (C : XMonotoneChains) : ArithResult (List (ℝ × ℝ)) :=
  ceilingGuardLoopCost C C.ceil.length [C.leftPt]

private theorem ceilingGuardChainsCost_val (C : XMonotoneChains) :
    (ceilingGuardChainsCost C).val = ceilingGuardChains C :=
  ceilingGuardLoopCost_val C C.ceil.length [C.leftPt]

private theorem ceilingGuardChainsCost_ops_le (C : XMonotoneChains) :
    (ceilingGuardChainsCost C).ops ≤ 400 * (C.floor.length + C.ceil.length) ^ 6 := by
  set V := C.floor.length + C.ceil.length
  have h1 : ([C.leftPt] : List (ℝ × ℝ)).length + C.ceil.length ≤ V := by
    have := C.floor_two_le; simp; omega
  have h := ceilingGuardLoopCost_ops_le C C.ceil.length [C.leftPt] h1
  have hcl : C.ceil.length ≤ V := by omega
  exact h.trans (by
    calc C.ceil.length * (400 * V ^ 5) ≤ V * (400 * V ^ 5) := Nat.mul_le_mul_right _ hcl
      _ = 400 * V ^ 6 := by ring)

/-- Instrumented symmetric floor-guarding algorithm matching `floorGuardChains`. -/
noncomputable def floorGuardChainsCost (C : XMonotoneChains) : ArithResult (List (ℝ × ℝ)) :=
  seq (mapList (fun p ↦ seq (rNeg p.2) fun ny ↦ ret (p.1, ny)) C.floor) fun _ ↦
  seq (mapList (fun p ↦ seq (rNeg p.2) fun ny ↦ ret (p.1, ny)) C.ceil) fun _ ↦
  seq (ceilingGuardChainsCost C.reflect) fun Gs ↦
  mapList (fun g ↦ seq (rNeg g.2) fun ny ↦ ret (g.1, ny)) Gs

private theorem floorGuardChainsCost_val (C : XMonotoneChains) :
    (floorGuardChainsCost C).val = floorGuardChains C := by
  unfold floorGuardChainsCost; rw [floorGuardChains_eq]
  simp only [seq_val, mapList_val, rNeg_val, ret_val, ceilingGuardChainsCost_val]

private theorem floorGuardChainsCost_ops_le (C : XMonotoneChains) :
    (floorGuardChainsCost C).ops ≤ 401 * (C.floor.length + C.ceil.length) ^ 6 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have hV26 : 2 * V ≤ V ^ 6 := by
    have h1 : V ^ 2 ≤ V ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  unfold floorGuardChainsCost
  simp only [seq_ops]
  have h1 := mapList_ops_le (M := 1) (fun p : ℝ × ℝ ↦ seq (rNeg p.2) fun ny ↦ ret (p.1, ny))
    C.floor (fun _ _ ↦ by simp)
  have h2 := mapList_ops_le (M := 1) (fun p : ℝ × ℝ ↦ seq (rNeg p.2) fun ny ↦ ret (p.1, ny))
    C.ceil (fun _ _ ↦ by simp)
  have h3 : (ceilingGuardChainsCost C.reflect).ops ≤ 400 * V ^ 6 := by
    have h := ceilingGuardChainsCost_ops_le C.reflect
    rw [C.reflect_floor_length, C.reflect_ceil_length, add_comm, ← hV] at h
    exact h
  have h4 := mapList_ops_le (M := 1) (fun g : ℝ × ℝ ↦ seq (rNeg g.2) fun ny ↦ ret (g.1, ny))
    (ceilingGuardChainsCost C.reflect).val (fun _ _ ↦ by simp)
  have hlen : (ceilingGuardChainsCost C.reflect).val.length ≤ V := by
    rw [ceilingGuardChainsCost_val]
    have hle := ceilingGuardChains_length_le C.reflect
    rw [C.reflect_ceil_length] at hle
    omega
  omega

/-- Instrumented `boundaryGuardChains`. -/
noncomputable def boundaryGuardChainsCost (C : XMonotoneChains) : ArithResult (List (ℝ × ℝ)) :=
  seq (ceilingGuardChainsCost C) fun Gc ↦
  seq (floorGuardChainsCost C) fun Gf ↦
  ret (Gc ++ Gf)

private theorem boundaryGuardChainsCost_val (C : XMonotoneChains) :
    (boundaryGuardChainsCost C).val = boundaryGuardChains C := by
  unfold boundaryGuardChainsCost; rw [boundaryGuardChains_eq]
  simp only [seq_val, ret_val, ceilingGuardChainsCost_val, floorGuardChainsCost_val]

private theorem boundaryGuardChainsCost_ops_le (C : XMonotoneChains) :
    (boundaryGuardChainsCost C).ops ≤ 801 * (C.floor.length + C.ceil.length) ^ 6 := by
  unfold boundaryGuardChainsCost
  simp only [seq_ops, ret_ops, add_zero]
  have h1 := ceilingGuardChainsCost_ops_le C
  have h2 := floorGuardChainsCost_ops_le C
  omega

/-- Instrumented `dedupSorted`. -/
noncomputable def dedupSortedCost : List ℝ → ArithResult (List ℝ)
  | [] => ret []
  | [x] => ret [x]
  | x :: y :: rest =>
    seq (rEq x y) fun heq ↦
    if heq then dedupSortedCost (y :: rest)
    else seq (dedupSortedCost (y :: rest)) fun tl ↦ ret (x :: tl)

private theorem dedupSortedCost_val (l : List ℝ) :
    (dedupSortedCost l).val = dedupSorted l := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    cases tl with
    | nil => rfl
    | cons y rest =>
      simp only [dedupSortedCost, dedupSorted_cons_cons, seq_val, val_ite, rEq_val, ret_val,
        decide_eq_true_eq]
      split_ifs <;> simp [ih]

private theorem dedupSortedCost_ops_le (l : List ℝ) :
    (dedupSortedCost l).ops ≤ l.length := by
  induction l with
  | nil => simp [dedupSortedCost]
  | cons x tl ih =>
    cases tl with
    | nil => simp [dedupSortedCost]
    | cons y rest =>
      simp only [dedupSortedCost, seq_ops, ops_ite, rEq_ops, ret_ops, List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- Instrumented `guardXs`. -/
noncomputable def guardXsCost (G : List (ℝ × ℝ)) : ArithResult (List ℝ) :=
  seq (sortRealListCost (G.map Prod.fst)) dedupSortedCost

private theorem guardXsCost_val (G : List (ℝ × ℝ)) :
    (guardXsCost G).val = guardXs G := by
  unfold guardXsCost; rw [guardXs_eq]
  simp only [seq_val, sortRealListCost_val, dedupSortedCost_val]

private theorem guardXsCost_ops_le (G : List (ℝ × ℝ)) :
    (guardXsCost G).ops ≤ G.length ^ 2 + G.length := by
  unfold guardXsCost
  simp only [seq_ops]
  have h1 := sortRealListCost_ops_le (G.map Prod.fst)
  rw [List.length_map] at h1
  have h2 := dedupSortedCost_ops_le (sortRealListCost (G.map Prod.fst)).val
  have hlen : (sortRealListCost (G.map Prod.fst)).val.length = G.length := by
    rw [sortRealListCost_val, (sortRealList_perm _).length_eq, List.length_map]
  rw [hlen] at h2
  omega

/-- Instrumented `halfSeesChainsBool`. -/
noncomputable def halfSeesChainsBoolCost (C : XMonotoneChains) (g q : ℝ × ℝ) : ArithResult Bool :=
  seq (rLe g.1 q.1) fun h1 ↦
  seq (rEq g.1 q.1) fun h2 ↦
  seq (visLowerBoundCost C g.1 q) fun lo ↦
  seq (visUpperBoundCost C g.1 q) fun hi ↦
  seq (rLe lo g.2) fun h3 ↦
  seq (rLe g.2 hi) fun h4 ↦
  ret (h1 && (h2 || (h3 && h4)))

private theorem halfSeesChainsBoolCost_val (C : XMonotoneChains) (g q : ℝ × ℝ) :
    (halfSeesChainsBoolCost C g q).val = halfSeesChainsBool C g q := by
  unfold halfSeesChainsBoolCost; rw [halfSeesChainsBool_eq]
  simp only [seq_val, rLe_val, rEq_val, ret_val, visLowerBoundCost_val, visUpperBoundCost_val]
  by_cases h1 : g.1 ≤ q.1 <;> by_cases h2 : g.1 = q.1 <;>
    by_cases h3 : visLowerBound C g.1 q ≤ g.2 <;>
    by_cases h4 : g.2 ≤ visUpperBound C g.1 q <;>
    simp [h1, h2, h3, h4]

private theorem halfSeesChainsBoolCost_ops_le (C : XMonotoneChains) (g q : ℝ × ℝ) :
    (halfSeesChainsBoolCost C g q).ops ≤ 17 * (C.floor.length + C.ceil.length) := by
  have hV4 : 4 ≤ C.floor.length + C.ceil.length := by
    have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold halfSeesChainsBoolCost
  simp only [seq_ops, rLe_ops, rEq_ops, ret_ops]
  have h1 := visLowerBoundCost_ops_le C g.1 q
  have h2 := visUpperBoundCost_ops_le C g.1 q
  omega

private noncomputable def lerpLineCost (g : ℝ × ℝ) (x₁ x₂ y₂ : ℝ) : ArithResult ℝ :=
  seq (rSub y₂ g.2) fun dy ↦
  seq (rSub x₁ g.1) fun dx1 ↦
  seq (rSub x₂ g.1) fun dx2 ↦
  seq (rDiv dx1 dx2) fun f ↦
  seq (rMul dy f) fun m ↦
  rAdd g.2 m

@[simp] private theorem lerpLineCost_val (g : ℝ × ℝ) (x₁ x₂ y₂ : ℝ) :
    (lerpLineCost g x₁ x₂ y₂).val = g.2 + (y₂ - g.2) * ((x₁ - g.1) / (x₂ - g.1)) := rfl

@[simp] private theorem lerpLineCost_ops (g : ℝ × ℝ) (x₁ x₂ y₂ : ℝ) :
    (lerpLineCost g x₁ x₂ y₂).ops = 6 := rfl

private noncomputable def gapGuardChoiceCost (x₁ x₂ t1 b1 t2 b2 : ℝ) :
    ArithResult (Option (ℝ × ℝ)) :=
  seq (rLe b1 t1) fun hbt ↦
  if hbt then
    seq (rAdd b1 t1) fun s ↦ seq (rDiv s 2) fun ym ↦ ret (some (x₁, ym))
  else
    seq (rSub b1 t1) fun d0 ↦
    seq (rSub t2 b2) fun d1 ↦
    seq (rAdd d0 d1) fun ds ↦
    seq (rDiv d0 ds) fun lam ↦
    seq (rSub x₂ x₁) fun dx ↦
    seq (rMul lam dx) fun ldx ↦
    seq (rAdd x₁ ldx) fun xS ↦
    seq (rSub t2 t1) fun dy ↦
    seq (rMul lam dy) fun ldy ↦
    seq (rAdd t1 ldy) fun yS ↦
    ret (some (xS, yS))

private theorem gapGuardChoiceCost_val (x₁ x₂ t1 b1 t2 b2 : ℝ) :
    (gapGuardChoiceCost x₁ x₂ t1 b1 t2 b2).val =
      if b1 ≤ t1 then some (x₁, (b1 + t1) / 2)
      else
        let d0 := b1 - t1
        let d1 := t2 - b2
        let lam := d0 / (d0 + d1)
        some (x₁ + lam * (x₂ - x₁), t1 + lam * (t2 - t1)) := by
  unfold gapGuardChoiceCost
  simp only [seq_val, val_ite, rLe_val, rAdd_val, rDiv_val, rSub_val, rMul_val, ret_val,
    decide_eq_true_eq]

private theorem gapGuardChoiceCost_ops_le (x₁ x₂ t1 b1 t2 b2 : ℝ) :
    (gapGuardChoiceCost x₁ x₂ t1 b1 t2 b2).ops ≤ 11 := by
  unfold gapGuardChoiceCost
  simp only [seq_ops, ops_ite, rLe_ops, rAdd_ops, rDiv_ops, rSub_ops, rMul_ops, ret_ops]
  split_ifs <;> omega

/-- Instrumented `gapGuard`. -/
noncomputable def gapGuardCost (C : XMonotoneChains) (G : List (ℝ × ℝ))
    (x₁ x₂ : ℝ) : ArithResult (Option (ℝ × ℝ)) :=
  seq (evalPLCost C.ceil x₂) fun t2 ↦
  seq (evalPLCost C.floor x₂) fun b2 ↦
  seq (findList (fun g ↦
    seq (rLe g.1 x₁) fun h1 ↦
    seq (halfSeesChainsBoolCost C g (x₂, t2)) fun h2 ↦
    ret (h1 && h2)) G) fun ogT ↦
  seq (findList (fun g ↦
    seq (rLe g.1 x₁) fun h1 ↦
    seq (halfSeesChainsBoolCost C g (x₂, b2)) fun h2 ↦
    ret (h1 && h2)) G) fun ogB ↦
  match ogT, ogB with
  | some gT, some gB =>
    seq (lerpLineCost gT x₁ x₂ t2) fun t1 ↦
    seq (lerpLineCost gB x₁ x₂ b2) fun b1 ↦
    gapGuardChoiceCost x₁ x₂ t1 b1 t2 b2
  | _, _ => ret none

private theorem gapGuardCost_val (C : XMonotoneChains) (G : List (ℝ × ℝ)) (x₁ x₂ : ℝ) :
    (gapGuardCost C G x₁ x₂).val = gapGuard C G x₁ x₂ := by
  unfold gapGuardCost; rw [gapGuard_eq]
  simp only [seq_val, evalPLCost_val, findList_val, rLe_val, halfSeesChainsBoolCost_val, ret_val]
  cases hT : G.find? (fun g ↦ decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, C.ceilFun x₂)) <;>
    cases hB : G.find? (fun g ↦ decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, C.floorFun x₂))
  · rfl
  · rfl
  · rfl
  · simp only [seq_val, lerpLineCost_val, gapGuardChoiceCost_val]

private theorem gapGuardCost_ops_le (C : XMonotoneChains) (G : List (ℝ × ℝ)) (x₁ x₂ : ℝ)
    (hG : G.length ≤ C.floor.length + C.ceil.length) :
    (gapGuardCost C G x₁ x₂).ops ≤ 45 * (C.floor.length + C.ceil.length) ^ 2 := by
  set V := C.floor.length + C.ceil.length with hV
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold gapGuardCost
  simp only [seq_ops]
  have h1 := evalPLCost_ops_le C.ceil x₂
  have h2 := evalPLCost_ops_le C.floor x₂
  have h3 := findList_ops_le (M := 18 * V) (fun g ↦
    seq (rLe g.1 x₁) fun h1 ↦
    seq (halfSeesChainsBoolCost C g (x₂, (evalPLCost C.ceil x₂).val)) fun h2 ↦
    ret (h1 && h2)) G (fun g _ ↦ by
    have hs : (halfSeesChainsBoolCost C g (x₂, (evalPLCost C.ceil x₂).val)).ops ≤ 17 * V := by
      simpa only [← hV] using halfSeesChainsBoolCost_ops_le C g (x₂, (evalPLCost C.ceil x₂).val)
    simp only [seq_ops, rLe_ops, ret_ops]; omega)
  have h4 := findList_ops_le (M := 18 * V) (fun g ↦
    seq (rLe g.1 x₁) fun h1 ↦
    seq (halfSeesChainsBoolCost C g (x₂, (evalPLCost C.floor x₂).val)) fun h2 ↦
    ret (h1 && h2)) G (fun g _ ↦ by
    have hs : (halfSeesChainsBoolCost C g (x₂, (evalPLCost C.floor x₂).val)).ops ≤ 17 * V := by
      simpa only [← hV] using halfSeesChainsBoolCost_ops_le C g (x₂, (evalPLCost C.floor x₂).val)
    simp only [seq_ops, rLe_ops, ret_ops]; omega)
  have hG18 : G.length * (18 * V) ≤ 18 * V ^ 2 := by
    calc G.length * (18 * V) ≤ V * (18 * V) := Nat.mul_le_mul_right _ hG
      _ = 18 * V ^ 2 := by ring
  have htail : 7 * V + 23 ≤ 9 * V ^ 2 := by nlinarith
  cases (findList _ G).val with
  | none =>
    cases (findList _ G).val <;> (simp only [ret_ops]; omega)
  | some gT =>
    cases (findList _ G).val with
    | none => simp only [ret_ops]; omega
    | some gB =>
      simp only [seq_ops, lerpLineCost_ops]
      have hc := gapGuardChoiceCost_ops_le x₁ x₂
        (lerpLineCost gT x₁ x₂ (evalPLCost C.ceil x₂).val).val
        (lerpLineCost gB x₁ x₂ (evalPLCost C.floor x₂).val).val
        (evalPLCost C.ceil x₂).val (evalPLCost C.floor x₂).val
      omega

/-- Instrumented `interiorGuardsChains`. -/
noncomputable def interiorGuardsChainsCost (C : XMonotoneChains) (G : List (ℝ × ℝ)) :
    ArithResult (List (ℝ × ℝ)) :=
  seq (guardXsCost G) fun xs ↦
  filterMapList (fun p ↦ gapGuardCost C G p.1 p.2) (xs.zip xs.tail)

private theorem interiorGuardsChainsCost_val (C : XMonotoneChains) (G : List (ℝ × ℝ)) :
    (interiorGuardsChainsCost C G).val = interiorGuardsChains C G := by
  unfold interiorGuardsChainsCost; rw [interiorGuardsChains_eq]
  simp only [seq_val, guardXsCost_val, filterMapList_val]
  congr 1; funext p; exact gapGuardCost_val C G p.1 p.2

private theorem interiorGuardsChainsCost_ops_le (C : XMonotoneChains) (G : List (ℝ × ℝ))
    (hG : G.length ≤ C.floor.length + C.ceil.length) :
    (interiorGuardsChainsCost C G).ops ≤ 50 * (C.floor.length + C.ceil.length) ^ 3 := by
  set V := C.floor.length + C.ceil.length
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  unfold interiorGuardsChainsCost
  simp only [seq_ops]
  have h1 := guardXsCost_ops_le G
  have hxs_len : (guardXsCost G).val.length ≤ G.length := by
    rw [guardXsCost_val]
    rw [guardXs_eq]
    have hded : ∀ l : List ℝ, (dedupSorted l).length ≤ l.length := by
      intro l; induction l with
      | nil => simp [dedupSorted_nil]
      | cons a tl ih =>
        cases tl with
        | nil => simp [dedupSorted_singleton]
        | cons b rest =>
          rw [dedupSorted_cons_cons]; split_ifs
          · exact ih.trans (by simp)
          · simp only [List.length_cons] at ih ⊢; omega
    exact (hded _).trans (by rw [(sortRealList_perm _).length_eq, List.length_map])
  have hzip_len : ((guardXsCost G).val.zip (guardXsCost G).val.tail).length ≤ V := by
    simp only [List.length_zip, List.length_tail]; omega
  have h2 := filterMapList_ops_le (M := 45 * V ^ 2)
    (fun p : ℝ × ℝ ↦ gapGuardCost C G p.1 p.2)
    ((guardXsCost G).val.zip (guardXsCost G).val.tail)
    (fun p _ ↦ gapGuardCost_ops_le C G p.1 p.2 hG)
  nlinarith

/-- Complete instrumented Real-RAM 8-approximation algorithm matching `eightApproxChains`. -/
noncomputable def eightApproxChainsCost (C : XMonotoneChains) : ArithResult (List (ℝ × ℝ)) :=
  seq (boundaryGuardChainsCost C) fun G ↦
  seq (interiorGuardsChainsCost C G) fun Gi ↦
  ret (G ++ Gi)

theorem eightApproxChainsCost_val (C : XMonotoneChains) :
    (eightApproxChainsCost C).val = eightApproxChains C := by
  unfold eightApproxChainsCost; rw [eightApproxChains_eq]
  simp only [seq_val, ret_val, boundaryGuardChainsCost_val, interiorGuardsChainsCost_val]

theorem eightApproxChainsCost_ops_le (C : XMonotoneChains) :
    (eightApproxChainsCost C).ops ≤ 2000 * (C.floor.length + C.ceil.length) ^ 6 := by
  set V := C.floor.length + C.ceil.length
  have hV4 : 4 ≤ V := by have := C.floor_two_le; have := C.ceil_two_le; omega
  have hV3 : V ^ 3 ≤ V ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hG_len : (boundaryGuardChainsCost C).val.length ≤ V := by
    rw [boundaryGuardChainsCost_val]
    rw [boundaryGuardChains_eq]
    rw [List.length_append]
    have h1 := ceilingGuardChains_length_le C
    have h2 := floorGuardChains_length_le C
    rw [C.reflect_ceil_length] at h2
    omega
  unfold eightApproxChainsCost
  simp only [seq_ops, ret_ops, add_zero]
  have hb : (boundaryGuardChainsCost C).ops ≤ 801 * V ^ 6 := boundaryGuardChainsCost_ops_le C
  have hi : (interiorGuardsChainsCost C (boundaryGuardChainsCost C).val).ops ≤ 50 * V ^ 3 :=
    interiorGuardsChainsCost_ops_le C (boundaryGuardChainsCost C).val hG_len
  nlinarith

/-! ### Theorem 4: Polynomial-Time 8-Approximation Algorithm -/

/-- **Theorem 4** (`main.tex:269-271`): For every `$x$-monotone` simple polygon `P` with
`n = P.numVertices` vertices, the instrumented Real-RAM algorithm
`eightApproxChainsCost (chainsOf P hM)` computes a valid point half-guard cover `G` of `P`
using at most `8 * |O|` guards for any optimal half-guard cover `O`, while executing at most
`2000 * (P.numVertices + 2) ^ 6` elementary Real-RAM arithmetic and comparison operations. -/
theorem eight_approx_point_guarding
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P) :
    let res := eightApproxChainsCost (chainsOf P hM)
    let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (res.val.map fun g ↦ mkPlane g.1 g.2).toFinset
    IsHalfGuardCover P G ∧
    (∀ O : Finset (EuclideanSpace ℝ (Fin 2)), IsHalfGuardCover P O → G.card ≤ 8 * O.card) ∧
    res.ops ≤ 2000 * (P.numVertices + 2) ^ 6 := by
  set C := chainsOf P hM
  have hval : (eightApproxChainsCost C).val = eightApproxChains C := eightApproxChainsCost_val C
  dsimp only
  rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · rw [isHalfGuardCover_iff]
    refine ⟨?_, ?_⟩
    · intro g hg
      simp only [List.mem_toFinset, List.mem_map] at hg
      obtain ⟨p, hp, rfl⟩ := hg
      rw [chainsOf_region P hM]
      exact eightApproxChains_in_region C p hp
    · intro q hq
      rw [chainsOf_region P hM] at hq
      obtain ⟨g, hg, hsees⟩ := eightApproxChains_covers C q hq
      refine ⟨mkPlane g.1 g.2, List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩), ?_⟩
      exact (halfSees_iff_chainsOf hM).mpr hsees
  · intro O hO
    have hOC : IsHalfGuardCover C.toSimplePolygon O := by
      rw [isHalfGuardCover_iff] at hO ⊢
      refine ⟨fun g hg ↦ ?_, fun q hq ↦ ?_⟩
      · rw [C.polygonRegion_toSimplePolygon, ← chainsOf_region P hM]; exact hO.1 g hg
      · rw [C.polygonRegion_toSimplePolygon, ← chainsOf_region P hM] at hq
        obtain ⟨g, hg, hsees⟩ := hO.2 q hq
        exact ⟨g, hg, (halfSees_iff_chainsOf hM).mp hsees⟩
    have hlen := eightApproxChains_length_le_eight_mul C hOC
    have hcard : ((eightApproxChains C).map fun g ↦ mkPlane g.1 g.2).toFinset.card ≤
        (eightApproxChains C).length :=
      (List.toFinset_card_le _).trans (by simp)
    omega
  · have hV : C.floor.length + C.ceil.length = P.numVertices + 2 := by
      have h1 : C.floor.length + C.ceil.length - 2 = P.numVertices := chainsOf_numVertices P hM
      have h2 := C.floor_two_le
      have h3 := C.ceil_two_le
      omega
    rw [← hV]
    exact eightApproxChainsCost_ops_le C

end Papers.arxiv_2204_13143
