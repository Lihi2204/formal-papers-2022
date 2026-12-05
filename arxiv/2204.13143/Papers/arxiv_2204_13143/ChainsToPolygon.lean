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

public import Papers.arxiv_2204_13143.Defs
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Realizing `$x$-Monotone` Chains as Simple Polygons (`arXiv:2204.13143`)

Constructs the canonical `TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))` from a pair of
strictly `$x$-increasing` piecewise-linear chains `C : XMonotoneChains`, proves `IsXMonotone`,
characterizes its boundary and filled hull (`polygonRegion C.toSimplePolygon = C.region`), and
proves uniqueness of the floor and ceiling height functions from the polygon boundary.

## Main definitions

* `Papers.arxiv_2204_13143.XMonotoneChains.vertList`: cyclic vertex list (floor then reversed
  interior ceiling).
* `Papers.arxiv_2204_13143.XMonotoneChains.toSimplePolygon`: canonical `TauCeti.SimplePolygon`.

## Main results

* `Papers.arxiv_2204_13143.XMonotoneChains.toSimplePolygon_boundary`
* `Papers.arxiv_2204_13143.XMonotoneChains.toSimplePolygon_isXMonotone`
* `Papers.arxiv_2204_13143.XMonotoneChains.polygonRegion_toSimplePolygon`
* `Papers.arxiv_2204_13143.chains_eq_functions_of_boundary_eq`
* `Papers.arxiv_2204_13143.pairwise_lt_getElem`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology

/-! ### Helper Lemmas on Sorted Lists and Segments -/

theorem pairwise_lt_getElem {α : Type*} {r : α → α → Prop} {l : List α}
    (h : l.Pairwise r) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    r l[i] l[j] :=
  List.pairwise_iff_getElem.mp h i j hi hj hij

theorem sorted_x_le_of_le {pts : List (ℝ × ℝ)}
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) {i j : ℕ}
    (hi : i < pts.length) (hj : j < pts.length) (hij : i ≤ j) :
    pts[i].1 ≤ pts[j].1 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (pairwise_lt_getElem hs hi hj hlt).le

theorem mem_affineSegment_plane_iff {a b : ℝ × ℝ} (hab : a.1 < b.1)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ affineSegment ℝ (mkPlane a.1 a.2) (mkPlane b.1 b.2) ↔
      a.1 ≤ p 0 ∧ p 0 ≤ b.1 ∧ p 1 = a.2 + (b.2 - a.2) * ((p 0 - a.1) / (b.1 - a.1)) := by
  rw [affineSegment_eq_segment, mem_segment_iff_lineHeight (by simpa using hab)]
  simp only [mem_Icc, lineHeight_eq, mkPlane_zero, mkPlane_one, and_assoc]

theorem exists_edge_of_mem_Icc {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length)
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) {x : ℝ}
    (hx1 : (pts.head (List.ne_nil_of_length_pos (by omega))).1 ≤ x)
    (hx2 : x ≤ (pts.getLast (List.ne_nil_of_length_pos (by omega))).1) :
    ∃ (i : ℕ) (hi : i + 1 < pts.length), pts[i].1 ≤ x ∧ x ≤ pts[i + 1].1 := by
  induction pts with
  | nil => simp at h2
  | cons a tl ih =>
    match tl with
    | [] => simp at h2
    | [b] =>
      exact ⟨0, by simp, by simpa using hx1, by simpa using hx2⟩
    | b :: c :: rest =>
      by_cases hxb : x ≤ b.1
      · exact ⟨0, by simp, by simpa using hx1, hxb⟩
      · have hs' := (List.pairwise_cons.mp hs).2
        obtain ⟨i, hi, h1, h2'⟩ := ih (by simp) hs' (le_of_not_ge hxb) (by simpa using hx2)
        exact ⟨i + 1, by simpa using hi, h1, h2'⟩

/-! ### Forward Direction: `XMonotoneChains → TauCeti.SimplePolygon` -/

namespace XMonotoneChains

variable (C : XMonotoneChains)

/-- Cyclic vertex list of `C`: floor left-to-right, then interior ceiling vertices right-to-left. -/
def vertList : List (ℝ × ℝ) :=
  C.floor ++ (C.ceil.drop 1).dropLast.reverse

theorem vertList_eq : C.vertList = C.floor ++ (C.ceil.drop 1).dropLast.reverse := by rfl

theorem length_vertList : C.vertList.length = C.floor.length + C.ceil.length - 2 := by
  simp only [vertList, List.length_append, List.length_reverse, List.length_dropLast,
    List.length_drop]
  have hf := C.floor_two_le
  have hc := C.ceil_two_le
  omega

theorem three_le_length_vertList : 3 ≤ C.vertList.length := by
  rw [C.length_vertList]
  have hf := C.floor_two_le
  have hc := C.ceil_two_le
  by_contra hlt
  have hf2 : C.floor.length = 2 := by omega
  have hc2 : C.ceil.length = 2 := by omega
  match hfl : C.floor, hcl : C.ceil with
  | [f0, f1], [c0, c1] =>
    have hl : f0 = c0 := by simpa [hfl, hcl] using C.left_eq
    have hr : f1 = c1 := by simpa [hfl, hcl] using C.right_eq
    have hlt' : f0.1 < f1.1 := by
      have h := C.xL_lt_xR
      simp only [XMonotoneChains.xL_eq, XMonotoneChains.xR_eq, C.leftPt_eq_floor_head,
    C.rightPt_eq_floor_getLast, hfl,
        List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at h
      exact h
    have hmid := C.floor_lt_ceil ((f0.1 + f1.1) / 2)
      (by simp [hfl]; linarith) (by simp [hfl]; linarith)
    simp [hfl, hcl, hl, hr] at hmid
  | f0 :: f1 :: f2 :: _, _ => simp [hfl] at hf2
  | [], _ => simp [hfl] at hf2
  | [_], _ => simp [hfl] at hf2
  | _, [] => simp [hcl] at hc2
  | _, [_] => simp [hcl] at hc2
  | _, c0 :: c1 :: c2 :: _ => simp [hcl] at hc2

instance neZero_length_vertList : NeZero C.vertList.length :=
  ⟨by have := C.three_le_length_vertList; omega⟩

/-- The underlying `Polygon` of `C` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) C.vertList.length :=
  ⟨fun i ↦ mkPlane C.vertList[i].1 C.vertList[i].2⟩

private theorem vertList_getElem_floor {i : ℕ} (hi : i < C.floor.length) :
    C.vertList[i]'(by rw [C.length_vertList]; have := C.ceil_two_le; omega) = C.floor[i] := by
  simp [vertList, List.getElem_append_left hi]

private theorem vertList_getElem_ceil {k : ℕ} (hk1 : C.floor.length ≤ k)
    (hk2 : k < C.vertList.length) :
    C.vertList[k] =
      C.ceil[C.vertList.length - k]'(by
        rw [C.length_vertList] at hk2 ⊢; have := C.ceil_two_le; omega) := by
  have hlen := C.length_vertList
  have hc := C.ceil_two_le
  simp only [vertList, List.getElem_append_right hk1, List.getElem_reverse,
    List.getElem_dropLast, List.getElem_drop, List.length_dropLast, List.length_drop,
    List.length_append, List.length_reverse]
  congr 1
  omega

private theorem toPolygon_edge_floor {i : Fin C.vertList.length} (hi : i.val + 1 < C.floor.length) :
    C.toPolygon i = mkPlane C.floor[i.val].1 C.floor[i.val].2 ∧
    C.toPolygon (finRotate C.vertList.length i) =
      mkPlane C.floor[i.val + 1].1 C.floor[i.val + 1].2 := by
  have hlen := C.length_vertList
  have hc := C.ceil_two_le
  have hrot : (finRotate C.vertList.length i).val = i.val + 1 := by
    have hlt : i.val + 1 < C.vertList.length := by omega
    rw [finRotate_apply]
    have : (i.val + 1) % C.vertList.length = i.val + 1 := Nat.mod_eq_of_lt hlt
    simpa [Fin.val_add] using this
  refine ⟨?_, ?_⟩
  · change mkPlane C.vertList[i.val].1 C.vertList[i.val].2 = _
    rw [C.vertList_getElem_floor (by omega)]
  · change mkPlane C.vertList[(finRotate C.vertList.length i).val].1
        C.vertList[(finRotate C.vertList.length i).val].2 = _
    simp_rw [hrot]
    rw [C.vertList_getElem_floor hi]

private theorem toPolygon_edge_ceil {i : Fin C.vertList.length}
    (hi : C.floor.length - 1 ≤ i.val) :
    C.toPolygon i =
      mkPlane (C.ceil[C.vertList.length - 1 - i.val + 1]'(by
        have := C.length_vertList; have := C.floor_two_le; have := C.ceil_two_le; omega)).1
        (C.ceil[C.vertList.length - 1 - i.val + 1]'(by
          have := C.length_vertList; have := C.floor_two_le; have := C.ceil_two_le; omega)).2 ∧
    C.toPolygon (finRotate C.vertList.length i) =
      mkPlane (C.ceil[C.vertList.length - 1 - i.val]'(by
        have := C.length_vertList; have := C.floor_two_le; have := C.ceil_two_le; omega)).1
        (C.ceil[C.vertList.length - 1 - i.val]'(by
          have := C.length_vertList; have := C.floor_two_le; have := C.ceil_two_le; omega)).2 := by
  have hlen := C.length_vertList
  have hf := C.floor_two_le
  have hc := C.ceil_two_le
  set j := C.vertList.length - 1 - i.val
  have hj : j + 1 < C.ceil.length := by omega
  constructor
  · change mkPlane C.vertList[i.val].1 C.vertList[i.val].2 = _
    by_cases heq : i.val = C.floor.length - 1
    · rw [C.vertList_getElem_floor (by omega)]
      have h1 : C.floor[i.val]'(by omega) = C.rightPt := by
        have := C.floor_getElem_last_eq_rightPt
        simpa [heq] using this
      have h2 : C.ceil[j + 1]'hj = C.rightPt := by
        have hjc : j + 1 = C.ceil.length - 1 := by omega
        have := C.ceil_getElem_last_eq_rightPt
        simpa [hjc] using this
      rw [h1, h2]
    · rw [C.vertList_getElem_ceil (by omega) i.isLt]
      have hidx : C.vertList.length - i.val = j + 1 := by omega
      have hpt : C.ceil[C.vertList.length - i.val]'(by omega) = C.ceil[j + 1]'hj := by
        congr 1
      rw [hpt]
  · change mkPlane C.vertList[(finRotate C.vertList.length i).val].1
        C.vertList[(finRotate C.vertList.length i).val].2 = _
    by_cases hlast : i.val + 1 = C.vertList.length
    · have hrot0 : (finRotate C.vertList.length i).val = 0 := by
        rw [finRotate_apply]
        simp [Fin.val_add, hlast]
      simp_rw [hrot0]
      rw [C.vertList_getElem_floor (by omega), C.floor_getElem_zero_eq_leftPt]
      have hj0 : j = 0 := by omega
      have h2 : C.ceil[j]'(by omega) = C.leftPt := by
        have := C.ceil_getElem_zero_eq_leftPt
        simpa [hj0] using this
      rw [h2]
    · have hrot : (finRotate C.vertList.length i).val = i.val + 1 := by
        rw [finRotate_apply]
        have hlt : i.val + 1 < C.vertList.length := by omega
        simpa [Fin.val_add] using Nat.mod_eq_of_lt hlt
      simp_rw [hrot]
      rw [C.vertList_getElem_ceil (by omega) (by omega)]
      have hidx : C.vertList.length - (i.val + 1) = j := by omega
      have hpt : C.ceil[C.vertList.length - (i.val + 1)]'(by omega) = C.ceil[j]'(by omega) := by
        congr 1
      rw [hpt]

private theorem mem_edgeSet_floor_iff {i : Fin C.vertList.length} (hi : i.val + 1 < C.floor.length)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.toPolygon.edgeSet ℝ i ↔
      C.floor[i.val].1 ≤ p 0 ∧ p 0 ≤ C.floor[i.val + 1].1 ∧ p 1 = C.floorFun (p 0) := by
  have ⟨h1, h2⟩ := C.toPolygon_edge_floor hi
  have hlt : C.floor[i.val].1 < C.floor[i.val + 1].1 :=
    pairwise_lt_getElem C.floor_sorted (by omega) hi (by omega)
  rw [Polygon.edgeSet, h1, h2, mem_affineSegment_plane_iff hlt]
  constructor
  · rintro ⟨hx1, hx2, hy⟩
    refine ⟨hx1, hx2, ?_⟩
    rw [hy, C.floorFun_on_edge hi hx1 hx2]
  · rintro ⟨hx1, hx2, hy⟩
    refine ⟨hx1, hx2, ?_⟩
    rw [hy, C.floorFun_on_edge hi hx1 hx2]

private theorem mem_edgeSet_ceil_iff {i : Fin C.vertList.length}
    (hi : C.floor.length - 1 ≤ i.val) {j : ℕ} (hjeq : j = C.vertList.length - 1 - i.val)
    (hj : j + 1 < C.ceil.length) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C.toPolygon.edgeSet ℝ i ↔
      C.ceil[j].1 ≤ p 0 ∧ p 0 ≤ C.ceil[j + 1].1 ∧ p 1 = C.ceilFun (p 0) := by
  have ⟨h1, h2⟩ := C.toPolygon_edge_ceil hi
  have hlt : C.ceil[j].1 < C.ceil[j + 1].1 :=
    pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
  have h1' : C.toPolygon i = mkPlane C.ceil[j + 1].1 C.ceil[j + 1].2 := by
    rw [h1]; congr 2 <;> simp [hjeq]
  have h2' : C.toPolygon (finRotate C.vertList.length i) = mkPlane C.ceil[j].1 C.ceil[j].2 := by
    rw [h2]; congr 2 <;> simp [hjeq]
  rw [Polygon.edgeSet, h1', h2', affineSegment_comm, mem_affineSegment_plane_iff hlt]
  constructor
  · rintro ⟨hx1, hx2, hy⟩
    refine ⟨hx1, hx2, ?_⟩
    rw [hy, C.ceilFun_on_edge hj hx1 hx2]
  · rintro ⟨hx1, hx2, hy⟩
    refine ⟨hx1, hx2, ?_⟩
    rw [hy, C.ceilFun_on_edge hj hx1 hx2]

private theorem finRotate_eq_of_val_succ {n : ℕ} {a b : Fin n}
    (h : b.val = a.val + 1) : b = finRotate n a := by
  ext
  rw [finRotate_apply, Fin.val_add]
  have hlt : a.val + 1 < n := by omega
  simpa [h] using (Nat.mod_eq_of_lt hlt).symm

private theorem finRotate_last_eq_zero {n : ℕ} {a b : Fin n}
    (ha : a.val + 1 = n) (hb : b.val = 0) : b = finRotate n a := by
  ext
  rw [finRotate_apply, Fin.val_add]
  simp [ha, hb]

private theorem floor_ceil_meet_at_endpoint {i₁ i₂ : Fin C.vertList.length}
    {x : EuclideanSpace ℝ (Fin 2)} (h1 : i₁.val + 1 < C.floor.length)
    (h2 : C.floor.length - 1 ≤ i₂.val)
    (hx₁ : x ∈ C.toPolygon.edgeSet ℝ i₁) (hx₂ : x ∈ C.toPolygon.edgeSet ℝ i₂) :
    (i₂ = finRotate C.vertList.length i₁ ∧ x = C.toPolygon i₂) ∨
    (i₁ = finRotate C.vertList.length i₂ ∧ x = C.toPolygon i₁) := by
  have hlen := C.length_vertList
  have hf := C.floor_two_le
  have hc := C.ceil_two_le
  set j₂ := C.vertList.length - 1 - i₂.val
  have hj₂ : j₂ + 1 < C.ceil.length := by omega
  rw [C.mem_edgeSet_floor_iff h1] at hx₁
  rw [C.mem_edgeSet_ceil_iff h2 rfl hj₂] at hx₂
  have hxL_le : C.xL ≤ x 0 := by
    have h0 : C.floor[0].1 ≤ C.floor[i₁.val].1 :=
      sorted_x_le_of_le C.floor_sorted (by omega) (by omega) (Nat.zero_le i₁.val)
    rw [XMonotoneChains.xL_eq, ← C.floor_getElem_zero_eq_leftPt]
    exact h0.trans hx₁.1
  have hx_leR : x 0 ≤ C.xR := by
    have hlast : C.floor[i₁.val + 1].1 ≤ C.floor[C.floor.length - 1].1 :=
      sorted_x_le_of_le C.floor_sorted h1 (by omega) (by omega)
    rw [XMonotoneChains.xR_eq, ← C.floor_getElem_last_eq_rightPt]
    exact hx₁.2.1.trans hlast
  have heq_y : C.floorFun (x 0) = C.ceilFun (x 0) := hx₁.2.2.symm.trans hx₂.2.2
  rcases eq_or_lt_of_le hxL_le with hL | hL
  · have hi1 : i₁.val = 0 := by
      by_contra h0
      have hlt0 : C.floor[0].1 < C.floor[i₁.val].1 :=
        pairwise_lt_getElem C.floor_sorted (by omega) (by omega) (by omega)
      rw [C.floor_getElem_zero_eq_leftPt] at hlt0
      linarith [hx₁.1]
    have hj2 : j₂ = 0 := by
      by_contra h0
      have hlt0 : C.ceil[0].1 < C.ceil[j₂].1 :=
        pairwise_lt_getElem C.ceil_sorted (by omega) (by omega) (by omega)
      rw [C.ceil_getElem_zero_eq_leftPt] at hlt0
      linarith [hx₂.1]
    right
    refine ⟨finRotate_last_eq_zero (by omega) hi1, ?_⟩
    rw [(C.toPolygon_edge_floor h1).1]
    have hhd : C.floor[i₁.val]'(by omega) = C.leftPt := by
      simpa [hi1] using C.floor_getElem_zero_eq_leftPt
    rw [hhd]
    ext idx
    fin_cases idx
    · simpa using hL.symm
    · simp only [mkPlane_one, Fin.mk_one, Fin.isValue]
      rw [hx₁.2.2, ← hL, C.floorFun_xL]
  · rcases eq_or_lt_of_le hx_leR with hR | hR
    · have hi1 : i₁.val + 1 = C.floor.length - 1 := by
        by_contra hneR
        have hltR : C.floor[i₁.val + 1].1 < C.floor[C.floor.length - 1].1 :=
          pairwise_lt_getElem C.floor_sorted h1 (by omega) (by omega)
        rw [C.floor_getElem_last_eq_rightPt] at hltR
        linarith [hx₁.2.1]
      have hj2 : j₂ + 1 = C.ceil.length - 1 := by
        by_contra hneR
        have hltR : C.ceil[j₂ + 1].1 < C.ceil[C.ceil.length - 1].1 :=
          pairwise_lt_getElem C.ceil_sorted hj₂ (by omega) (by omega)
        rw [C.ceil_getElem_last_eq_rightPt] at hltR
        linarith [hx₂.2.1]
      left
      refine ⟨finRotate_eq_of_val_succ (by omega), ?_⟩
      rw [(C.toPolygon_edge_ceil h2).1]
      have hl : C.ceil[j₂ + 1]'hj₂ = C.rightPt := by
        simpa [hj2] using C.ceil_getElem_last_eq_rightPt
      have hl' : C.ceil[C.vertList.length - 1 - i₂.val + 1]'(by omega) = C.rightPt := hl
      rw [hl']
      ext idx
      fin_cases idx
      · simpa using hR
      · simp only [mkPlane_one, Fin.mk_one, Fin.isValue]
        rw [hx₁.2.2, hR, C.floorFun_xR]
    · have hlt_fc := C.floor_lt_ceil (x 0) (by rw [← C.leftPt_eq_floor_head]; exact hL)
        (by rw [← C.rightPt_eq_floor_getLast]; exact hR)
      exact absurd heq_y hlt_fc.ne

theorem toPolygon_isSimple : C.toPolygon.IsSimple ℝ := by
  have hlen := C.length_vertList
  have hf := C.floor_two_le
  have hc := C.ceil_two_le
  refine ⟨fun i heq ↦ ?_, fun i₁ i₂ x hne hx₁ hx₂ ↦ ?_⟩
  · by_cases hi : i.val + 1 < C.floor.length
    · have ⟨h1, h2⟩ := C.toPolygon_edge_floor hi
      have hlt : C.floor[i.val].1 < C.floor[i.val + 1].1 :=
        pairwise_lt_getElem C.floor_sorted (by omega) hi (by omega)
      have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h1.symm.trans (heq.trans h2))
      simp only [mkPlane_zero] at hx
      exact hlt.ne hx
    · have ⟨h1, h2⟩ := C.toPolygon_edge_ceil (by omega : C.floor.length - 1 ≤ i.val)
      set j := C.vertList.length - 1 - i.val
      have hj : j + 1 < C.ceil.length := by omega
      have hlt : C.ceil[j].1 < C.ceil[j + 1].1 :=
        pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
      have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h1.symm.trans (heq.trans h2))
      simp only [mkPlane_zero] at hx
      exact hlt.ne' hx
  · by_cases h1 : i₁.val + 1 < C.floor.length <;> by_cases h2 : i₂.val + 1 < C.floor.length
    · rw [C.mem_edgeSet_floor_iff h1] at hx₁
      rw [C.mem_edgeSet_floor_iff h2] at hx₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : C.floor[i₁.val + 1].1 ≤ C.floor[i₂.val].1 :=
          sorted_x_le_of_le C.floor_sorted h1 (by omega) (by omega)
        have hxeq : x 0 = C.floor[i₂.val].1 := le_antisymm (hx₁.2.1.trans hle) hx₂.1
        have hi2 : i₂.val = i₁.val + 1 := by
          by_contra hne2
          have hlt2 : C.floor[i₁.val + 1].1 < C.floor[i₂.val].1 :=
            pairwise_lt_getElem C.floor_sorted h1 (by omega) (by omega)
          linarith [hx₁.2.1, hx₂.1]
        left
        refine ⟨finRotate_eq_of_val_succ hi2, ?_⟩
        rw [(C.toPolygon_edge_floor h2).1]
        ext idx
        fin_cases idx
        · simpa using hxeq
        · simp only [mkPlane_one, Fin.mk_one, Fin.isValue]
          rw [hx₂.2.2, hxeq, C.floorFun_mem (List.getElem_mem _)]
      · have hle : C.floor[i₂.val + 1].1 ≤ C.floor[i₁.val].1 :=
          sorted_x_le_of_le C.floor_sorted h2 (by omega) (by omega)
        have hxeq : x 0 = C.floor[i₁.val].1 := le_antisymm (hx₂.2.1.trans hle) hx₁.1
        have hi1 : i₁.val = i₂.val + 1 := by
          by_contra hne1
          have hlt1 : C.floor[i₂.val + 1].1 < C.floor[i₁.val].1 :=
            pairwise_lt_getElem C.floor_sorted h2 (by omega) (by omega)
          linarith [hx₂.2.1, hx₁.1]
        right
        refine ⟨finRotate_eq_of_val_succ hi1, ?_⟩
        rw [(C.toPolygon_edge_floor h1).1]
        ext idx
        fin_cases idx
        · simpa using hxeq
        · simp only [mkPlane_one, Fin.mk_one, Fin.isValue]
          rw [hx₁.2.2, hxeq, C.floorFun_mem (List.getElem_mem _)]
    · exact C.floor_ceil_meet_at_endpoint h1 (by omega) hx₁ hx₂
    · exact (C.floor_ceil_meet_at_endpoint h2 (by omega) hx₂ hx₁).symm
    · have h1' : C.floor.length - 1 ≤ i₁.val := by omega
      have h2' : C.floor.length - 1 ≤ i₂.val := by omega
      set j₁ := C.vertList.length - 1 - i₁.val
      set j₂ := C.vertList.length - 1 - i₂.val
      have hj₁ : j₁ + 1 < C.ceil.length := by omega
      have hj₂ : j₂ + 1 < C.ceil.length := by omega
      rw [C.mem_edgeSet_ceil_iff h1' rfl hj₁] at hx₁
      rw [C.mem_edgeSet_ceil_iff h2' rfl hj₂] at hx₂
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : C.ceil[j₂ + 1].1 ≤ C.ceil[j₁].1 :=
          sorted_x_le_of_le C.ceil_sorted hj₂ (by omega) (by omega)
        have hxeq : x 0 = C.ceil[j₁].1 := le_antisymm (hx₂.2.1.trans hle) hx₁.1
        have hj12 : j₁ = j₂ + 1 := by
          by_contra hne2
          have hlt2 : C.ceil[j₂ + 1].1 < C.ceil[j₁].1 :=
            pairwise_lt_getElem C.ceil_sorted hj₂ (by omega) (by omega)
          linarith [hx₂.2.1, hx₁.1]
        left
        refine ⟨finRotate_eq_of_val_succ (by omega), ?_⟩
        rw [(C.toPolygon_edge_ceil h2').1]
        have hpt : C.ceil[C.vertList.length - 1 - i₂.val + 1]'(by omega) =
            C.ceil[j₁]'(by omega) := by
          congr 1; omega
        rw [hpt]
        ext idx
        fin_cases idx
        · simpa using hxeq
        · simp only [mkPlane_one, Fin.mk_one, Fin.isValue]
          rw [hx₁.2.2, hxeq, C.ceilFun_mem (List.getElem_mem _)]
      · have hle : C.ceil[j₁ + 1].1 ≤ C.ceil[j₂].1 :=
          sorted_x_le_of_le C.ceil_sorted hj₁ (by omega) (by omega)
        have hxeq : x 0 = C.ceil[j₂].1 := le_antisymm (hx₁.2.1.trans hle) hx₂.1
        have hj21 : j₂ = j₁ + 1 := by
          by_contra hne1
          have hlt1 : C.ceil[j₁ + 1].1 < C.ceil[j₂].1 :=
            pairwise_lt_getElem C.ceil_sorted hj₁ (by omega) (by omega)
          linarith [hx₁.2.1, hx₂.1]
        right
        refine ⟨finRotate_eq_of_val_succ (by omega), ?_⟩
        rw [(C.toPolygon_edge_ceil h1').1]
        have hpt : C.ceil[C.vertList.length - 1 - i₁.val + 1]'(by omega) =
            C.ceil[j₂]'(by omega) := by
          congr 1; omega
        rw [hpt]
        ext idx
        fin_cases idx
        · simpa using hxeq
        · simp only [mkPlane_one, Fin.mk_one, Fin.isValue]
          rw [hx₂.2.2, hxeq, C.ceilFun_mem (List.getElem_mem _)]

/-- The genuine `TauCeti.SimplePolygon` realized by `C : XMonotoneChains`. -/
noncomputable def toSimplePolygon : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) where
  numVertices := C.vertList.length
  toPolygon := C.toPolygon
  isSimple := C.toPolygon_isSimple

theorem toSimplePolygon_numVertices : C.toSimplePolygon.numVertices = C.vertList.length := by rfl

theorem toSimplePolygon_apply (i : Fin C.toSimplePolygon.numVertices) :
    C.toSimplePolygon.toPolygon i =
      let v := C.vertList[i.val]'(by rw [← C.toSimplePolygon_numVertices]; exact i.isLt)
      mkPlane v.1 v.2 := by
  rfl

theorem toSimplePolygon_boundary :
    C.toSimplePolygon.toPolygon.boundary ℝ =
      {p | C.xL ≤ p 0 ∧ p 0 ≤ C.xR ∧ (p 1 = C.floorFun (p 0) ∨ p 1 = C.ceilFun (p 0))} := by
  have hlen := C.length_vertList
  have hf := C.floor_two_le
  have hc := C.ceil_two_le
  change C.toPolygon.boundary ℝ = _
  ext p
  rw [Polygon.mem_boundary_iff]
  constructor
  · rintro ⟨i, hi⟩
    change p ∈ C.toPolygon.edgeSet ℝ i at hi
    by_cases hfl : i.val + 1 < C.floor.length
    · rw [C.mem_edgeSet_floor_iff hfl] at hi
      have h0 : C.floor[0].1 ≤ C.floor[i.val].1 :=
        sorted_x_le_of_le C.floor_sorted (by omega) (by omega) (Nat.zero_le i.val)
      have h1 : C.floor[i.val + 1].1 ≤ C.floor[C.floor.length - 1].1 :=
        sorted_x_le_of_le C.floor_sorted hfl (by omega) (by omega)
      exact ⟨by rw [XMonotoneChains.xL_eq, ← C.floor_getElem_zero_eq_leftPt]; exact h0.trans hi.1,
        by rw [XMonotoneChains.xR_eq, ← C.floor_getElem_last_eq_rightPt]; exact hi.2.1.trans h1,
        .inl hi.2.2⟩
    · have hfl' : C.floor.length - 1 ≤ i.val := by omega
      set j := C.vertList.length - 1 - i.val
      have hj : j + 1 < C.ceil.length := by omega
      rw [C.mem_edgeSet_ceil_iff hfl' rfl hj] at hi
      have h0 : C.ceil[0].1 ≤ C.ceil[j].1 :=
        sorted_x_le_of_le C.ceil_sorted (by omega) (by omega) (Nat.zero_le j)
      have h1 : C.ceil[j + 1].1 ≤ C.ceil[C.ceil.length - 1].1 :=
        sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
      exact ⟨by rw [XMonotoneChains.xL_eq, ← C.ceil_getElem_zero_eq_leftPt]; exact h0.trans hi.1,
        by rw [XMonotoneChains.xR_eq, ← C.ceil_getElem_last_eq_rightPt]; exact hi.2.1.trans h1,
        .inr hi.2.2⟩
  · rintro ⟨hxL, hxR, hy | hy⟩
    · have hxL' : (C.floor.head C.floor_ne_nil).1 ≤ p 0 := by
        rw [← C.leftPt_eq_floor_head]; exact hxL
      have hxR' : p 0 ≤ (C.floor.getLast C.floor_ne_nil).1 := by
        rw [← C.rightPt_eq_floor_getLast]; exact hxR
      obtain ⟨i, hi, h1, h2⟩ := exists_edge_of_mem_Icc C.floor_two_le C.floor_sorted hxL' hxR'
      exact ⟨⟨i, by omega⟩, (C.mem_edgeSet_floor_iff hi).mpr ⟨h1, h2, hy⟩⟩
    · have hxL' : (C.ceil.head C.ceil_ne_nil).1 ≤ p 0 := by
        rw [← C.leftPt_eq_ceil_head]; exact hxL
      have hxR' : p 0 ≤ (C.ceil.getLast C.ceil_ne_nil).1 := by
        rw [← C.rightPt_eq_ceil_getLast]; exact hxR
      obtain ⟨j, hj, h1, h2⟩ := exists_edge_of_mem_Icc C.ceil_two_le C.ceil_sorted hxL' hxR'
      let k : Fin C.vertList.length := ⟨C.vertList.length - 1 - j, by omega⟩
      have hk : C.floor.length - 1 ≤ k.val := by dsimp [k]; omega
      have hjk : j = C.vertList.length - 1 - k.val := by dsimp [k]; omega
      exact ⟨k, (C.mem_edgeSet_ceil_iff hk hjk hj).mpr ⟨h1, h2, hy⟩⟩

theorem toSimplePolygon_isXMonotone : IsXMonotone C.toSimplePolygon := by
  rw [isXMonotone_iff]
  intro x
  have hsub : {p ∈ C.toSimplePolygon.toPolygon.boundary ℝ | p 0 = x} ⊆
      ({mkPlane x (C.floorFun x), mkPlane x (C.ceilFun x)} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p ⟨hp, hpx⟩
    rw [C.toSimplePolygon_boundary] at hp
    rcases hp.2.2 with hy | hy
    · left; rw [← hpx, ← hy, mkPlane_eta]
    · right; simp only [mem_singleton_iff]; rw [← hpx, ← hy, mkPlane_eta]
  have hpair : ({mkPlane x (C.floorFun x), mkPlane x (C.ceilFun x)} :
      Set (EuclideanSpace ℝ (Fin 2))).encard ≤ 2 := by
    calc ({mkPlane x (C.floorFun x), mkPlane x (C.ceilFun x)} :
            Set (EuclideanSpace ℝ (Fin 2))).encard
        ≤ ({mkPlane x (C.ceilFun x)} : Set (EuclideanSpace ℝ (Fin 2))).encard + 1 :=
          Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; norm_num
  exact (Set.encard_le_encard hsub).trans hpair

theorem isBounded_region : Bornology.IsBounded C.region := by
  have hcp : IsCompact (Icc C.xL C.xR) := isCompact_Icc
  have hfb : Bornology.IsBounded (C.floorFun '' Icc C.xL C.xR) :=
    (hcp.image_of_continuousOn C.continuousOn_floorFun).isBounded
  have hcb : Bornology.IsBounded (C.ceilFun '' Icc C.xL C.xR) :=
    (hcp.image_of_continuousOn C.continuousOn_ceilFun).isBounded
  obtain ⟨Rf, hRf⟩ := hfb.subset_closedBall (0 : ℝ)
  obtain ⟨Rc, hRc⟩ := hcb.subset_closedBall (0 : ℝ)
  set M := max (max |C.xL| |C.xR|) (max (max Rf Rc) 0)
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2 * M, fun p hp ↦ ?_⟩
  rw [C.mem_region_iff] at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx0 : |p 0| ≤ M := by
    have h1 : |p 0| ≤ max |C.xL| |C.xR| :=
      abs_le.mpr ⟨by linarith [neg_abs_le C.xL, le_max_left |C.xL| |C.xR|, hp.1],
        by linarith [le_abs_self C.xR, le_max_right |C.xL| |C.xR|, hp.2.1]⟩
    exact h1.trans (le_max_left _ _)
  have hf_le : |C.floorFun (p 0)| ≤ M := by
    have hmem : C.floorFun (p 0) ∈ Metric.closedBall (0 : ℝ) Rf :=
      hRf ⟨p 0, ⟨hp.1, hp.2.1⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hc_le : |C.ceilFun (p 0)| ≤ M := by
    have hmem : C.ceilFun (p 0) ∈ Metric.closedBall (0 : ℝ) Rc :=
      hRc ⟨p 0, ⟨hp.1, hp.2.1⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hy0 : |p 1| ≤ M :=
    abs_le.mpr ⟨by linarith [neg_abs_le (C.floorFun (p 0)), hp.2.2.1],
      by linarith [le_abs_self (C.ceilFun (p 0)), hp.2.2.2]⟩
  have hM0 : 0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2, ‖p i‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩

theorem isClosed_region : IsClosed C.region := by
  have hcont0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h1 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | C.xL ≤ p 0} :=
    isClosed_le continuous_const hcont0
  have h2 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ C.xR} :=
    isClosed_le hcont0 continuous_const
  have h3 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | C.floorFun (p 0) ≤ p 1} :=
    isClosed_le (C.continuous_floorFun.comp hcont0) hcont1
  have h4 : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 1 ≤ C.ceilFun (p 0)} :=
    isClosed_le hcont1 (C.continuous_ceilFun.comp hcont0)
  have heq : C.region =
      ({p | C.xL ≤ p 0} ∩ {p | p 0 ≤ C.xR}) ∩
      ({p | C.floorFun (p 0) ≤ p 1} ∩ {p | p 1 ≤ C.ceilFun (p 0)}) := by
    ext p; rw [C.mem_region_iff]; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private theorem open_interior_subset_region :
    {p : EuclideanSpace ℝ (Fin 2) |
      C.xL < p 0 ∧ p 0 < C.xR ∧ C.floorFun (p 0) < p 1 ∧ p 1 < C.ceilFun (p 0)} ⊆
    interior C.region := by
  have hcont0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hcont1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | C.xL < p 0} :=
    isOpen_lt continuous_const hcont0
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 < C.xR} :=
    isOpen_lt hcont0 continuous_const
  have h3 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | C.floorFun (p 0) < p 1} :=
    isOpen_lt (C.continuous_floorFun.comp hcont0) hcont1
  have h4 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 1 < C.ceilFun (p 0)} :=
    isOpen_lt hcont1 (C.continuous_ceilFun.comp hcont0)
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) |
      C.xL < p 0 ∧ p 0 < C.xR ∧ C.floorFun (p 0) < p 1 ∧ p 1 < C.ceilFun (p 0)} := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) |
        C.xL < p 0 ∧ p 0 < C.xR ∧ C.floorFun (p 0) < p 1 ∧ p 1 < C.ceilFun (p 0)} =
        ({p | C.xL < p 0} ∩ {p | p 0 < C.xR}) ∩
        ({p | C.floorFun (p 0) < p 1} ∩ {p | p 1 < C.ceilFun (p 0)}) := by
      ext p; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]; exact (h1.inter h2).inter (h3.inter h4)
  exact interior_maximal
    (fun p hp ↦ C.mem_region_iff.mpr ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) hopen

private theorem frontier_region_subset_boundary :
    frontier C.region ⊆ C.toSimplePolygon.toPolygon.boundary ℝ := by
  intro p hp
  have hmem : p ∈ C.region := C.isClosed_region.frontier_subset hp
  rw [C.mem_region_iff] at hmem
  rw [C.toSimplePolygon_boundary]
  refine ⟨hmem.1, hmem.2.1, ?_⟩
  by_contra hne
  push Not at hne
  have hfl : C.floorFun (p 0) < p 1 := lt_of_le_of_ne hmem.2.2.1 (Ne.symm hne.1)
  have hcl : p 1 < C.ceilFun (p 0) := lt_of_le_of_ne hmem.2.2.2 hne.2
  have hxL : C.xL < p 0 := by
    rcases eq_or_lt_of_le hmem.1 with heq | hlt
    · rw [← heq] at hfl hcl
      rw [C.floorFun_xL] at hfl
      rw [C.ceilFun_xL] at hcl
      linarith
    · exact hlt
  have hxR : p 0 < C.xR := by
    rcases eq_or_lt_of_le hmem.2.1 with heq | hlt
    · rw [heq] at hfl hcl
      rw [C.floorFun_xR] at hfl
      rw [C.ceilFun_xR] at hcl
      linarith
    · exact hlt
  exact hp.2 (C.open_interior_subset_region ⟨hxL, hxR, hfl, hcl⟩)

private theorem not_mem_filledHull_of_ray {K : Set (EuclideanSpace ℝ (Fin 2))}
    {p v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hdisj : ∀ t : ℝ, 0 ≤ t → p + t • v ∉ K) :
    p ∉ TauCeti.filledHull K := by
  intro hp
  let ray : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ p + t • v) '' Ici 0
  have hcont : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hconn : IsPreconnected ray := isPreconnected_Ici.image _ hcont.continuousOn
  have hsub : ray ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩; exact hdisj t ht
  have hpray : p ∈ ray := ⟨0, le_rfl, by simp⟩
  obtain ⟨R, hR⟩ := ((TauCeti.mem_filledHull_iff.mp hp).subset
    (hconn.subset_connectedComponentIn hpray hsub)).subset_closedBall p
  have hpos : (0 : ℝ) < |R| + 1 := by positivity
  have hmem := Metric.mem_closedBall.mp (hR ⟨|R| + 1, hpos.le, rfl⟩)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs,
    abs_of_pos hpos] at hmem
  linarith [le_abs_self R]

/-- **Region characterization**: the filled hull `polygonRegion C.toSimplePolygon` equals the
analytic region `C.region` between the floor and ceiling chains. -/
theorem polygonRegion_toSimplePolygon : polygonRegion C.toSimplePolygon = C.region := by
  rw [polygonRegion_eq_filledHull]
  refine Subset.antisymm (fun p hp ↦ ?_) ?_
  · by_contra hnot
    rw [C.mem_region_iff] at hnot
    push Not at hnot
    have hbdy := C.toSimplePolygon_boundary
    have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖mkPlane a b‖ = 1 := by
      intro a b hab
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [mkPlane_zero, mkPlane_one, Real.norm_eq_abs, sq_abs, hab, Real.sqrt_one]
    by_cases h1 : C.xL ≤ p 0
    · by_cases h2 : p 0 ≤ C.xR
      · by_cases h3 : C.floorFun (p 0) ≤ p 1
        · have htop : C.ceilFun (p 0) < p 1 := hnot h1 h2 h3
          refine not_mem_filledHull_of_ray (v := mkPlane 0 1) (hnorm 0 1 (by norm_num))
            (fun t ht hm ↦ ?_) hp
          rw [hbdy] at hm
          simp only [mem_ofPred_eq] at hm
          have hx : (p + t • mkPlane 0 1) 0 = p 0 := by simp
          have hy : (p + t • mkPlane 0 1) 1 = p 1 + t := by simp
          rw [hx, hy] at hm
          have hle := C.floorFun_le_ceilFun hm.1 hm.2.1
          rcases hm.2.2 with ha | hb <;> linarith
        · have hbot : p 1 < C.floorFun (p 0) := lt_of_not_ge h3
          refine not_mem_filledHull_of_ray (v := mkPlane 0 (-1)) (hnorm 0 (-1) (by norm_num))
            (fun t ht hm ↦ ?_) hp
          rw [hbdy] at hm
          simp only [mem_ofPred_eq] at hm
          have hx : (p + t • mkPlane 0 (-1)) 0 = p 0 := by simp
          have hy : (p + t • mkPlane 0 (-1)) 1 = p 1 - t := by simp; ring
          rw [hx, hy] at hm
          have hle := C.floorFun_le_ceilFun hm.1 hm.2.1
          rcases hm.2.2 with ha | hb <;> linarith
      · have hgt : C.xR < p 0 := lt_of_not_ge h2
        refine not_mem_filledHull_of_ray (v := mkPlane 1 0) (hnorm 1 0 (by norm_num))
          (fun t ht hm ↦ ?_) hp
        rw [hbdy] at hm
        have hx : (p + t • mkPlane 1 0) 0 = p 0 + t := by simp
        linarith [hm.2.1]
    · have hlt : p 0 < C.xL := lt_of_not_ge h1
      refine not_mem_filledHull_of_ray (v := mkPlane (-1) 0) (hnorm (-1) 0 (by norm_num))
        (fun t ht hm ↦ ?_) hp
      rw [hbdy] at hm
      have hx : (p + t • mkPlane (-1) 0) 0 = p 0 - t := by simp; ring
      linarith [hm.1]
  · exact TauCeti.subset_filledHull_of_frontier_subset C.isBounded_region
      C.frontier_region_subset_boundary

end XMonotoneChains

/-- Uniqueness of floor/ceiling functions from equality of boundaries: if two `XMonotoneChains`
have the same polygon boundary, they have the exact same `xL`, `xR`, `floorFun`, and `ceilFun`. -/
theorem chains_eq_functions_of_boundary_eq {C₁ C₂ : XMonotoneChains}
    (hb : C₁.toSimplePolygon.toPolygon.boundary ℝ = C₂.toSimplePolygon.toPolygon.boundary ℝ) :
    C₁.xL = C₂.xL ∧ C₁.xR = C₂.xR ∧
    (∀ x ∈ Icc C₁.xL C₁.xR, C₁.floorFun x = C₂.floorFun x) ∧
    (∀ x ∈ Icc C₁.xL C₁.xR, C₁.ceilFun x = C₂.ceilFun x) := by
  have hmem : ∀ p : EuclideanSpace ℝ (Fin 2),
      (C₁.xL ≤ p 0 ∧ p 0 ≤ C₁.xR ∧ (p 1 = C₁.floorFun (p 0) ∨ p 1 = C₁.ceilFun (p 0))) ↔
      (C₂.xL ≤ p 0 ∧ p 0 ≤ C₂.xR ∧ (p 1 = C₂.floorFun (p 0) ∨ p 1 = C₂.ceilFun (p 0))) := by
    intro p
    have := Set.ext_iff.mp hb p
    rwa [C₁.toSimplePolygon_boundary, C₂.toSimplePolygon_boundary] at this
  have hxL : C₁.xL = C₂.xL := by
    apply le_antisymm
    · exact ((hmem (mkPlane C₂.xL (C₂.floorFun C₂.xL))).mpr
        ⟨le_rfl, C₂.xL_lt_xR.le, .inl rfl⟩).1
    · exact ((hmem (mkPlane C₁.xL (C₁.floorFun C₁.xL))).mp
        ⟨le_rfl, C₁.xL_lt_xR.le, .inl rfl⟩).1
  have hxR : C₁.xR = C₂.xR := by
    apply le_antisymm
    · exact ((hmem (mkPlane C₁.xR (C₁.floorFun C₁.xR))).mp
        ⟨C₁.xL_lt_xR.le, le_rfl, .inl rfl⟩).2.1
    · exact ((hmem (mkPlane C₂.xR (C₂.floorFun C₂.xR))).mpr
        ⟨C₂.xL_lt_xR.le, le_rfl, .inl rfl⟩).2.1
  have hfc : ∀ x ∈ Icc C₁.xL C₁.xR,
      C₁.floorFun x = C₂.floorFun x ∧ C₁.ceilFun x = C₂.ceilFun x := by
    intro x ⟨hx1, hx2⟩
    have hx1' : C₂.xL ≤ x := hxL ▸ hx1
    have hx2' : x ≤ C₂.xR := hxR ▸ hx2
    have hf1 := (hmem (mkPlane x (C₁.floorFun x))).mp ⟨hx1, hx2, .inl rfl⟩
    have hc1 := (hmem (mkPlane x (C₁.ceilFun x))).mp ⟨hx1, hx2, .inr rfl⟩
    have hf2 := (hmem (mkPlane x (C₂.floorFun x))).mpr ⟨hx1', hx2', .inl rfl⟩
    have hc2 := (hmem (mkPlane x (C₂.ceilFun x))).mpr ⟨hx1', hx2', .inr rfl⟩
    have hle1 := C₁.floorFun_le_ceilFun hx1 hx2
    have hle2 := C₂.floorFun_le_ceilFun hx1' hx2'
    simp only [mkPlane_zero, mkPlane_one] at hf1 hc1 hf2 hc2
    rcases hf1.2.2 with h1 | h1 <;> rcases hc1.2.2 with h2 | h2 <;>
      rcases hf2.2.2 with h3 | h3 <;> rcases hc2.2.2 with h4 | h4 <;>
      exact ⟨by linarith, by linarith⟩
  exact ⟨hxL, hxR, fun x hx ↦ (hfc x hx).1, fun x hx ↦ (hfc x hx).2⟩

end Papers.arxiv_2204_13143
