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

public import Papers.arxiv_2204_13143.EdgeIntervals
import Mathlib.Topology.Sequences

/-!
# Sliding Analysis and Exact Next-Guard Height (`arXiv:2204.13143`, Section 2.1)

Formalizes the exact finite-arithmetic computation `nextGuardY` of the optimal sliding height
`y* = sInf {visUpperBound C xp (x, C.ceilFun x) | x ∈ unseenVisSet C S xp}` on vertical line
`l_p`, and proves that `(xp, nextGuardY C S xp)` guards the entire remainder of the ceiling edge
containing `xp` (guaranteeing termination of Algorithm 1 in `< n` steps).

## Main definitions

* `Papers.arxiv_2204_13143.unseenVisSet`: set of ceiling `x`-coordinates strictly to the right
  of `xp`, unseen by `S`, and visible from some point on `l_p`.
* `Papers.arxiv_2204_13143.edgeUpperLimit`: right-continuous extension `b^+(t)` of
  `visUpperBound` along a ceiling edge.
* `Papers.arxiv_2204_13143.nextGuardY`: exact sliding height `y*` computed in finite arithmetic.

## Main results

* `Papers.arxiv_2204_13143.nextGuardY_eq_sInf`
* `Papers.arxiv_2204_13143.nextGuardY_mem_Icc`
* `Papers.arxiv_2204_13143.nextGuardY_sees_edge_right`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology Filter

/-! ### Insertion Sort on `List ℝ` -/

/-- Insert a real number into a sorted list. -/
@[expose] noncomputable def insertReal (x : ℝ) : List ℝ → List ℝ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertReal x ys

/-- Insertion sort on `List ℝ`. -/
@[expose] noncomputable def sortRealList : List ℝ → List ℝ
  | [] => []
  | x :: xs => insertReal x (sortRealList xs)

theorem insertReal_nil (x : ℝ) : insertReal x [] = [x] := rfl

theorem insertReal_cons (x y : ℝ) (ys : List ℝ) :
    insertReal x (y :: ys) = if x ≤ y then x :: y :: ys else y :: insertReal x ys := rfl

theorem sortRealList_nil : sortRealList [] = [] := rfl

theorem sortRealList_cons (x : ℝ) (xs : List ℝ) :
    sortRealList (x :: xs) = insertReal x (sortRealList xs) := rfl

private theorem insertReal_perm (x : ℝ) (l : List ℝ) : (insertReal x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertReal
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sortRealList_perm (l : List ℝ) : (sortRealList l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertReal_perm x _).trans (ih.cons x)

theorem mem_sortRealList_iff {x : ℝ} {l : List ℝ} : x ∈ sortRealList l ↔ x ∈ l :=
  (sortRealList_perm l).mem_iff

private theorem insertReal_sorted (x : ℝ) {l : List ℝ} (hs : l.Pairwise (· ≤ ·)) :
    (insertReal x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertReal]
  | cons y ys ih =>
    unfold insertReal
    have hy := (List.pairwise_cons.mp hs).1
    have hys := (List.pairwise_cons.mp hs).2
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, hs⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact hxy
      · exact hxy.trans (hy z hzys)
    · rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, ih hys⟩
      rw [(insertReal_perm x ys).mem_iff] at hz
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact le_of_not_ge hxy
      · exact hy z hzys

theorem sortRealList_sorted (l : List ℝ) : (sortRealList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortRealList]
  | cons x xs ih => exact insertReal_sorted x ih

private theorem exists_mem_or_adj_of_sorted {l : List ℝ} (hs : l.Pairwise (· ≤ ·))
    {a b x : ℝ} (ha : a ∈ l) (hb : b ∈ l) (hax : a ≤ x) (hxb : x ≤ b) :
    x ∈ l ∨ ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] < x ∧ x < l[i + 1] := by
  induction l generalizing a with
  | nil => simp at ha
  | cons y ys ih =>
    rcases ys with _ | ⟨z, zs⟩
    · simp only [List.mem_singleton] at ha hb
      subst ha hb
      exact .inl (by simp [le_antisymm hxb hax])
    · have hy := (List.pairwise_cons.mp hs).1
      have hys := (List.pairwise_cons.mp hs).2
      by_cases hxy : x = y
      · exact .inl (by simp [hxy])
      · by_cases hxz : x < z
        · have hyx : y < x := by
            rcases List.mem_cons.mp ha with hay | hays
            · exact lt_of_le_of_ne (hay ▸ hax) (Ne.symm hxy)
            · exact lt_of_le_of_ne ((hy a hays).trans hax) (Ne.symm hxy)
          exact .inr ⟨0, by simp, by simpa using hyx, by simpa using hxz⟩
        · have hzx : z ≤ x := le_of_not_gt hxz
          have hb_mem : b ∈ z :: zs := by
            rcases List.mem_cons.mp hb with hby | hbzs
            · have hyz : y ≤ z := hy z (by simp)
              have hxb' : x ≤ y := hby ▸ hxb
              exact absurd (le_antisymm hxb' (hyz.trans hzx)) hxy
            · exact hbzs
          rcases ih hys (a := z) (by simp) hb_mem hzx with hm | ⟨i, hi, h1, h2⟩
          · exact .inl (List.mem_cons_of_mem y hm)
          · exact .inr ⟨i + 1, by simpa using hi, h1, h2⟩

/-! ### Unseen Visible Ceiling Set and Right-Limit Function `edgeUpperLimit` -/

/-- Ceiling `x`-coordinates strictly right of `xp` that are unseen by `S` and visible from some
point on the vertical line `l_p` (`x = xp`). -/
def unseenVisSet (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) : Set ℝ :=
  {x | xp < x ∧ x ≤ C.xR ∧
    (∀ g ∈ S, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) ∧
    visLowerBound C xp (x, C.ceilFun x) ≤ visUpperBound C xp (x, C.ceilFun x)}

theorem mem_unseenVisSet_iff {C : XMonotoneChains} {S : List (ℝ × ℝ)} {xp x : ℝ} :
    x ∈ unseenVisSet C S xp ↔
      xp < x ∧ x ≤ C.xR ∧
      (∀ g ∈ S, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) ∧
      visLowerBound C xp (x, C.ceilFun x) ≤ visUpperBound C xp (x, C.ceilFun x) := by
  rfl

theorem unseenVisSet_nonempty (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR) :
    (unseenVisSet C S (rightmostContigSeen C S)).Nonempty := by
  set xp := rightmostContigSeen C S
  obtain ⟨hxp1, hxp2, -, hgap⟩ := rightmostContigSeen_spec C hS hL
  obtain ⟨xg, hxg1, hxg2, hno⟩ := hgap hlt
  let verts := (C.floor ++ C.ceil).filter fun w ↦ decide (xp < w.1)
  let xend := (verts.map Prod.fst).foldl min xg
  have hxend_gt : xp < xend := by
    have hfold : ∀ (l : List ℝ) (acc : ℝ), xp < acc → (∀ y ∈ l, xp < y) → xp < l.foldl min acc := by
      intro l; induction l with
      | nil => intro acc ha _; exact ha
      | cons y tl ihtl =>
        intro acc ha hyl
        exact ihtl (min acc y) (lt_min ha (hyl y (by simp)))
          (fun z hz ↦ hyl z (List.mem_cons_of_mem y hz))
    refine hfold _ xg hxg1 fun y hy ↦ ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    exact of_decide_eq_true (List.mem_filter.mp hw).2
  have hxend_le : xend ≤ xg := by
    have hfold : ∀ (l : List ℝ) (acc : ℝ), l.foldl min acc ≤ acc := by
      intro l; induction l with
      | nil => intro acc; exact le_rfl
      | cons y tl ihtl => intro acc; exact (ihtl (min acc y)).trans (min_le_left _ _)
    exact hfold _ xg
  have hxend_le_vert : ∀ w ∈ C.floor ++ C.ceil, xp < w.1 → xend ≤ w.1 := by
    intro w hw hxp_w
    have hmem : w.1 ∈ verts.map Prod.fst :=
      List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, decide_eq_true hxp_w⟩, rfl⟩
    have hfold : ∀ (l : List ℝ) (acc : ℝ), ∀ y ∈ l, l.foldl min acc ≤ y := by
      intro l; induction l with
      | nil => intro _ _ hy; simp at hy
      | cons z tl ihtl =>
        intro acc y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · have hle_acc : ∀ (m : List ℝ) (a : ℝ), m.foldl min a ≤ a := by
            intro m; induction m with
            | nil => intro _; exact le_rfl
            | cons u us ihu => intro a; exact (ihu (min a u)).trans (min_le_left _ _)
          exact (hle_acc tl (min acc y)).trans (min_le_right _ _)
        · exact ihtl (min acc z) y hytl
    exact hfold _ xg w.1 hmem
  set xm := (xp + xend) / 2
  have hxm1 : xp < xm := by dsimp [xm]; linarith
  have hxm2 : xm < xend := by dsimp [xm]; linarith
  refine ⟨xm, hxm1, by linarith, hno xm ⟨hxm1, lt_of_lt_of_le hxm2 hxend_le⟩, ?_⟩
  have ha_eq : visLowerBound C xp (xm, C.ceilFun xm) ≤ C.floorFun xp := by
    rw [visLowerBound_le_iff]
    refine ⟨le_rfl, fun v hvf h1 h2 ↦ ?_⟩
    have := hxend_le_vert v (List.mem_append_left _ hvf) h1
    linarith
  have hb_eq : C.ceilFun xp ≤ visUpperBound C xp (xm, C.ceilFun xm) := by
    rw [le_visUpperBound_iff]
    refine ⟨le_rfl, fun u huc h1 h2 ↦ ?_⟩
    have := hxend_le_vert u (List.mem_append_right _ huc) h1
    linarith
  exact ha_eq.trans ((C.floorFun_le_ceilFun hxp1 hxp2).trans hb_eq)

theorem bddBelow_visUpperBound_unseen (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) :
    BddBelow ((fun x ↦ visUpperBound C xp (x, C.ceilFun x)) '' unseenVisSet C S xp) := by
  refine ⟨C.floorFun xp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hfl : C.floorFun xp ≤ visLowerBound C xp (x, C.ceilFun x) :=
    ((visLowerBound_le_iff C xp _ _).mp le_rfl).1
  exact hfl.trans hx.2.2.2

/-- Right-continuous extension `b^+(t)` of `x ↦ visUpperBound C xp (x, C.ceilFun x)` along
ceiling edge `[a, b]` at any `t ∈ [max xp a.1, b.1]`. -/
@[expose] noncomputable def edgeUpperLimit (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ)
    (t : ℝ) : ℝ :=
  if t ≤ xp then C.ceilFun xp
  else
    let m := edgeSlope a b
    let c := edgeIntercept a b
    C.ceil.foldl (fun acc u ↦
      if xp < u.1 ∧ u.1 ≤ a.1 then
        min acc (if u.1 = a.1 then m * xp + c else rayHeightAt xp (t, m * t + c) u)
      else acc) (C.ceilFun xp)

theorem edgeUpperLimit_eq (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) (t : ℝ) :
    edgeUpperLimit C xp a b t =
      if t ≤ xp then C.ceilFun xp
      else
        let m := edgeSlope a b
        let c := edgeIntercept a b
        C.ceil.foldl (fun acc u ↦
          if xp < u.1 ∧ u.1 ≤ a.1 then
            min acc (if u.1 = a.1 then m * xp + c else rayHeightAt xp (t, m * t + c) u)
          else acc) (C.ceilFun xp) := rfl

theorem edgeUpperLimit_of_le (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) {t : ℝ}
    (ht : t ≤ xp) : edgeUpperLimit C xp a b t = C.ceilFun xp := by
  unfold edgeUpperLimit; simp [ht]

theorem edgeUpperLimit_attained (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) {t : ℝ}
    (ht : xp < t) :
    edgeUpperLimit C xp a b t = C.ceilFun xp ∨
    (∃ u ∈ C.ceil, xp < u.1 ∧ u.1 = a.1 ∧
      edgeUpperLimit C xp a b t = edgeSlope a b * xp + edgeIntercept a b) ∨
    (∃ u ∈ C.ceil, xp < u.1 ∧ u.1 < a.1 ∧
      edgeUpperLimit C xp a b t =
        rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u) := by
  have hfold_ex : ∀ (l : List (ℝ × ℝ)) (init : ℝ),
      let res := l.foldl (fun acc u ↦
        if xp < u.1 ∧ u.1 ≤ a.1 then
          min acc (if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
            else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u)
        else acc) init
      res = init ∨ ∃ u ∈ l, xp < u.1 ∧ u.1 ≤ a.1 ∧
        res = if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
          else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u := by
    intro l; induction l with
    | nil => intro init; exact .inl rfl
    | cons u tl ih =>
      intro init
      simp only [List.foldl_cons]
      set nxt := if xp < u.1 ∧ u.1 ≤ a.1 then
          min init (if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
            else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u)
        else init
      rcases ih nxt with h | ⟨w, hwtl, hw1, hw2, hweq⟩
      · rw [h]; dsimp only [nxt]
        by_cases hu : xp < u.1 ∧ u.1 ≤ a.1
        · simp only [hu, and_self, ↓reduceIte]
          rcases min_choice init _ with hm | hm
          · exact .inl hm
          · exact .inr ⟨u, by simp, hu.1, hu.2, hm⟩
        · simp only [hu, ↓reduceIte]
          exact .inl trivial
      · exact .inr ⟨w, List.mem_cons_of_mem u hwtl, hw1, hw2, hweq⟩
  unfold edgeUpperLimit
  simp only [not_le.mpr ht, ↓reduceIte]
  rcases hfold_ex C.ceil (C.ceilFun xp) with h | ⟨u, huc, hu1, hu2, hueq⟩
  · exact .inl h
  · by_cases hua : u.1 = a.1
    · simp only [hua, ↓reduceIte] at hueq
      exact .inr (.inl ⟨u, huc, hu1, hua, hueq⟩)
    · simp only [hua, ↓reduceIte] at hueq
      exact .inr (.inr ⟨u, huc, hu1, lt_of_le_of_ne hu2 hua, hueq⟩)

theorem le_edgeUpperLimit_iff (C : XMonotoneChains) (xp : ℝ) (a b : ℝ × ℝ) {t y : ℝ}
    (ht : xp < t) :
    y ≤ edgeUpperLimit C xp a b t ↔
      y ≤ C.ceilFun xp ∧
      ∀ u ∈ C.ceil, xp < u.1 → u.1 ≤ a.1 →
        y ≤ if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
          else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u := by
  unfold edgeUpperLimit
  simp only [not_le.mpr ht, ↓reduceIte]
  have hfold : ∀ (l : List (ℝ × ℝ)) (init : ℝ),
      y ≤ l.foldl (fun acc u ↦
        if xp < u.1 ∧ u.1 ≤ a.1 then
          min acc (if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
            else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u)
        else acc) init ↔
      y ≤ init ∧ ∀ u ∈ l, xp < u.1 → u.1 ≤ a.1 →
        y ≤ if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
          else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons u tl ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih]
      by_cases hu : xp < u.1 ∧ u.1 ≤ a.1
      · simp only [hu, and_self, ↓reduceIte, le_min_iff, true_implies]
        tauto
      · simp only [hu, ↓reduceIte]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h1' h2' ↦ absurd ⟨h1', h2'⟩ hu, h2⟩
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  exact hfold C.ceil (C.ceilFun xp)

theorem edgeUpperLimit_eq_visUpperBound (C : XMonotoneChains) {xp : ℝ} {j : ℕ}
    (hj : j + 1 < C.ceil.length) {x : ℝ} (hx1 : max xp C.ceil[j].1 < x) (hx2 : x ≤
      C.ceil[j + 1].1) :
    edgeUpperLimit C xp C.ceil[j] C.ceil[j + 1] x = visUpperBound C xp (x, C.ceilFun x) := by
  set a := C.ceil[j]
  set b := C.ceil[j + 1]
  have hxp_lt : xp < x := lt_of_le_of_lt (le_max_left _ _) hx1
  have ha_lt : a.1 < x := lt_of_le_of_lt (le_max_right _ _) hx1
  have hceq := ceilFun_eq_edge_line C hj ha_lt.le hx2
  apply le_antisymm
  · rw [le_visUpperBound_iff]
    have hself := (le_edgeUpperLimit_iff C xp a b hxp_lt).mp le_rfl
    refine ⟨hself.1, fun u huc h1 h2 ↦ ?_⟩
    obtain ⟨k, hk, huk⟩ := List.getElem_of_mem huc
    have hkj : k ≤ j := by
      by_contra hgt
      have hle : b.1 ≤ u.1 := by rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted hj hk (by omega)
      linarith
    have hu_le : u.1 ≤ a.1 := by rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted hk (by omega) hkj
    have h3 := hself.2 u huc h1 hu_le
    rw [hceq]
    by_cases hua : u.1 = a.1
    · simp only [hua, ↓reduceIte] at h3
      have hu2 : u.2 = a.2 := by
        have hm1 := C.ceilFun_mem huc
        have hm2 := C.ceilFun_mem (List.getElem_mem (show j < C.ceil.length by omega))
        rw [hua] at hm1; exact hm1.symm.trans hm2
      have hray : rayHeightAt xp (x, edgeSlope a b * x + edgeIntercept a b) u =
          edgeSlope a b * xp + edgeIntercept a b := by
        rw [rayHeightAt_on_line_eq xp (edgeSlope a b) (edgeIntercept a b) u (hua ▸ ha_lt),
          hua, hu2, edge_line_left]
        ring
      rwa [hray]
    · simp only [hua, ↓reduceIte] at h3; exact h3
  · rw [le_edgeUpperLimit_iff C xp a b hxp_lt]
    have hself := (le_visUpperBound_iff C xp _ (x, C.ceilFun x)).mp le_rfl
    refine ⟨hself.1, fun u huc h1 h2 ↦ ?_⟩
    have hux : u.1 < x := lt_of_le_of_lt h2 ha_lt
    have h3 := hself.2 u huc h1 hux
    by_cases hua : u.1 = a.1
    · simp only [hua, ↓reduceIte]
      have hu2 : u.2 = a.2 := by
        have hm1 := C.ceilFun_mem huc
        have hm2 := C.ceilFun_mem (List.getElem_mem (show j < C.ceil.length by omega))
        rw [hua] at hm1; exact hm1.symm.trans hm2
      have hray : rayHeightAt xp (x, C.ceilFun x) u = edgeSlope a b * xp + edgeIntercept a b := by
        rw [hceq, rayHeightAt_on_line_eq xp (edgeSlope a b) (edgeIntercept a b) u (hua ▸ ha_lt),
          hua, hu2, edge_line_left]
        ring
      rwa [hray] at h3
    · simp only [hua, ↓reduceIte]; rwa [← hceq]

theorem min_edgeUpperLimit_le_visUpperBound (C : XMonotoneChains) {xp : ℝ} {j : ℕ}
    (hj : j + 1 < C.ceil.length) {t₁ t₂ x : ℝ}
    (ht1 : max xp C.ceil[j].1 ≤ t₁) (h1x : t₁ < x) (hx2 : x < t₂) (ht2 : t₂ ≤ C.ceil[j + 1].1) :
    min (edgeUpperLimit C xp C.ceil[j] C.ceil[j + 1] t₁)
        (edgeUpperLimit C xp C.ceil[j] C.ceil[j + 1] t₂) ≤
      visUpperBound C xp (x, C.ceilFun x) := by
  set a := C.ceil[j]
  set b := C.ceil[j + 1]
  rw [← edgeUpperLimit_eq_visUpperBound C hj (lt_of_le_of_lt ht1 h1x) (hx2.le.trans ht2)]
  have hx_gt : xp < x := lt_of_le_of_lt ((le_max_left _ _).trans ht1) h1x
  have ht2_gt : xp < t₂ := hx_gt.trans hx2
  rw [le_edgeUpperLimit_iff C xp a b hx_gt]
  refine ⟨?_, fun u huc h1 h2 ↦ ?_⟩
  · exact (min_le_right _ _).trans ((le_edgeUpperLimit_iff C xp a b ht2_gt).mp le_rfl).1
  · by_cases hua : u.1 = a.1
    · simp only [hua, ↓reduceIte]
      have htmp := ((le_edgeUpperLimit_iff C xp a b ht2_gt).mp le_rfl).2 u huc h1 h2
      simp only [hua, ↓reduceIte] at htmp
      exact (min_le_right _ _).trans htmp
    · simp only [hua, ↓reduceIte]
      have hu_lt_a : u.1 < a.1 := lt_of_le_of_ne h2 hua
      have ht1_gt : xp < t₁ := lt_of_lt_of_le (h1.trans hu_lt_a) ((le_max_right _ _).trans ht1)
      have hu_lt_t1 : u.1 < t₁ := lt_of_lt_of_le hu_lt_a ((le_max_right _ _).trans ht1)
      have hle1 : edgeUpperLimit C xp a b t₁ ≤
          rayHeightAt xp (t₁, edgeSlope a b * t₁ + edgeIntercept a b) u := by
        have htmp := ((le_edgeUpperLimit_iff C xp a b ht1_gt).mp le_rfl).2 u huc h1 h2
        simp only [hua, ↓reduceIte] at htmp; exact htmp
      have hle2 : edgeUpperLimit C xp a b t₂ ≤
          rayHeightAt xp (t₂, edgeSlope a b * t₂ + edgeIntercept a b) u := by
        have htmp := ((le_edgeUpperLimit_iff C xp a b ht2_gt).mp le_rfl).2 u huc h1 h2
        simp only [hua, ↓reduceIte] at htmp; exact htmp
      rcases rayHeightAt_on_line_monotone_or_antitone xp (edgeSlope a b) (edgeIntercept a b) u h1
        with hmono | hanti
      · exact (min_le_left _ _).trans (hle1.trans (hmono t₁ x hu_lt_t1 h1x.le))
      · exact (min_le_right _ _).trans (hle2.trans (hanti x t₂ (hu_lt_t1.trans h1x) hx2.le))

theorem continuousOn_edgeUpperLimit (C : XMonotoneChains) {xp : ℝ} {j : ℕ}
    (hj : j + 1 < C.ceil.length) :
    ContinuousOn (edgeUpperLimit C xp C.ceil[j] C.ceil[j + 1])
      (Icc (max xp C.ceil[j].1) C.ceil[j + 1].1) := by
  set a := C.ceil[j]
  set b := C.ceil[j + 1]
  by_cases ha : a.1 ≤ xp
  · have hconst : ∀ t ∈ Icc (max xp a.1) b.1, edgeUpperLimit C xp a b t = C.ceilFun xp := by
      intro t _
      unfold edgeUpperLimit
      split_ifs
      · rfl
      · have hfold : ∀ (l : List (ℝ × ℝ)) (acc : ℝ),
            (∀ u ∈ l, ¬ (xp < u.1 ∧ u.1 ≤ a.1)) →
            l.foldl (fun acc u ↦
              if xp < u.1 ∧ u.1 ≤ a.1 then
                min acc (if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
                  else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u)
              else acc) acc = acc := by
          intro l; induction l with
          | nil => intro acc _; rfl
          | cons u tl ih =>
            intro acc hno
            simp only [List.foldl_cons, hno u (by simp), ↓reduceIte]
            exact ih acc fun w hw ↦ hno w (List.mem_cons_of_mem u hw)
        exact hfold C.ceil (C.ceilFun xp) fun u _ ⟨h1, h2⟩ ↦ by linarith
    exact continuousOn_const.congr hconst
  · have hxpa : xp < a.1 := lt_of_not_ge ha
    have hmax : max xp a.1 = a.1 := max_eq_right hxpa.le
    rw [hmax]
    have hfold_cont : ∀ (l : List (ℝ × ℝ)) (f : ℝ → ℝ),
        ContinuousOn f (Icc a.1 b.1) →
        ContinuousOn (fun t ↦ l.foldl (fun acc u ↦
          if xp < u.1 ∧ u.1 ≤ a.1 then
            min acc (if u.1 = a.1 then edgeSlope a b * xp + edgeIntercept a b
              else rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u)
          else acc) (f t)) (Icc a.1 b.1) := by
      intro l
      induction l with
      | nil => intro f hf; simpa using hf
      | cons u tl ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        by_cases hu : xp < u.1 ∧ u.1 ≤ a.1
        · simp only [hu, and_self, ↓reduceIte]
          by_cases hua : u.1 = a.1
          · simp only [hua, ↓reduceIte]
            exact fun x hx ↦ (hf x hx).min (continuousOn_const x hx)
          · simp only [hua, ↓reduceIte]
            have hlt : u.1 < a.1 := lt_of_le_of_ne hu.2 hua
            have hray_cont : ContinuousOn
                (fun t ↦ rayHeightAt xp (t, edgeSlope a b * t + edgeIntercept a b) u)
                (Icc a.1 b.1) := by
              simp only [rayHeightAt_eq]
              refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_)
              refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
              exact (sub_pos.mpr (lt_of_lt_of_le hlt ht.1)).ne'
            exact fun x hx ↦ (hf x hx).min (hray_cont x hx)
        · simp only [hu, ↓reduceIte]; exact hf
    refine (hfold_cont C.ceil (fun _ ↦ C.ceilFun xp) continuousOn_const).congr fun t ht ↦ ?_
    unfold edgeUpperLimit
    simp only [not_le.mpr (lt_of_lt_of_le hxpa ht.1), ↓reduceIte]

/-! ### Exact Finite-Arithmetic Computation of `nextGuardY` -/

/-- All critical split `x`-coordinates on ceiling edge `[a, b]` right of `xp`. -/
@[expose] noncomputable def edgeSplitPoints (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) : List ℝ :=
  let x0 := max xp a.1
  let m := edgeSlope a b
  let c := edgeIntercept a b
  let ivPts := S.flatMap fun g ↦
    let iv := guardEdgeInterval C g a b
    [iv.1, iv.2]
  let flPts := C.floor.map Prod.fst
  let crossVU := C.floor.flatMap fun v ↦
    C.ceil.map fun u ↦ lineCrossEdgeX v u m c
  let crossVC := C.floor.map fun v ↦ lineCrossEdgeX v (xp, C.ceilFun xp) m c
  let crossFU := C.ceil.map fun u ↦ lineCrossEdgeX (xp, C.floorFun xp) u m c
  let raw := [x0, b.1] ++ (ivPts ++ flPts ++ crossVU ++ crossVC ++ crossFU).filter
    (fun t ↦ decide (x0 ≤ t ∧ t ≤ b.1))
  sortRealList raw

/-- Check whether `x` on edge `[a, b]` is unseen by every guard in `S`. -/
@[expose] noncomputable def isUnseenOnEdge (C : XMonotoneChains) (S : List (ℝ × ℝ))
    (a b : ℝ × ℝ) (x : ℝ) : Bool :=
  S.all fun g ↦
    let iv := guardEdgeInterval C g a b
    decide (¬ (iv.1 ≤ x ∧ x ≤ iv.2))

/-- Exact minimum of `visUpperBound C xp (x, C.ceilFun x)` over `x ∈ unseenVisSet C S xp`
restricted to ceiling edge `[a, b]`. -/
@[expose] noncomputable def edgeMinUpperBound (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ)
    (a b : ℝ × ℝ) : ℝ :=
  if b.1 ≤ xp then C.ceilFun xp
  else
    let pts := edgeSplitPoints C S xp a b
    let m := edgeSlope a b
    let c := edgeIntercept a b
    let minPts := pts.foldl (fun acc t ↦
      if xp < t ∧ isUnseenOnEdge C S a b t = true ∧
          visLowerBound C xp (t, m * t + c) ≤ visUpperBound C xp (t, m * t + c) then
        min acc (visUpperBound C xp (t, m * t + c))
      else acc) (C.ceilFun xp)
    (pts.zip pts.tail).foldl (fun acc seg ↦
      if seg.1 < seg.2 then
        let mid := (seg.1 + seg.2) / 2
        if isUnseenOnEdge C S a b mid = true ∧
            visLowerBound C xp (mid, m * mid + c) ≤ visUpperBound C xp (mid, m * mid + c) then
          min acc (min (edgeUpperLimit C xp a b seg.1) (edgeUpperLimit C xp a b seg.2))
        else acc
      else acc) minPts

/-- Exact optimal guard `y`-coordinate on vertical line `x = xp` for Algorithm 1. -/
@[expose] noncomputable def nextGuardY (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) : ℝ :=
  (ceilEdges C).foldl (fun acc e ↦ min acc (edgeMinUpperBound C S xp e.1 e.2)) (C.ceilFun xp)

theorem edgeSplitPoints_eq (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) (a b : ℝ × ℝ) :
    edgeSplitPoints C S xp a b =
      let x0 := max xp a.1
      let m := edgeSlope a b
      let c := edgeIntercept a b
      let ivPts := S.flatMap fun g ↦ let iv := guardEdgeInterval C g a b; [iv.1, iv.2]
      let flPts := C.floor.map Prod.fst
      let crossVU := C.floor.flatMap fun v ↦ C.ceil.map fun u ↦ lineCrossEdgeX v u m c
      let crossVC := C.floor.map fun v ↦ lineCrossEdgeX v (xp, C.ceilFun xp) m c
      let crossFU := C.ceil.map fun u ↦ lineCrossEdgeX (xp, C.floorFun xp) u m c
      let raw := [x0, b.1] ++ (ivPts ++ flPts ++ crossVU ++ crossVC ++ crossFU).filter
        (fun t ↦ decide (x0 ≤ t ∧ t ≤ b.1))
      sortRealList raw := rfl

theorem isUnseenOnEdge_eq (C : XMonotoneChains) (S : List (ℝ × ℝ)) (a b : ℝ × ℝ) (x : ℝ) :
    isUnseenOnEdge C S a b x =
      S.all (fun g ↦ let iv := guardEdgeInterval C g a b; decide (¬ (iv.1 ≤ x ∧ x ≤ iv.2))) := rfl

theorem edgeMinUpperBound_eq (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) (a b : ℝ × ℝ) :
    edgeMinUpperBound C S xp a b =
      if b.1 ≤ xp then C.ceilFun xp
      else
        let pts := edgeSplitPoints C S xp a b
        let m := edgeSlope a b
        let c := edgeIntercept a b
        let minPts := pts.foldl (fun acc t ↦
          if xp < t ∧ isUnseenOnEdge C S a b t = true ∧
              visLowerBound C xp (t, m * t + c) ≤ visUpperBound C xp (t, m * t + c) then
            min acc (visUpperBound C xp (t, m * t + c))
          else acc) (C.ceilFun xp)
        (pts.zip pts.tail).foldl (fun acc seg ↦
          if seg.1 < seg.2 then
            let mid := (seg.1 + seg.2) / 2
            if isUnseenOnEdge C S a b mid = true ∧
                visLowerBound C xp (mid, m * mid + c) ≤ visUpperBound C xp (mid, m * mid + c) then
              min acc (min (edgeUpperLimit C xp a b seg.1) (edgeUpperLimit C xp a b seg.2))
            else acc
          else acc) minPts := rfl

theorem nextGuardY_eq (C : XMonotoneChains) (S : List (ℝ × ℝ)) (xp : ℝ) :
    nextGuardY C S xp =
      (ceilEdges C).foldl (fun acc e ↦ min acc (edgeMinUpperBound C S xp e.1 e.2))
        (C.ceilFun xp) := rfl

private theorem isUnseenOnEdge_eq_true_iff (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) {j : ℕ} (hj : j + 1 < C.ceil.length)
    {x : ℝ} (hx : x ∈ Icc C.ceil[j].1 C.ceil[j + 1].1) :
    isUnseenOnEdge C S C.ceil[j] C.ceil[j + 1] x = true ↔
      ∀ g ∈ S, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
  unfold isUnseenOnEdge
  rw [List.all_eq_true]
  constructor
  · intro h g hgS hsees
    have hmem := (mem_guardEdgeInterval_iff C (hS g hgS) hj).mpr ⟨hx, hsees⟩
    exact (of_decide_eq_true (h g hgS)) hmem
  · intro h g hgS
    refine decide_eq_true (fun hmem ↦ ?_)
    exact h g hgS ((mem_guardEdgeInterval_iff C (hS g hgS) hj).mp hmem).2

private theorem mem_edgeSplitPoints_bounds {C : XMonotoneChains} {S : List (ℝ × ℝ)}
    {xp : ℝ} {a b : ℝ × ℝ} (hb : xp < b.1) (hab : a.1 < b.1) {t : ℝ}
    (ht : t ∈ edgeSplitPoints C S xp a b) :
    max xp a.1 ≤ t ∧ t ≤ b.1 := by
  unfold edgeSplitPoints at ht
  rw [mem_sortRealList_iff] at ht
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filter,
    decide_eq_true_eq] at ht
  rcases ht with (rfl | rfl) | ⟨-, h1, h2⟩
  · exact ⟨le_rfl, max_le hb.le hab.le⟩
  · exact ⟨max_le hb.le hab.le, le_rfl⟩
  · exact ⟨h1, h2⟩

private theorem no_root_in_Ioo_sign {A B t₁ t₂ x y : ℝ}
    (hno : A ≠ 0 → B / A ∉ Ioo t₁ t₂) (hx : x ∈ Ioo t₁ t₂) (hy : y ∈ Ioo t₁ t₂)
    (hle : A * x - B ≤ 0) : A * y - B ≤ 0 := by
  by_cases hA : A = 0
  · subst hA; simpa using hle
  · by_contra hgt
    have hy_pos : 0 < A * y - B := lt_of_not_ge hgt
    have hr : B / A ∈ Ioo t₁ t₂ := by
      rcases lt_or_gt_of_ne hA with hneg | hpos
      · have h1 : B / A ≤ x := (div_le_iff_of_neg hneg).mpr (by linarith)
        have h2 : y < B / A := (lt_div_iff_of_neg hneg).mpr (by linarith)
        exact ⟨hy.1.trans h2, h1.trans_lt hx.2⟩
      · have h1 : x ≤ B / A := (le_div_iff₀ hpos).mpr (by linarith)
        have h2 : B / A < y := (div_lt_iff₀ hpos).mpr (by linarith)
        exact ⟨hx.1.trans_le h1, h2.trans hy.2⟩
    exact hno hA hr

private theorem split_interval_constant_vis (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    {xp : ℝ} (hxp1 : C.xL ≤ xp) (hxp2 : xp ≤ C.xR)
    {j : ℕ} (hj : j + 1 < C.ceil.length) (hb : xp < C.ceil[j + 1].1)
    {i : ℕ} (hi : i + 1 < (edgeSplitPoints C S xp C.ceil[j] C.ceil[j + 1]).length)
    {x y : ℝ}
    (hx : x ∈ Ioo ((edgeSplitPoints C S xp C.ceil[j] C.ceil[j + 1])[i])
                  ((edgeSplitPoints C S xp C.ceil[j] C.ceil[j + 1])[i + 1]))
    (hy : y ∈ Ioo ((edgeSplitPoints C S xp C.ceil[j] C.ceil[j + 1])[i])
                  ((edgeSplitPoints C S xp C.ceil[j] C.ceil[j + 1])[i + 1])) :
    let a := C.ceil[j]
    let b := C.ceil[j + 1]
    (isUnseenOnEdge C S a b x = true ↔ isUnseenOnEdge C S a b y = true) ∧
    (visLowerBound C xp (x, C.ceilFun x) ≤ visUpperBound C xp (x, C.ceilFun x) ↔
      visLowerBound C xp (y, C.ceilFun y) ≤ visUpperBound C xp (y, C.ceilFun y)) := by
  intro a b
  set pts := edgeSplitPoints C S xp a b
  have hsorted : pts.Pairwise (· ≤ ·) := sortRealList_sorted _
  have hab : a.1 < b.1 := pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
  have ht1_bnd :=
    mem_edgeSplitPoints_bounds hb hab (List.getElem_mem (show i < pts.length by omega))
  have ht2_bnd := mem_edgeSplitPoints_bounds hb hab (List.getElem_mem hi)
  have hno_in : ∀ t ∈ pts, t ∉ Ioo pts[i] pts[i + 1] := by
    intro t ht ⟨h1, h2⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    by_cases hki : k ≤ i
    · have := List.pairwise_iff_getElem.mp hsorted
      have hle : pts[k] ≤ pts[i] := by
        rcases eq_or_lt_of_le hki with rfl | hlt
        · exact le_rfl
        · exact this k i hk (by omega) hlt
      linarith
    · have hk_ge : i + 1 ≤ k := by omega
      have hle : pts[i + 1] ≤ pts[k] := by
        rcases eq_or_lt_of_le hk_ge with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hsorted (i + 1) k hi hk hlt
      linarith
  have hx_edge : x ∈ Icc a.1 b.1 :=
    ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hx.1.le), hx.2.le.trans ht2_bnd.2⟩
  have hy_edge : y ∈ Icc a.1 b.1 :=
    ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hy.1.le), hy.2.le.trans ht2_bnd.2⟩
  have hxp_x : xp < x := lt_of_le_of_lt ((le_max_left _ _).trans ht1_bnd.1) hx.1
  have hxp_y : xp < y := lt_of_le_of_lt ((le_max_left _ _).trans ht1_bnd.1) hy.1
  have ha_x : a.1 < x := lt_of_le_of_lt ((le_max_right _ _).trans ht1_bnd.1) hx.1
  have ha_y : a.1 < y := lt_of_le_of_lt ((le_max_right _ _).trans ht1_bnd.1) hy.1
  have hunseen_imp : ∀ {z w : ℝ}, z ∈ Ioo pts[i] pts[i + 1] → w ∈ Ioo pts[i] pts[i + 1] →
      isUnseenOnEdge C S a b z = true → isUnseenOnEdge C S a b w = true := by
    intro z w hz hw hzu
    unfold isUnseenOnEdge at hzu ⊢
    rw [List.all_eq_true] at hzu ⊢
    intro g hgS
    refine decide_eq_true (fun hwin ↦ ?_)
    set iv := guardEdgeInterval C g a b
    have hzout : ¬ (iv.1 ≤ z ∧ z ≤ iv.2) := of_decide_eq_true (hzu g hgS)
    have hiv1_not : iv.1 ∉ Ioo pts[i] pts[i + 1] := by
      intro hin
      have hmem : iv.1 ∈ pts := by
        unfold pts edgeSplitPoints
        rw [mem_sortRealList_iff]
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
        refine .inr ⟨?_, ht1_bnd.1.trans hin.1.le, hin.2.le.trans ht2_bnd.2⟩
        simp only [List.mem_flatMap]
        exact .inl (.inl (.inl (.inl ⟨g, hgS, by simp [iv]⟩)))
      exact hno_in iv.1 hmem hin
    have hiv2_not : iv.2 ∉ Ioo pts[i] pts[i + 1] := by
      intro hin
      have hmem : iv.2 ∈ pts := by
        unfold pts edgeSplitPoints
        rw [mem_sortRealList_iff]
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
        refine .inr ⟨?_, ht1_bnd.1.trans hin.1.le, hin.2.le.trans ht2_bnd.2⟩
        simp only [List.mem_flatMap]
        exact .inl (.inl (.inl (.inl ⟨g, hgS, by simp [iv]⟩)))
      exact hno_in iv.2 hmem hin
    have h1 : iv.1 ≤ pts[i] := by
      by_contra hgt
      exact hiv1_not ⟨lt_of_not_ge hgt, hwin.1.trans_lt hw.2⟩
    have h2 : pts[i + 1] ≤ iv.2 := by
      by_contra hlt'
      exact hiv2_not ⟨hw.1.trans_le hwin.2, lt_of_not_ge hlt'⟩
    exact hzout ⟨h1.trans hz.1.le, hz.2.le.trans h2⟩
  have hvis_imp : ∀ {z w : ℝ}, z ∈ Ioo pts[i] pts[i + 1] → w ∈ Ioo pts[i] pts[i + 1] →
      visLowerBound C xp (z, C.ceilFun z) ≤ visUpperBound C xp (z, C.ceilFun z) →
      visLowerBound C xp (w, C.ceilFun w) ≤ visUpperBound C xp (w, C.ceilFun w) := by
    intro z w hz hw hzw
    have hz_edge : z ∈ Icc a.1 b.1 :=
      ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hz.1.le), hz.2.le.trans ht2_bnd.2⟩
    have hw_edge : w ∈ Icc a.1 b.1 :=
      ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hw.1.le), hw.2.le.trans ht2_bnd.2⟩
    have hxp_z : xp < z := lt_of_le_of_lt ((le_max_left _ _).trans ht1_bnd.1) hz.1
    have hxp_w : xp < w := lt_of_le_of_lt ((le_max_left _ _).trans ht1_bnd.1) hw.1
    have ha_z : a.1 < z := lt_of_le_of_lt ((le_max_right _ _).trans ht1_bnd.1) hz.1
    have ha_w : a.1 < w := lt_of_le_of_lt ((le_max_right _ _).trans ht1_bnd.1) hw.1
    have hcz := ceilFun_eq_edge_line C hj hz_edge.1 hz_edge.2
    have hcw := ceilFun_eq_edge_line C hj hw_edge.1 hw_edge.2
    set m := edgeSlope a b
    set c := edgeIntercept a b
    have hfl_same : ∀ v ∈ C.floor, v.1 < w → v.1 < z := by
      intro v hvf hvw
      have hv_not : v.1 ∉ Ioo pts[i] pts[i + 1] := by
        intro hin
        have hmem : v.1 ∈ pts := by
          unfold pts edgeSplitPoints
          rw [mem_sortRealList_iff]
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
          refine .inr ⟨?_, ht1_bnd.1.trans hin.1.le, hin.2.le.trans ht2_bnd.2⟩
          simp only [List.mem_map]
          exact .inl (.inl (.inl (.inr ⟨v, hvf, rfl⟩)))
        exact hno_in v.1 hmem hin
      have hvle : v.1 ≤ pts[i] := by
        by_contra hgt
        exact hv_not ⟨lt_of_not_ge hgt, hvw.trans hw.2⟩
      exact lt_of_le_of_lt hvle hz.1
    have hcl_same : ∀ u ∈ C.ceil, u.1 < w → u.1 < z := by
      intro u huc huw
      obtain ⟨k, hk, huk⟩ := List.getElem_of_mem huc
      have hkj : k ≤ j := by
        by_contra hgt
        have hle : b.1 ≤ u.1 := by
          rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted hj hk (by omega)
        linarith [hw_edge.2]
      have hu_le : u.1 ≤ a.1 := by
        rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted hk (by omega) hkj
      exact lt_of_le_of_lt hu_le ha_z
    -- Unpack `visLowerBound ≤ visUpperBound` into its 4 pairwise inequalities:
    rw [le_visUpperBound_iff] at hzw ⊢
    rw [visLowerBound_le_iff] at hzw ⊢
    refine ⟨⟨C.floorFun_le_ceilFun hxp1 hxp2, fun v hvf hv1 hv2 ↦ ?_⟩, fun u huc hu1 hu2 ↦ ?_⟩
    · have hvz : v.1 < z := hfl_same v hvf hv2
      have hle_z : rayHeightAt xp (z, m * z + c) v ≤ C.ceilFun xp := by
        rw [← hcz]; exact hzw.1.2 v hvf hv1 hvz
      rw [hcw]
      have hsubz := rayHeightAt_sub_const_eq xp (C.ceilFun xp) m c v hvz
      have hsubw := rayHeightAt_sub_const_eq xp (C.ceilFun xp) m c v hv2
      have hAz : lineCrossDenom v (xp, C.ceilFun xp) m * z - lineCrossNum v (xp, C.ceilFun xp) c ≤
        0 := by
        have hdiv : (lineCrossDenom v (xp, C.ceilFun xp) m * z -
            lineCrossNum v (xp, C.ceilFun xp) c) / (z - v.1) ≤ 0 := by linarith
        exact (div_le_iff₀ (sub_pos.mpr hvz)).mp hdiv |>.trans (by simp)
      have hAw := no_root_in_Ioo_sign (fun hne hin ↦ by
        have hmem : lineCrossEdgeX v (xp, C.ceilFun xp) m c ∈ pts := by
          unfold pts edgeSplitPoints
          rw [mem_sortRealList_iff]
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
          refine .inr ⟨?_, ht1_bnd.1.trans hin.1.le, hin.2.le.trans ht2_bnd.2⟩
          simp only [List.mem_map]
          exact .inl (.inr ⟨v, hvf, rfl⟩)
        exact hno_in _ hmem hin) hz hw hAz
      have hdivw : (lineCrossDenom v (xp, C.ceilFun xp) m * w -
          lineCrossNum v (xp, C.ceilFun xp) c) / (w - v.1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hAw (sub_pos.mpr hv2).le
      linarith
    · rw [visLowerBound_le_iff]
      have huz : u.1 < z := hcl_same u huc hu2
      have hzu := (visLowerBound_le_iff C xp _ _).mp (hzw.2 u huc hu1 huz)
      refine ⟨?_, fun v hvf hv1 hv2 ↦ ?_⟩
      · have hle_z : C.floorFun xp ≤ rayHeightAt xp (z, m * z + c) u := by
          rw [← hcz]; exact hzu.1
        rw [hcw]
        have hsubz := rayHeightAt_sub_const_eq xp (C.floorFun xp) m c u huz
        have hsubw := rayHeightAt_sub_const_eq xp (C.floorFun xp) m c u hu2
        -- Note `lineCrossDenom (xp, floor) u m = - lineCrossDenom u (xp, floor) m`
        have hAz : lineCrossDenom (xp, C.floorFun xp) u m * z -
            lineCrossNum (xp, C.floorFun xp) u c ≤ 0 := by
          have hdiv : 0 ≤ (lineCrossDenom u (xp, C.floorFun xp) m * z -
              lineCrossNum u (xp, C.floorFun xp) c) / (z - u.1) := by linarith
          have hnn : 0 ≤ lineCrossDenom u (xp, C.floorFun xp) m * z -
              lineCrossNum u (xp, C.floorFun xp) c := by
            have := (le_div_iff₀ (sub_pos.mpr huz)).mp hdiv; linarith
          simp only [lineCrossDenom_eq, lineCrossNum_eq] at hnn ⊢; linarith
        have hAw := no_root_in_Ioo_sign (fun hne hin ↦ by
          have hmem : lineCrossEdgeX (xp, C.floorFun xp) u m c ∈ pts := by
            unfold pts edgeSplitPoints
            rw [mem_sortRealList_iff]
            simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
            refine .inr ⟨?_, ht1_bnd.1.trans hin.1.le, hin.2.le.trans ht2_bnd.2⟩
            simp only [List.mem_map]
            exact .inr ⟨u, huc, rfl⟩
          exact hno_in _ hmem hin) hz hw hAz
        have hnnw : 0 ≤ lineCrossDenom u (xp, C.floorFun xp) m * w -
            lineCrossNum u (xp, C.floorFun xp) c := by
          simp only [lineCrossDenom_eq, lineCrossNum_eq] at hAw ⊢; linarith
        have hdivw : 0 ≤ (lineCrossDenom u (xp, C.floorFun xp) m * w -
            lineCrossNum u (xp, C.floorFun xp) c) / (w - u.1) :=
          div_nonneg hnnw (sub_pos.mpr hu2).le
        linarith
      · have hvz : v.1 < z := hfl_same v hvf hv2
        have hle_z : rayHeightAt xp (z, m * z + c) v ≤ rayHeightAt xp (z, m * z + c) u := by
          rw [← hcz]; exact hzu.2 v hvf hv1 hvz
        rw [hcw]
        have hsubz := rayHeightAt_sub_rayHeightAt_eq xp m c v u hvz huz
        have hsubw := rayHeightAt_sub_rayHeightAt_eq xp m c v u hv2 hu2
        have hposz : 0 < (z - v.1) * (z - u.1) := mul_pos (sub_pos.mpr hvz) (sub_pos.mpr huz)
        have hposw : 0 < (w - v.1) * (w - u.1) := mul_pos (sub_pos.mpr hv2) (sub_pos.mpr hu2)
        have hAz : lineCrossDenom v u m * z - lineCrossNum v u c ≤ 0 := by
          have hdiv : (z - xp) * (lineCrossDenom v u m * z - lineCrossNum v u c) /
              ((z - v.1) * (z - u.1)) ≤ 0 := by linarith
          have hmul : (z - xp) * (lineCrossDenom v u m * z - lineCrossNum v u c) ≤ 0 := by
            have := (div_le_iff₀ hposz).mp hdiv; linarith
          exact nonpos_of_mul_nonpos_right hmul (sub_pos.mpr hxp_z)
        have hAw := no_root_in_Ioo_sign (fun hne hin ↦ by
          have hmem : lineCrossEdgeX v u m c ∈ pts := by
            unfold pts edgeSplitPoints
            rw [mem_sortRealList_iff]
            simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
            refine .inr ⟨?_, ht1_bnd.1.trans hin.1.le, hin.2.le.trans ht2_bnd.2⟩
            simp only [List.mem_flatMap, List.mem_map]
            exact .inl (.inl (.inr ⟨v, hvf, u, huc, rfl⟩))
          exact hno_in _ hmem hin) hz hw hAz
        have hdivw : (w - xp) * (lineCrossDenom v u m * w - lineCrossNum v u c) /
            ((w - v.1) * (w - u.1)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hxp_w).le hAw)
            hposw.le
        linarith
  exact ⟨⟨hunseen_imp hx hy, hunseen_imp hy hx⟩, ⟨hvis_imp hx hy, hvis_imp hy hx⟩⟩

private theorem foldl_min_le_init {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    (hf : ∀ a acc, f a acc ≤ acc) (init : ℝ) :
    l.foldl (fun acc a ↦ f a acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a tl ih => exact (ih (f a init)).trans (hf a init)

private theorem le_foldl_min_cond {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (init y : ℝ) :
    y ≤ l.foldl (fun acc a ↦ if P a then min acc (f a) else acc) init ↔
      y ≤ init ∧ ∀ a ∈ l, P a → y ≤ f a := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    rw [ih]
    by_cases ha : P a
    · simp only [ha, ↓reduceIte, le_min_iff, true_implies]; tauto
    · simp only [ha, ↓reduceIte, false_implies, true_and]

private theorem foldl_min_nested_le {α : Type*} (l : List α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (f : α → ℝ) (init : ℝ) {a : α}
    (ha : a ∈ l) (hP : P a) (hQ : Q a) :
    l.foldl (fun acc x ↦ if P x then if Q x then min acc (f x) else acc else acc) init ≤ f a := by
  induction l generalizing init with
  | nil => simp at ha
  | cons b tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hatl
    · simp only [hP, hQ, ↓reduceIte]
      refine (foldl_min_le_init tl _ (fun x acc ↦ ?_) _).trans (min_le_right _ _)
      by_cases h1 : P x
      · by_cases h2 : Q x
        · simp only [h1, h2, ↓reduceIte]; exact min_le_left _ _
        · simp only [h1, h2, ↓reduceIte]; exact le_rfl
      · simp only [h1, ↓reduceIte]; exact le_rfl
    · exact ih _ hatl

private theorem nextGuardY_le_sInf (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR) :
    nextGuardY C S (rightmostContigSeen C S) ≤
      sInf ((fun x ↦ visUpperBound C (rightmostContigSeen C S) (x, C.ceilFun x)) ''
        unseenVisSet C S (rightmostContigSeen C S)) := by
  set xp := rightmostContigSeen C S
  obtain ⟨hxp1, hxp2, -, -⟩ := rightmostContigSeen_spec C hS hL
  have hne := unseenVisSet_nonempty C hS hL hlt
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx_gt, hx_le, hx_unseen, hx_vis⟩ := hx
  have hx_geL : (C.ceil.head C.ceil_ne_nil).1 ≤ x := by
    rw [← C.leftPt_eq_ceil_head]; exact hxp1.trans hx_gt.le
  have hx_leR : x ≤ (C.ceil.getLast C.ceil_ne_nil).1 := by
    rw [← C.rightPt_eq_ceil_getLast]; exact hx_le
  obtain ⟨j, hj, hj1, hj2⟩ := exists_edge_of_mem_Icc (x := x) C.ceil_two_le C.ceil_sorted
    hx_geL hx_leR
  set a := C.ceil[j]
  set b := C.ceil[j + 1]
  have hab : a.1 < b.1 := pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
  have hb_gt : xp < b.1 := lt_of_lt_of_le hx_gt hj2
  have hmem_e : (a, b) ∈ ceilEdges C := by
    rw [← ceilEdges_getElem C hj]
    exact List.getElem_mem (by rw [length_ceilEdges C]; omega)
  have hnext_le_e : nextGuardY C S xp ≤ edgeMinUpperBound C S xp a b := by
    unfold nextGuardY
    have hfold : ∀ (l : List ((ℝ × ℝ) × (ℝ × ℝ))) (acc : ℝ),
        ∀ e ∈ l, l.foldl (fun acc e ↦ min acc (edgeMinUpperBound C S xp e.1 e.2)) acc ≤
          edgeMinUpperBound C S xp e.1 e.2 := by
      intro l; induction l with
      | nil => intro _ _ h; simp at h
      | cons e0 tl ih =>
        intro acc e he
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp he with rfl | hetl
        · exact (foldl_min_le_init tl (fun e a ↦ min a (edgeMinUpperBound C S xp e.1 e.2))
            (fun _ _ ↦ min_le_left _ _) _).trans (min_le_right _ _)
        · exact ih _ e hetl
    exact hfold (ceilEdges C) (C.ceilFun xp) (a, b) hmem_e
  refine hnext_le_e.trans ?_
  unfold edgeMinUpperBound
  simp only [not_le.mpr hb_gt, ↓reduceIte]
  set pts := edgeSplitPoints C S xp a b
  have hsorted : pts.Pairwise (· ≤ ·) := sortRealList_sorted _
  have hx0_mem : max xp a.1 ∈ pts := by
    unfold pts edgeSplitPoints; rw [mem_sortRealList_iff]; simp
  have hb_mem : b.1 ∈ pts := by
    unfold pts edgeSplitPoints; rw [mem_sortRealList_iff]; simp
  have hceq := ceilFun_eq_edge_line C hj hj1 hj2
  rcases exists_mem_or_adj_of_sorted hsorted hx0_mem hb_mem (max_le hx_gt.le hj1) hj2 with
    hx_in | ⟨i, hi, h1x, hx2⟩
  · have hzip_le : ∀ (acc : ℝ),
        (pts.zip pts.tail).foldl (fun acc seg ↦
          if seg.1 < seg.2 then
            let mid := (seg.1 + seg.2) / 2
            if isUnseenOnEdge C S a b mid = true ∧
                visLowerBound C xp (mid, edgeSlope a b * mid + edgeIntercept a b) ≤
                  visUpperBound C xp (mid, edgeSlope a b * mid + edgeIntercept a b) then
              min acc (min (edgeUpperLimit C xp a b seg.1) (edgeUpperLimit C xp a b seg.2))
            else acc
          else acc) acc ≤ acc := by
      intro acc
      refine foldl_min_le_init (pts.zip pts.tail) _ (fun seg a' ↦ ?_) acc
      dsimp only
      by_cases h1 : seg.1 < seg.2
      · simp only [h1, ↓reduceIte]
        by_cases h2 : isUnseenOnEdge C S a b ((seg.1 + seg.2) / 2) = true ∧
            visLowerBound C xp ((seg.1 + seg.2) / 2,
              edgeSlope a b * ((seg.1 + seg.2) / 2) + edgeIntercept a b) ≤
            visUpperBound C xp ((seg.1 + seg.2) / 2,
              edgeSlope a b * ((seg.1 + seg.2) / 2) + edgeIntercept a b)
        · simp only [h2, and_self, ↓reduceIte]; exact min_le_left _ _
        · simp only [h2, ↓reduceIte]; exact le_rfl
      · simp only [h1, ↓reduceIte]; exact le_rfl
    refine (hzip_le _).trans ?_
    have hpts_le := (le_foldl_min_cond pts
      (fun t ↦ xp < t ∧ isUnseenOnEdge C S a b t = true ∧
        visLowerBound C xp (t, edgeSlope a b * t + edgeIntercept a b) ≤
          visUpperBound C xp (t, edgeSlope a b * t + edgeIntercept a b))
      (fun t ↦ visUpperBound C xp (t, edgeSlope a b * t + edgeIntercept a b))
      (C.ceilFun xp) _).mp le_rfl
    have hcond : xp < x ∧ isUnseenOnEdge C S a b x = true ∧
        visLowerBound C xp (x, edgeSlope a b * x + edgeIntercept a b) ≤
          visUpperBound C xp (x, edgeSlope a b * x + edgeIntercept a b) :=
      ⟨hx_gt, (isUnseenOnEdge_eq_true_iff C hS hj ⟨hj1, hj2⟩).mpr hx_unseen, hceq ▸ hx_vis⟩
    rw [hceq]
    exact hpts_le.2 x hx_in hcond
  · have hi0 : i < pts.length := by omega
    set t₁ : ℝ := pts[i]'hi0
    set t₂ : ℝ := pts[i + 1]'hi
    have ht12 : t₁ < t₂ := h1x.trans hx2
    have hseg_mem : (t₁, t₂) ∈ pts.zip pts.tail := by
      have hlen : i < (pts.zip pts.tail).length := by
        simp only [List.length_zip, List.length_tail]; omega
      have heq : (pts.zip pts.tail)[i]'hlen = (t₁, t₂) := by
        simp only [List.getElem_zip, List.getElem_tail, t₁, t₂]
      rw [← heq]; exact List.getElem_mem hlen
    set mid := (t₁ + t₂) / 2
    have hmid_in : mid ∈ Ioo t₁ t₂ := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hconst := split_interval_constant_vis C hxp1 hxp2 hj hb_gt hi ⟨h1x, hx2⟩ hmid_in
    have ht1_bnd := mem_edgeSplitPoints_bounds hb_gt hab (List.getElem_mem hi0)
    have ht2_bnd := mem_edgeSplitPoints_bounds hb_gt hab (List.getElem_mem hi)
    have hmid_edge : mid ∈ Icc a.1 b.1 :=
      ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hmid_in.1.le), hmid_in.2.le.trans ht2_bnd.2⟩
    have hcmid := ceilFun_eq_edge_line C hj hmid_edge.1 hmid_edge.2
    have hmid_unseen : isUnseenOnEdge C S a b mid = true :=
      hconst.1.mp ((isUnseenOnEdge_eq_true_iff C hS hj ⟨hj1, hj2⟩).mpr hx_unseen)
    have hmid_vis : visLowerBound C xp (mid, edgeSlope a b * mid + edgeIntercept a b) ≤
        visUpperBound C xp (mid, edgeSlope a b * mid + edgeIntercept a b) := by
      rw [← hcmid]; exact hconst.2.mp hx_vis
    have hle_seg := fun (init : ℝ) ↦ foldl_min_nested_le (pts.zip pts.tail)
      (fun seg ↦ seg.1 < seg.2)
      (fun seg ↦ isUnseenOnEdge C S a b ((seg.1 + seg.2) / 2) = true ∧
        visLowerBound C xp ((seg.1 + seg.2) / 2,
          edgeSlope a b * ((seg.1 + seg.2) / 2) + edgeIntercept a b) ≤
        visUpperBound C xp ((seg.1 + seg.2) / 2,
          edgeSlope a b * ((seg.1 + seg.2) / 2) + edgeIntercept a b))
      (fun seg ↦ min (edgeUpperLimit C xp a b seg.1) (edgeUpperLimit C xp a b seg.2))
      init hseg_mem ht12 ⟨hmid_unseen, hmid_vis⟩
    exact (hle_seg _).trans (min_edgeUpperLimit_le_visUpperBound C hj ht1_bnd.1 h1x hx2 ht2_bnd.2)

private theorem sInf_le_nextGuardY (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR) :
    sInf ((fun x ↦ visUpperBound C (rightmostContigSeen C S) (x, C.ceilFun x)) ''
      unseenVisSet C S (rightmostContigSeen C S)) ≤
      nextGuardY C S (rightmostContigSeen C S) := by
    set xp := rightmostContigSeen C S
    obtain ⟨hxp1, hxp2, -, -⟩ := rightmostContigSeen_spec C hS hL
    have hne := unseenVisSet_nonempty C hS hL hlt
    have hbdd := bddBelow_visUpperBound_unseen C S xp
    set yInf := sInf ((fun x ↦ visUpperBound C xp (x, C.ceilFun x)) '' unseenVisSet C S xp)
    have hInf_le_ceil : yInf ≤ C.ceilFun xp := by
      obtain ⟨x0, hx0⟩ := hne
      have h1 : yInf ≤ visUpperBound C xp (x0, C.ceilFun x0) := csInf_le hbdd ⟨x0, hx0, rfl⟩
      have h2 : visUpperBound C xp (x0, C.ceilFun x0) ≤ C.ceilFun xp :=
        ((le_visUpperBound_iff C xp _ _).mp le_rfl).1
      exact h1.trans h2
    unfold nextGuardY
    have hfold_ge : ∀ (l : List ((ℝ × ℝ) × (ℝ × ℝ))) (acc : ℝ),
        yInf ≤ acc → (∀ e ∈ l, yInf ≤ edgeMinUpperBound C S xp e.1 e.2) →
        yInf ≤ l.foldl (fun acc e ↦ min acc (edgeMinUpperBound C S xp e.1 e.2)) acc := by
      intro l; induction l with
      | nil => intro acc ha _; exact ha
      | cons e0 tl ih =>
        intro acc ha hl
        exact ih _ (le_min ha (hl e0 (by simp))) (fun e he ↦ hl e (List.mem_cons_of_mem e0 he))
    refine hfold_ge (ceilEdges C) (C.ceilFun xp) hInf_le_ceil fun e he ↦ ?_
    obtain ⟨j, hj_len, rfl⟩ := List.getElem_of_mem he
    have hj : j + 1 < C.ceil.length := by rw [length_ceilEdges C] at hj_len; omega
    rw [ceilEdges_getElem C hj]
    set a := C.ceil[j]
    set b := C.ceil[j + 1]
    have hab : a.1 < b.1 := pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
    have hb_le_xR : b.1 ≤ C.xR := by
      have h1 : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
        sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
      rwa [C.ceil_getElem_last_eq_rightPt] at h1
    unfold edgeMinUpperBound
    split_ifs with hble
    · exact hInf_le_ceil
    · have hb_gt : xp < b.1 := lt_of_not_ge hble
      set pts := edgeSplitPoints C S xp a b
      have hminPts_ge : yInf ≤ pts.foldl (fun acc t ↦
          if xp < t ∧ isUnseenOnEdge C S a b t = true ∧
              visLowerBound C xp (t, edgeSlope a b * t + edgeIntercept a b) ≤
                visUpperBound C xp (t, edgeSlope a b * t + edgeIntercept a b) then
            min acc (visUpperBound C xp (t, edgeSlope a b * t + edgeIntercept a b))
          else acc) (C.ceilFun xp) := by
        rw [le_foldl_min_cond]
        refine ⟨hInf_le_ceil, fun t ht ⟨ht_gt, ht_unseen, ht_vis⟩ ↦ ?_⟩
        have ht_bnd := mem_edgeSplitPoints_bounds hb_gt hab ht
        have ht_edge : t ∈ Icc a.1 b.1 := ⟨(le_max_right _ _).trans ht_bnd.1, ht_bnd.2⟩
        have hct := ceilFun_eq_edge_line C hj ht_edge.1 ht_edge.2
        rw [← hct] at ht_vis ⊢
        refine csInf_le hbdd ⟨t, ⟨ht_gt, ht_bnd.2.trans hb_le_xR, ?_, ht_vis⟩, rfl⟩
        exact (isUnseenOnEdge_eq_true_iff C hS hj ht_edge).mp ht_unseen
      have hfold_zip : ∀ (l : List (ℝ × ℝ)) (acc : ℝ),
          yInf ≤ acc →
          (∀ seg ∈ l, seg ∈ pts.zip pts.tail) →
          yInf ≤ l.foldl (fun acc seg ↦
            if seg.1 < seg.2 then
              let mid := (seg.1 + seg.2) / 2
              if isUnseenOnEdge C S a b mid = true ∧
                  visLowerBound C xp (mid, edgeSlope a b * mid + edgeIntercept a b) ≤
                    visUpperBound C xp (mid, edgeSlope a b * mid + edgeIntercept a b) then
                min acc (min (edgeUpperLimit C xp a b seg.1) (edgeUpperLimit C xp a b seg.2))
              else acc
            else acc) acc := by
        intro l; induction l with
        | nil => intro acc ha _; exact ha
        | cons seg tl ih =>
          intro acc ha hl
          simp only [List.foldl_cons]
          apply ih _ _ (fun s hs ↦ hl s (List.mem_cons_of_mem seg hs))
          split_ifs with hlt_seg hcond
          · have hseg_in : seg ∈ pts.zip pts.tail := hl seg (by simp)
            obtain ⟨i, hi_zip, hseg_eq⟩ := List.getElem_of_mem hseg_in
            have hi : i + 1 < pts.length := by
              simp only [List.length_zip, List.length_tail] at hi_zip; omega
            have hi0 : i < pts.length := by omega
            set p1 : ℝ := pts[i]'hi0
            set p2 : ℝ := pts[i + 1]'hi
            have hget : (pts.zip pts.tail)[i]'hi_zip = (p1, p2) := by
              simp only [List.getElem_zip, List.getElem_tail, p1, p2]
            have hseg_pair : seg = (p1, p2) := hseg_eq.symm.trans hget
            have hseg1 : seg.1 = p1 := congrArg Prod.fst hseg_pair
            have hseg2 : seg.2 = p2 := congrArg Prod.snd hseg_pair
            have ht1_bnd := mem_edgeSplitPoints_bounds hb_gt hab (List.getElem_mem hi0)
            have ht2_bnd := mem_edgeSplitPoints_bounds hb_gt hab (List.getElem_mem hi)
            set mid := (seg.1 + seg.2) / 2
            have hmid_in : mid ∈ Ioo p1 p2 := by
              rw [← hseg1, ← hseg2]; exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
            have hmid_edge : mid ∈ Icc a.1 b.1 :=
              ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hmid_in.1.le),
                hmid_in.2.le.trans ht2_bnd.2⟩
            have hcmid := ceilFun_eq_edge_line C hj hmid_edge.1 hmid_edge.2
            have hall_Ioo : ∀ x ∈ Ioo p1 p2, yInf ≤ edgeUpperLimit C xp a b x := by
              intro x hx
              have hconst := split_interval_constant_vis C hxp1 hxp2 hj hb_gt hi hmid_in hx
              have hx_edge : x ∈ Icc a.1 b.1 :=
                ⟨(le_max_right _ _).trans (ht1_bnd.1.trans hx.1.le), hx.2.le.trans ht2_bnd.2⟩
              have hx_unseen : ∀ g ∈ S, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2)
                  (mkPlane x (C.ceilFun x)) :=
                (isUnseenOnEdge_eq_true_iff C hS hj hx_edge).mp (hconst.1.mp hcond.1)
              have hx_vis : visLowerBound C xp (x, C.ceilFun x) ≤
                  visUpperBound C xp (x, C.ceilFun x) :=
                hconst.2.mp (hcmid ▸ hcond.2)
              have hx_gt : xp < x := lt_of_le_of_lt ((le_max_left _ _).trans ht1_bnd.1) hx.1
              have heq_lim := edgeUpperLimit_eq_visUpperBound C hj
                (lt_of_le_of_lt ht1_bnd.1 hx.1) (hx.2.le.trans ht2_bnd.2)
              rw [heq_lim]
              exact csInf_le hbdd ⟨x, ⟨hx_gt, hx.2.le.trans (ht2_bnd.2.trans hb_le_xR),
                hx_unseen, hx_vis⟩, rfl⟩
            have hcont := continuousOn_edgeUpperLimit C (xp := xp) hj
            have hdiff : 0 < p2 - p1 := by rw [← hseg1, ← hseg2]; linarith
            refine le_min ha (le_min ?_ ?_)
            · -- Limit from the right at `seg.1 = p1`:
              let seq : ℕ → ℝ := fun n ↦ p1 + (p2 - p1) / (n + 2)
              have hseq_in : ∀ n, seq n ∈ Ioo p1 p2 := fun n ↦ by
                have hpos : (0 : ℝ) < n + 2 := by positivity
                have hgt1 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                refine ⟨by dsimp [seq]; linarith [div_pos hdiff hpos], ?_⟩
                dsimp [seq]
                have hdiv : (p2 - p1) / (n + 2) < p2 - p1 := div_lt_self hdiff hgt1
                linarith
              have hseq_Icc : ∀ n, seq n ∈ Icc (max xp a.1) b.1 := fun n ↦
                ⟨ht1_bnd.1.trans (hseq_in n).1.le, (hseq_in n).2.le.trans ht2_bnd.2⟩
              have htend_x : Tendsto seq atTop (𝓝 p1) := by
                have h0 : Tendsto (fun n : ℕ ↦ (p2 - p1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa [seq] using tendsto_const_nhds.add h0
              have htend_f : Tendsto (fun n ↦ edgeUpperLimit C xp a b (seq n)) atTop
                  (𝓝 (edgeUpperLimit C xp a b p1)) :=
                (hcont p1 ht1_bnd).tendsto.comp
                  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_x
                    (Eventually.of_forall hseq_Icc))
              rw [hseg1]
              exact ge_of_tendsto htend_f
                (Eventually.of_forall fun n ↦ hall_Ioo (seq n) (hseq_in n))
            · -- Limit from the left at `seg.2 = p2`:
              let seq : ℕ → ℝ := fun n ↦ p2 - (p2 - p1) / (n + 2)
              have hseq_in : ∀ n, seq n ∈ Ioo p1 p2 := fun n ↦ by
                have hpos : (0 : ℝ) < n + 2 := by positivity
                have hgt1 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                refine ⟨?_, by dsimp [seq]; linarith [div_pos hdiff hpos]⟩
                dsimp [seq]
                have hdiv : (p2 - p1) / (n + 2) < p2 - p1 := div_lt_self hdiff hgt1
                linarith
              have hseq_Icc : ∀ n, seq n ∈ Icc (max xp a.1) b.1 := fun n ↦
                ⟨ht1_bnd.1.trans (hseq_in n).1.le, (hseq_in n).2.le.trans ht2_bnd.2⟩
              have htend_x : Tendsto seq atTop (𝓝 p2) := by
                have h0 : Tendsto (fun n : ℕ ↦ (p2 - p1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa [seq] using tendsto_const_nhds.sub h0
              have htend_f : Tendsto (fun n ↦ edgeUpperLimit C xp a b (seq n)) atTop
                  (𝓝 (edgeUpperLimit C xp a b p2)) :=
                (hcont p2 ht2_bnd).tendsto.comp
                  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_x
                    (Eventually.of_forall hseq_Icc))
              rw [hseg2]
              exact ge_of_tendsto htend_f
                (Eventually.of_forall fun n ↦ hall_Ioo (seq n) (hseq_in n))
          · exact ha
          · exact ha
      exact hfold_zip (pts.zip pts.tail) _ hminPts_ge (fun _ h ↦ h)

/-- Exact `sInf` characterization of `nextGuardY`: when `xp = rightmostContigSeen C S < C.xR`,
`nextGuardY C S xp` equals
`sInf {visUpperBound C xp (x, C.ceilFun x) | x ∈ unseenVisSet C S xp}`. -/
theorem nextGuardY_eq_sInf (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR) :
    nextGuardY C S (rightmostContigSeen C S) =
      sInf ((fun x ↦ visUpperBound C (rightmostContigSeen C S) (x, C.ceilFun x)) ''
        unseenVisSet C S (rightmostContigSeen C S)) :=
  le_antisymm (nextGuardY_le_sInf C hS hL hlt) (sInf_le_nextGuardY C hS hL hlt)

theorem nextGuardY_mem_Icc (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR) :
    C.floorFun (rightmostContigSeen C S) ≤ nextGuardY C S (rightmostContigSeen C S) ∧
    nextGuardY C S (rightmostContigSeen C S) ≤ C.ceilFun (rightmostContigSeen C S) := by
  set xp := rightmostContigSeen C S
  rw [nextGuardY_eq_sInf C hS hL hlt]
  have hne := unseenVisSet_nonempty C hS hL hlt
  have hbdd := bddBelow_visUpperBound_unseen C S xp
  refine ⟨le_csInf (hne.image _) ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (((visLowerBound_le_iff C xp _ _).mp le_rfl).1).trans hx.2.2.2
  · obtain ⟨x0, hx0⟩ := hne
    exact (csInf_le hbdd ⟨x0, hx0, rfl⟩).trans (((le_visUpperBound_iff C xp _ _).mp le_rfl).1)

/-- **Advancement Theorem (via Lemma 1)**: placing the guard at `(xp, nextGuardY C S xp)` guards
the entire remainder `[xp, C.ceil[j + 1].1]` of the ceiling edge containing `xp`. -/
theorem nextGuardY_sees_edge_right (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S)
    (hlt : rightmostContigSeen C S < C.xR)
    {j : ℕ} (hj : j + 1 < C.ceil.length)
    (hxp_ge : C.ceil[j].1 ≤ rightmostContigSeen C S)
    (hxp_lt : rightmostContigSeen C S < C.ceil[j + 1].1) :
    ∀ x ∈ Icc (rightmostContigSeen C S) C.ceil[j + 1].1,
      HalfSees C.toSimplePolygon
        (mkPlane (rightmostContigSeen C S) (nextGuardY C S (rightmostContigSeen C S)))
        (mkPlane x (C.ceilFun x)) := by
  set xp := rightmostContigSeen C S
  set yStar := nextGuardY C S xp
  obtain ⟨hxp1, hxp2, -, -⟩ := rightmostContigSeen_spec C hS hL
  obtain ⟨hy1, hy2⟩ := nextGuardY_mem_Icc C hS hL hlt
  have hg_reg : mkPlane xp yStar ∈ C.region :=
    C.mem_region_iff.mpr ⟨hxp1, hxp2, hy1, hy2⟩
  set b := C.ceil[j + 1]
  have hb_le_xR : b.1 ≤ C.xR := by
    have h1 : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at h1
  have hb_reg : mkPlane b.1 (C.ceilFun b.1) ∈ C.region :=
    C.mem_region_iff.mpr ⟨hxp1.trans hxp_lt.le, hb_le_xR,
      C.floorFun_le_ceilFun (hxp1.trans hxp_lt.le) hb_le_xR, le_rfl⟩
  -- First show `g = (xp, yStar)` sees `b`:
  have hg_sees_b : HalfSees C.toSimplePolygon (mkPlane xp yStar) (mkPlane b.1 (C.ceilFun b.1)) := by
    rw [halfSees_vertical_interval_iff C hxp1 hxp2 (q := (b.1, C.ceilFun b.1)) hb_reg hxp_lt]
    have hno_ceil : ∀ u ∈ C.ceil, xp < u.1 → u.1 < b.1 → False := by
      intro u huc hu1 hu2
      obtain ⟨k, hk, huk⟩ := List.getElem_of_mem huc
      by_cases hkj : k ≤ j
      · have hle : u.1 ≤ C.ceil[j].1 := by
          rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted hk (by omega) hkj
        linarith
      · have hle : b.1 ≤ u.1 := by
          rw [← huk]; exact sorted_x_le_of_le C.ceil_sorted hj hk (by omega)
        linarith
    have hb_upper : visUpperBound C xp (b.1, C.ceilFun b.1) = C.ceilFun xp := by
      apply le_antisymm
      · exact ((le_visUpperBound_iff C xp _ _).mp le_rfl).1
      · rw [le_visUpperBound_iff]
        exact ⟨le_rfl, fun u huc h1 h2 ↦ absurd (hno_ceil u huc h1 h2) id⟩
    refine ⟨?_, by rw [hb_upper]; exact hy2⟩
    -- Show `visLowerBound C xp (b.1, C.ceilFun b.1) ≤ yStar` using `nextGuardY_eq_sInf` & Lemma 1:
    rw [show yStar =
      sInf ((fun x ↦ visUpperBound C xp (x, C.ceilFun x)) '' unseenVisSet C S xp) from
      nextGuardY_eq_sInf C hS hL hlt]
    refine le_csInf ((unseenVisSet_nonempty C hS hL hlt).image _) ?_
    rintro _ ⟨r, hr, rfl⟩
    by_cases hrb : r ≤ b.1
    · -- No ceiling vertices in `(xp, r)`, so `visUpperBound C xp (r, C.ceilFun r) = C.ceilFun xp`,
      -- and `(xp, C.ceilFun xp)` sees `b` along the straight ceiling edge!
      have hbr_eq : visUpperBound C xp (r, C.ceilFun r) = C.ceilFun xp := by
        apply le_antisymm
        · exact ((le_visUpperBound_iff C xp _ _).mp le_rfl).1
        · rw [le_visUpperBound_iff]
          exact ⟨le_rfl, fun u huc h1 h2 ↦ absurd (hno_ceil u huc h1 (lt_of_lt_of_le h2 hrb)) id⟩
      dsimp only
      rw [hbr_eq]
      have hceil_sees_b : HalfSees C.toSimplePolygon (mkPlane xp (C.ceilFun xp))
          (mkPlane b.1 (C.ceilFun b.1)) := by
        have htop_reg : mkPlane xp (C.ceilFun xp) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hxp1, hxp2, C.floorFun_le_ceilFun hxp1 hxp2, le_rfl⟩
        rw [halfSees_iff_vertices C htop_reg hb_reg (by simpa using hxp_lt)]
        refine ⟨fun v hvf hv1 hv2 ↦ ?_, fun u huc hu1 hu2 ↦ absurd (hno_ceil u huc hu1 hu2) id⟩
        simp only [mkPlane_zero] at hv1 hv2
        have h1 : C.xL < v.1 := lt_of_le_of_lt hxp1 hv1
        have h2 : v.1 < C.xR := lt_of_lt_of_le hv2 hb_le_xR
        have hfc := C.floor_lt_ceil v.1 (by rw [← C.leftPt_eq_floor_head]; exact h1)
          (by rw [← C.rightPt_eq_floor_getLast]; exact h2)
        have hlh : lineHeight (mkPlane xp (C.ceilFun xp)) (mkPlane b.1 (C.ceilFun b.1)) v.1 =
            C.ceilFun v.1 := by
          rw [ceilFun_eq_edge_line C hj (hxp_ge.trans hv1.le) hv2.le,
            ceilFun_eq_edge_line C hj hxp_ge hxp_lt.le,
            ceilFun_eq_edge_line C hj (hxp_ge.trans hxp_lt.le) le_rfl]
          have hne : b.1 - xp ≠ 0 := (sub_pos.mpr hxp_lt).ne'
          simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
          field_simp; ring
        rw [hlh, ← C.floorFun_mem hvf]
        exact hfc.le
      exact ((halfSees_vertical_interval_iff C hxp1 hxp2 (q := (b.1, C.ceilFun b.1))
        hb_reg hxp_lt).mp hceil_sees_b).1
    · -- `b.1 < r`: `(xp, b(r))` sees `(r, C.ceilFun r)`, so Lemma 1 prevents floor blocking at `b`
      have hbr : b.1 < r := lt_of_not_ge hrb
      set yr := visUpperBound C xp (r, C.ceilFun r)
      have hr_reg : mkPlane r (C.ceilFun r) ∈ C.region :=
        C.mem_region_iff.mpr ⟨hxp1.trans hr.1.le, hr.2.1,
          C.floorFun_le_ceilFun (hxp1.trans hr.1.le) hr.2.1, le_rfl⟩
      have hgr_sees_r : HalfSees C.toSimplePolygon (mkPlane xp yr) (mkPlane r (C.ceilFun r)) :=
        (halfSees_vertical_interval_iff C hxp1 hxp2 hr_reg hr.1).mpr ⟨hr.2.2.2, le_rfl⟩
      have hM := C.toSimplePolygon_isXMonotone
      have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
      have hb_ceil : IsCeilingPoint C.toSimplePolygon hM (mkPlane b.1 (C.ceilFun b.1)) := by
        rw [isCeilingPoint_iff]
        refine ⟨by simp [← hch.1, hxp1.trans hxp_lt.le], by simp [← hch.2.1, hb_le_xR], ?_⟩
        simp only [mkPlane_zero, mkPlane_one]
        exact hch.2.2.2 b.1 ⟨hxp1.trans hxp_lt.le, hb_le_xR⟩
      have hnb := floorBlocker_ceiling hM hgr_sees_r hb_ceil (by simpa using hxp_lt)
        (by simpa using hbr)
      have hgr_reg : mkPlane xp yr ∈ polygonRegion C.toSimplePolygon :=
        ((halfSees_iff _ _ _).mp hgr_sees_r).1
      have hgr_sees_b : HalfSees C.toSimplePolygon (mkPlane xp yr) (mkPlane b.1 (C.ceilFun b.1))
        := by
        rw [halfSees_iff_not_blocked hM hgr_reg
          (by rw [C.polygonRegion_toSimplePolygon]; exact hb_reg)]
        refine ⟨by simpa using hxp_lt.le, hnb, ?_⟩
        rw [blockedByCeiling_iff]
        rintro ⟨-, t, ⟨ht1, ht2⟩, hcl⟩
        simp only [mkPlane_zero] at ht1 ht2
        have hceqt := hch.2.2.2 t ⟨hxp1.trans ht1.le, ht2.le.trans hb_le_xR⟩
        rw [← hceqt] at hcl
        have hyr_le : yr ≤ C.ceilFun xp := ((le_visUpperBound_iff C xp _ _).mp le_rfl).1
        have hlin_le : lineHeight (mkPlane xp yr) (mkPlane b.1 (C.ceilFun b.1)) t ≤
            lineHeight (mkPlane xp (C.ceilFun xp)) (mkPlane b.1 (C.ceilFun b.1)) t := by
          have h1 := lineHeight_eq_convex (mkPlane xp yr) (mkPlane b.1 (C.ceilFun b.1)) t
          have h2 := lineHeight_eq_convex (mkPlane xp (C.ceilFun xp))
            (mkPlane b.1 (C.ceilFun b.1)) t
          dsimp only [mkPlane_zero, mkPlane_one] at h1 h2
          set lam := (t - xp) / (b.1 - xp)
          have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hxp_lt)).mpr (sub_le_sub_right ht2.le xp)
          nlinarith
        have hlin_eq : lineHeight (mkPlane xp (C.ceilFun xp)) (mkPlane b.1 (C.ceilFun b.1)) t =
            C.ceilFun t := by
          rw [ceilFun_eq_edge_line C hj (hxp_ge.trans ht1.le) ht2.le,
            ceilFun_eq_edge_line C hj hxp_ge hxp_lt.le,
            ceilFun_eq_edge_line C hj (hxp_ge.trans hxp_lt.le) le_rfl]
          have hne : b.1 - xp ≠ 0 := (sub_pos.mpr hxp_lt).ne'
          simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
          field_simp; ring
        linarith
      exact ((halfSees_vertical_interval_iff C hxp1 hxp2 (q := (b.1, C.ceilFun b.1))
        hb_reg hxp_lt).mp hgr_sees_b).1
  -- Now deduce `(xp, yStar)` sees EVERY `x ∈ [xp, b.1]` using Lemma 1 again!
  intro x ⟨hx1, hx2⟩
  rcases eq_or_lt_of_le hx1 with rfl | hxp_x
  · exact halfSees_same_x C.toSimplePolygon_isXMonotone
      (by rw [C.polygonRegion_toSimplePolygon]; exact hg_reg)
      (by rw [C.polygonRegion_toSimplePolygon, C.mem_region_iff];
          exact ⟨hxp1, hxp2, C.floorFun_le_ceilFun hxp1 hxp2, le_rfl⟩) rfl
  · rcases eq_or_lt_of_le hx2 with rfl | hx_b
    · exact hg_sees_b
    · have hM := C.toSimplePolygon_isXMonotone
      have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
      have hx_reg : mkPlane x (C.ceilFun x) ∈ C.region :=
        C.mem_region_iff.mpr ⟨hxp1.trans hxp_x.le, hx_b.le.trans hb_le_xR,
          C.floorFun_le_ceilFun (hxp1.trans hxp_x.le) (hx_b.le.trans hb_le_xR), le_rfl⟩
      have hx_ceil : IsCeilingPoint C.toSimplePolygon hM (mkPlane x (C.ceilFun x)) := by
        rw [isCeilingPoint_iff]
        refine ⟨by simp [← hch.1, hxp1.trans hxp_x.le],
          by simp [← hch.2.1, hx_b.le.trans hb_le_xR], ?_⟩
        simp only [mkPlane_zero, mkPlane_one]
        exact hch.2.2.2 x ⟨hxp1.trans hxp_x.le, hx_b.le.trans hb_le_xR⟩
      have hnb := floorBlocker_ceiling hM hg_sees_b hx_ceil (by simpa using hxp_x)
        (by simpa using hx_b)
      rw [halfSees_iff_not_blocked hM (by rw [C.polygonRegion_toSimplePolygon]; exact hg_reg)
        (by rw [C.polygonRegion_toSimplePolygon]; exact hx_reg)]
      refine ⟨by simpa using hxp_x.le, hnb, ?_⟩
      rw [blockedByCeiling_iff]
      rintro ⟨-, t, ⟨ht1, ht2⟩, hcl⟩
      simp only [mkPlane_zero] at ht1 ht2
      have hceqt := hch.2.2.2 t ⟨hxp1.trans ht1.le, ht2.le.trans (hx_b.le.trans hb_le_xR)⟩
      rw [← hceqt] at hcl
      have hlin_le : lineHeight (mkPlane xp yStar) (mkPlane x (C.ceilFun x)) t ≤
          lineHeight (mkPlane xp (C.ceilFun xp)) (mkPlane x (C.ceilFun x)) t := by
        have h1 := lineHeight_eq_convex (mkPlane xp yStar) (mkPlane x (C.ceilFun x)) t
        have h2 := lineHeight_eq_convex (mkPlane xp (C.ceilFun xp)) (mkPlane x (C.ceilFun x)) t
        dsimp only [mkPlane_zero, mkPlane_one] at h1 h2
        set lam := (t - xp) / (x - xp)
        have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hxp_x)).mpr (sub_le_sub_right ht2.le xp)
        nlinarith
      have hlin_eq : lineHeight (mkPlane xp (C.ceilFun xp)) (mkPlane x (C.ceilFun x)) t =
          C.ceilFun t := by
        rw [ceilFun_eq_edge_line C hj (hxp_ge.trans ht1.le) (ht2.le.trans hx_b.le),
          ceilFun_eq_edge_line C hj hxp_ge hxp_lt.le,
          ceilFun_eq_edge_line C hj (hxp_ge.trans hxp_x.le) hx_b.le]
        have hne : x - xp ≠ 0 := (sub_pos.mpr hxp_x).ne'
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
        field_simp; ring
      linarith

end Papers.arxiv_2204_13143

