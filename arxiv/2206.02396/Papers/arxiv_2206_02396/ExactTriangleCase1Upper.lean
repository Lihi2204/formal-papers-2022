module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.ExactTriangleCase1Geom

/-!
# Upper-Boundary Monotone-Stack Left-Blocker Partition for Theorem 1 (Case (i))

This module constructs and verifies the exact `O(m)` left-blocker partition `upperLeftSegs T` of
`T.upperBoundary` derived directly from `runMonotoneStack T` for Case (i) of **Theorem 1**
(`thm:exacttri`, `main.tex:342-345`) in Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"*
(`arXiv:2206.02396`).

## Main definitions

* `Papers.arxiv_2206_02396.LeftBlockerSeg`: an upper-edge sub-segment `[x₁, x₂]` on edge
  `k : Fin T.m` with constant left blocker `uL : Point`.
* `Papers.arxiv_2206_02396.edgeLeftSegs` and `Papers.arxiv_2206_02396.upperLeftSegs`:
  functional model of the monotone-stack left-blocker partition (already sorted by `x`, length
  `≤ 2 * T.m`).

## Main results

* `Papers.arxiv_2206_02396.edgeLeftSegs_spec`: soundness, continuity, contiguity, coverage, and
  left-blocker optimality on a single upper edge `e_k`.
* `Papers.arxiv_2206_02396.upperLeftSegs_spec`: global soundness, contiguity across `[T.leftX,
  T.rightX]`, length bound `≤ 2 * T.m`, and left-blocker optimality on all interior edge points.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Upper-Boundary Left-Blocker Segment Structures and Definitions -/

/-- A single upper-boundary left-blocker sub-segment on edge `k : Fin T.m`, covering `x ∈ [x₁, x₂]`
with constant left blocker `uL : Point`. -/
@[ext] structure LeftBlockerSeg (T : Terrain) where
  /-- Upper edge index. -/
  k : Fin T.m
  /-- Left `x`-endpoint (`T.xs k.castSucc ≤ x₁`). -/
  x₁ : ℝ
  /-- Right `x`-endpoint (`x₁ ≤ x₂ ≤ T.xs k.succ`). -/
  x₂ : ℝ
  /-- Left blocker point (`uL 1 = 0` or `uL 1 < y` on the whole sub-segment). -/
  uL : Point

/-- Soundness and continuity of a `LeftBlockerSeg`: `x₁ ≤ x₂` lies inside edge `k`, `blockerBaseX`
is continuous along the closed sub-segment, and `(blockerBaseX c uL, 0)` is visible to every `c`
on the closed sub-segment. -/
@[expose] def LeftBlockerSegValid (T : Terrain) (s : LeftBlockerSeg T) : Prop :=
  T.xs s.k.castSucc ≤ s.x₁ ∧ s.x₁ ≤ s.x₂ ∧ s.x₂ ≤ T.xs s.k.succ ∧
  (s.uL 1 = 0 ∨ (s.uL 1 < T.edgeLinear s.k s.x₁ ∧ s.uL 1 < T.edgeLinear s.k s.x₂)) ∧
  ∀ x ∈ Icc s.x₁ s.x₂,
    let c := mkPt x (T.edgeLinear s.k x)
    let a := mkPt (blockerBaseX c s.uL) 0
    a ∈ T.base ∧ a 0 ≤ c 0 ∧ T.Visible a c

/-- Exact optimality of a `LeftBlockerSeg` for every strictly positive interior point
`x ∈ (T.xs k, T.xs (k+1))` with `0 < T.edgeLinear s.k x` covered by `[s.x₁, s.x₂]`. -/
@[expose] def LeftBlockerSegOptimal (T : Terrain) (s : LeftBlockerSeg T) : Prop :=
  ∀ x ∈ Icc s.x₁ s.x₂, T.xs s.k.castSucc < x → x < T.xs s.k.succ →
    0 < T.edgeLinear s.k x →
    let c := mkPt x (T.edgeLinear s.k x)
    ∀ a ∈ T.base, T.Visible a c → blockerBaseX c s.uL ≤ a 0

/-- Helper building the tail of `edgeLeftSegs` from the popped pairs after the first pop. -/
@[expose] noncomputable def edgeLeftSegsAux (T : Terrain) (k : Fin T.m)
    (curX : ℝ) (curU : Fin (T.m + 1)) :
    List (Fin (T.m + 1) × Fin (T.m + 1)) → List (LeftBlockerSeg T)
  | [] => [⟨k, curX, T.xs k.succ, T.groundedKnot curU⟩]
  | (uNext, uCur) :: rest =>
    let xHit := (rayEdgeHit (T.groundedKnot uNext) (T.groundedKnot uCur)
      (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0
    ⟨k, curX, xHit, T.groundedKnot uCur⟩ :: edgeLeftSegsAux T k xHit uNext rest

@[simp] theorem edgeLeftSegsAux_nil (T : Terrain) (k : Fin T.m) (curX : ℝ)
    (curU : Fin (T.m + 1)) :
    edgeLeftSegsAux T k curX curU [] = [⟨k, curX, T.xs k.succ, T.groundedKnot curU⟩] := rfl

@[simp] theorem edgeLeftSegsAux_cons (T : Terrain) (k : Fin T.m) (curX : ℝ)
    (curU uNext uCur : Fin (T.m + 1)) (rest : List (Fin (T.m + 1) × Fin (T.m + 1))) :
    edgeLeftSegsAux T k curX curU ((uNext, uCur) :: rest) =
      let xHit := (rayEdgeHit (T.groundedKnot uNext) (T.groundedKnot uCur)
        (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0
      ⟨k, curX, xHit, T.groundedKnot uCur⟩ :: edgeLeftSegsAux T k xHit uNext rest := rfl

/-- Exact left-blocker partition of edge `e_k = [v_k, v_{k+1}]` produced by
`popStack T k.succ S_k`. -/
@[expose] noncomputable def edgeLeftSegs (T : Terrain) (k : Fin T.m) : List (LeftBlockerSeg T) :=
  let st := (runMonotoneStack T (k.val + 1) (by omega)).1
  let pop := popStack T k.succ st
  match pop.2 with
  | [] =>
    let uL := if k.val = 0 then T.leftBase
              else mkPt (rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0
    [⟨k, T.xs k.castSucc, T.xs k.succ, uL⟩]
  | (u1, _) :: rest =>
    edgeLeftSegsAux T k (T.xs k.castSucc) u1 rest

/-- Formula for `edgeLeftSegs T k` when no stack pops occur at `k.succ`. -/
theorem edgeLeftSegs_of_pop_nil (T : Terrain) (k : Fin T.m)
    (h : (popStack T k.succ (runMonotoneStack T (k.val + 1) (by omega)).1).2 = []) :
    edgeLeftSegs T k =
      [⟨k, T.xs k.castSucc, T.xs k.succ,
        if k.val = 0 then T.leftBase
        else mkPt (rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0⟩] := by
  simp [edgeLeftSegs, h]

/-- Formula for `edgeLeftSegs T k` when pops `(u1, w1) :: rest` occur at `k.succ`. -/
theorem edgeLeftSegs_of_pop_cons (T : Terrain) (k : Fin T.m) {u1 w1 : Fin (T.m + 1)}
    {rest : List (Fin (T.m + 1) × Fin (T.m + 1))}
    (h : (popStack T k.succ (runMonotoneStack T (k.val + 1) (by omega)).1).2 = (u1, w1) :: rest) :
    edgeLeftSegs T k = edgeLeftSegsAux T k (T.xs k.castSucc) u1 rest := by
  simp [edgeLeftSegs, h]

/-- Concatenation of `edgeLeftSegs T k` over all edges `k = 0 .. T.m - 1`, already sorted in
increasing `x`-order and contiguously covering `[T.leftX, T.rightX]`. -/
@[expose] noncomputable def upperLeftSegs (T : Terrain) : List (LeftBlockerSeg T) :=
  (List.finRange T.m).flatMap (edgeLeftSegs T)

/-- Flat-map formula for `upperLeftSegs T`. -/
theorem upperLeftSegs_eq_flatMap (T : Terrain) :
    upperLeftSegs T = (List.finRange T.m).flatMap (edgeLeftSegs T) := rfl

theorem edgeLeftSegsAux_length (T : Terrain) (k : Fin T.m) (curX : ℝ) (curU : Fin (T.m + 1))
    (l : List (Fin (T.m + 1) × Fin (T.m + 1))) :
    (edgeLeftSegsAux T k curX curU l).length = l.length + 1 := by
  induction l generalizing curX curU with
  | nil => rfl
  | cons p rest ih => simp [edgeLeftSegsAux, ih]

theorem edgeLeftSegs_length (T : Terrain) (k : Fin T.m) :
    (edgeLeftSegs T k).length =
      max 1 (popStack T k.succ (runMonotoneStack T (k.val + 1) (by omega)).1).2.length := by
  dsimp only [edgeLeftSegs]
  rcases h : (popStack T k.succ (runMonotoneStack T (k.val + 1) (by omega)).1).2 with
    _ | ⟨⟨u1, w1⟩, rest⟩
  · simp
  · simp [edgeLeftSegsAux_length]

theorem edgeLeftSegs_ne_nil (T : Terrain) (k : Fin T.m) : edgeLeftSegs T k ≠ [] := by
  have h : 0 < (edgeLeftSegs T k).length := by rw [edgeLeftSegs_length]; omega
  exact List.ne_nil_of_length_pos h

/-! ## Helper Lemmas for `popStack` and `rayEdgeHit` on an Upper Edge -/

/-- Exact linear-algebraic intersection characterization on edge `e_k`: if
`0 < cross2 u w v₁` and `cross2 u w v₂ ≤ 0`, then `xHit = (rayEdgeHit u w v₁ v₂) 0 ∈ (v₁ 0, v₂ 0]`
and `cross2 u w (mkPt x (edgeLinear k x))` has the same sign as `xHit - x`. -/
theorem cross2_edgeLinear_rayEdgeHit {T : Terrain} (k : Fin T.m) {u w : Point}
    (h1 : 0 < cross2 u w (T.upperVertex k.castSucc))
    (h2 : cross2 u w (T.upperVertex k.succ) ≤ 0) :
    let v₁ := T.upperVertex k.castSucc
    let v₂ := T.upperVertex k.succ
    let xHit := (rayEdgeHit u w v₁ v₂) 0
    v₁ 0 < xHit ∧ xHit ≤ v₂ 0 ∧
    ∀ x : ℝ,
      let c := mkPt x (T.edgeLinear k x)
      (x ≤ xHit → 0 ≤ cross2 u w c) ∧
      (xHit ≤ x → cross2 u w c ≤ 0) ∧
      (x = xHit → cross2 u w c = 0) := by
  intro v₁ v₂ xHit
  have hvx : v₁ 0 < v₂ 0 := T.hxs Fin.castSucc_lt_succ
  set c1 := cross2 u w v₁
  set c2 := cross2 u w v₂
  have hden : 0 < c1 - c2 := by linarith
  have ht_pos : 0 < c1 / (c1 - c2) := div_pos h1 hden
  have ht_le : c1 / (c1 - c2) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hxHit_eq : xHit = v₁ 0 + (c1 / (c1 - c2)) * (v₂ 0 - v₁ 0) := rfl
  have hlt : v₁ 0 < xHit := by rw [hxHit_eq]; nlinarith [sub_pos.mpr hvx]
  have hle : xHit ≤ v₂ 0 := by rw [hxHit_eq]; nlinarith [sub_pos.mpr hvx]
  have haff : ∀ x : ℝ,
      (v₂ 0 - v₁ 0) * cross2 u w (mkPt x (T.edgeLinear k x)) =
        (c1 - c2) * (xHit - x) := by
    intro x
    have hvx_ne : T.xs k.succ - T.xs k.castSucc ≠ 0 := (sub_pos.mpr hvx).ne'
    have hden_ne : c1 - c2 ≠ 0 := hden.ne'
    simp only [cross2_eq_det, Terrain.edgeLinear_eq_formula, mkPt_zero, mkPt_one, hxHit_eq, v₁, v₂,
      Terrain.upperVertex_zero]
    have hc1_eq : c1 = (w 0 - u 0) * (T.ys k.castSucc - u 1) -
        (w 1 - u 1) * (T.xs k.castSucc - u 0) := rfl
    have hc2_eq : c2 = (w 0 - u 0) * (T.ys k.succ - u 1) -
        (w 1 - u 1) * (T.xs k.succ - u 0) := rfl
    rw [hc1_eq, hc2_eq] at hden_ne ⊢
    field_simp [hvx_ne, hden_ne]; ring
  refine ⟨hlt, hle, fun x ↦ ?_⟩
  have hpos : 0 < v₂ 0 - v₁ 0 := sub_pos.mpr hvx
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have := haff x; nlinarith
  · have := haff x; nlinarith
  · subst hx
    have := haff xHit; rw [sub_self, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hpos.ne'

/-- On any nonempty stack `st`, `popStack` pops strictly fewer than `st.length` elements. -/
theorem popStack_snd_length_lt (T : Terrain) (k : Fin (T.m + 1)) :
    ∀ st : List (Fin (T.m + 1)), st ≠ [] → (popStack T k st).2.length < st.length
  | [], h => (h rfl).elim
  | [_], _ => by simp
  | w :: u :: rest, _ => by
    simp only [popStack_cons_cons]
    split_ifs
    · have ih := popStack_snd_length_lt T k (u :: rest) (List.cons_ne_nil _ _)
      simp only [List.length_cons] at ih ⊢; omega
    · simp

/-- Exact stack-index characterization of `popStack T k st`: the popped pairs are consecutive
stack pairs `[(st[1], st[0]), ..., (st[p], st[p-1])]` and `pop.1 = st.drop p`. -/
theorem popStack_eq_drop (T : Terrain) (k : Fin (T.m + 1)) (st : List (Fin (T.m + 1)))
    (hne : st ≠ []) :
    let pop := popStack T k st
    let p := pop.2.length
    have hplt : p < st.length := popStack_snd_length_lt T k st hne
    pop.1 = st.drop p ∧
    (∀ j, (hj : j < p) →
      pop.2[j]'hj = (st[j + 1]'(by omega), st[j]'(by omega))) ∧
    (∀ j, (hj : j < p) →
      cross2 (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega))) (T.groundedKnot k) ≤ 0) ∧
    (∀ (hlt : p + 1 < st.length),
      0 < cross2 (T.groundedKnot (st[p + 1]'hlt))
        (T.groundedKnot (st[p]'(by omega))) (T.groundedKnot k)) := by
  induction st with
  | nil => exact (hne rfl).elim
  | cons w tl ih =>
    cases tl with
    | nil => simp
    | cons u rest =>
      simp only [popStack_cons_cons]
      split_ifs with hle
      · obtain ⟨hdrop, hget, hcr, hstop⟩ := ih (List.cons_ne_nil _ _)
        refine ⟨by simpa using hdrop, fun j hj ↦ ?_, fun j hj ↦ ?_, fun hlt ↦ ?_⟩
        · cases j with
          | zero => simp
          | succ j' =>
            have hj' : j' < (popStack T k (u :: rest)).2.length := by simp at hj; omega
            have h := hget j' hj'
            simpa only [List.getElem_cons_succ] using h
        · cases j with
          | zero => simpa using hle
          | succ j' =>
            have hj' : j' < (popStack T k (u :: rest)).2.length := by simp at hj; omega
            have h := hcr j' hj'
            simpa only [List.getElem_cons_succ] using h
        · have hlt' : (popStack T k (u :: rest)).2.length + 1 < (u :: rest).length := by
            simp at hlt ⊢; omega
          have h := hstop hlt'
          simpa only [List.length_cons, List.getElem_cons_succ] using h
      · refine ⟨rfl, fun j hj ↦ by simp at hj, fun j hj ↦ by simp at hj,
          fun _ ↦ not_le.mp hle⟩

/-- On any strictly convex monotone stack `st`, every non-top edge `(st[j+1], st[j])` (`1 ≤ j`)
lies strictly below the stack head `st[0]`: `0 < cross2 (Q st[j+1]) (Q st[j]) (Q st[0])`. -/
theorem stack_strict_above_head {T : Terrain} {st : List (Fin (T.m + 1))}
    (hstr : ∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega)))
    (hconv : ∀ j, (hj : j + 2 < st.length) →
      0 < cross2 (T.groundedKnot (st[j + 2]'hj)) (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega))))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < st.length) :
    (0 : ℝ) < cross2 (T.groundedKnot (st[j + 1]'hj2)) (T.groundedKnot (st[j]'(by omega)))
      (T.groundedKnot (st[0]'(by omega))) := by
  let sl : ℝ := ((T.groundedKnot (st[j]'(by omega))) 1 - (T.groundedKnot (st[j + 1]'hj2)) 1) /
    (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'hj2))
  have hdx_j : 0 < T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'hj2) :=
    sub_pos.mpr (T.hxs (hstr j hj2))
  -- Induct on `d = 0 .. j - 1`: edge `(st[j - d], st[j - 1 - d])` has slope `> sl`, and
  -- `sl * (x(st[j - 1 - d]) - x(st[j])) < y(st[j - 1 - d]) - y(st[j])`.
  have hind : ∀ d (hd : d < j),
      sl < ((T.groundedKnot (st[j - 1 - d]'(by omega))) 1 -
          (T.groundedKnot (st[j - d]'(by omega))) 1) /
        (T.xs (st[j - 1 - d]'(by omega)) - T.xs (st[j - d]'(by omega))) ∧
      sl * (T.xs (st[j - 1 - d]'(by omega)) - T.xs (st[j]'(by omega))) <
        (T.groundedKnot (st[j - 1 - d]'(by omega))) 1 -
          (T.groundedKnot (st[j]'(by omega))) 1 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hc := hconv (j - 1) (by omega)
      have h1 : st[j - 1 + 2]'(by omega) = st[j + 1]'hj2 := by congr 1; omega
      have h2 : st[j - 1 + 1]'(by omega) = st[j]'(by omega) := by congr 1; omega
      rw [h1, h2] at hc
      have hdx0 : 0 < T.xs (st[j - 1]'(by omega)) - T.xs (st[j]'(by omega)) := by
        rw [← h2]; exact sub_pos.mpr (T.hxs (hstr (j - 1) (by omega)))
      simp only [cross2_eq_det, Terrain.groundedKnot_zero_x] at hc
      have hsl_lt : sl < ((T.groundedKnot (st[j - 1]'(by omega))) 1 -
          (T.groundedKnot (st[j]'(by omega))) 1) /
          (T.xs (st[j - 1]'(by omega)) - T.xs (st[j]'(by omega))) := by
        dsimp only [sl]
        rw [div_lt_div_iff₀ hdx_j hdx0]; linarith
      refine ⟨by simpa using hsl_lt, ?_⟩
      simpa using (lt_div_iff₀ hdx0).mp hsl_lt
    | succ d' ih =>
      intro hd
      obtain ⟨hprev_sl, hprev_dy⟩ := ih (by omega)
      let r := j - 1 - (d' + 1)
      have hc := hconv r (by omega)
      have hr2 : st[r + 2]'(by omega) = st[j - d']'(by omega) := by congr 1; omega
      have hr1 : st[r + 1]'(by omega) = st[j - 1 - d']'(by omega) := by congr 1; omega
      have hr1' : st[j - (d' + 1)]'(by omega) = st[j - 1 - d']'(by omega) := by congr 1; omega
      have hdx_a : 0 < T.xs (st[r + 1]'(by omega)) - T.xs (st[r + 2]'(by omega)) :=
        sub_pos.mpr (T.hxs (hstr (r + 1) (by omega)))
      have hdx_b : 0 < T.xs (st[r]'(by omega)) - T.xs (st[r + 1]'(by omega)) :=
        sub_pos.mpr (T.hxs (hstr r (by omega)))
      simp only [cross2_eq_det, Terrain.groundedKnot_zero_x] at hc
      have hsl_step : ((T.groundedKnot (st[r + 1]'(by omega))) 1 -
          (T.groundedKnot (st[r + 2]'(by omega))) 1) /
          (T.xs (st[r + 1]'(by omega)) - T.xs (st[r + 2]'(by omega))) <
          ((T.groundedKnot (st[r]'(by omega))) 1 - (T.groundedKnot (st[r + 1]'(by omega))) 1) /
          (T.xs (st[r]'(by omega)) - T.xs (st[r + 1]'(by omega))) := by
        rw [div_lt_div_iff₀ hdx_a hdx_b]; linarith
      rw [hr2, hr1] at hsl_step
      rw [hr1] at hdx_b
      have hnew_sl : sl < ((T.groundedKnot (st[r]'(by omega))) 1 -
          (T.groundedKnot (st[j - 1 - d']'(by omega))) 1) /
          (T.xs (st[r]'(by omega)) - T.xs (st[j - 1 - d']'(by omega))) :=
        hprev_sl.trans hsl_step
      have hdy_step : sl * (T.xs (st[r]'(by omega)) - T.xs (st[j - 1 - d']'(by omega))) <
          (T.groundedKnot (st[r]'(by omega))) 1 -
            (T.groundedKnot (st[j - 1 - d']'(by omega))) 1 :=
        (lt_div_iff₀ hdx_b).mp hnew_sl
      refine ⟨by simpa [r, hr1'] using hnew_sl, ?_⟩
      change sl * (T.xs (st[r]'(by omega)) - T.xs (st[j]'(by omega))) <
        (T.groundedKnot (st[r]'(by omega))) 1 - (T.groundedKnot (st[j]'(by omega))) 1
      linarith
  have hfinal := (hind (j - 1) (by omega)).2
  have h0_eq : st[j - 1 - (j - 1)]'(by omega) = st[0]'(by omega) := by congr 1; omega
  rw [h0_eq] at hfinal
  have hmul : (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'hj2)) *
      (sl * (T.xs (st[0]'(by omega)) - T.xs (st[j]'(by omega)))) <
      (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'hj2)) *
      ((T.groundedKnot (st[0]'(by omega))) 1 - (T.groundedKnot (st[j]'(by omega))) 1) :=
    mul_lt_mul_of_pos_left hfinal hdx_j
  have hsimpl : (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'hj2)) *
      (sl * (T.xs (st[0]'(by omega)) - T.xs (st[j]'(by omega)))) =
      ((T.groundedKnot (st[j]'(by omega))) 1 - (T.groundedKnot (st[j + 1]'hj2)) 1) *
      (T.xs (st[0]'(by omega)) - T.xs (st[j]'(by omega))) := by
    dsimp only [sl]; field_simp [hdx_j.ne']
  rw [hsimpl] at hmul
  have hcr_id : cross2 (T.groundedKnot (st[j + 1]'hj2)) (T.groundedKnot (st[j]'(by omega)))
      (T.groundedKnot (st[0]'(by omega))) =
      (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'hj2)) *
        ((T.groundedKnot (st[0]'(by omega))) 1 - (T.groundedKnot (st[j]'(by omega))) 1) -
      ((T.groundedKnot (st[j]'(by omega))) 1 - (T.groundedKnot (st[j + 1]'hj2)) 1) *
        (T.xs (st[0]'(by omega)) - T.xs (st[j]'(by omega))) := by
    simp only [cross2_eq_det, Terrain.groundedKnot_zero_x]; ring
  rw [hcr_id]; exact sub_pos.mpr hmul

/-- Helper: `edgeLeftSegsAux` indexed explicitly via `xCross`. -/
private theorem edgeLeftSegsAux_getElem {T : Terrain} (k : Fin T.m)
    (st : List (Fin (T.m + 1))) (p : ℕ) (hp_lt : p < st.length)
    (xCross : ∀ j : ℕ, j ≤ p → ℝ)
    (hx_mid : ∀ j (_ : 1 ≤ j) (hjp : j < p),
      xCross j (by omega) = (rayEdgeHit (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega)))
        (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0)
    (hx_end : xCross p (le_refl p) = T.xs k.succ)
    (pops : List (Fin (T.m + 1) × Fin (T.m + 1)))
    (idx : ℕ) (hidx : idx + 1 + pops.length = p)
    (hpops : ∀ r (hr : r < pops.length),
      pops[r]'hr = (st[idx + r + 2]'(by omega), st[idx + r + 1]'(by omega))) :
    let res := edgeLeftSegsAux T k (xCross idx (by omega)) (st[idx + 1]'(by omega)) pops
    res.length = pops.length + 1 ∧
    ∀ r (hr : r < pops.length + 1),
      res[r]'(by rw [edgeLeftSegsAux_length]; exact hr) =
        ⟨k, xCross (idx + r) (by omega), xCross (idx + r + 1) (by omega),
          T.groundedKnot (st[idx + r + 1]'(by omega))⟩ := by
  induction pops generalizing idx with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hidx
    refine ⟨rfl, fun r hr ↦ ?_⟩
    simp only [List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hr
    subst hr
    simp only [edgeLeftSegsAux, List.getElem_singleton, Nat.add_zero]
    ext
    · rfl
    · rfl
    · simp only [← hx_end]
      subst hidx; rfl
    · rfl
  | cons pair rest ih =>
    simp only [List.length_cons] at hidx
    have hpair := hpops 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hpair
    rcases pair with ⟨uNext, uCur⟩
    have huNext : uNext = st[idx + 2]'(by omega) := (Prod.mk.inj hpair).1
    have huCur : uCur = st[idx + 1]'(by omega) := (Prod.mk.inj hpair).2
    have hxHit : (rayEdgeHit (T.groundedKnot uNext) (T.groundedKnot uCur)
        (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0 = xCross (idx + 1) (by omega) := by
      rw [huNext, huCur, hx_mid (idx + 1) (by omega) (by omega)]
    have hih := ih (idx + 1) (by omega) (fun r hr ↦ by
      have h := hpops (r + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h
      convert h using 2 <;> congr 1 <;> omega)
    refine ⟨by simp [edgeLeftSegsAux, edgeLeftSegsAux_length], fun r hr ↦ ?_⟩
    cases r with
    | zero =>
      simp only [edgeLeftSegsAux, List.getElem_cons_zero, Nat.add_zero]
      rw [hxHit, huCur]
    | succ r' =>
      simp only [edgeLeftSegsAux, List.getElem_cons_succ]
      have hrec : edgeLeftSegsAux T k
          (rayEdgeHit (T.groundedKnot uNext) (T.groundedKnot uCur)
            (T.upperVertex k.castSucc) (T.upperVertex k.succ) 0) uNext rest =
          edgeLeftSegsAux T k (xCross (idx + 1) (by omega))
            (st[(idx + 1) + 1]'(by omega)) rest := by
        rw [hxHit, huNext]
      have hr' : r' < rest.length + 1 := by simp at hr; omega
      have h := hih.2 r' hr'
      have h' : (edgeLeftSegsAux T k
          (rayEdgeHit (T.groundedKnot uNext) (T.groundedKnot uCur)
            (T.upperVertex k.castSucc) (T.upperVertex k.succ) 0) uNext rest)[r']'(by
              rw [edgeLeftSegsAux_length]; exact hr') =
          (edgeLeftSegsAux T k (xCross (idx + 1) (by omega))
            (st[(idx + 1) + 1]'(by omega)) rest)[r']'(by
              rw [edgeLeftSegsAux_length]; exact hr') := by
        simp only [hrec]
      rw [h', h]
      congr 1 <;> try omega
      · congr 1; omega
      · congr 1; omega
      · congr 1; congr 1; omega

/-! ## Single-Edge and Full Upper-Boundary Partition Theorems -/

/-- Main soundness, continuity, coverage, contiguity, and left-blocker optimality theorem for
`edgeLeftSegs T k` on a single upper edge `e_k = [v_k, v_{k+1}]` (`k : Fin T.m`). -/
theorem edgeLeftSegs_spec (T : Terrain) (k : Fin T.m) :
    let segs := edgeLeftSegs T k
    segs ≠ [] ∧
    (∀ s ∈ segs, s.k = k ∧ LeftBlockerSegValid T s ∧ LeftBlockerSegOptimal T s) ∧
    (∀ j, (hj : j + 1 < segs.length) → (segs[j]'(by omega)).x₂ = (segs[j + 1]'hj).x₁) ∧
    (segs[0]'(List.length_pos_of_ne_nil (edgeLeftSegs_ne_nil T k))).x₁ = T.xs k.castSucc ∧
    (segs[segs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (edgeLeftSegs_ne_nil T k))
      Nat.zero_lt_one)).x₂ = T.xs k.succ ∧
    (∀ x ∈ Icc (T.xs k.castSucc) (T.xs k.succ), ∃ s ∈ segs, x ∈ Icc s.x₁ s.x₂) := by
  intro segs
  have hinv := runMonotoneStack_invariant T (k.val + 1) (by omega) (Nat.succ_pos _)
  let st := (runMonotoneStack T (k.val + 1) (by omega)).1
  let pop := popStack T k.succ st
  have hne_st : st ≠ [] := hinv.1
  have hlast_st : st.getLast hne_st = 0 := hinv.2.1
  have hhead_st : st.head hne_st = k.castSucc := hinv.2.2.1.trans (Fin.ext (by simp))
  have hstr_st : ∀ j, (hj : j + 1 < st.length) → (st[j + 1]'hj) < (st[j]'(by omega)) :=
    hinv.2.2.2.1
  have hconv_st : ∀ j, (hj : j + 2 < st.length) →
      0 < cross2 (T.groundedKnot (st[j + 2]'hj)) (T.groundedKnot (st[j + 1]'(by omega)))
        (T.groundedKnot (st[j]'(by omega))) := hinv.2.2.2.2.2.1
  have hlower_st : ∀ j, (hj : j + 1 < st.length) → ∀ r : Fin (T.m + 1), r.val ≤ k.val →
      0 ≤ cross2 (T.groundedKnot (st[j + 1]'hj)) (T.groundedKnot (st[j]'(by omega)))
        (T.groundedKnot r) :=
    fun j hj r hr ↦ hinv.2.2.2.2.2.2.1 j hj r (by omega)
  have hy_mono := stack_y_mono hne_st hlast_st hstr_st hconv_st
  have hdrop := popStack_eq_drop T k.succ st hne_st
  have he_lt : T.xs k.castSucc < T.xs k.succ := T.hxs Fin.castSucc_lt_succ
  have hvk_eq : T.upperVertex k.succ = T.groundedKnot k.succ :=
    (T.groundedKnot_eq_upperVertex (by simp)).symm
  have hedge_reg : ∀ x ∈ Icc (T.xs k.castSucc) (T.xs k.succ),
      mkPt x (T.edgeLinear k x) ∈ T.region := fun x hx ↦ by
    have hup : T.upperEnv x = T.edgeLinear k x := T.upperEnv_eq_edgeLinear k hx.1 hx.2
    refine ⟨(T.hxs.monotone (Fin.zero_le _)).trans hx.1,
      hx.2.trans (T.hxs.monotone (Fin.le_last _)),
      ?_, by simp [hup]⟩
    rw [← hup]
    exact T.upperEnv_nonneg ((T.hxs.monotone (Fin.zero_le _)).trans hx.1)
      (hx.2.trans (T.hxs.monotone (Fin.le_last _)))
  have hr_le_k : ∀ (r : Fin (T.m + 1)) (x : ℝ), x ≤ T.xs k.succ → T.xs r < x → r.val ≤ k.val :=
    fun r x hx hrx ↦ by
      have hlt : r < k.succ := T.hxs.lt_iff_lt.mp (hrx.trans_le hx)
      have : r.val < k.val + 1 := hlt
      omega
  cases hpop2 : pop.2 with
  | nil =>
    have hsegs_eq : segs = [⟨k, T.xs k.castSucc, T.xs k.succ,
        if k.val = 0 then T.leftBase
        else mkPt (rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0⟩] := by
      simp [segs, edgeLeftSegs, pop, st, hpop2]
    have hp0 : pop.2.length = 0 := by simp [hpop2]
    refine ⟨by simp [hsegs_eq], ?_, fun j hj ↦ by simp [hsegs_eq] at hj,
      by simp [hsegs_eq], by simp [hsegs_eq],
      fun x hx ↦ ⟨⟨k, T.xs k.castSucc, T.xs k.succ,
        if k.val = 0 then T.leftBase
        else mkPt (rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0⟩,
        by simp [hsegs_eq], hx⟩⟩
    intro s hs
    simp only [hsegs_eq, List.mem_singleton] at hs
    subst hs
    refine ⟨rfl, ?_, ?_⟩
    · by_cases hk0 : k.val = 0
      · refine ⟨le_refl _, he_lt.le, le_refl _, Or.inl (by simp [hk0]),
          fun x hx ↦ ?_⟩
        have ha_eq : mkPt (blockerBaseX (mkPt x (T.edgeLinear k x)) T.leftBase) 0 = T.leftBase :=
          point_ext (by simp [blockerBaseX_of_y_eq_zero (show T.leftBase 1 = 0 from rfl)])
            (by simp)
        simp only [hk0, ↓reduceIte, ha_eq]
        refine ⟨⟨le_refl _, T.leftX_lt_rightX.le, rfl⟩,
          by simp only [Terrain.leftBase_zero, Terrain.leftX_eq_xs_zero]
             exact (T.hxs.monotone (Fin.zero_le _)).trans hx.1, ?_⟩
        exact visible_leftBase_of_knots_above (hedge_reg x hx) (fun r hrx ↦ by
          have hr0 : r.val ≤ 0 := by have := hr_le_k r x hx.2 hrx; omega
          have hr_eq : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr0)
          subst hr_eq; simp [cross2_eq_det])
      · have hst_len2 : 2 ≤ st.length := by
          cases hst : st with
          | nil => exact (hne_st hst).elim
          | cons a tl =>
            cases tl with
            | nil =>
              have h1 : a = k.castSucc := by simpa [hst] using hhead_st
              have h2 : a = 0 := by simpa [hst] using hlast_st
              have := congrArg Fin.val (h1.symm.trans h2)
              simp only [Fin.val_castSucc, Fin.val_zero] at this
              exact (hk0 this).elim
            | cons _ _ => simp
        have hst0 : st[0]'(by omega) = k.castSucc := by
          simpa [List.head_eq_getElem] using hhead_st
        have hv1_eq : T.upperVertex k.castSucc = T.groundedKnot k.castSucc :=
          (T.groundedKnot_eq_upperVertex (Nat.pos_of_ne_zero hk0)).symm
        have hpos_cr : (0 : ℝ) < cross2 (T.groundedKnot (st[1]'(by omega)))
            (T.upperVertex k.castSucc) (T.upperVertex k.succ) := by
          have hp0' : (popStack T k.succ st).2.length = 0 := hp0
          have h := hdrop.2.2.2 (by rw [hp0']; omega)
          simp only [hp0', zero_add, hst0, ← hv1_eq, ← hvk_eq] at h
          exact h
        have hs1_lt : st[1]'(by omega) < k.castSucc := by
          rw [← hst0]; exact hstr_st 0 (by omega)
        have hs1_y : (T.groundedKnot (st[1]'(by omega))) 1 ≤ (T.upperVertex k.castSucc) 1 := by
          have h := hy_mono.1 0 (by omega); simpa [hst0, hv1_eq] using h
        have hv12_y : (T.upperVertex k.castSucc) 1 < (T.upperVertex k.succ) 1 :=
          blocker_y_lt_of_cross2
            (by simp only [Terrain.groundedKnot_zero_x, Terrain.upperVertex_zero]
                exact T.hxs hs1_lt)
            he_lt hs1_y hpos_cr.le (Or.inl hpos_cr)
        have hbase_ge : T.leftX ≤ rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ) := by
          have hcr0 : 0 ≤ cross2 T.leftBase (T.upperVertex k.castSucc) (T.upperVertex k.succ) := by
            have h0 := cross2_nonneg_of_ray_above
              (p := T.groundedKnot (st[1]'(by omega))) (u := T.upperVertex k.castSucc)
              (c := T.upperVertex k.succ) (r := T.leftBase)
              (by simp only [Terrain.groundedKnot_zero_x, Terrain.upperVertex_zero]
                  exact T.hxs hs1_lt)
              he_lt
              (by simp only [Terrain.leftBase_zero, Terrain.upperVertex_zero,
                Terrain.leftX_eq_xs_zero]
                  exact T.hxs.monotone (Fin.zero_le _))
              hpos_cr.le
              (by have h := hlower_st 0 (by omega) 0 (Nat.zero_le _)
                  rw [hst0, ← hv1_eq] at h
                  simpa using h)
            have hsym : cross2 T.leftBase (T.upperVertex k.castSucc) (T.upperVertex k.succ) =
                cross2 (T.upperVertex k.castSucc) (T.upperVertex k.succ) T.leftBase := by
              simp only [cross2_eq_det]; ring
            rwa [hsym]
          exact leftX_le_rayBaseX_of_cross2_zero hv12_y hcr0
        have hray_le : rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ) ≤
            T.xs k.castSucc := by
          have h := (blockerBaseX_lineY_eq he_lt hv12_y (T.hys_nonneg _)).1
          rwa [blockerBaseX_eq_rayBaseX hv12_y] at h
        refine ⟨le_refl _, he_lt.le, le_refl _, Or.inl (by simp [hk0]), fun x hx ↦ ?_⟩
        simp only [hk0, ↓reduceIte, blockerBaseX_of_y_eq_zero (mkPt_one _ 0), mkPt_zero]
        have ha_base : mkPt (rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0 ∈
            T.base := ⟨hbase_ge, hray_le.trans (T.hxs.monotone (Fin.le_last _)), rfl⟩
        refine ⟨ha_base, hray_le.trans hx.1, ?_⟩
        rcases lt_or_eq_of_le (hray_le.trans hx.1) with hlt | heq
        · rw [T.visible_iff_knots (T.base_subset_region ha_base) (hedge_reg x hx)
            (by simpa using hlt)]
          intro r hr1 hr2
          have hrk : r.val ≤ k.val := hr_le_k r x hx.2 hr2
          have hline_eq : lineY (mkPt (rayBaseX (T.upperVertex k.castSucc)
              (T.upperVertex k.succ)) 0) (mkPt x (T.edgeLinear k x)) (T.xs r) =
              lineY (T.upperVertex k.castSucc) (T.upperVertex k.succ) (T.xs r) := by
            set rb := rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)
            have h1 : x - rb ≠ 0 := (sub_pos.mpr hlt).ne'
            have h2 : T.xs k.succ - T.xs k.castSucc ≠ 0 := (sub_pos.mpr he_lt).ne'
            have h3 : T.ys k.succ - T.ys k.castSucc ≠ 0 := (sub_pos.mpr hv12_y).ne'
            have hrb : (T.ys k.succ - T.ys k.castSucc) * (T.xs k.castSucc - rb) =
                T.ys k.castSucc * (T.xs k.succ - T.xs k.castSucc) := by
              simp only [rb, rayBaseX_eq_formula, Terrain.upperVertex_zero, Terrain.upperVertex_one]
              field_simp [h3]; ring
            simp only [lineY_eq_formula, Terrain.edgeLinear_eq_formula, Terrain.upperVertex_zero,
              Terrain.upperVertex_one, mkPt_zero, mkPt_one]
            field_simp [h1, h2]
            linear_combination (x - T.xs r) * hrb
          rw [hline_eq]
          have hcr_r : 0 ≤ cross2 (T.upperVertex k.castSucc) (T.upperVertex k.succ)
              (T.groundedKnot r) :=
            cross2_nonneg_of_ray_above
              (p := T.groundedKnot (st[1]'(by omega))) (u := T.upperVertex k.castSucc)
              (c := T.upperVertex k.succ) (r := T.groundedKnot r)
              (by simp only [Terrain.groundedKnot_zero_x, Terrain.upperVertex_zero]
                  exact T.hxs hs1_lt)
              he_lt
              (by simp only [Terrain.groundedKnot_zero_x, Terrain.upperVertex_zero]
                  exact T.hxs.monotone (show r ≤ k.castSucc from hrk))
              hpos_cr.le
              (by have h := hlower_st 0 (by omega) r hrk; simpa [hst0, hv1_eq] using h)
          have hpos : 0 < T.xs k.succ - T.xs k.castSucc := sub_pos.mpr he_lt
          have hle_g : lineY (T.upperVertex k.castSucc) (T.upperVertex k.succ) (T.xs r) ≤
              (T.groundedKnot r) 1 := by
            simp only [lineY_eq_formula, cross2_eq_det, Terrain.upperVertex_zero,
              Terrain.upperVertex_one, Terrain.groundedKnot_zero_x] at hcr_r ⊢
            rw [← sub_nonneg]
            have hEq : (T.groundedKnot r) 1 - (T.ys k.castSucc +
                (T.ys k.succ - T.ys k.castSucc) * ((T.xs r - T.xs k.castSucc) /
                  (T.xs k.succ - T.xs k.castSucc))) =
                ((T.xs k.succ - T.xs k.castSucc) * ((T.groundedKnot r) 1 - T.ys k.castSucc) -
                 (T.ys k.succ - T.ys k.castSucc) * (T.xs r - T.xs k.castSucc)) /
                (T.xs k.succ - T.xs k.castSucc) := by field_simp [hpos.ne']; ring
            rw [hEq]; exact div_nonneg hcr_r hpos.le
          exact hle_g.trans (T.groundedKnot_y_le_ys r)
        · have hx_eq : x = T.xs k.castSucc := le_antisymm (heq ▸ hray_le) hx.1
          have hy_zero : T.edgeLinear k x = 0 := by
            rw [hx_eq, T.edgeLinear_left]
            have h := heq.trans hx_eq
            simp only [rayBaseX_eq_formula, Terrain.upperVertex_zero, Terrain.upperVertex_one] at h
            have hnum : T.ys k.castSucc * (T.xs k.succ - T.xs k.castSucc) = 0 := by
              have hden : T.ys k.succ - T.ys k.castSucc ≠ 0 := (sub_pos.mpr hv12_y).ne'
              have hdiv : T.ys k.castSucc * (T.xs k.succ - T.xs k.castSucc) /
                  (T.ys k.succ - T.ys k.castSucc) = 0 := by linarith
              exact (div_eq_zero_iff.mp hdiv).resolve_right hden
            exact (mul_eq_zero.mp hnum).resolve_right (sub_pos.mpr he_lt).ne'
          have hpt_eq : mkPt (rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0 =
              mkPt x (T.edgeLinear k x) := point_ext (by simp [heq]) (by simp [hy_zero])
          rw [hpt_eq]; exact T.visible_self (hedge_reg x hx)
    · dsimp only [LeftBlockerSegOptimal]
      intro x hx hx1 _ _ a ha hvis
      by_cases hk0 : k.val = 0
      · simp [hk0, blockerBaseX_of_y_eq_zero (show T.leftBase 1 = 0 from rfl), ha.1]
      · have hst_len2 : 2 ≤ st.length := by
          cases hst : st with
          | nil => exact (hne_st hst).elim
          | cons a tl =>
            cases tl with
            | nil =>
              have h1 : a = k.castSucc := by simpa [hst] using hhead_st
              have h2 : a = 0 := by simpa [hst] using hlast_st
              have := congrArg Fin.val (h1.symm.trans h2)
              simp only [Fin.val_castSucc, Fin.val_zero] at this
              exact (hk0 this).elim
            | cons _ _ => simp
        have hst0 : st[0]'(by omega) = k.castSucc := by
          simpa [List.head_eq_getElem] using hhead_st
        have hv1_eq : T.upperVertex k.castSucc = T.groundedKnot k.castSucc :=
          (T.groundedKnot_eq_upperVertex (Nat.pos_of_ne_zero hk0)).symm
        have hpos_cr : (0 : ℝ) < cross2 (T.groundedKnot (st[1]'(by omega)))
            (T.upperVertex k.castSucc) (T.upperVertex k.succ) := by
          have hp0' : (popStack T k.succ st).2.length = 0 := hp0
          have h := hdrop.2.2.2 (by rw [hp0']; omega)
          simp only [hp0', zero_add, hst0, ← hv1_eq, ← hvk_eq] at h
          exact h
        have hs1_lt : st[1]'(by omega) < k.castSucc := by
          rw [← hst0]; exact hstr_st 0 (by omega)
        have hs1_y : (T.groundedKnot (st[1]'(by omega))) 1 ≤ (T.upperVertex k.castSucc) 1 := by
          have h := hy_mono.1 0 (by omega); simpa [hst0, hv1_eq] using h
        have hv12_y : (T.upperVertex k.castSucc) 1 < (T.upperVertex k.succ) 1 :=
          blocker_y_lt_of_cross2
            (by simp only [Terrain.groundedKnot_zero_x, Terrain.upperVertex_zero]
                exact T.hxs hs1_lt)
            he_lt hs1_y hpos_cr.le (Or.inl hpos_cr)
        have hcy_gt : (T.groundedKnot k.castSucc) 1 < T.edgeLinear k x := by
          rw [← hv1_eq]; simp only [Terrain.edgeLinear_eq_formula, Terrain.upperVertex_one]
          have h1 : 0 < T.ys k.succ - T.ys k.castSucc := sub_pos.mpr hv12_y
          have h2 : 0 < (x - T.xs k.castSucc) / (T.xs k.succ - T.xs k.castSucc) :=
            div_pos (sub_pos.mpr hx1) (sub_pos.mpr he_lt)
          nlinarith
        have hle_a := blockerBaseX_le_of_visible ha (hedge_reg x hx) hvis hx1 hcy_gt
        have hray_eq : rayBaseX (T.upperVertex k.castSucc) (T.upperVertex k.succ) =
            blockerBaseX (mkPt x (T.edgeLinear k x)) (T.groundedKnot k.castSucc) := by
          rw [blockerBaseX_eq_rayBaseX hcy_gt, ← hv1_eq]
          simp only [rayBaseX_eq_formula, Terrain.edgeLinear_eq_formula, Terrain.upperVertex_zero,
            Terrain.upperVertex_one, mkPt_zero, mkPt_one]
          have h1 : T.ys k.succ - T.ys k.castSucc ≠ 0 := (sub_pos.mpr hv12_y).ne'
          have h2 : T.xs k.succ - T.xs k.castSucc ≠ 0 := (sub_pos.mpr he_lt).ne'
          have h3 : x - T.xs k.castSucc ≠ 0 := (sub_pos.mpr hx1).ne'
          have h4 : T.ys k.castSucc + (T.ys k.succ - T.ys k.castSucc) *
              ((x - T.xs k.castSucc) / (T.xs k.succ - T.xs k.castSucc)) - T.ys k.castSucc ≠ 0 := by
            rw [add_sub_cancel_left]
            exact mul_ne_zero h1 (div_ne_zero h3 h2)
          field_simp [h1, h2, h3, h4]; ring
        simpa [hk0, hray_eq, blockerBaseX_of_y_eq_zero (mkPt_one _ 0)] using hle_a
  | cons pair0 restPops =>
    let p := pop.2.length
    have hp_eq : p = restPops.length + 1 := by simp [p, hpop2]
    have hp_lt_st : p < st.length := popStack_snd_length_lt T k.succ st hne_st
    have hk_pos : 1 ≤ k.val := by
      by_contra h0; push Not at h0
      have hst0 : st[0]'(by omega) = 0 := by
        have h := hhead_st; rw [List.head_eq_getElem] at h
        exact h.trans (Fin.ext (by simp; omega))
      have h1 := hstr_st 0 (by omega)
      rw [hst0] at h1; exact (Fin.not_lt_zero _ h1).elim
    have hst0 : st[0]'(by omega) = k.castSucc := by simpa [List.head_eq_getElem] using hhead_st
    have hv1_eq : T.upperVertex k.castSucc = T.groundedKnot (st[0]'(by omega)) := by
      have hk_gt0 : 0 < k.castSucc.val := Nat.lt_of_lt_of_le Nat.zero_lt_one hk_pos
      rw [hst0, T.groundedKnot_eq_upperVertex hk_gt0]
    let xCross : ∀ j : ℕ, j ≤ p → ℝ := fun j hj ↦
      if hj0 : j = 0 then T.xs k.castSucc
      else if hjp : j < p then
        (rayEdgeHit (T.groundedKnot (st[j + 1]'(by omega)))
          (T.groundedKnot (st[j]'(by omega)))
          (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0
      else T.xs k.succ
    have hxCross_hit : ∀ j (hj1 : 1 ≤ j) (hjp : j < p),
        let u := T.groundedKnot (st[j + 1]'(by omega))
        let w := T.groundedKnot (st[j]'(by omega))
        T.xs k.castSucc < xCross j (by omega) ∧ xCross j (by omega) ≤ T.xs k.succ ∧
        ∀ x : ℝ,
          let c := mkPt x (T.edgeLinear k x)
          (x ≤ xCross j (by omega) → 0 ≤ cross2 u w c) ∧
          (xCross j (by omega) ≤ x → cross2 u w c ≤ 0) ∧
          (x = xCross j (by omega) → cross2 u w c = 0) := by
      intro j hj1 hjp
      have hpos1 : 0 < cross2 (T.groundedKnot (st[j + 1]'(by omega)))
          (T.groundedKnot (st[j]'(by omega))) (T.upperVertex k.castSucc) := by
        rw [hv1_eq]; exact stack_strict_above_head hstr_st hconv_st hj1 (by omega)
      have hle2 : cross2 (T.groundedKnot (st[j + 1]'(by omega)))
          (T.groundedKnot (st[j]'(by omega))) (T.upperVertex k.succ) ≤ 0 := by
        rw [hvk_eq]; exact hdrop.2.2.1 j hjp
      have h := cross2_edgeLinear_rayEdgeHit k hpos1 hle2
      have hxeq : xCross j (by omega) = (rayEdgeHit (T.groundedKnot (st[j + 1]'(by omega)))
          (T.groundedKnot (st[j]'(by omega)))
          (T.upperVertex k.castSucc) (T.upperVertex k.succ)) 0 := by
        simp [xCross, Nat.ne_of_gt hj1, hjp]
      simpa [hxeq] using h
    have hxCross_mono : ∀ j (hj : j < p), xCross j (by omega) ≤ xCross (j + 1) (by omega) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0
        by_cases h1p : 1 < p
        · have h := (hxCross_hit 1 (le_refl 1) h1p).1
          simp only [xCross, ↓reduceDIte]; exact h.le
        · have : p = 1 := by omega
          simp [xCross, this, he_lt.le]
      · by_cases hjp : j + 1 < p
        · by_contra hgt; push Not at hgt
          let cj := mkPt (xCross j (by omega)) (T.edgeLinear k (xCross j (by omega)))
          have hhit_j := hxCross_hit j (by omega) hj
          have hcr_j0 : cross2 (T.groundedKnot (st[j + 1]'(by omega)))
              (T.groundedKnot (st[j]'(by omega))) cj = 0 := (hhit_j.2.2 _).2.2 rfl
          have hhit_j1 := hxCross_hit (j + 1) (by omega) hjp
          have hcr_j1_le : cross2 (T.groundedKnot (st[j + 2]'(by omega)))
              (T.groundedKnot (st[j + 1]'(by omega))) cj ≤ 0 := (hhit_j1.2.2 _).2.1 hgt.le
          have hconv_j := hconv_st j (by omega)
          have hdx1 : 0 < T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega)) :=
            sub_pos.mpr (T.hxs (hstr_st j (by omega)))
          have hdec_st : st[j + 1]'(by omega) < st[0]'(by omega) := by
            have hdec : ∀ r (hr : r < st.length), 0 < r → st[r]'hr < st[0]'(by omega) := by
              intro r; induction r with
              | zero => intro _ h; omega
              | succ r' ih =>
                intro hr _; by_cases hr0 : r' = 0
                · subst hr0; exact hstr_st 0 hr
                · exact (hstr_st r' hr).trans (ih (by omega) (by omega))
            exact hdec (j + 1) (by omega) (Nat.succ_pos _)
          have hdx_c : 0 < cj 0 - T.xs (st[j + 1]'(by omega)) := by
            have h1 : T.xs (st[j + 1]'(by omega)) < T.xs k.castSucc := by
              rw [← hst0]; exact T.hxs hdec_st
            have h2 := hhit_j.1
            simp only [cj, mkPt_zero]; linarith
          have hid : (T.xs (st[j]'(by omega)) - T.xs (st[j + 1]'(by omega))) *
              cross2 (T.groundedKnot (st[j + 2]'(by omega)))
                (T.groundedKnot (st[j + 1]'(by omega))) cj =
              (cj 0 - T.xs (st[j + 1]'(by omega))) *
                cross2 (T.groundedKnot (st[j + 2]'(by omega)))
                  (T.groundedKnot (st[j + 1]'(by omega))) (T.groundedKnot (st[j]'(by omega))) +
              (T.xs (st[j + 1]'(by omega)) - T.xs (st[j + 2]'(by omega))) *
                cross2 (T.groundedKnot (st[j + 1]'(by omega)))
                  (T.groundedKnot (st[j]'(by omega))) cj := by
            simp only [cross2_eq_det, Terrain.groundedKnot_zero_x]; ring
          rw [hcr_j0, mul_zero, add_zero] at hid
          nlinarith
        · have hpeq : j + 1 = p := by omega
          have hp_ne : p ≠ 0 := by omega
          have h1 := (hxCross_hit j (by omega) hj).2.1
          have h2 : xCross (j + 1) (by omega) = T.xs k.succ := by
            simp [xCross, hpeq, hp_ne]
          rwa [h2]
    have hxCross_bounds : ∀ j (hj : j ≤ p),
        T.xs k.castSucc ≤ xCross j hj ∧ xCross j hj ≤ T.xs k.succ := fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; simp [xCross, he_lt.le]
      · by_cases hjp : j < p
        · have h := hxCross_hit j (by omega) hjp; exact ⟨h.1.le, h.2.1⟩
        · have hjeq : j = p := by omega
          have hp_ne : p ≠ 0 := by omega
          subst hjeq; simp [xCross, hp_ne, he_lt.le]
    -- Relate `segs` directly to `edgeLeftSegsAux_getElem`!
    have hpair0 : pair0 = (st[1]'(by omega), st[0]'(by omega)) := by
      have h0_lt : 0 < pop.2.length := by rw [hpop2]; simp
      have h := hdrop.2.1 0 h0_lt
      simpa [pop, hpop2] using h
    have hsegs_aux : segs = edgeLeftSegsAux T k (xCross 0 (Nat.zero_le p))
        (st[1]'(by omega)) restPops := by
      have hu1 : pair0.1 = st[1]'(by omega) := congrArg Prod.fst hpair0
      simp only [segs, edgeLeftSegs, pop, st, hpop2, xCross, ↓reduceDIte, hu1]
    have hget_segs := edgeLeftSegsAux_getElem k st p hp_lt_st xCross
      (fun j hj1 hjp ↦ by simp [xCross, Nat.ne_of_gt hj1, hjp])
      (by simp [xCross, show p ≠ 0 by omega])
      restPops 0 (by omega)
      (fun r hr ↦ by
        have hr1_lt : r + 1 < pop.2.length := by rw [hpop2]; simp; omega
        have h := hdrop.2.1 (r + 1) hr1_lt
        simpa [pop, hpop2] using h)
    have hsegs_len : segs.length = p := by
      rw [hsegs_aux, hget_segs.1]; omega
    have hsegs_get : ∀ j (hj : j < segs.length),
        segs[j]'hj = ⟨k, xCross j (by omega), xCross (j + 1) (by omega),
          T.groundedKnot (st[j + 1]'(by omega))⟩ := fun j hj ↦ by
      have hj' : j < restPops.length + 1 := by omega
      have h := hget_segs.2 j hj'
      have heq_el : segs[j]'hj =
          (edgeLeftSegsAux T k (xCross 0 (Nat.zero_le p)) (st[1]'(by omega)) restPops)[j]'(by
            rw [edgeLeftSegsAux_length]; exact hj') := by simp only [hsegs_aux]
      rw [heq_el, h]; simp only [Nat.zero_add]
    refine ⟨by exact List.ne_nil_of_length_pos (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      rw [hsegs_get j hj]
      have hjp : j < p := by omega
      have hst_lt_k : st[j + 1]'(by omega) < k.castSucc := by
        rw [← hst0]
        have hdec : ∀ r (hr : r < st.length), 0 < r → st[r]'hr < st[0]'(by omega) := by
          intro r; induction r with
          | zero => intro _ h; omega
          | succ r' ih =>
            intro hr _; by_cases hr0 : r' = 0
            · subst hr0; exact hstr_st 0 hr
            · exact (hstr_st r' hr).trans (ih (by omega) (by omega))
        exact hdec (j + 1) (by omega) (Nat.succ_pos _)
      -- Ray sandwich for ANY `x ∈ [xCross j, xCross (j + 1)]`:
      have hbelow_j : ∀ x ∈ Icc (xCross j (by omega)) (xCross (j + 1) (by omega)),
          cross2 (T.groundedKnot (st[j + 1]'(by omega)))
            (T.groundedKnot (st[j]'(by omega))) (mkPt x (T.edgeLinear k x)) ≤ 0 := by
        intro x hx
        by_cases hj0 : j = 0
        · subst hj0
          have hle_v2 : cross2 (T.groundedKnot (st[1]'(by omega)))
              (T.groundedKnot (st[0]'(by omega))) (T.upperVertex k.succ) ≤ 0 := by
            rw [hvk_eq]; exact hdrop.2.2.1 0 hjp
          have haff : (T.xs k.succ - T.xs k.castSucc) *
              cross2 (T.groundedKnot (st[1]'(by omega))) (T.groundedKnot (st[0]'(by omega)))
                (mkPt x (T.edgeLinear k x)) =
              (x - T.xs k.castSucc) *
                cross2 (T.groundedKnot (st[1]'(by omega))) (T.groundedKnot (st[0]'(by omega)))
                  (T.upperVertex k.succ) := by
            have hne_e : T.xs k.succ - T.xs k.castSucc ≠ 0 := (sub_pos.mpr he_lt).ne'
            rw [← hv1_eq]
            simp only [cross2_eq_det, Terrain.edgeLinear_eq_formula, Terrain.upperVertex_zero,
              Terrain.upperVertex_one, mkPt_zero, mkPt_one]
            field_simp [hne_e]; ring
          have hx1 : T.xs k.castSucc ≤ x := (hxCross_bounds 0 (Nat.zero_le p)).1.trans hx.1
          have hpos_e : 0 < T.xs k.succ - T.xs k.castSucc := sub_pos.mpr he_lt
          nlinarith
        · exact ((hxCross_hit j (by omega) hjp).2.2 x).2.1 hx.1
      have habove_j : ∀ (h2 : j + 2 < st.length),
          ∀ x ∈ Icc (xCross j (by omega)) (xCross (j + 1) (by omega)),
            0 ≤ cross2 (T.groundedKnot (st[j + 2]'h2))
              (T.groundedKnot (st[j + 1]'(by omega))) (mkPt x (T.edgeLinear k x)) := by
        intro h2 x hx
        by_cases h1p : j + 1 < p
        · exact ((hxCross_hit (j + 1) (by omega) h1p).2.2 x).1 hx.2
        · have hpeq : j + 1 = p := by omega
          have hpos1 : 0 < cross2 (T.groundedKnot (st[j + 2]'h2))
              (T.groundedKnot (st[j + 1]'(by omega))) (T.upperVertex k.castSucc) := by
            rw [hv1_eq]; exact stack_strict_above_head hstr_st hconv_st (by omega) h2
          have hpos2 : 0 < cross2 (T.groundedKnot (st[j + 2]'h2))
              (T.groundedKnot (st[j + 1]'(by omega))) (T.upperVertex k.succ) := by
            rw [hvk_eq]
            have hp1_lt : pop.2.length + 1 < st.length := by dsimp only [p] at hpeq; omega
            have h := hdrop.2.2.2 hp1_lt
            have e1 : st[pop.2.length + 1]'hp1_lt = st[j + 2]'h2 := by
              congr 1; dsimp only [p] at hpeq; omega
            have e2 : st[pop.2.length]'(by omega) = st[j + 1]'(by omega) := by
              congr 1; dsimp only [p] at hpeq; omega
            rwa [e1, e2] at h
          have hx1 : T.xs k.castSucc ≤ x := (hxCross_bounds j (by omega)).1.trans hx.1
          have hx2 : x ≤ T.xs k.succ := hx.2.trans (hxCross_bounds (j + 1) (by omega)).2
          have haff : (T.xs k.succ - T.xs k.castSucc) *
              cross2 (T.groundedKnot (st[j + 2]'h2)) (T.groundedKnot (st[j + 1]'(by omega)))
                (mkPt x (T.edgeLinear k x)) =
              (T.xs k.succ - x) *
                cross2 (T.groundedKnot (st[j + 2]'h2)) (T.groundedKnot (st[j + 1]'(by omega)))
                  (T.upperVertex k.castSucc) +
              (x - T.xs k.castSucc) *
                cross2 (T.groundedKnot (st[j + 2]'h2)) (T.groundedKnot (st[j + 1]'(by omega)))
                  (T.upperVertex k.succ) := by
            have hne_e : T.xs k.succ - T.xs k.castSucc ≠ 0 := (sub_pos.mpr he_lt).ne'
            simp only [cross2_eq_det, Terrain.edgeLinear_eq_formula, Terrain.upperVertex_zero,
              Terrain.upperVertex_one, mkPt_zero, mkPt_one]
            field_simp [hne_e]; ring
          have hpos_e : 0 < T.xs k.succ - T.xs k.castSucc := sub_pos.mpr he_lt
          nlinarith
      -- Continuity: if `(Q st[j+1]) 1 > 0`, then `(Q st[j+1]) 1 < edgeLinear k x` for ALL `x` in
      -- the sub-segment!
      have hy_strict_of_pos : (T.groundedKnot (st[j + 1]'(by omega))) 1 ≠ 0 →
          ∀ x ∈ Icc (xCross j (by omega)) (xCross (j + 1) (by omega)),
            (T.groundedKnot (st[j + 1]'(by omega))) 1 < T.edgeLinear k x := by
        intro huy0 x hx
        have h2 : j + 2 < st.length := by
          by_contra hge
          have hlast_eq : st[j + 1]'(by omega) = 0 := by
            have e : j + 1 = st.length - 1 := by omega
            simpa [e, List.getLast_eq_getElem] using hlast_st
          exact huy0 (by simp [hlast_eq])
        have hylt : (T.groundedKnot (st[j + 2]'h2)) 1 <
            (T.groundedKnot (st[j + 1]'(by omega))) 1 := by
          rcases eq_or_lt_of_le (hy_mono.1 (j + 1) h2) with heq | hlt
          · by_cases h3 : j + 3 < st.length
            · exact (not_lt_of_ge heq.ge (hy_mono.2 (j + 1) h3)).elim
            · have hlast_eq : st[j + 2]'h2 = 0 := by
                have e : j + 2 = st.length - 1 := by omega
                simpa [e, List.getLast_eq_getElem] using hlast_st
              exact (huy0 (heq.symm.trans (by simp [hlast_eq]))).elim
          · exact hlt
        have hx1 : (T.groundedKnot (st[j + 2]'h2)) 0 <
            (T.groundedKnot (st[j + 1]'(by omega))) 0 := by
          simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr_st (j + 1) h2)
        have hx2 : (T.groundedKnot (st[j + 1]'(by omega))) 0 < x := by
          have h1 : T.xs (st[j + 1]'(by omega)) < T.xs k.castSucc := T.hxs hst_lt_k
          have h2' := (hxCross_bounds j (by omega)).1.trans hx.1
          simp only [Terrain.groundedKnot_zero_x]; linarith
        exact blocker_y_lt_of_cross2 hx1 (by simpa using hx2) hylt.le (habove_j h2 x hx)
          (Or.inr hylt)
      have hcont : (T.groundedKnot (st[j + 1]'(by omega))) 1 = 0 ∨
          ((T.groundedKnot (st[j + 1]'(by omega))) 1 < T.edgeLinear k (xCross j (by omega)) ∧
           (T.groundedKnot (st[j + 1]'(by omega))) 1 <
             T.edgeLinear k (xCross (j + 1) (by omega))) := by
        by_cases hy0 : (T.groundedKnot (st[j + 1]'(by omega))) 1 = 0
        · exact Or.inl hy0
        · exact Or.inr ⟨hy_strict_of_pos hy0 _ ⟨le_refl _, hxCross_mono j hjp⟩,
            hy_strict_of_pos hy0 _ ⟨hxCross_mono j hjp, le_refl _⟩⟩
      refine ⟨rfl, ⟨(hxCross_bounds j (by omega)).1, hxCross_mono j hjp,
          (hxCross_bounds (j +
            1) (by omega)).2, hcont, fun x hx ↦ ?_⟩, fun x hx hx1 _ hcy a ha hvis ↦ ?_⟩
      · have hx_edge : x ∈ Icc (T.xs k.castSucc) (T.xs k.succ) :=
          ⟨(hxCross_bounds j (by omega)).1.trans hx.1,
            hx.2.trans (hxCross_bounds (j + 1) (by omega)).2⟩
        have hc_reg := hedge_reg x hx_edge
        have hu_lt_c : (T.groundedKnot (st[j + 1]'(by omega))) 0 < x := by
          simp only [Terrain.groundedKnot_zero_x]
          exact (T.hxs hst_lt_k).trans_le hx_edge.1
        have hcr_above : ∀ r : Fin (T.m + 1), T.xs r < x →
            0 ≤ cross2 (T.groundedKnot (st[j + 1]'(by omega))) (mkPt x (T.edgeLinear k x))
              (T.groundedKnot r) := by
          intro r hrx
          have hrk : r.val ≤ k.val := hr_le_k r x hx_edge.2 hrx
          have hu_lt_q : (T.groundedKnot (st[j + 1]'(by omega))) 0 <
              (T.groundedKnot (st[j]'(by omega))) 0 := by
            simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr_st j (by omega))
          by_cases h2 : j + 2 < st.length
          · have hp_lt_u : (T.groundedKnot (st[j + 2]'h2)) 0 <
                (T.groundedKnot (st[j + 1]'(by omega))) 0 := by
              simp only [Terrain.groundedKnot_zero_x]; exact T.hxs (hstr_st (j + 1) h2)
            exact cross2_nonneg_of_ray_sandwich hp_lt_u hu_lt_q (by simpa using hu_lt_c)
              (habove_j h2 x hx) (hbelow_j x hx)
              (hlower_st (j + 1) h2 r hrk) (hlower_st j (by omega) r hrk)
          · have hlast_eq : st[j + 1]'(by omega) = 0 := by
              have e : j + 1 = st.length - 1 := by omega
              simpa [e, List.getLast_eq_getElem] using hlast_st
            have hur : (T.groundedKnot (st[j + 1]'(by omega))) 0 ≤ (T.groundedKnot r) 0 := by
              simp only [hlast_eq,
                Terrain.groundedKnot_zero_x]; exact T.hxs.monotone (Fin.zero_le r)
            exact cross2_nonneg_of_ray_below hu_lt_q (by simpa using hu_lt_c) hur
              (hbelow_j x hx) (hlower_st j (by omega) r hrk)
        by_cases hy0 : (T.groundedKnot (st[j + 1]'(by omega))) 1 = 0
        · have ha_eq : blockerBaseX (mkPt x (T.edgeLinear k x))
              (T.groundedKnot (st[j + 1]'(by omega))) =
              (T.groundedKnot (st[j + 1]'(by omega))) 0 := by
            simp [hy0]
          have hu_base : mkPt ((T.groundedKnot (st[j + 1]'(by omega))) 0) 0 =
              T.groundedKnot (st[j + 1]'(by omega)) := point_ext rfl hy0.symm
          have ha_base : mkPt (blockerBaseX (mkPt x (T.edgeLinear k x))
              (T.groundedKnot (st[j + 1]'(by omega)))) 0 ∈ T.base := by
            rw [ha_eq]
            exact ⟨(T.groundedKnot_mem_region _).1, (T.groundedKnot_mem_region _).2.1, rfl⟩
          refine ⟨ha_base, by simp only [ha_eq, mkPt_zero]; exact hu_lt_c.le, ?_⟩
          rw [ha_eq, hu_base]
          rw [T.visible_iff_knots (T.groundedKnot_mem_region _) hc_reg (by simpa using hu_lt_c)]
          intro r _ hr2
          have hcr := hcr_above r hr2
          have hpos : 0 < x - T.xs (st[j + 1]'(by omega)) := by
            simpa [Terrain.groundedKnot_zero_x] using sub_pos.mpr hu_lt_c
          have hle_g : lineY (T.groundedKnot (st[j + 1]'(by omega)))
              (mkPt x (T.edgeLinear k x)) (T.xs r) ≤ (T.groundedKnot r) 1 := by
            simp only [lineY_eq_formula, cross2_eq_det, mkPt_zero, mkPt_one,
              Terrain.groundedKnot_zero_x] at hcr ⊢
            rw [← sub_nonneg]
            have hEq : (T.groundedKnot r) 1 -
                ((T.groundedKnot (st[j + 1]'(by omega))) 1 +
                  (T.edgeLinear k x - (T.groundedKnot (st[j + 1]'(by omega))) 1) *
                    ((T.xs r - T.xs (st[j + 1]'(by omega))) /
                      (x - T.xs (st[j + 1]'(by omega))))) =
                ((x - T.xs (st[j + 1]'(by omega))) *
                  ((T.groundedKnot r) 1 - (T.groundedKnot (st[j + 1]'(by omega))) 1) -
                 (T.edgeLinear k x - (T.groundedKnot (st[j + 1]'(by omega))) 1) *
                  (T.xs r - T.xs (st[j + 1]'(by omega)))) /
                  (x - T.xs (st[j + 1]'(by omega))) := by
              field_simp [hpos.ne']; ring
            rw [hEq]; exact div_nonneg hcr hpos.le
          exact hle_g.trans (T.groundedKnot_y_le_ys r)
        · have huy_lt : (T.groundedKnot (st[j + 1]'(by omega))) 1 < T.edgeLinear k x :=
            hy_strict_of_pos hy0 x hx
          have hcr0 : 0 ≤ cross2 T.leftBase (T.groundedKnot (st[j + 1]'(by omega)))
              (mkPt x (T.edgeLinear k x)) := by
            have h0 := hcr_above 0 ((T.hxs.monotone (Fin.zero_le _)).trans_lt
              ((T.hxs hst_lt_k).trans_le hx_edge.1))
            have hsym : cross2 T.leftBase (T.groundedKnot (st[j + 1]'(by omega)))
                (mkPt x (T.edgeLinear k x)) =
                cross2 (T.groundedKnot (st[j + 1]'(by omega)))
                  (mkPt x (T.edgeLinear k x)) T.leftBase := by simp only [cross2_eq_det]; ring
            rw [hsym]; simpa using h0
          have hbase_ge : T.leftX ≤ rayBaseX (T.groundedKnot (st[j + 1]'(by omega)))
              (mkPt x (T.edgeLinear k x)) := leftX_le_rayBaseX_of_cross2_zero huy_lt hcr0
          obtain ⟨ha_b, ha_lt, hvis⟩ := visible_blocker_of_knots_above
            hc_reg (T.groundedKnot_mem_region _) hu_lt_c huy_lt hbase_ge hcr_above
          exact ⟨ha_b, ha_lt.le, hvis⟩
      · -- Optimality for `x ∈ (T.xs k, T.xs (k+1))`, `0 < edgeLinear k x`:
        have hx_edge : x ∈ Icc (T.xs k.castSucc) (T.xs k.succ) :=
          ⟨(hxCross_bounds j (by omega)).1.trans hx.1,
            hx.2.trans (hxCross_bounds (j + 1) (by omega)).2⟩
        have hu_lt_x : T.xs (st[j + 1]'(by omega)) < x := (T.hxs hst_lt_k).trans hx1
        have huy_lt : (T.groundedKnot (st[j + 1]'(by omega))) 1 < T.edgeLinear k x := by
          by_cases hy0 : (T.groundedKnot (st[j + 1]'(by omega))) 1 = 0
          · rwa [hy0]
          · exact hy_strict_of_pos hy0 x hx
        exact blockerBaseX_le_of_visible ha (hedge_reg x hx_edge) hvis hu_lt_x huy_lt
    · intro j hj
      rw [hsegs_get j (by omega), hsegs_get (j + 1) hj]
    · rw [hsegs_get 0 (by omega)]; simp [xCross]
    · rw [hsegs_get (segs.length - 1) (by omega)]
      have h1 : segs.length - 1 + 1 = p := by omega
      simp [xCross, h1, show p ≠ 0 by omega]
    · intro x hx
      let S : Finset (Fin p) := Finset.univ.filter fun j ↦ x ≤ xCross (j.val + 1) (by omega)
      have hSne : S.Nonempty := ⟨⟨p - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 : p - 1 + 1 = p := by omega
        simpa [xCross, h1, show p ≠ 0 by omega] using hx.2⟩⟩
      let j := S.min' hSne
      have hj_hi : x ≤ xCross (j.val + 1) (by omega) :=
        (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hj_lo : xCross j.val (by omega) ≤ x := by
        by_cases hj0 : j.val = 0
        · simpa [xCross, hj0] using hx.1
        · by_contra hgt; push Not at hgt
          let j' : Fin p := ⟨j.val - 1, by omega⟩
          have hj'S : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 : j'.val + 1 = j.val := by simp [j']; omega
            simpa [h1] using hgt.le⟩
          have hle := Finset.min'_le S j' hj'S
          exact not_lt_of_ge (show j.val ≤ j'.val from hle) (by simp [j']; omega)
      refine ⟨segs[j.val]'(by omega), List.getElem_mem _, ?_⟩
      rw [hsegs_get j.val (by omega)]
      exact ⟨hj_lo, hj_hi⟩

/-- Total pop count across the entire monotone stack is at most `T.m`. -/
private theorem sum_popStack_length_le (T : Terrain) :
    ∀ (n : ℕ) (hn : n ≤ T.m + 1), 1 ≤ n →
      (runMonotoneStack T n hn).1.length +
        (runMonotoneStack T n hn).2.1.length = n := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n' ih =>
    intro hn _
    cases n' with
    | zero => simp
    | succ n'' =>
      have hprev := ih (by omega) (Nat.succ_pos _)
      have hinv := runMonotoneStack_invariant T (n'' + 1) (by omega) (Nat.succ_pos _)
      let st := (runMonotoneStack T (n'' + 1) (by omega)).1
      let k : Fin (T.m + 1) := ⟨n'' + 1, by omega⟩
      have hpop := popStack_eq_drop T k st hinv.1
      have hplt := popStack_snd_length_lt T k st hinv.1
      have hlen_pop : (popStack T k st).1.length + (popStack T k st).2.length = st.length := by
        rw [hpop.1, List.length_drop]; omega
      dsimp only [st, k] at hlen_pop
      simp only [runMonotoneStack_succ_succ, List.length_cons, List.length_append,
        List.length_map]
      omega

private theorem list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, List.map_map, Fin.sum_univ_castSucc]
    exact congrArg (· + f (Fin.last n')) (ih (f ∘ Fin.castSucc))

private theorem segs_chain_append {T : Terrain} {L1 L2 : List (LeftBlockerSeg T)} {a b c : ℝ}
    (hne1 : L1 ≠ []) (hne2 : L2 ≠ [])
    (h1c : ∀ j (hj : j + 1 < L1.length), (L1[j]'(by omega)).x₂ = (L1[j + 1]'hj).x₁)
    (h1f : ∀ h : 0 < L1.length, (L1[0]'h).x₁ = a)
    (h1l : ∀ h : 0 < L1.length, (L1[L1.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).x₂ = b)
    (h2c : ∀ j (hj : j + 1 < L2.length), (L2[j]'(by omega)).x₂ = (L2[j + 1]'hj).x₁)
    (h2f : ∀ h : 0 < L2.length, (L2[0]'h).x₁ = b)
    (h2l : ∀ h : 0 < L2.length, (L2[L2.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).x₂ = c) :
    (L1 ++ L2) ≠ [] ∧
    (∀ j (hj : j + 1 < (L1 ++ L2).length),
      ((L1 ++ L2)[j]'(by omega)).x₂ = ((L1 ++ L2)[j + 1]'hj).x₁) ∧
    (∀ h : 0 < (L1 ++ L2).length, ((L1 ++ L2)[0]'h).x₁ = a) ∧
    (∀ h : 0 < (L1 ++ L2).length,
      ((L1 ++ L2)[(L1 ++ L2).length - 1]'(Nat.sub_lt h Nat.zero_lt_one)).x₂ = c) := by
  have hpos1 : 0 < L1.length := List.length_pos_of_ne_nil hne1
  have hpos2 : 0 < L2.length := List.length_pos_of_ne_nil hne2
  refine ⟨by simp [hne1], ?_, ?_, ?_⟩
  · intro j hj
    by_cases hj1 : j + 1 < L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]; exact h1c j hj1
    · by_cases hjeq : j + 1 = L1.length
      · have hj_last : j = L1.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hleft : (L1[j]'(by omega)).x₂ = b := by simpa [hj_last] using h1l hpos1
        have hright : (L2[j + 1 - L1.length]'(by omega)).x₁ = b := by
          have hz : j + 1 - L1.length = 0 := by omega
          simpa [hz] using h2f hpos2
        rw [hleft, hright]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hidx : j + 1 - L1.length = (j - L1.length) + 1 := by omega
        simpa [hidx] using h2c (j - L1.length) (by simp at hj; omega)
  · intro _; rw [List.getElem_append_left hpos1]; exact h1f hpos1
  · intro _
    rw [List.getElem_append_right (by simp; omega)]
    have hidx : L1.length + L2.length - 1 - L1.length = L2.length - 1 := by omega
    simpa [hidx] using h2l hpos2

/-- Exact global specification of `upperLeftSegs T`: length `≤ 2 * T.m`, every segment valid and
optimal on interior positive-height points, contiguous from `T.leftX` to `T.rightX`, and covering
every `x ∈ [T.leftX, T.rightX]` inside its owning edge `e_k`. -/
theorem upperLeftSegs_spec (T : Terrain) :
    let segs := upperLeftSegs T
    segs ≠ [] ∧
    segs.length ≤ 2 * T.m ∧
    (∀ s ∈ segs, LeftBlockerSegValid T s ∧ LeftBlockerSegOptimal T s) ∧
    (∀ j, (hj : j + 1 < segs.length) → (segs[j]'(by omega)).x₂ = (segs[j + 1]'hj).x₁) ∧
    (∀ hne : 0 < segs.length, (segs[0]'hne).x₁ = T.leftX) ∧
    (∀ hne : 0 < segs.length, (segs[segs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)).x₂ =
      T.rightX) ∧
    (∀ (k : Fin T.m) (x : ℝ), x ∈ Icc (T.xs k.castSucc) (T.xs k.succ) →
      ∃ s ∈ segs, s.k = k ∧ x ∈ Icc s.x₁ s.x₂) := by
  intro segs
  have hlen_sum : segs.length = ∑ k : Fin T.m, (edgeLeftSegs T k).length := by
    simp only [segs, upperLeftSegs, List.length_flatMap, list_sum_map_finRange]
  have hpop_sum : (∑ k : Fin T.m,
      (popStack T k.succ (runMonotoneStack T (k.val + 1) (by omega)).1).2.length) =
      (runMonotoneStack T (T.m + 1) (le_refl _)).2.1.length := by
    have hgen : ∀ (n : ℕ) (hn : n ≤ T.m),
        (∑ k : Fin n, (popStack T ⟨k.val + 1, by omega⟩
          (runMonotoneStack T (k.val + 1) (by omega)).1).2.length) =
        (runMonotoneStack T (n + 1) (by omega)).2.1.length := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n' ih =>
        intro hn
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        simp only [runMonotoneStack_succ_succ, List.length_append, List.length_map]
        omega
    have h := hgen T.m (le_refl T.m)
    rw [← h]
    refine Finset.sum_congr rfl fun k _ ↦ rfl
  have hlen_le : segs.length ≤ 2 * T.m := by
    rw [hlen_sum]
    have h1 : ∑ k : Fin T.m, (edgeLeftSegs T k).length ≤
        ∑ k : Fin T.m, (1 + (popStack T k.succ
          (runMonotoneStack T (k.val + 1) (by omega)).1).2.length) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [edgeLeftSegs_length]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, hpop_sum] at h1
    have htot := sum_popStack_length_le T (T.m + 1) (le_refl _) (Nat.succ_pos _)
    have hst_pos : 1 ≤ (runMonotoneStack T (T.m + 1) (le_refl _)).1.length :=
      List.length_pos_of_ne_nil (runMonotoneStack_invariant T (T.m + 1) (le_refl _)
        (Nat.succ_pos _)).1
    omega
  have hne : segs ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [hlen_sum]
    have hpos : 0 < (edgeLeftSegs T ⟨0, T.hm⟩).length :=
      List.length_pos_of_ne_nil (edgeLeftSegs_ne_nil T ⟨0, T.hm⟩)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun k : Fin T.m ↦ (edgeLeftSegs T k).length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, T.hm⟩ : Fin T.m)))
  have hchain : ∀ (n : ℕ) (hn : n ≤ T.m), 1 ≤ n →
      ∀ L : List (LeftBlockerSeg T),
        L = (List.finRange n).flatMap (fun i ↦ edgeLeftSegs T ⟨i.val, by omega⟩) →
        L ≠ [] ∧
        (∀ j (hj : j + 1 < L.length), (L[j]'(by omega)).x₂ = (L[j + 1]'hj).x₁) ∧
        (∀ hpos : 0 < L.length, (L[0]'hpos).x₁ = T.leftX) ∧
        (∀ hpos : 0 < L.length,
          (L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)).x₂ = T.xs ⟨n, by omega⟩) := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n' ih =>
      intro hn _ L hL
      cases n' with
      | zero =>
        have hspec := edgeLeftSegs_spec T ⟨0, T.hm⟩
        have hEq : L = edgeLeftSegs T ⟨0, T.hm⟩ := by
          rw [hL]; simp [List.finRange_succ]
        subst hEq
        exact ⟨hspec.1, hspec.2.2.1,
          fun _ ↦ by simpa [Terrain.leftX_eq_xs_zero] using hspec.2.2.2.1,
          fun _ ↦ hspec.2.2.2.2.1⟩
      | succ n'' =>
        let L1 := (List.finRange (n'' + 1)).flatMap fun i ↦ edgeLeftSegs T ⟨i.val, by omega⟩
        obtain ⟨hne1, hcont1, hfirst1, hlast1⟩ := ih (by omega) (Nat.succ_pos _) L1 rfl
        let kLast : Fin T.m := ⟨n'' + 1, by omega⟩
        have hspec := edgeLeftSegs_spec T kLast
        have hEq : L = L1 ++ edgeLeftSegs T kLast := by
          rw [hL, List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
            List.flatMap_map]
          rfl
        subst hEq
        exact segs_chain_append hne1 hspec.1 hcont1 hfirst1 hlast1
          hspec.2.2.1 (fun _ ↦ hspec.2.2.2.1) (fun _ ↦ hspec.2.2.2.2.1)
  obtain ⟨_, hcont, hfirst, hlast⟩ := hchain T.m (le_refl T.m) T.hm segs rfl
  refine ⟨hne, hlen_le, ?_, hcont, hfirst,
    fun hpos ↦ by simpa [Terrain.rightX_eq_xs_last, Fin.last] using hlast hpos, ?_⟩
  · intro s hs
    simp only [segs, upperLeftSegs, List.mem_flatMap, List.mem_finRange, true_and] at hs
    obtain ⟨k, hsk⟩ := hs
    exact ⟨((edgeLeftSegs_spec T k).2.1 s hsk).2.1, ((edgeLeftSegs_spec T k).2.1 s hsk).2.2⟩
  · intro k x hx
    obtain ⟨s, hsk, hsx⟩ := (edgeLeftSegs_spec T k).2.2.2.2.2 x hx
    exact ⟨s, List.mem_flatMap.mpr ⟨k, List.mem_finRange _, hsk⟩,
      ((edgeLeftSegs_spec T k).2.1 s hsk).1, hsx⟩

end Papers.arxiv_2206_02396
