module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASAreaPad

/-!
# Andrew Monotone-Chain Convex Hull on Lexicographically Sorted Planar Points

This module formalizes Andrew monotone-chain convex hull (`andrewHull`) on strictly
lexicographically sorted point lists, together with deduplicating lexicographic insertion sort
(`lexSortDedup`) and proofs of strict CCW convexity, vertex-count bound, subset inclusion, and
convex-hull preservation.

## Main definitions

* `Papers.arxiv_2206_02396.ptLexLt`, `Papers.arxiv_2206_02396.IsLexSorted`: strict
  lexicographic ordering on planar points.
* `Papers.arxiv_2206_02396.hullPushCCW`, `Papers.arxiv_2206_02396.andrewLower`,
  `Papers.arxiv_2206_02396.andrewUpper`, `Papers.arxiv_2206_02396.andrewHull`: Andrew
  monotone-chain convex hull algorithm.
* `Papers.arxiv_2206_02396.lexSortDedup`: lexicographic deduplicating insertion sort.

## Main results

* `Papers.arxiv_2206_02396.andrewHull_ccw`, `Papers.arxiv_2206_02396.andrewHull_length_le`,
  `Papers.arxiv_2206_02396.andrewHull_subset`, and
  `Papers.arxiv_2206_02396.subset_convexHull_andrewHull`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Section 1: Strict Lexicographic Order and Andrew's Monotone Chain -/

/-- Strict lexicographic order on planar points `(x, y)`. -/
@[expose] def ptLexLt (p q : Point) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

/-- Coordinate characterization of `ptLexLt`. -/
theorem ptLexLt_iff (p q : Point) : ptLexLt p q ↔ p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1) := Iff.rfl

/-- Strict lexicographic sortedness of a point list. -/
@[expose] def IsLexSorted (ps : List Point) : Prop :=
  ps.Pairwise ptLexLt

/-- Pairwise characterization of `IsLexSorted`. -/
theorem isLexSorted_iff_pairwise (ps : List Point) : IsLexSorted ps ↔ ps.Pairwise ptLexLt :=
  Iff.rfl

theorem ptLexLt_trans {a b c : Point} (hab : ptLexLt a b) (hbc : ptLexLt b c) :
    ptLexLt a c := by
  rcases hab with h1 | ⟨h1x, h1y⟩ <;> rcases hbc with h2 | ⟨h2x, h2y⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2x ▸ h1)
  · exact Or.inl (h1x.symm ▸ h2)
  · exact Or.inr ⟨h1x.trans h2x, h1y.trans h2y⟩

theorem ptLexLt_irrefl (a : Point) : ¬ ptLexLt a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

theorem ptLexLt_ne {a b : Point} (h : ptLexLt a b) : a ≠ b :=
  fun heq ↦ ptLexLt_irrefl a (heq ▸ h)

theorem ptLexLt_x_le {a b : Point} (h : ptLexLt a b) : a 0 ≤ b 0 := by
  rcases h with h | ⟨h, _⟩ <;> linarith

theorem ptLexLt_trichotomy (a b : Point) : ptLexLt a b ∨ a = b ∨ ptLexLt b a := by
  rcases lt_trichotomy (a 0) (b 0) with hx | hx | hx
  · exact Or.inl (Or.inl hx)
  · rcases lt_trichotomy (a 1) (b 1) with hy | hy | hy
    · exact Or.inl (Or.inr ⟨hx, hy⟩)
    · exact Or.inr (Or.inl (point_ext hx hy))
    · exact Or.inr (Or.inr (Or.inr ⟨hx.symm, hy⟩))
  · exact Or.inr (Or.inr (Or.inl hx))

/-- **2D Grassmann Cross-Product Transitivity** in the open right half-plane `ptLexLt`. -/
private theorem grassmann_ccw_lex {a b c d : Point}
    (hab : ptLexLt a b) (hbc : ptLexLt b c) (hcd : ptLexLt c d)
    (h1 : 0 < cross2 a b c) (h2 : 0 < cross2 b c d) :
    0 < cross2 a b d ∧ 0 < cross2 a c d := by
  set ux := b 0 - a 0; set uy := b 1 - a 1
  set vx := c 0 - b 0; set vy := c 1 - b 1
  set wx := d 0 - c 0; set wy := d 1 - c 1
  have hu_nn : 0 ≤ ux := sub_nonneg.mpr (ptLexLt_x_le hab)
  have hv_nn : 0 ≤ vx := sub_nonneg.mpr (ptLexLt_x_le hbc)
  have hw_nn : 0 ≤ wx := sub_nonneg.mpr (ptLexLt_x_le hcd)
  have h1' : 0 < ux * vy - uy * vx := by
    have : cross2 a b c = ux * vy - uy * vx := by
      simp only [cross2_eq_det]; dsimp only [ux, uy, vx, vy]; ring
    linarith
  have h2' : 0 < vx * wy - vy * wx := by
    have : cross2 b c d = vx * wy - vy * wx := by
      simp only [cross2_eq_det]; dsimp only [vx, vy, wx, wy]; ring
    linarith
  have hux_pos : 0 < ux := by
    rcases lt_or_eq_of_le hu_nn with h | h
    · exact h
    · exfalso
      have huy : 0 < uy := by rcases hab with hx | ⟨_, hy⟩ <;> linarith
      rw [← h] at h1'; nlinarith
  have hvx_pos : 0 < vx := by
    rcases lt_or_eq_of_le hv_nn with h | h
    · exact h
    · exfalso
      have hvy : 0 < vy := by rcases hbc with hx | ⟨_, hy⟩ <;> linarith
      rw [← h] at h2'; nlinarith
  have huw_pos : 0 < ux * wy - uy * wx := by
    rcases lt_or_eq_of_le hw_nn with hwx | hwx
    · have hid : (ux * wy - uy * wx) * vx =
          (ux * vy - uy * vx) * wx + (vx * wy - vy * wx) * ux := by ring
      nlinarith
    · have hwy : 0 < wy := by rcases hcd with hx | ⟨_, hy⟩ <;> linarith
      rw [← hwx]; nlinarith
  constructor
  · have : cross2 a b d = (ux * vy - uy * vx) + (ux * wy - uy * wx) := by
      simp only [cross2_eq_det]; dsimp only [ux, uy, vx, vy, wx, wy]; ring
    linarith
  · have : cross2 a c d = (ux * wy - uy * wx) + (vx * wy - vy * wx) := by
      simp only [cross2_eq_det]; dsimp only [ux, uy, vx, vy, wx, wy]; ring
    linarith

/-- Single stack push of Andrew's monotone chain (pops clockwise/collinear right turns). -/
@[expose] noncomputable def hullPushCCW : List Point → Point → List Point
  | b :: a :: rest, p =>
      if cross2 a b p ≤ 0 then hullPushCCW (a :: rest) p
      else p :: b :: a :: rest
  | st, p => p :: st

@[simp] theorem hullPushCCW_nil (p : Point) : hullPushCCW [] p = [p] := rfl
@[simp] theorem hullPushCCW_singleton (a p : Point) : hullPushCCW [a] p = [p, a] := rfl

/-- Recursive step of `hullPushCCW` on a stack of height `≥ 2`. -/
theorem hullPushCCW_cons_cons (b a : Point) (rest : List Point) (p : Point) :
    hullPushCCW (b :: a :: rest) p =
      if cross2 a b p ≤ 0 then hullPushCCW (a :: rest) p else p :: b :: a :: rest := rfl

/-- Lower chain of Andrew's monotone hull (in CCW order from `p_min` to `p_max`). -/
@[expose] noncomputable def andrewLower (ps : List Point) : List Point :=
  (ps.foldl hullPushCCW []).reverse

/-- Upper chain of Andrew's monotone hull (in CCW order from `p_max` to `p_min`). -/
@[expose] noncomputable def andrewUpper (ps : List Point) : List Point :=
  (ps.reverse.foldl hullPushCCW []).reverse

/-- Andrew's monotone-chain convex hull on a strictly lexicographically sorted list of points. -/
@[expose] noncomputable def andrewHull (ps : List Point) : List Point :=
  if ps.length ≤ 1 then ps
  else (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast

/-- `andrewHull` is the identity on lists of length `≤ 1`. -/
theorem andrewHull_of_length_le_one {ps : List Point} (h : ps.length ≤ 1) :
    andrewHull ps = ps := by
  simp [andrewHull, h]

/-- Decomposition of `andrewHull` into lower and upper chains for lists of length `≥ 2`. -/
theorem andrewHull_of_two_le {ps : List Point} (h : 2 ≤ ps.length) :
    andrewHull ps = (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast := by
  simp [andrewHull, show ¬ ps.length ≤ 1 by omega]

/-- A chain is strictly CCW-adjacent if consecutive triples have positive `cross2`. -/
private def IsAdjCCW : List Point → Prop
  | a :: b :: c :: rest => 0 < cross2 a b c ∧ IsAdjCCW (b :: c :: rest)
  | _ => True

private theorem isAdjCCW_append_singleton {xs : List Point} {a b p : Point}
    (h : IsAdjCCW (xs ++ [a, b])) (habp : 0 < cross2 a b p) :
    IsAdjCCW (xs ++ [a, b, p]) := by
  induction xs with
  | nil => exact ⟨habp, trivial⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsAdjCCW] at h ⊢
      exact ⟨h.1, habp, trivial⟩
    | cons y rest' =>
      cases rest' with
      | nil =>
        simp only [List.cons_append, List.nil_append, IsAdjCCW] at h ⊢
        exact ⟨h.1, ih h.2⟩
      | cons z rest'' =>
        simp only [List.cons_append, IsAdjCCW] at h ⊢
        exact ⟨h.1, ih h.2⟩

private theorem isAdjCCW_dropLast {xs : List Point} (h : IsAdjCCW xs) :
    IsAdjCCW xs.dropLast := by
  match xs with
  | [] => trivial
  | [_] => trivial
  | [_, _] => trivial
  | [_, _, _] => trivial
  | a :: b :: c :: d :: rest =>
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    exact ⟨h.1, isAdjCCW_dropLast h.2⟩

private theorem isAdjCCW_to_all_triples_lex {xs : List Point}
    (hlex : xs.Pairwise ptLexLt) (hadj : IsAdjCCW xs) :
    ∀ i j l : Fin xs.length, i < j → j < l →
      0 < cross2 (xs.get i) (xs.get j) (xs.get l) := by
  induction xs with
  | nil => intro i; exact Fin.elim0 i
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro i j _ hij
      have hi : i.val < 1 := i.isLt; have hj : j.val < 1 := j.isLt
      have hlt : i.val < j.val := Fin.lt_def.mp hij; omega
    | cons b rest' =>
      cases rest' with
      | nil =>
        intro i j l hij hjl
        have hi : i.val < 2 := i.isLt; have hj : j.val < 2 := j.isLt
        have hl : l.val < 2 := l.isLt
        have h1 : i.val < j.val := Fin.lt_def.mp hij
        have h2 : j.val < l.val := Fin.lt_def.mp hjl; omega
      | cons c tail =>
        have hlex_tail : (b :: c :: tail).Pairwise ptLexLt := (List.pairwise_cons.mp hlex).2
        have ih_tail := ih hlex_tail hadj.2
        have ha_lt : ∀ p ∈ b :: c :: tail, ptLexLt a p := (List.pairwise_cons.mp hlex).1
        have hstep : ∀ (n : ℕ) (hn : n < (a :: b :: c :: tail).length), 2 ≤ n →
            0 < cross2 a b ((a :: b :: c :: tail).get ⟨n, hn⟩) := by
          intro n
          induction n with
          | zero => intro _ h2; omega
          | succ m ihm =>
            intro hn h2
            by_cases hm2 : m = 1
            · subst hm2; exact hadj.1
            · have hprev := ihm (by omega) (by omega)
              have hm_lt : m - 1 < (b :: c :: tail).length := by simp at hn ⊢; omega
              have hnext_lt : m < (b :: c :: tail).length := by simp at hn ⊢; omega
              have htail_cr := ih_tail ⟨0, by simp⟩ ⟨m - 1, hm_lt⟩ ⟨m, hnext_lt⟩
                (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
              have hget_m : (a :: b :: c :: tail).get ⟨m, by omega⟩ =
                  (b :: c :: tail).get ⟨m - 1, hm_lt⟩ := by
                simp only [List.get_eq_getElem]
                cases m with | zero => omega | succ m' => rfl
              have hget_ms : (a :: b :: c :: tail).get ⟨m + 1, hn⟩ =
                  (b :: c :: tail).get ⟨m, hnext_lt⟩ := by
                simp only [List.get_eq_getElem]; rfl
              rw [hget_ms]; rw [hget_m] at hprev
              have hpw := List.pairwise_iff_get.mp hlex_tail
              exact (grassmann_ccw_lex (ha_lt b (by simp))
                (hpw ⟨0, by simp⟩ ⟨m - 1, hm_lt⟩ (Fin.lt_def.mpr (by dsimp; omega)))
                (hpw ⟨m - 1, hm_lt⟩ ⟨m, hnext_lt⟩ (Fin.lt_def.mpr (by dsimp; omega)))
                hprev htail_cr).1
        intro i j l hij hjl
        by_cases hi0 : i.val = 0
        · have hi : i = ⟨0, by simp⟩ := Fin.ext hi0
          subst hi
          by_cases hj1 : j.val = 1
          · have hj : j = ⟨1, by simp⟩ := Fin.ext hj1
            subst hj
            exact hstep l.val l.isLt (by omega)
          · have h01j := hstep j.val j.isLt (by omega)
            have hj_lt : j.val - 1 < (b :: c :: tail).length := by have := j.isLt; simp at *; omega
            have hl_lt : l.val - 1 < (b :: c :: tail).length := by have := l.isLt; simp at *; omega
            have h1jl := ih_tail ⟨0, by simp⟩ ⟨j.val - 1, hj_lt⟩ ⟨l.val - 1, hl_lt⟩
              (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
            have hgj : (a :: b :: c :: tail).get j = (b :: c :: tail).get ⟨j.val - 1, hj_lt⟩ := by
              simp only [List.get_eq_getElem]
              rcases j with ⟨jv, hjv⟩; cases jv with | zero => omega | succ j' => rfl
            have hgl : (a :: b :: c :: tail).get l = (b :: c :: tail).get ⟨l.val - 1, hl_lt⟩ := by
              simp only [List.get_eq_getElem]
              rcases l with ⟨lv, hlv⟩; cases lv with | zero => omega | succ l' => rfl
            rw [hgj, hgl]; rw [hgj] at h01j
            have hpw := List.pairwise_iff_get.mp hlex_tail
            exact (grassmann_ccw_lex (ha_lt b (by simp))
              (hpw ⟨0, by simp⟩ ⟨j.val - 1, hj_lt⟩ (Fin.lt_def.mpr (by dsimp; omega)))
              (hpw ⟨j.val - 1, hj_lt⟩ ⟨l.val - 1, hl_lt⟩ (Fin.lt_def.mpr (by dsimp; omega)))
              h01j h1jl).2
        · have hi_lt : i.val - 1 < (b :: c :: tail).length := by have := i.isLt; simp at *; omega
          have hj_lt : j.val - 1 < (b :: c :: tail).length := by have := j.isLt; simp at *; omega
          have hl_lt : l.val - 1 < (b :: c :: tail).length := by have := l.isLt; simp at *; omega
          have hgi : (a :: b :: c :: tail).get i = (b :: c :: tail).get ⟨i.val - 1, hi_lt⟩ := by
            simp only [List.get_eq_getElem]
            rcases i with ⟨iv, hiv⟩; cases iv with | zero => exact (hi0 rfl).elim | succ i' => rfl
          have hgj : (a :: b :: c :: tail).get j = (b :: c :: tail).get ⟨j.val - 1, hj_lt⟩ := by
            have hj0 : j.val ≠ 0 := by omega
            simp only [List.get_eq_getElem]
            rcases j with ⟨jv, hjv⟩; cases jv with | zero => exact (hj0 rfl).elim | succ j' => rfl
          have hgl : (a :: b :: c :: tail).get l = (b :: c :: tail).get ⟨l.val - 1, hl_lt⟩ := by
            have hl0 : l.val ≠ 0 := by omega
            simp only [List.get_eq_getElem]
            rcases l with ⟨lv, hlv⟩; cases lv with | zero => exact (hl0 rfl).elim | succ l' => rfl
          rw [hgi, hgj, hgl]
          exact ih_tail ⟨i.val - 1, hi_lt⟩ ⟨j.val - 1, hj_lt⟩ ⟨l.val - 1, hl_lt⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))

private theorem isAdjCCW_to_all_triples_revLex {xs : List Point}
    (hlex : xs.Pairwise (fun p q ↦ ptLexLt q p)) (hadj : IsAdjCCW xs) :
    ∀ i j l : Fin xs.length, i < j → j < l →
      0 < cross2 (xs.get i) (xs.get j) (xs.get l) := by
  let neg : Point → Point := fun p ↦ mkPt (-p 0) (-p 1)
  have hneg_lt : ∀ {p q : Point}, ptLexLt q p → ptLexLt (neg p) (neg q) := by
    intro p q h; rcases h with hx | ⟨hx, hy⟩
    · exact Or.inl (by simp [neg]; linarith)
    · exact Or.inr ⟨by simp [neg]; linarith, by simp [neg]; linarith⟩
  have hneg_cr : ∀ p q r : Point, cross2 (neg p) (neg q) (neg r) = cross2 p q r := by
    intro p q r; simp only [cross2_eq_det]; simp [neg]; ring
  have hlex' : (xs.map neg).Pairwise ptLexLt := by
    rw [List.pairwise_map]; exact hlex.imp fun h ↦ hneg_lt h
  have hadj' : IsAdjCCW (xs.map neg) := by
    clear hlex hlex'
    induction xs with
    | nil => trivial
    | cons a rest ih =>
      cases rest with
      | nil => trivial
      | cons b rest' =>
        cases rest' with
        | nil => trivial
        | cons c tail =>
          simp only [List.map_cons, IsAdjCCW] at hadj ⊢
          exact ⟨by rw [hneg_cr]; exact hadj.1, ih hadj.2⟩
  intro i j l hij hjl
  have h := isAdjCCW_to_all_triples_lex hlex' hadj'
    ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ ⟨l.val, by simp⟩
    (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjl)
  simp only [List.get_eq_getElem, List.getElem_map] at h
  rw [hneg_cr] at h
  simpa only [List.get_eq_getElem] using h

/-- Upward epigraph of a planar set `K`: points lying vertically on or above `K`. -/
private def upwardEpigraph (K : Set Point) : Set Point :=
  {q | ∃ r ∈ K, r 0 = q 0 ∧ r 1 ≤ q 1}

private theorem convex_upwardEpigraph {K : Set Point} (hK : Convex ℝ K) :
    Convex ℝ (upwardEpigraph K) := by
  rintro p ⟨rp, hrp, hpx, hpy⟩ q ⟨rq, hrq, hqx, hqy⟩ a b ha hb hab
  refine ⟨a • rp + b • rq, hK hrp hrq ha hb hab, ?_, ?_⟩
  · simp [hpx, hqx]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith

private theorem subset_upwardEpigraph {K : Set Point} : K ⊆ upwardEpigraph K :=
  fun p hp ↦ ⟨p, hp, rfl, le_refl _⟩

private theorem upwardEpigraph_mono_hull {A B : Set Point}
    (h : A ⊆ upwardEpigraph (convexHull ℝ B)) :
    upwardEpigraph (convexHull ℝ A) ⊆ upwardEpigraph (convexHull ℝ B) := by
  have hsub : convexHull ℝ A ⊆ upwardEpigraph (convexHull ℝ B) :=
    convexHull_min h (convex_upwardEpigraph (convex_convexHull ℝ B))
  rintro p ⟨r, hr, hrx, hry⟩
  obtain ⟨s, hs, hsx, hsy⟩ := hsub hr
  exact ⟨s, hs, hsx.trans hrx, hsy.trans hry⟩

private theorem hullPushCCW_inv {st : List Point} {p : Point} {seen : List Point}
    (hlex : st.reverse.Pairwise ptLexLt)
    (hadj : IsAdjCCW st.reverse)
    (hgt : ∀ q ∈ st, ptLexLt q p)
    (hsub : ∀ q ∈ st, q ∈ seen)
    (hepi : ∀ q ∈ seen, q ∈ upwardEpigraph (convexHull ℝ {v | v ∈ st})) :
    let st' := hullPushCCW st p
    st'.reverse.Pairwise ptLexLt ∧
    IsAdjCCW st'.reverse ∧
    st'.head? = some p ∧
    (st ≠ [] → st'.reverse.head? = st.reverse.head?) ∧
    (∀ q ∈ st', q ∈ seen ∨ q = p) ∧
    (∀ q ∈ seen, q ∈ upwardEpigraph (convexHull ℝ {v | v ∈ st'})) := by
  induction st generalizing seen with
  | nil =>
    refine ⟨by simp [hullPushCCW], by simp [hullPushCCW, IsAdjCCW],
      by simp [hullPushCCW], fun h ↦ (h rfl).elim,
      fun q hq ↦ Or.inr (by simpa [hullPushCCW] using hq), ?_⟩
    intro q hq
    obtain ⟨r, hr, _, _⟩ := hepi q hq
    simp at hr
  | cons b tail ih =>
    cases tail with
    | nil =>
      have hbp : ptLexLt b p := hgt b (by simp)
      refine ⟨by simp [hullPushCCW, hbp], by simp [hullPushCCW, IsAdjCCW],
        by simp [hullPushCCW], fun _ ↦ by simp [hullPushCCW], ?_, ?_⟩
      · intro q hq
        have hsub_b : b ∈ seen := hsub b (by simp)
        simp only [hullPushCCW, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl hsub_b
      · intro q hq
        obtain ⟨r, hr, hrx, hry⟩ := hepi q hq
        refine ⟨r, convexHull_mono (fun v hv ↦ ?_) hr, hrx, hry⟩
        simp only [hullPushCCW, Set.mem_ofPred_eq, List.mem_cons] at hv ⊢
        exact Or.inr hv
    | cons a rest =>
      by_cases hcr : cross2 a b p ≤ 0
      · have hab : ptLexLt a b := by
          have hrev : (b :: a :: rest).reverse = rest.reverse ++ [a, b] := by simp
          rw [hrev] at hlex
          exact (List.pairwise_cons.mp (List.pairwise_append.mp hlex).2.1).1 b (by simp)
        have hbp : ptLexLt b p := hgt b (by simp)
        have hb_epi : b ∈ upwardEpigraph (convexHull ℝ ({a, p} : Set Point)) := by
          have hax_le : a 0 ≤ b 0 := ptLexLt_x_le hab
          have hbx_le : b 0 ≤ p 0 := ptLexLt_x_le hbp
          rcases eq_or_lt_of_le (hax_le.trans hbx_le) with heq | hlt
          · have habx : a 0 = b 0 := by linarith
            have haby : a 1 < b 1 := by rcases hab with hx | ⟨_, hy⟩ <;> [linarith; exact hy]
            exact ⟨a, subset_convexHull ℝ _ (by simp), habx, haby.le⟩
          · set t := (b 0 - a 0) / (p 0 - a 0)
            have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax_le) (sub_pos.mpr hlt).le
            have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
            let r := (1 - t) • a + t • p
            have hr_mem : r ∈ convexHull ℝ ({a, p} : Set Point) :=
              convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
                (subset_convexHull ℝ _ (by simp)) (sub_nonneg.mpr ht1) ht0 (by ring)
            have hrx : r 0 = b 0 := by
              simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
            have hry : r 1 ≤ b 1 := by
              have hdiff : (p 0 - a 0) * (r 1 - b 1) = cross2 a b p := by
                simp only [cross2_eq_det]
                simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
              nlinarith [sub_pos.mpr hlt]
            exact ⟨r, hr_mem, hrx, hry⟩
        have hlex_pop : (a :: rest).reverse.Pairwise ptLexLt := by
          have h1 : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
          rw [h1] at hlex; exact (List.pairwise_append.mp hlex).1
        have hadj_pop : IsAdjCCW (a :: rest).reverse := by
          have h1 : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
          have h2 : (b :: a :: rest).reverse.dropLast = (a :: rest).reverse := by
            rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
          rw [← h2]; exact isAdjCCW_dropLast hadj
        have hgt_pop : ∀ q ∈ a :: rest, ptLexLt q p := fun q hq ↦ hgt q (by simp [hq])
        have hsub_pop : ∀ q ∈ a :: rest, q ∈ seen := fun q hq ↦ hsub q (by simp [hq])
        have hrec := ih hlex_pop hadj_pop hgt_pop (fun _ hq ↦ hq)
          (fun _ hq ↦ subset_upwardEpigraph (subset_convexHull ℝ _ hq))
        have hstep_eq : hullPushCCW (b :: a :: rest) p = hullPushCCW (a :: rest) p := by
          simp [hullPushCCW, hcr]
        rw [hstep_eq]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrec
        refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
        · intro _
          have h4' := h4 (List.cons_ne_nil _ _)
          rw [h4']
          have hr1 : (b :: a :: rest).reverse = (a :: rest).reverse ++ [b] := by simp
          rw [hr1, List.head?_append_of_ne_nil _ (by simp)]
        · intro q hq
          rcases h5 q hq with hqa | rfl
          · exact Or.inl (hsub_pop q hqa)
          · exact Or.inr rfl
        · intro q hq
          have hsub_old : ({v | v ∈ b :: a :: rest} : Set Point) ⊆
              upwardEpigraph (convexHull ℝ {v | v ∈ hullPushCCW (a :: rest) p}) := by
            intro v hv
            simp only [Set.mem_ofPred_eq, List.mem_cons] at hv
            rcases hv with rfl | hvar
            · have ha_mem := h6 a (by simp)
              have hp_in : p ∈ hullPushCCW (a :: rest) p := by
                rcases List.head?_eq_some_iff.mp h3 with ⟨t, ht⟩; rw [ht]; simp
              have hp_mem : p ∈ upwardEpigraph (convexHull ℝ {v | v ∈ hullPushCCW (a :: rest) p}) :=
                subset_upwardEpigraph (subset_convexHull ℝ _ hp_in)
              exact upwardEpigraph_mono_hull (fun w hw ↦ by
                rcases hw with rfl | rfl
                · exact ha_mem
                · exact hp_mem) hb_epi
            · exact h6 v (List.mem_cons.mpr hvar)
          exact upwardEpigraph_mono_hull hsub_old (hepi q hq)
      · push Not at hcr
        have hstep_eq : hullPushCCW (b :: a :: rest) p = p :: b :: a :: rest := by
          simp [hullPushCCW, not_le.mpr hcr]
        rw [hstep_eq]
        have hrev_eq : (p :: b :: a :: rest).reverse = (b :: a :: rest).reverse ++ [p] := by simp
        refine ⟨?_, ?_, by simp, ?_, ?_, ?_⟩
        · rw [hrev_eq, List.pairwise_append]
          refine ⟨hlex, by simp, fun x hx y hy ↦ ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          exact hgt x (List.mem_reverse.mp hx)
        · have hrev2 : (b :: a :: rest).reverse = rest.reverse ++ [a, b] := by simp
          rw [hrev_eq, hrev2, List.append_assoc]
          exact isAdjCCW_append_singleton (hrev2 ▸ hadj) hcr
        · intro _; rw [hrev_eq, List.head?_append_of_ne_nil _ (by simp)]
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inr rfl
          · exact Or.inl (hsub q hq')
        · intro q hq
          obtain ⟨r, hr, hrx, hry⟩ := hepi q hq
          exact ⟨r, convexHull_mono (fun v hv ↦ List.mem_cons_of_mem p hv) hr, hrx, hry⟩

private theorem foldl_hullPushCCW_inv {ps : List Point} (hlex : IsLexSorted ps) :
    let st := ps.foldl hullPushCCW []
    st.reverse.Pairwise ptLexLt ∧
    IsAdjCCW st.reverse ∧
    (∀ q ∈ st, q ∈ ps) ∧
    (∀ q ∈ ps, q ∈ upwardEpigraph (convexHull ℝ {v | v ∈ st})) ∧
    (ps ≠ [] → st.reverse.head? = ps.head? ∧ st.head? = ps.getLast?) := by
  induction ps using List.reverseRecOn with
  | nil =>
    exact ⟨by simp, by simp [IsAdjCCW], by simp, by simp, fun h ↦ (h rfl).elim⟩
  | append_singleton init p ih =>
    have hpw := List.pairwise_append.mp hlex
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hpw.1
    have hgt : ∀ q ∈ init.foldl hullPushCCW [], ptLexLt q p :=
      fun q hq ↦ hpw.2.2 q (h3 q hq) p (by simp)
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := hullPushCCW_inv h1 h2 hgt h3 h4
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨hp1, hp2, ?_, ?_, ?_⟩
    · intro q hq
      rcases hp5 q hq with hi | rfl
      · exact List.mem_append_left _ hi
      · exact List.mem_append_right _ (by simp)
    · intro q hq
      rcases List.mem_append.mp hq with hqi | hqp
      · exact hp6 q hqi
      · simp only [List.mem_singleton] at hqp; rw [hqp]
        have hp_in : p ∈ hullPushCCW (init.foldl hullPushCCW []) p := by
          rcases List.head?_eq_some_iff.mp hp3 with ⟨t, ht⟩; rw [ht]; simp
        exact subset_upwardEpigraph (subset_convexHull ℝ _ hp_in)
    · intro _
      refine ⟨?_, ?_⟩
      · cases init with
        | nil => simp
        | cons x xs =>
          have ⟨hh, hl⟩ := h5 (List.cons_ne_nil _ _)
          have hne_st : (x :: xs).foldl hullPushCCW [] ≠ [] := by
            intro hnil; rw [hnil] at hl
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
            cases hl
          rw [hp4 hne_st, hh]; simp
      · rw [hp3, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; simp

private theorem foldl_hullPushCCW_rev_inv {ps : List Point} (hlex : IsLexSorted ps) :
    let st := ps.reverse.foldl hullPushCCW []
    st.reverse.Pairwise (fun p q ↦ ptLexLt q p) ∧
    IsAdjCCW st.reverse ∧
    (∀ q ∈ st, q ∈ ps) ∧
    (∀ q ∈ ps, ∃ r ∈ convexHull ℝ {v | v ∈ st}, r 0 = q 0 ∧ q 1 ≤ r 1) ∧
    (ps ≠ [] → st.reverse.head? = ps.getLast? ∧ st.head? = ps.head?) := by
  let neg : Point → Point := fun p ↦ mkPt (-p 0) (-p 1)
  have hneg_inv : ∀ p : Point, neg (neg p) = p := fun p ↦
    point_ext (by simp [neg]) (by simp [neg])
  have hneg_lt : ∀ {p q : Point}, ptLexLt p q → ptLexLt (neg q) (neg p) := by
    intro p q h; rcases h with hx | ⟨hx, hy⟩
    · exact Or.inl (by simp [neg]; linarith)
    · exact Or.inr ⟨by simp [neg]; linarith, by simp [neg]; linarith⟩
  have hneg_cr : ∀ p q r : Point, cross2 (neg p) (neg q) (neg r) = cross2 p q r := by
    intro p q r; simp only [cross2_eq_det]; simp [neg]; ring
  have hpush_map : ∀ (st : List Point) (p : Point),
      hullPushCCW (st.map neg) (neg p) = (hullPushCCW st p).map neg := by
    intro st p
    induction st with
    | nil => simp [hullPushCCW]
    | cons b tail ih =>
      cases tail with
      | nil => simp [hullPushCCW]
      | cons a rest =>
        simp only [List.map_cons, hullPushCCW, hneg_cr]
        split_ifs with h
        · exact ih
        · rfl
  have hfold_map : ∀ (xs st : List Point),
      (xs.map neg).foldl hullPushCCW (st.map neg) = (xs.foldl hullPushCCW st).map neg := by
    intro xs
    induction xs with
    | nil => intro st; rfl
    | cons x rest ih =>
      intro st; simp only [List.map_cons, List.foldl_cons, hpush_map]; exact ih _
  have hlex_rev : IsLexSorted (ps.reverse.map neg) := by
    unfold IsLexSorted
    rw [List.pairwise_map, List.pairwise_reverse]
    exact hlex.imp fun h ↦ hneg_lt h
  obtain ⟨h1, h2, h3, h4, h5⟩ := foldl_hullPushCCW_inv hlex_rev
  have hst_eq : (ps.reverse.map neg).foldl hullPushCCW [] =
      (ps.reverse.foldl hullPushCCW []).map neg := by
    simpa using hfold_map ps.reverse []
  rw [hst_eq] at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← List.map_reverse, List.pairwise_map] at h1
    exact h1.imp fun h ↦ by simpa [hneg_inv] using hneg_lt h
  · rw [← List.map_reverse] at h2
    have hmap_adj : ∀ xs : List Point, IsAdjCCW (xs.map neg) → IsAdjCCW xs := by
      intro xs
      induction xs with
      | nil => intro _; trivial
      | cons a rest ih =>
        cases rest with
        | nil => intro _; trivial
        | cons b rest' =>
          cases rest' with
          | nil => intro _; trivial
          | cons c tail =>
            intro h; simp only [List.map_cons, IsAdjCCW, hneg_cr] at h ⊢
            exact ⟨h.1, ih h.2⟩
    exact hmap_adj _ h2
  · intro q hq
    have hq' := h3 (neg q) (List.mem_map_of_mem hq)
    rw [List.mem_map] at hq'
    obtain ⟨u, hu, heq⟩ := hq'
    have : u = q := by have := congrArg neg heq; rwa [hneg_inv, hneg_inv] at this
    subst this; exact List.mem_reverse.mp hu
  · intro q hq
    obtain ⟨r, hr, hrx, hry⟩ := h4 (neg q) (List.mem_map_of_mem (List.mem_reverse.mpr hq))
    have hmap_hull : ∀ s : Point,
        s ∈ convexHull ℝ {v | v ∈ (ps.reverse.foldl hullPushCCW []).map neg} →
        neg s ∈ convexHull ℝ {v | v ∈ ps.reverse.foldl hullPushCCW []} := by
      intro s hs
      have hsub : convexHull ℝ {v | v ∈ (ps.reverse.foldl hullPushCCW []).map neg} ⊆
          {z | neg z ∈ convexHull ℝ {v | v ∈ ps.reverse.foldl hullPushCCW []}} := by
        refine convexHull_min (fun v hv ↦ ?_) ?_
        · simp only [Set.mem_ofPred_eq, List.mem_map] at hv ⊢
          obtain ⟨u, hu, rfl⟩ := hv
          rw [hneg_inv]; exact subset_convexHull ℝ _ hu
        · intro x hx y hy a b ha hb hab
          have hlin : neg (a • x + b • y) = a • neg x + b • neg y :=
            point_ext (by simp [neg]; ring) (by simp [neg]; ring)
          simp only [Set.mem_ofPred_eq, hlin]
          exact convex_convexHull ℝ _ hx hy ha hb hab
      exact hsub hs
    refine ⟨neg r, hmap_hull r hr, ?_, ?_⟩
    · simp only [neg, mkPt_zero] at hrx ⊢; linarith
    · simp only [neg, mkPt_one] at hry ⊢; linarith
  · intro hne
    have hne' : ps.reverse.map neg ≠ [] := by simp [hne]
    obtain ⟨ha, hb⟩ := h5 hne'
    rw [← List.map_reverse, List.head?_map, List.head?_map] at ha
    conv_rhs at ha => rw [List.head?_reverse]
    rw [List.head?_map, List.getLast?_map, List.getLast?_reverse] at hb
    have hinj : Function.Injective neg := fun x y h ↦ by
      have := congrArg neg h; rwa [hneg_inv, hneg_inv] at this
    have hopt : ∀ {o1 o2 : Option Point}, o1.map neg = o2.map neg → o1 = o2 := by
      intro o1 o2 h; cases o1 <;> cases o2 <;> simp_all [hinj.eq_iff]
    exact ⟨hopt ha, hopt hb⟩

theorem andrewHull_subset {ps : List Point} (hlex : IsLexSorted ps) :
    ∀ p ∈ andrewHull ps, p ∈ ps := by
  unfold andrewHull
  split_ifs with h
  · intro p hp; exact hp
  · intro p hp
    have hlo := (foldl_hullPushCCW_inv hlex).2.2.1
    have hhi := (foldl_hullPushCCW_rev_inv hlex).2.2.1
    rcases List.mem_append.mp hp with h1 | h2
    · exact hlo p (List.mem_reverse.mp (List.dropLast_subset _ h1))
    · exact hhi p (List.mem_reverse.mp (List.dropLast_subset _ h2))

theorem subset_convexHull_andrewHull {ps : List Point} (hlex : IsLexSorted ps) :
    ∀ p ∈ ps, p ∈ convexHull ℝ {v | v ∈ andrewHull ps} := by
  unfold andrewHull
  split_ifs with h
  · intro p hp; exact subset_convexHull ℝ _ hp
  · have hne : ps ≠ [] := by intro h0; subst h0; simp at h
    have hlo_inv := foldl_hullPushCCW_inv hlex
    have hhi_inv := foldl_hullPushCCW_rev_inv hlex
    have hne_ends : ps.head? ≠ ps.getLast? := by
      cases ps with
      | nil => exact (hne rfl).elim
      | cons a rest =>
        cases rest with
        | nil => simp at h
        | cons b tail =>
          have hlt := (List.pairwise_cons.mp hlex).1
            ((b :: tail).getLast (List.cons_ne_nil _ _)) (List.getLast_mem _)
          intro heq
          rw [List.head?_cons, List.getLast?_cons_cons,
            List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at heq
          exact ptLexLt_ne hlt heq
    have hhead_mem : ∀ {l : List Point} {x : Point}, 2 ≤ l.length → l.head? = some x →
        x ∈ l.dropLast := by
      intro l x hl hx
      match l with
      | a :: b :: rest =>
        simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
        simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    have hlo_ne : andrewLower ps ≠ [] := by
      intro h0; have := (hlo_inv.2.2.2.2 hne).1
      change (andrewLower ps).head? = _ at this
      rw [h0, List.head?_eq_some_head hne] at this; cases this
    have hhi_ne : andrewUpper ps ≠ [] := by
      intro h0; have := (hhi_inv.2.2.2.2 hne).1
      change (andrewUpper ps).head? = _ at this
      rw [h0, List.getLast?_eq_some_getLast hne] at this; cases this
    have hlo_sub : ∀ v ∈ andrewLower ps,
        v ∈ (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast := by
      intro v hv
      by_cases hlast : v = (andrewLower ps).getLast hlo_ne
      · rw [hlast]
        have hlast_eq : some ((andrewLower ps).getLast hlo_ne) = (andrewLower ps).getLast? :=
          (List.getLast?_eq_some_getLast hlo_ne).symm
        have hlo_last : (andrewLower ps).getLast? = ps.getLast? := by
          unfold andrewLower; rw [List.getLast?_reverse]; exact (hlo_inv.2.2.2.2 hne).2
        have hhi_head : (andrewUpper ps).head? = ps.getLast? := (hhi_inv.2.2.2.2 hne).1
        have hhi_last : (andrewUpper ps).getLast? = ps.head? := by
          unfold andrewUpper; rw [List.getLast?_reverse]; exact (hhi_inv.2.2.2.2 hne).2
        have hlen_hi : 2 ≤ (andrewUpper ps).length := by
          by_contra hlt2
          have h1' : (andrewUpper ps).length = 1 := by
            have := List.length_pos_of_ne_nil hhi_ne; omega
          rcases List.length_eq_one_iff.mp h1' with ⟨x, hx⟩
          rw [hx] at hhi_head hhi_last
          simp only [List.head?_cons, List.getLast?_singleton] at hhi_head hhi_last
          exact hne_ends (hhi_last.symm.trans hhi_head)
        exact List.mem_append_right _
          (hhead_mem hlen_hi (hhi_head.trans (hlo_last.symm.trans hlast_eq.symm)))
      · apply List.mem_append_left
        rw [← List.dropLast_append_getLast hlo_ne] at hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact h1
        · simp only [List.mem_singleton] at h2; exact (hlast h2).elim
    have hhi_sub : ∀ v ∈ andrewUpper ps,
        v ∈ (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast := by
      intro v hv
      by_cases hlast : v = (andrewUpper ps).getLast hhi_ne
      · rw [hlast]
        have hlast_eq : some ((andrewUpper ps).getLast hhi_ne) = (andrewUpper ps).getLast? :=
          (List.getLast?_eq_some_getLast hhi_ne).symm
        have hhi_last : (andrewUpper ps).getLast? = ps.head? := by
          unfold andrewUpper; rw [List.getLast?_reverse]; exact (hhi_inv.2.2.2.2 hne).2
        have hlo_head : (andrewLower ps).head? = ps.head? := (hlo_inv.2.2.2.2 hne).1
        have hlo_last : (andrewLower ps).getLast? = ps.getLast? := by
          unfold andrewLower; rw [List.getLast?_reverse]; exact (hlo_inv.2.2.2.2 hne).2
        have hlen_lo : 2 ≤ (andrewLower ps).length := by
          by_contra hlt2
          have h1' : (andrewLower ps).length = 1 := by
            have := List.length_pos_of_ne_nil hlo_ne; omega
          rcases List.length_eq_one_iff.mp h1' with ⟨x, hx⟩
          rw [hx] at hlo_head hlo_last
          simp only [List.head?_cons, List.getLast?_singleton] at hlo_head hlo_last
          exact hne_ends (hlo_head.symm.trans hlo_last)
        exact List.mem_append_left _
          (hhead_mem hlen_lo (hlo_head.trans (hhi_last.symm.trans hlast_eq.symm)))
      · apply List.mem_append_right
        rw [← List.dropLast_append_getLast hhi_ne] at hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact h1
        · simp only [List.mem_singleton] at h2; exact (hlast h2).elim
    intro p hp
    obtain ⟨rLo, hrLo, hrxLo, hryLo⟩ := hlo_inv.2.2.2.1 p hp
    obtain ⟨rHi, hrHi, hrxHi, hryHi⟩ := hhi_inv.2.2.2.1 p hp
    have hrLo' : rLo ∈ convexHull ℝ
        {v | v ∈ (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast} :=
      convexHull_mono (fun v hv ↦ hlo_sub v (List.mem_reverse.mpr hv)) hrLo
    have hrHi' : rHi ∈ convexHull ℝ
        {v | v ∈ (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast} :=
      convexHull_mono (fun v hv ↦ hhi_sub v (List.mem_reverse.mpr hv)) hrHi
    rcases eq_or_lt_of_le (hryLo.trans hryHi) with heq | hlt
    · have hp_eq : p = rLo := point_ext hrxLo.symm (by linarith)
      rw [hp_eq]; exact hrLo'
    · set t := (p 1 - rLo 1) / (rHi 1 - rLo 1)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hryLo) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      have hp_eq : p = (1 - t) • rLo + t • rHi := by
        apply point_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hrxLo, hrxHi]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [hp_eq]
      exact convex_convexHull ℝ _ hrLo' hrHi' (sub_nonneg.mpr ht1) ht0 (by ring)

theorem andrewHull_ccw {ps : List Point} (hlex : IsLexSorted ps) :
    IsCCWConvex (andrewHull ps) := by
  by_cases hlen : (andrewHull ps).length ≤ 2
  · exact Or.inl hlen
  · refine Or.inr ⟨by omega, ?_⟩
    have hps2 : ¬ ps.length ≤ 1 := by
      intro h1; unfold andrewHull at hlen; simp [h1] at hlen; omega
    have hne : ps ≠ [] := by intro h0; subst h0; simp at hps2
    have hdef : andrewHull ps = (andrewLower ps).dropLast ++ (andrewUpper ps).dropLast := by
      unfold andrewHull; simp [hps2]
    have hlo_inv := foldl_hullPushCCW_inv hlex
    have hhi_inv := foldl_hullPushCCW_rev_inv hlex
    set L := andrewLower ps
    set U := andrewUpper ps
    have hL_pw : L.Pairwise ptLexLt := hlo_inv.1
    have hL_adj : IsAdjCCW L := hlo_inv.2.1
    have hU_pw : U.Pairwise (fun p q ↦ ptLexLt q p) := hhi_inv.1
    have hU_adj : IsAdjCCW U := hhi_inv.2.1
    have hL_tri := isAdjCCW_to_all_triples_lex hL_pw hL_adj
    have hU_tri := isAdjCCW_to_all_triples_revLex hU_pw hU_adj
    set pMin := ps.head hne
    set pMax := ps.getLast hne
    have hL_ne : L ≠ [] := by
      intro h0; have := (hlo_inv.2.2.2.2 hne).1
      change L.head? = ps.head? at this
      rw [h0, List.head?_eq_some_head hne] at this; cases this
    have hU_ne : U ≠ [] := by
      intro h0; have := (hhi_inv.2.2.2.2 hne).1
      change U.head? = ps.getLast? at this
      rw [h0, List.getLast?_eq_some_getLast hne] at this; cases this
    have hL0 : L.get ⟨0, List.length_pos_of_ne_nil hL_ne⟩ = pMin := by
      have h1 : L.head? = ps.head? := (hlo_inv.2.2.2.2 hne).1
      rw [List.head?_eq_some_head hL_ne, List.head?_eq_some_head hne, Option.some.injEq] at h1
      dsimp only [pMin]; simpa [List.head_eq_getElem_zero] using h1
    have hL_last : L.get ⟨L.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos⟩ =
        pMax := by
      have h1 : L.getLast? = ps.getLast? := by
        change (ps.foldl hullPushCCW []).reverse.getLast? = _
        rw [List.getLast?_reverse]; exact (hlo_inv.2.2.2.2 hne).2
      rw [List.getLast?_eq_some_getLast hL_ne, List.getLast?_eq_some_getLast hne,
        Option.some.injEq] at h1
      dsimp only [pMax]; simpa [List.getLast_eq_getElem] using h1
    have hU0 : U.get ⟨0, List.length_pos_of_ne_nil hU_ne⟩ = pMax := by
      have h1 : U.head? = ps.getLast? := (hhi_inv.2.2.2.2 hne).1
      rw [List.head?_eq_some_head hU_ne, List.getLast?_eq_some_getLast hne, Option.some.injEq] at h1
      dsimp only [pMax]; simpa [List.head_eq_getElem_zero] using h1
    have hU_last : U.get ⟨U.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hU_ne) Nat.one_pos⟩ =
        pMin := by
      have h1 : U.getLast? = ps.head? := by
        change (ps.reverse.foldl hullPushCCW []).reverse.getLast? = _
        rw [List.getLast?_reverse]; exact (hhi_inv.2.2.2.2 hne).2
      rw [List.getLast?_eq_some_getLast hU_ne, List.head?_eq_some_head hne, Option.some.injEq] at h1
      dsimp only [pMin]; simpa [List.getLast_eq_getElem] using h1
    have hpMin_lt_pMax : ptLexLt pMin pMax := by
      cases ps with
      | nil => exact (hne rfl).elim
      | cons a rest =>
        cases rest with
        | nil => simp at hps2
        | cons b tail => exact (List.pairwise_cons.mp hlex).1 _ (List.getLast_mem _)
    have hL_len2 : 2 ≤ L.length := by
      by_contra hlt2; have h1 : L.length = 1 := by have := List.length_pos_of_ne_nil hL_ne; omega
      have : pMin = pMax := by
        rw [← hL0, ← hL_last]; congr 1; exact Fin.ext (by dsimp; omega)
      exact ptLexLt_ne hpMin_lt_pMax this
    have hU_len2 : 2 ≤ U.length := by
      by_contra hlt2; have h1 : U.length = 1 := by have := List.length_pos_of_ne_nil hU_ne; omega
      have : pMax = pMin := by
        rw [← hU0, ← hU_last]; congr 1; exact Fin.ext (by dsimp; omega)
      exact ptLexLt_ne hpMin_lt_pMax this.symm
    have hpMin_x_lt : pMin 0 < pMax 0 := by
      rcases lt_or_eq_of_le (ptLexLt_x_le hpMin_lt_pMax) with h | heq
      · exact h
      · exfalso
        have hL2 : L.length = 2 := by
          by_contra hne2; have h3 : 3 ≤ L.length := by omega
          have hcr := hL_tri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨L.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          have hpw := List.pairwise_iff_get.mp hL_pw
          have hx1 := ptLexLt_x_le (hpw ⟨0, by omega⟩ ⟨1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)))
          have hx2 := ptLexLt_x_le (hpw ⟨1, by omega⟩ ⟨L.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)))
          rw [hL0] at hcr hx1; rw [hL_last] at hcr hx2
          have h1eq : (L.get ⟨1, by omega⟩) 0 = pMin 0 := by linarith
          simp only [cross2_eq_det] at hcr; rw [h1eq, heq] at hcr; linarith
        have hU2 : U.length = 2 := by
          by_contra hne2; have h3 : 3 ≤ U.length := by omega
          have hcr := hU_tri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨U.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          have hpw := List.pairwise_iff_get.mp hU_pw
          have hx1 := ptLexLt_x_le (hpw ⟨0, by omega⟩ ⟨1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)))
          have hx2 := ptLexLt_x_le (hpw ⟨1, by omega⟩ ⟨U.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)))
          rw [hU0] at hcr hx1; rw [hU_last] at hcr hx2
          have h1eq : (U.get ⟨1, by omega⟩) 0 = pMin 0 := by linarith
          simp only [cross2_eq_det] at hcr; rw [h1eq, heq] at hcr; linarith
        rw [hdef, List.length_append, List.length_dropLast, List.length_dropLast, hL2, hU2] at hlen
        omega
    -- Strict `x`-monotonicity on `L.dropLast` and `U.dropLast`:
    have hL_x_lt : ∀ a b : Fin L.length, a < b → b.val < L.length - 1 →
        (L.get a) 0 < (L.get b) 0 := by
      intro a b hab hb
      have hpw := List.pairwise_iff_get.mp hL_pw
      have hlt_ab := hpw a b hab
      rcases lt_or_eq_of_le (ptLexLt_x_le hlt_ab) with h | heq
      · exact h
      · exfalso
        have hcr := hL_tri a b ⟨L.length - 1, by omega⟩ hab (Fin.lt_def.mpr hb)
        have hby : (L.get a) 1 < (L.get b) 1 := by
          rcases hlt_ab with h | ⟨_, hy⟩ <;> [linarith; exact hy]
        have hbx : (L.get b) 0 ≤ (L.get ⟨L.length - 1, by omega⟩) 0 :=
          ptLexLt_x_le (hpw b ⟨L.length - 1, by omega⟩ (Fin.lt_def.mpr hb))
        simp only [cross2_eq_det] at hcr; rw [heq] at hcr; nlinarith
    have hU_x_gt : ∀ a b : Fin U.length, a < b → b.val < U.length - 1 →
        (U.get b) 0 < (U.get a) 0 := by
      intro a b hab hb
      have hpw := List.pairwise_iff_get.mp hU_pw
      have hlt_ba := hpw a b hab
      rcases lt_or_eq_of_le (ptLexLt_x_le hlt_ba) with h | heq
      · exact h
      · exfalso
        have hcr := hU_tri a b ⟨U.length - 1, by omega⟩ hab (Fin.lt_def.mpr hb)
        have hby : (U.get b) 1 < (U.get a) 1 := by
          rcases hlt_ba with h | ⟨_, hy⟩ <;> [linarith; exact hy]
        have hbx : (U.get ⟨U.length - 1, by omega⟩) 0 ≤ (U.get b) 0 :=
          ptLexLt_x_le (hpw b ⟨U.length - 1, by omega⟩ (Fin.lt_def.mpr hb))
        simp only [cross2_eq_det] at hcr; rw [heq] at hcr; nlinarith
    -- Every `v ∈ L` / `w ∈ U` has `x ∈ [pMin 0, pMax 0]`:
    have hU_x_mem : ∀ k : Fin U.length, pMin 0 ≤ (U.get k) 0 ∧ (U.get k) 0 ≤ pMax 0 := by
      intro k
      have hpw := List.pairwise_iff_get.mp hU_pw
      constructor
      · by_cases hk : k.val = U.length - 1
        · rw [show k = ⟨U.length - 1, by omega⟩ from Fin.ext hk, hU_last]
        · rw [← hU_last]
          exact ptLexLt_x_le (hpw k ⟨U.length - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
      · by_cases hk : k.val = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk, hU0]
        · rw [← hU0]
          exact ptLexLt_x_le (hpw ⟨0, by omega⟩ k (Fin.lt_def.mpr (by dsimp; omega)))
    have hL_x_mem : ∀ k : Fin L.length, pMin 0 ≤ (L.get k) 0 ∧ (L.get k) 0 ≤ pMax 0 := by
      intro k
      have hpw := List.pairwise_iff_get.mp hL_pw
      constructor
      · by_cases hk : k.val = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk, hL0]
        · rw [← hL0]
          exact ptLexLt_x_le (hpw ⟨0, by omega⟩ k (Fin.lt_def.mpr (by dsimp; omega)))
      · by_cases hk : k.val = L.length - 1
        · rw [show k = ⟨L.length - 1, by omega⟩ from Fin.ext hk, hL_last]
        · rw [← hL_last]
          exact ptLexLt_x_le (hpw k ⟨L.length - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
    -- Key 5-line affine chord dominance:
    -- (1) For `a < b < L.length - 1` and `k < U.length - 1`, `0 < cross2 (L a) (L b) (U k)`:
    have hLLU : ∀ (a b : Fin L.length), a < b → b.val < L.length - 1 →
        ∀ (k : Fin U.length), k.val < U.length - 1 →
        0 < cross2 (L.get a) (L.get b) (U.get k) := by
      intro a b hab hb k hk
      by_cases hk0 : k.val = 0
      · have hkeq : U.get k = L.get ⟨L.length - 1, by omega⟩ := by
          rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hU0, hL_last]
        rw [hkeq]
        exact hL_tri a b ⟨L.length - 1, by omega⟩ hab (Fin.lt_def.mpr hb)
      · have hUk_above : 0 < cross2 pMin pMax (U.get k) := by
          have h := hU_tri ⟨0, by omega⟩ k ⟨U.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hk)
          rw [hU0, hU_last] at h
          have : cross2 pMin pMax (U.get k) = cross2 pMax (U.get k) pMin := by
            simp only [cross2_eq_det]; ring
          linarith
        have hc0 : 0 ≤ cross2 (L.get a) (L.get b) pMin := by
          by_cases ha0 : a.val = 0
          · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, hL0]; simp [cross2_eq_det]
          · have h := hL_tri ⟨0, by omega⟩ a b (Fin.lt_def.mpr (by dsimp; omega)) hab
            rw [hL0] at h
            have : cross2 (L.get a) (L.get b) pMin = cross2 pMin (L.get a) (L.get b) := by
              simp only [cross2_eq_det]; ring
            linarith
        have hc1 : 0 < cross2 (L.get a) (L.get b) pMax := by
          rw [← hL_last]; exact hL_tri a b ⟨L.length - 1, by omega⟩ hab (Fin.lt_def.mpr hb)
        have hdxL : 0 < (L.get b) 0 - (L.get a) 0 := sub_pos.mpr (hL_x_lt a b hab hb)
        have hdxM : 0 < pMax 0 - pMin 0 := sub_pos.mpr hpMin_x_lt
        have ⟨hx1, hx2⟩ := hU_x_mem k
        set t := ((U.get k) 0 - pMin 0) / (pMax 0 - pMin 0)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1) hdxM.le
        have ht1 : t ≤ 1 := (div_le_one hdxM).mpr (by linarith)
        -- Express `cross2 (L a) (L b) (U k)` via `(1 - t) * hc0 + t * hc1 + dxL * (Uk 1 - chord)`:
        have hchord_y : 0 < (U.get k) 1 - ((1 - t) * pMin 1 + t * pMax 1) := by
          have hid : (pMax 0 - pMin 0) * ((U.get k) 1 - ((1 - t) * pMin 1 + t * pMax 1)) =
              cross2 pMin pMax (U.get k) := by
            simp only [cross2_eq_det]; dsimp only [t]; field_simp [hdxM.ne']; ring
          nlinarith
        have hid2 : cross2 (L.get a) (L.get b) (U.get k) =
            (1 - t) * cross2 (L.get a) (L.get b) pMin + t * cross2 (L.get a) (L.get b) pMax +
              ((L.get b) 0 - (L.get a) 0) * ((U.get k) 1 - ((1 - t) * pMin 1 + t * pMax 1)) := by
          simp only [cross2_eq_det]; dsimp only [t]; field_simp [hdxM.ne']; ring
        rw [hid2]; nlinarith
    -- (2) Symmetrically, `0 < cross2 (U a) (U b) (L k)`:
    have hUUL : ∀ (a b : Fin U.length), a < b → b.val < U.length - 1 →
        ∀ (k : Fin L.length), k.val < L.length - 1 →
        0 < cross2 (U.get a) (U.get b) (L.get k) := by
      intro a b hab hb k hk
      by_cases hk0 : k.val = 0
      · have hkeq : L.get k = U.get ⟨U.length - 1, by omega⟩ := by
          rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hL0, hU_last]
        rw [hkeq]
        exact hU_tri a b ⟨U.length - 1, by omega⟩ hab (Fin.lt_def.mpr hb)
      · have hLk_below : 0 < cross2 pMax pMin (L.get k) := by
          have h := hL_tri ⟨0, by omega⟩ k ⟨L.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hk)
          rw [hL0, hL_last] at h
          have : cross2 pMax pMin (L.get k) = cross2 pMin (L.get k) pMax := by
            simp only [cross2_eq_det]; ring
          linarith
        have hc0 : 0 ≤ cross2 (U.get a) (U.get b) pMax := by
          by_cases ha0 : a.val = 0
          · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, hU0]; simp [cross2_eq_det]
          · have h := hU_tri ⟨0, by omega⟩ a b (Fin.lt_def.mpr (by dsimp; omega)) hab
            rw [hU0] at h
            have : cross2 (U.get a) (U.get b) pMax = cross2 pMax (U.get a) (U.get b) := by
              simp only [cross2_eq_det]; ring
            linarith
        have hc1 : 0 < cross2 (U.get a) (U.get b) pMin := by
          rw [← hU_last]; exact hU_tri a b ⟨U.length - 1, by omega⟩ hab (Fin.lt_def.mpr hb)
        have hdxU : 0 < (U.get a) 0 - (U.get b) 0 := sub_pos.mpr (hU_x_gt a b hab hb)
        have hdxM : 0 < pMax 0 - pMin 0 := sub_pos.mpr hpMin_x_lt
        have ⟨hx1, hx2⟩ := hL_x_mem k
        set t := (pMax 0 - (L.get k) 0) / (pMax 0 - pMin 0)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx2) hdxM.le
        have ht1 : t ≤ 1 := (div_le_one hdxM).mpr (by linarith)
        have hchord_y : 0 < ((1 - t) * pMax 1 + t * pMin 1) - (L.get k) 1 := by
          have hid : (pMax 0 - pMin 0) * (((1 - t) * pMax 1 + t * pMin 1) - (L.get k) 1) =
              cross2 pMax pMin (L.get k) := by
            simp only [cross2_eq_det]; dsimp only [t]; field_simp [hdxM.ne']; ring
          nlinarith
        have hid2 : cross2 (U.get a) (U.get b) (L.get k) =
            (1 - t) * cross2 (U.get a) (U.get b) pMax + t * cross2 (U.get a) (U.get b) pMin +
              ((U.get a) 0 - (U.get b) 0) * (((1 - t) * pMax 1 + t * pMin 1) - (L.get k) 1) := by
          simp only [cross2_eq_det]; dsimp only [t]; field_simp [hdxM.ne']; ring
        rw [hid2]; nlinarith
    -- Now check all triples `i < j < l` in `L.dropLast ++ U.dropLast`:
    intro i j l hij hjl
    have hlen_def : (andrewHull ps).length = (L.length - 1) + (U.length - 1) := by
      rw [hdef, List.length_append, List.length_dropLast, List.length_dropLast]
    have hget_L : ∀ idx : Fin (andrewHull ps).length, (h : idx.val < L.length - 1) →
        (andrewHull ps).get idx = L.get ⟨idx.val, by omega⟩ := by
      intro idx h
      simp only [List.get_eq_getElem, hdef]
      rw [List.getElem_append_left (by rw [List.length_dropLast]; exact h), List.getElem_dropLast]
    have hget_U : ∀ idx : Fin (andrewHull ps).length, (h : L.length - 1 ≤ idx.val) →
        (andrewHull ps).get idx = U.get ⟨idx.val - (L.length - 1), by have := idx.isLt; omega⟩ := by
      intro idx h
      simp only [List.get_eq_getElem, hdef]
      rw [List.getElem_append_right (by rw [List.length_dropLast]; exact h)]
      simp only [List.length_dropLast, List.getElem_dropLast]
    by_cases hlL : l.val < L.length - 1
    · rw [hget_L i (by omega), hget_L j (by omega), hget_L l hlL]
      exact hL_tri ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨l.val, by omega⟩
        (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjl)
    · by_cases hjL : j.val < L.length - 1
      · rw [hget_L i (by omega), hget_L j hjL, hget_U l (by omega)]
        exact hLLU ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.lt_def.mpr hij) hjL
          ⟨l.val - (L.length - 1), by have := l.isLt; omega⟩ (by have := l.isLt; dsimp; omega)
      · by_cases hiL : i.val < L.length - 1
        · rw [hget_L i hiL, hget_U j (by omega), hget_U l (by omega)]
          rw [← cross2_cycle]
          exact hUUL ⟨j.val - (L.length - 1), by have := j.isLt; omega⟩
            ⟨l.val - (L.length - 1), by have := l.isLt; omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (by have := l.isLt; dsimp; omega)
            ⟨i.val, by omega⟩ hiL
        · rw [hget_U i (by omega), hget_U j (by omega), hget_U l (by omega)]
          exact hU_tri ⟨i.val - (L.length - 1), by have := i.isLt; omega⟩
            ⟨j.val - (L.length - 1), by have := j.isLt; omega⟩
            ⟨l.val - (L.length - 1), by have := l.isLt; omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))

theorem andrewHull_length_le {ps : List Point} (hlex : IsLexSorted ps) :
    (andrewHull ps).length ≤ ps.length := by
  unfold andrewHull
  split_ifs with h
  · exact le_refl _
  · have hne : ps ≠ [] := by intro h0; subst h0; simp at h
    have hlo_inv := foldl_hullPushCCW_inv hlex
    have hhi_inv := foldl_hullPushCCW_rev_inv hlex
    set L := andrewLower ps
    set U := andrewUpper ps
    have hL_pw : L.Pairwise ptLexLt := hlo_inv.1
    have hL_adj : IsAdjCCW L := hlo_inv.2.1
    have hU_pw : U.Pairwise (fun p q ↦ ptLexLt q p) := hhi_inv.1
    have hU_adj : IsAdjCCW U := hhi_inv.2.1
    have hL_nodup : L.dropLast.Nodup :=
      (hL_pw.imp fun h ↦ ptLexLt_ne h).sublist (List.dropLast_sublist L)
    have hU_nodup : U.dropLast.Nodup :=
      (hU_pw.imp fun h ↦ (ptLexLt_ne h).symm).sublist (List.dropLast_sublist U)
    have hdisj : List.Disjoint L.dropLast U.dropLast := by
      intro x hxL hxU
      have hL_tri := isAdjCCW_to_all_triples_lex hL_pw hL_adj
      have hU_tri := isAdjCCW_to_all_triples_revLex hU_pw hU_adj
      set pMin := ps.head hne
      set pMax := ps.getLast hne
      have hL_ne : L ≠ [] := by
        intro h0; have := (hlo_inv.2.2.2.2 hne).1
        change L.head? = ps.head? at this
        rw [h0, List.head?_eq_some_head hne] at this; cases this
      have hU_ne : U ≠ [] := by
        intro h0; have := (hhi_inv.2.2.2.2 hne).1
        change U.head? = ps.getLast? at this
        rw [h0, List.getLast?_eq_some_getLast hne] at this; cases this
      have hL0 : L.get ⟨0, List.length_pos_of_ne_nil hL_ne⟩ = pMin := by
        have h1 : L.head? = ps.head? := (hlo_inv.2.2.2.2 hne).1
        rw [List.head?_eq_some_head hL_ne, List.head?_eq_some_head hne, Option.some.injEq] at h1
        dsimp only [pMin]; simpa [List.head_eq_getElem_zero] using h1
      have hL_last : L.get ⟨L.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil hL_ne) Nat.one_pos⟩ = pMax := by
        have h1 : L.getLast? = ps.getLast? := by
          change (ps.foldl hullPushCCW []).reverse.getLast? = _
          rw [List.getLast?_reverse]; exact (hlo_inv.2.2.2.2 hne).2
        rw [List.getLast?_eq_some_getLast hL_ne, List.getLast?_eq_some_getLast hne,
          Option.some.injEq] at h1
        dsimp only [pMax]; simpa [List.getLast_eq_getElem] using h1
      have hU0 : U.get ⟨0, List.length_pos_of_ne_nil hU_ne⟩ = pMax := by
        have h1 : U.head? = ps.getLast? := (hhi_inv.2.2.2.2 hne).1
        rw [List.head?_eq_some_head hU_ne, List.getLast?_eq_some_getLast hne,
          Option.some.injEq] at h1
        dsimp only [pMax]; simpa [List.head_eq_getElem_zero] using h1
      have hU_last : U.get ⟨U.length - 1,
          Nat.sub_lt (List.length_pos_of_ne_nil hU_ne) Nat.one_pos⟩ = pMin := by
        have h1 : U.getLast? = ps.head? := by
          change (ps.reverse.foldl hullPushCCW []).reverse.getLast? = _
          rw [List.getLast?_reverse]; exact (hhi_inv.2.2.2.2 hne).2
        rw [List.getLast?_eq_some_getLast hU_ne, List.head?_eq_some_head hne,
          Option.some.injEq] at h1
        dsimp only [pMin]; simpa [List.getLast_eq_getElem] using h1
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hxL
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hxU
      have hi_lt : i.val < L.length - 1 := by
        simpa [List.length_dropLast] using i.isLt
      have hj_lt : j.val < U.length - 1 := by
        simpa [List.length_dropLast] using j.isLt
      have hx_eqL : x = L.get ⟨i.val, by omega⟩ := by
        rw [← hi]; simp [List.get_eq_getElem, List.getElem_dropLast]
      have hx_eqU : x = U.get ⟨j.val, by omega⟩ := by
        rw [← hj]; simp [List.get_eq_getElem, List.getElem_dropLast]
      by_cases hi0 : i.val = 0
      · have hx_min : x = pMin := by
          rw [hx_eqL, show (⟨i.val, by omega⟩ : Fin L.length) = ⟨0, by omega⟩ from Fin.ext hi0,
            hL0]
        have hpwU := List.pairwise_iff_get.mp hU_pw
        have hlt := hpwU ⟨j.val, by omega⟩ ⟨U.length - 1, by omega⟩ (Fin.lt_def.mpr hj_lt)
        rw [← hx_eqU, hU_last, hx_min] at hlt
        exact ptLexLt_irrefl pMin hlt
      · by_cases hj0 : j.val = 0
        · have hx_max : x = pMax := by
            rw [hx_eqU, show (⟨j.val, by omega⟩ : Fin U.length) = ⟨0, by omega⟩ from Fin.ext hj0,
              hU0]
          have hpwL := List.pairwise_iff_get.mp hL_pw
          have hlt := hpwL ⟨i.val, by omega⟩ ⟨L.length - 1, by omega⟩ (Fin.lt_def.mpr hi_lt)
          rw [← hx_eqL, hL_last, hx_max] at hlt
          exact ptLexLt_irrefl pMax hlt
        · have hcL := hL_tri ⟨0, by omega⟩ ⟨i.val, by omega⟩ ⟨L.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hi_lt)
          have hcU := hU_tri ⟨0, by omega⟩ ⟨j.val, by omega⟩ ⟨U.length - 1, by omega⟩
            (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr hj_lt)
          rw [hL0, ← hx_eqL, hL_last] at hcL
          rw [hU0, ← hx_eqU, hU_last] at hcU
          have hsum : cross2 pMin x pMax + cross2 pMax x pMin = 0 := by
            simp only [cross2_eq_det]; ring
          linarith
    have hnodup : (L.dropLast ++ U.dropLast).Nodup :=
      List.nodup_append.mpr ⟨hL_nodup, hU_nodup, fun a ha b hb h ↦ hdisj ha (h ▸ hb)⟩
    have hsub : ∀ p ∈ L.dropLast ++ U.dropLast, p ∈ ps := by
      intro p hp
      have := andrewHull_subset hlex p
      unfold andrewHull at this; simp only [h, ↓reduceIte] at this
      exact this hp
    have hcard : (L.dropLast ++ U.dropLast).toFinset.card ≤ ps.toFinset.card :=
      Finset.card_le_card fun p hp ↦ List.mem_toFinset.mpr (hsub p (List.mem_toFinset.mp hp))
    rw [List.toFinset_card_of_nodup hnodup] at hcard
    exact hcard.trans (List.toFinset_card_le ps)

/-- Classical boolean test for strict lexicographic order on points. -/
private noncomputable def ptLexLtBool (p q : Point) : Bool := by
  classical exact decide (ptLexLt p q)

private theorem ptLexLtBool_eq_true (p q : Point) :
    ptLexLtBool p q = true ↔ ptLexLt p q := by
  classical simp [ptLexLtBool]

/-- Classical boolean test for point equality. -/
private noncomputable def ptEqBool (p q : Point) : Bool := by
  classical exact decide (p = q)

private theorem ptEqBool_eq_true (p q : Point) :
    ptEqBool p q = true ↔ p = q := by
  classical simp [ptEqBool]

/-- Insert a point into a strictly lex-sorted list, dropping duplicates. -/
noncomputable def lexInsertDedup (p : Point) : List Point → List Point
  | [] => [p]
  | q :: qs =>
    if ptLexLtBool p q then p :: q :: qs
    else if ptEqBool p q then q :: qs
    else q :: lexInsertDedup p qs

/-- Sort and deduplicate any list of planar points in strict lexicographic order. -/
noncomputable def lexSortDedup : List Point → List Point
  | [] => []
  | p :: ps => lexInsertDedup p (lexSortDedup ps)

private theorem lexInsertDedup_spec (p : Point) {qs : List Point} (hqs : IsLexSorted qs) :
    IsLexSorted (lexInsertDedup p qs) ∧
    (lexInsertDedup p qs).length ≤ qs.length + 1 ∧
    ∀ x, x ∈ lexInsertDedup p qs ↔ x = p ∨ x ∈ qs := by
  induction qs with
  | nil =>
    exact ⟨by simp [lexInsertDedup, IsLexSorted], by simp [lexInsertDedup],
      by simp [lexInsertDedup]⟩
  | cons q rest ih =>
    have hrest : IsLexSorted rest := (List.pairwise_cons.mp hqs).2
    have hq_lt : ∀ y ∈ rest, ptLexLt q y := (List.pairwise_cons.mp hqs).1
    unfold lexInsertDedup
    split_ifs with hlt heq
    · have hlt' : ptLexLt p q := (ptLexLtBool_eq_true p q).mp hlt
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hqs⟩, by simp, fun x ↦ by simp⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hlt'
      · exact ptLexLt_trans hlt' (hq_lt y hy')
    · have heq' : p = q := (ptEqBool_eq_true p q).mp heq
      subst heq'
      exact ⟨hqs, by simp, fun x ↦ by simp⟩
    · have hlt' : ¬ ptLexLt p q := fun h ↦ hlt ((ptLexLtBool_eq_true p q).mpr h)
      have heq' : p ≠ q := fun h ↦ heq ((ptEqBool_eq_true p q).mpr h)
      have hqp : ptLexLt q p := by
        rcases ptLexLt_trichotomy p q with h | h | h
        · exact (hlt' h).elim
        · exact (heq' h).elim
        · exact h
      obtain ⟨h1, h2, h3⟩ := ih hrest
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, h1⟩, by simp; omega, fun x ↦ ?_⟩
      · rcases (h3 y).mp hy with rfl | hy'
        · exact hqp
        · exact hq_lt y hy'
      · simp only [List.mem_cons, h3]; tauto

theorem lexSortDedup_sorted (ps : List Point) : IsLexSorted (lexSortDedup ps) := by
  induction ps with
  | nil => simp [lexSortDedup, IsLexSorted]
  | cons p rest ih => exact (lexInsertDedup_spec p ih).1

theorem lexSortDedup_length_le (ps : List Point) : (lexSortDedup ps).length ≤ ps.length := by
  induction ps with
  | nil => simp [lexSortDedup]
  | cons p rest ih =>
    exact ((lexInsertDedup_spec p (lexSortDedup_sorted rest)).2.1).trans (Nat.succ_le_succ ih)

theorem mem_lexSortDedup_iff (ps : List Point) (x : Point) :
    x ∈ lexSortDedup ps ↔ x ∈ ps := by
  induction ps with
  | nil => simp [lexSortDedup]
  | cons p rest ih =>
    simp only [lexSortDedup, (lexInsertDedup_spec p (lexSortDedup_sorted rest)).2.2, ih,
      List.mem_cons]


end Papers.arxiv_2206_02396
