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

public import Papers.arxiv_2204_13143.Visibility

/-!
# Ceiling-Edge Visibility Intervals and Contiguous Coverage (`arXiv:2204.13143`, Section 2.1)

Computes the exact closed visibility interval `guardEdgeInterval C g a b` seen by a single guard
`g` along a ceiling edge `[a, b]`, proves its exact characterization and ray-endpoint property
(relating interval endpoints to the paper's `C(S)` ray hits), and computes the rightmost
contiguously guarded ceiling `x`-coordinate `rightmostContigSeen C S`.

## Main definitions

* `Papers.arxiv_2204_13143.lineCrossEdgeX`: `x`-coordinate where the line through `w₁, w₂`
  crosses `y = m * x + c`.
* `Papers.arxiv_2204_13143.guardEdgeInterval`: exact closed `x`-interval seen by `g` on edge
  `[a, b]`.
* `Papers.arxiv_2204_13143.advanceAlongIntervals`: fixed-point contiguous reach across a list of
  closed intervals.
* `Papers.arxiv_2204_13143.rightmostContigSeen`: rightmost `x` such that `[xL, x]` of the
  ceiling is seen by `S`.

## Main results

* `Papers.arxiv_2204_13143.mem_guardEdgeInterval_iff`
* `Papers.arxiv_2204_13143.guardEdgeInterval_endpoints_mem`
* `Papers.arxiv_2204_13143.rightmostContigSeen_covered`
* `Papers.arxiv_2204_13143.rightmostContigSeen_gap_right`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function

/-! ### Exact Linear Crossings with a Ceiling Edge -/

/-- Coefficient `A` of the linear equation `A * x = B` for the intersection of the line through
`w₁, w₂` with `y = m * x + c`. -/
@[expose] noncomputable def lineCrossDenom (w₁ w₂ : ℝ × ℝ) (m : ℝ) : ℝ :=
  (w₁.2 - w₂.2) - m * (w₁.1 - w₂.1)

theorem lineCrossDenom_eq (w₁ w₂ : ℝ × ℝ) (m : ℝ) :
    lineCrossDenom w₁ w₂ m = (w₁.2 - w₂.2) - m * (w₁.1 - w₂.1) := rfl

/-- Right-hand side `B` of the linear equation `A * x = B` for the intersection of the line
through `w₁, w₂` with `y = m * x + c`. -/
@[expose] noncomputable def lineCrossNum (w₁ w₂ : ℝ × ℝ) (c : ℝ) : ℝ :=
  c * (w₁.1 - w₂.1) + (w₂.1 * w₁.2 - w₁.1 * w₂.2)

theorem lineCrossNum_eq (w₁ w₂ : ℝ × ℝ) (c : ℝ) :
    lineCrossNum w₁ w₂ c = c * (w₁.1 - w₂.1) + (w₂.1 * w₁.2 - w₁.1 * w₂.2) := rfl

/-- `x`-coordinate where the line through `w₁` and `w₂` meets `y = m * x + c`. -/
@[expose] noncomputable def lineCrossEdgeX (w₁ w₂ : ℝ × ℝ) (m c : ℝ) : ℝ :=
  lineCrossNum w₁ w₂ c / lineCrossDenom w₁ w₂ m

theorem rayHeightAt_sub_rayHeightAt_eq (xp m c : ℝ) (w₁ w₂ : ℝ × ℝ) {x : ℝ}
    (hx1 : w₁.1 < x) (hx2 : w₂.1 < x) :
    rayHeightAt xp (x, m * x + c) w₁ - rayHeightAt xp (x, m * x + c) w₂ =
      (x - xp) * (lineCrossDenom w₁ w₂ m * x - lineCrossNum w₁ w₂ c) /
        ((x - w₁.1) * (x - w₂.1)) := by
  have h1 : x - w₁.1 ≠ 0 := (sub_pos.mpr hx1).ne'
  have h2 : x - w₂.1 ≠ 0 := (sub_pos.mpr hx2).ne'
  simp only [rayHeightAt_eq, lineCrossDenom_eq, lineCrossNum_eq]
  field_simp
  ring

theorem rayHeightAt_sub_const_eq (xp y₀ m c : ℝ) (w₁ : ℝ × ℝ) {x : ℝ} (hx1 : w₁.1 < x) :
    rayHeightAt xp (x, m * x + c) w₁ - y₀ =
      (lineCrossDenom w₁ (xp, y₀) m * x - lineCrossNum w₁ (xp, y₀) c) / (x - w₁.1) := by
  have h1 : x - w₁.1 ≠ 0 := (sub_pos.mpr hx1).ne'
  simp only [rayHeightAt_eq, lineCrossDenom_eq, lineCrossNum_eq]
  field_simp
  ring

theorem lineCross_eval_at_first (w₁ w₂ : ℝ × ℝ) (m c : ℝ) :
    lineCrossDenom w₁ w₂ m * w₁.1 - lineCrossNum w₁ w₂ c =
      (w₁.2 - (m * w₁.1 + c)) * (w₁.1 - w₂.1) := by
  dsimp only [lineCrossDenom, lineCrossNum]
  ring

/-- Slope `m` of the line through `a` and `b`. -/
@[expose] noncomputable def edgeSlope (a b : ℝ × ℝ) : ℝ :=
  (b.2 - a.2) / (b.1 - a.1)

theorem edgeSlope_eq (a b : ℝ × ℝ) : edgeSlope a b = (b.2 - a.2) / (b.1 - a.1) := rfl

/-- Intercept `c` of the line through `a` and `b`. -/
@[expose] noncomputable def edgeIntercept (a b : ℝ × ℝ) : ℝ :=
  a.2 - edgeSlope a b * a.1

theorem edgeIntercept_eq (a b : ℝ × ℝ) :
    edgeIntercept a b = a.2 - edgeSlope a b * a.1 := rfl

theorem ceilFun_eq_edge_line (C : XMonotoneChains) {j : ℕ} (hj : j + 1 < C.ceil.length)
    {x : ℝ} (hx1 : C.ceil[j].1 ≤ x) (hx2 : x ≤ C.ceil[j + 1].1) :
    C.ceilFun x =
      edgeSlope C.ceil[j] C.ceil[j + 1] * x + edgeIntercept C.ceil[j] C.ceil[j + 1] := by
  rw [C.ceilFun_on_edge hj hx1 hx2]
  dsimp only [edgeSlope, edgeIntercept]
  ring

theorem edge_line_left {a b : ℝ × ℝ} :
    edgeSlope a b * a.1 + edgeIntercept a b = a.2 := by
  dsimp only [edgeSlope, edgeIntercept]; ring

theorem edge_line_right {a b : ℝ × ℝ} (hab : a.1 < b.1) :
    edgeSlope a b * b.1 + edgeIntercept a b = b.2 := by
  have hne : b.1 - a.1 ≠ 0 := (sub_pos.mpr hab).ne'
  dsimp only [edgeSlope, edgeIntercept]
  field_simp; ring

/-- List of consecutive ceiling edges `(C.ceil[j], C.ceil[j + 1])`. -/
@[expose] def ceilEdges (C : XMonotoneChains) : List ((ℝ × ℝ) × (ℝ × ℝ)) :=
  C.ceil.zip C.ceil.tail

theorem length_ceilEdges (C : XMonotoneChains) : (ceilEdges C).length = C.ceil.length - 1 := by
  simp only [ceilEdges, List.length_zip, List.length_tail]
  have := C.ceil_two_le
  omega

theorem ceilEdges_getElem (C : XMonotoneChains) {j : ℕ} (hj : j + 1 < C.ceil.length) :
    (ceilEdges C)[j]'(by rw [length_ceilEdges C]; omega) = (C.ceil[j], C.ceil[j + 1]) := by
  simp only [ceilEdges, List.getElem_zip, List.getElem_tail]

/-! ### Exact Single-Guard Visibility Interval on a Ceiling Edge -/

/-- Intersect closed interval `(lo, hi)` with `{x | A * x ≤ B}` (empty sentinel `(hi + 1, hi)`). -/
@[expose] noncomputable def tightenLe (lo hi A B : ℝ) : ℝ × ℝ :=
  if 0 < A then (lo, min hi (B / A))
  else if A < 0 then (max lo (B / A), hi)
  else if 0 ≤ B then (lo, hi)
  else (hi + 1, hi)

/-- Intersect closed interval `(lo, hi)` with `{x | B ≤ A * x}`. -/
@[expose] noncomputable def tightenGe (lo hi A B : ℝ) : ℝ × ℝ :=
  tightenLe lo hi (-A) (-B)

theorem tightenLe_eq (lo hi A B : ℝ) :
    tightenLe lo hi A B =
      if 0 < A then (lo, min hi (B / A))
      else if A < 0 then (max lo (B / A), hi)
      else if 0 ≤ B then (lo, hi)
      else (hi + 1, hi) := rfl

theorem tightenGe_eq (lo hi A B : ℝ) :
    tightenGe lo hi A B = tightenLe lo hi (-A) (-B) := rfl

theorem mem_Icc_tightenLe_iff {lo hi A B x : ℝ} :
    x ∈ Icc (tightenLe lo hi A B).1 (tightenLe lo hi A B).2 ↔
      x ∈ Icc lo hi ∧ A * x ≤ B := by
  unfold tightenLe
  split_ifs with hpos hneg hB
  · simp only [mem_Icc, le_min_iff, le_div_iff₀ hpos]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by linarith⟩
  · simp only [mem_Icc, max_le_iff, div_le_iff_of_neg hneg]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by linarith⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  · have hA0 : A = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp only [mem_Icc, hA0, zero_mul]
    exact ⟨fun h ↦ ⟨h, hB⟩, fun h ↦ h.1⟩
  · have hA0 : A = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    simp only [mem_Icc, hA0, zero_mul]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · rintro ⟨-, h⟩; exact absurd h hB

theorem mem_Icc_tightenGe_iff {lo hi A B x : ℝ} :
    x ∈ Icc (tightenGe lo hi A B).1 (tightenGe lo hi A B).2 ↔
      x ∈ Icc lo hi ∧ B ≤ A * x := by
  rw [tightenGe, mem_Icc_tightenLe_iff]
  constructor
  · rintro ⟨h, hle⟩; exact ⟨h, by linarith⟩
  · rintro ⟨h, hge⟩; exact ⟨h, by linarith⟩

/-- Exact closed `x`-interval `(lo, hi)` of ceiling points on edge `[a, b]` seen by guard `g`. -/
@[expose] noncomputable def guardEdgeInterval (C : XMonotoneChains) (g a b : ℝ × ℝ) : ℝ × ℝ :=
  if b.1 < g.1 then (b.1 + 1, b.1)
  else if b.1 = g.1 then (b.1, b.1)
  else
    let m := edgeSlope a b
    let c := edgeIntercept a b
    let iv0 := (max a.1 g.1, b.1)
    let iv1 := C.floor.foldl (fun iv v ↦
      if g.1 < v.1 ∧ v.1 < b.1 then
        let A := lineCrossDenom v g m
        let B := lineCrossNum v g c
        if v.1 < a.1 then tightenLe iv.1 iv.2 A B
        else if 0 < A then (iv.1, min iv.2 (B / A))
        else iv
      else iv) iv0
    C.ceil.foldl (fun iv u ↦
      if g.1 < u.1 ∧ u.1 < b.1 then
        let A := lineCrossDenom u g m
        let B := lineCrossNum u g c
        if u.1 < a.1 then tightenGe iv.1 iv.2 A B
        else if A < 0 then (iv.1, min iv.2 a.1)
        else iv
      else iv) iv1

theorem guardEdgeInterval_eq (C : XMonotoneChains) (g a b : ℝ × ℝ) :
    guardEdgeInterval C g a b =
      if b.1 < g.1 then (b.1 + 1, b.1)
      else if b.1 = g.1 then (b.1, b.1)
      else
        let m := edgeSlope a b
        let c := edgeIntercept a b
        let iv0 := (max a.1 g.1, b.1)
        let iv1 := C.floor.foldl (fun iv v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe iv.1 iv.2 A B
            else if 0 < A then (iv.1, min iv.2 (B / A))
            else iv
          else iv) iv0
        C.ceil.foldl (fun iv u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe iv.1 iv.2 A B
            else if A < 0 then (iv.1, min iv.2 a.1)
            else iv
          else iv) iv1 := rfl

private theorem floor_step_iff {g a b v : ℝ × ℝ} {lo hi x : ℝ}
    (hsub : Icc lo hi ⊆ Icc (max a.1 g.1) b.1) (hv1 : g.1 < v.1)
    (hv_below : a.1 ≤ v.1 → v.2 < edgeSlope a b * v.1 + edgeIntercept a b) :
    let m := edgeSlope a b
    let c := edgeIntercept a b
    let A := lineCrossDenom v g m
    let B := lineCrossNum v g c
    let iv' := if v.1 < a.1 then tightenLe lo hi A B
      else if 0 < A then (lo, min hi (B / A)) else (lo, hi)
    x ∈ Icc iv'.1 iv'.2 ↔
      x ∈ Icc lo hi ∧ (v.1 < x → rayHeightAt g.1 (x, m * x + c) v ≤ g.2) := by
  intro m c A B iv'
  by_cases hva : v.1 < a.1
  · simp only [iv', hva, ↓reduceIte, mem_Icc_tightenLe_iff]
    constructor
    · rintro ⟨hx, hAB⟩
      refine ⟨hx, fun hvx ↦ ?_⟩
      have hsub' := rayHeightAt_sub_const_eq g.1 g.2 m c v hvx
      have hdiv : (A * x - B) / (x - v.1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hvx).le
      linarith
    · rintro ⟨hx, hray⟩
      refine ⟨hx, ?_⟩
      have hvx : v.1 < x := lt_of_lt_of_le hva ((le_max_left a.1 g.1).trans (hsub hx).1)
      have hsub' : rayHeightAt g.1 (x, m * x + c) v - g.2 = (A * x - B) / (x - v.1) :=
        rayHeightAt_sub_const_eq g.1 g.2 m c v hvx
      have hdiv : (A * x - B) / (x - v.1) ≤ 0 := by linarith [hray hvx]
      have hmul := (div_le_iff₀ (sub_pos.mpr hvx)).mp hdiv
      linarith
  · have hva' : a.1 ≤ v.1 := le_of_not_gt hva
    have hlt_v : v.2 < m * v.1 + c := hv_below hva'
    have hAvB : A * v.1 - B < 0 := by
      rw [lineCross_eval_at_first v g m c]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt_v) (sub_pos.mpr hv1)
    by_cases hA : 0 < A
    · simp only [iv', hva, hA, ↓reduceIte, mem_Icc, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun hvx ↦ ?_⟩
        have hAB : A * x ≤ B := by
          have := (le_div_iff₀ hA).mp h3
          linarith
        have hsub' : rayHeightAt g.1 (x, m * x + c) v - g.2 = (A * x - B) / (x - v.1) :=
          rayHeightAt_sub_const_eq g.1 g.2 m c v hvx
        have hdiv : (A * x - B) / (x - v.1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hvx).le
        linarith
      · rintro ⟨⟨h1, h2⟩, hray⟩
        refine ⟨h1, h2, ?_⟩
        by_cases hvx : v.1 < x
        · have hsub' : rayHeightAt g.1 (x, m * x + c) v - g.2 = (A * x - B) / (x - v.1) :=
            rayHeightAt_sub_const_eq g.1 g.2 m c v hvx
          have hdiv : (A * x - B) / (x - v.1) ≤ 0 := by linarith [hray hvx]
          have hAB : A * x ≤ B := by
            have := (div_le_iff₀ (sub_pos.mpr hvx)).mp hdiv
            linarith
          exact (le_div_iff₀ hA).mpr (by linarith)
        · have hxle : x ≤ v.1 := le_of_not_gt hvx
          have hvlt : v.1 < B / A := (lt_div_iff₀ hA).mpr (by linarith)
          exact hxle.trans hvlt.le
    · have hAle : A ≤ 0 := le_of_not_gt hA
      simp only [iv', hva, hA, ↓reduceIte]
      constructor
      · intro hx
        refine ⟨hx, fun hvx ↦ ?_⟩
        have hsub' : rayHeightAt g.1 (x, m * x + c) v - g.2 = (A * x - B) / (x - v.1) :=
          rayHeightAt_sub_const_eq g.1 g.2 m c v hvx
        have hAxB : A * x - B < 0 := by nlinarith
        have hdiv : (A * x - B) / (x - v.1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hAxB.le (sub_pos.mpr hvx).le
        linarith
      · exact fun h ↦ h.1

private theorem ceil_step_iff {g a b u : ℝ × ℝ} {lo hi x : ℝ}
    (hsub : Icc lo hi ⊆ Icc (max a.1 g.1) b.1) (hu_le : u.1 ≤ a.1)
    (hu_eq : u.1 = a.1 → u.2 = a.2) :
    let m := edgeSlope a b
    let c := edgeIntercept a b
    let A := lineCrossDenom u g m
    let B := lineCrossNum u g c
    let iv' := if u.1 < a.1 then tightenGe lo hi A B
      else if A < 0 then (lo, min hi a.1) else (lo, hi)
    x ∈ Icc iv'.1 iv'.2 ↔
      x ∈ Icc lo hi ∧ (u.1 < x → g.2 ≤ rayHeightAt g.1 (x, m * x + c) u) := by
  intro m c A B iv'
  by_cases hua : u.1 < a.1
  · simp only [iv', hua, ↓reduceIte, mem_Icc_tightenGe_iff]
    constructor
    · rintro ⟨hx, hBA⟩
      refine ⟨hx, fun hux ↦ ?_⟩
      have hsub' : rayHeightAt g.1 (x, m * x + c) u - g.2 = (A * x - B) / (x - u.1) :=
        rayHeightAt_sub_const_eq g.1 g.2 m c u hux
      have hdiv : 0 ≤ (A * x - B) / (x - u.1) :=
        div_nonneg (by linarith) (sub_pos.mpr hux).le
      linarith
    · rintro ⟨hx, hray⟩
      refine ⟨hx, ?_⟩
      have hux : u.1 < x := lt_of_lt_of_le hua ((le_max_left a.1 g.1).trans (hsub hx).1)
      have hsub' : rayHeightAt g.1 (x, m * x + c) u - g.2 = (A * x - B) / (x - u.1) :=
        rayHeightAt_sub_const_eq g.1 g.2 m c u hux
      have hdiv : 0 ≤ (A * x - B) / (x - u.1) := by linarith [hray hux]
      have hmul := (le_div_iff₀ (sub_pos.mpr hux)).mp hdiv
      linarith
  · have hua_eq : u.1 = a.1 := le_antisymm hu_le (le_of_not_gt hua)
    have hAuB : A * a.1 - B = 0 := by
      have h1 := lineCross_eval_at_first u g m c
      rw [hua_eq, hu_eq hua_eq, edge_line_left, sub_self, zero_mul] at h1
      exact h1
    by_cases hA : A < 0
    · simp only [iv', hua, hA, ↓reduceIte, mem_Icc, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2⟩, fun hux ↦ ?_⟩
        linarith
      · rintro ⟨⟨h1, h2⟩, hray⟩
        refine ⟨h1, h2, ?_⟩
        by_contra hgt
        have hux : u.1 < x := by rw [hua_eq]; exact lt_of_not_ge hgt
        have hsub' : rayHeightAt g.1 (x, m * x + c) u - g.2 = (A * x - B) / (x - u.1) :=
          rayHeightAt_sub_const_eq g.1 g.2 m c u hux
        have hAxB : A * x - B < 0 := by
          have : A * x - B = A * (x - a.1) := by linarith
          rw [this]
          exact mul_neg_of_neg_of_pos hA (by linarith)
        have hdiv : (A * x - B) / (x - u.1) < 0 := div_neg_of_neg_of_pos hAxB (sub_pos.mpr hux)
        linarith [hray hux]
    · have hAge : 0 ≤ A := le_of_not_gt hA
      simp only [iv', hua, hA, ↓reduceIte]
      constructor
      · intro hx
        refine ⟨hx, fun hux ↦ ?_⟩
        have hsub' : rayHeightAt g.1 (x, m * x + c) u - g.2 = (A * x - B) / (x - u.1) :=
          rayHeightAt_sub_const_eq g.1 g.2 m c u hux
        have hAxB : 0 ≤ A * x - B := by
          have : A * x - B = A * (x - a.1) := by linarith
          rw [this]
          exact mul_nonneg hAge (by linarith)
        have hdiv : 0 ≤ (A * x - B) / (x - u.1) := div_nonneg hAxB (sub_pos.mpr hux).le
        linarith
      · exact fun h ↦ h.1

/-- Exact characterization of `guardEdgeInterval`: for any guard `g ∈ C.region` and ceiling edge
`j` (`a = C.ceil[j]`, `b = C.ceil[j+1]`), `x` lies in `guardEdgeInterval C g a b` iff
`x ∈ [a.1, b.1]` and `g` half-sees `(x, C.ceilFun x)`. -/
theorem mem_guardEdgeInterval_iff (C : XMonotoneChains) {g : ℝ × ℝ}
    (hg : mkPlane g.1 g.2 ∈ C.region) {j : ℕ} (hj : j + 1 < C.ceil.length) {x : ℝ} :
    let a := C.ceil[j]
    let b := C.ceil[j + 1]
    x ∈ Icc (guardEdgeInterval C g a b).1 (guardEdgeInterval C g a b).2 ↔
      x ∈ Icc a.1 b.1 ∧ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
  intro a b
  have hab : a.1 < b.1 := pairwise_lt_getElem C.ceil_sorted (by omega) hj (by omega)
  have hM := C.toSimplePolygon_isXMonotone
  have hreg := C.polygonRegion_toSimplePolygon
  have hxL_le_a : C.xL ≤ a.1 := by
    have h0 : C.ceil[0].1 ≤ a.1 :=
      sorted_x_le_of_le C.ceil_sorted (by omega) (by omega) (Nat.zero_le j)
    rwa [C.ceil_getElem_zero_eq_leftPt] at h0
  have hb_le_xR : b.1 ≤ C.xR := by
    have h1 : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at h1
  unfold guardEdgeInterval
  split_ifs with hlt heq
  · simp only [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · rintro ⟨⟨-, hx2⟩, hsees⟩
      have hgx : g.1 ≤ x := by simpa using ((halfSees_iff _ _ _).mp hsees).2.2.1
      linarith
  · simp only [mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have hxb : x = b.1 := le_antisymm h2 h1
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [hxb]
      have hb_reg : mkPlane b.1 (C.ceilFun b.1) ∈ polygonRegion C.toSimplePolygon := by
        rw [hreg, C.mem_region_iff]
        exact ⟨hxL_le_a.trans hab.le, hb_le_xR,
          C.floorFun_le_ceilFun (hxL_le_a.trans hab.le) hb_le_xR, le_rfl⟩
      exact halfSees_same_x hM (by rw [hreg]; exact hg) hb_reg (by simp [heq])
    · rintro ⟨⟨-, hx2⟩, hsees⟩
      have hgx : g.1 ≤ x := by simpa using ((halfSees_iff _ _ _).mp hsees).2.2.1
      exact ⟨by linarith, hx2⟩
  · have hgb : g.1 < b.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
    set m := edgeSlope a b
    set c := edgeIntercept a b
    have hfloor_fold : ∀ (l : List (ℝ × ℝ)) (iv : ℝ × ℝ),
        (∀ v ∈ l, v ∈ C.floor) →
        Icc iv.1 iv.2 ⊆ Icc (max a.1 g.1) b.1 →
        let res := l.foldl (fun iv v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe iv.1 iv.2 A B
            else if 0 < A then (iv.1, min iv.2 (B / A))
            else iv
          else iv) iv
        Icc res.1 res.2 ⊆ Icc (max a.1 g.1) b.1 ∧
        ∀ y, y ∈ Icc res.1 res.2 ↔ y ∈ Icc iv.1 iv.2 ∧
          ∀ v ∈ l, g.1 < v.1 → v.1 < y → rayHeightAt g.1 (y, m * y + c) v ≤ g.2 := by
      intro l
      induction l with
      | nil => intro iv _ hsub; exact ⟨hsub, fun y ↦ by simp⟩
      | cons v tl ih =>
        intro iv hmem hsub
        have hv_mem : v ∈ C.floor := hmem v (by simp)
        have htl_mem : ∀ w ∈ tl, w ∈ C.floor := fun w hw ↦ hmem w (List.mem_cons_of_mem v hw)
        simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
        by_cases hv : g.1 < v.1 ∧ v.1 < b.1
        · have hv_below : a.1 ≤ v.1 → v.2 < m * v.1 + c := by
            intro hva
            have h1 : C.xL < v.1 := lt_of_le_of_lt (C.mem_region_iff.mp hg).1 hv.1
            have h2 : v.1 < C.xR := lt_of_lt_of_le hv.2 hb_le_xR
            have hfc := C.floor_lt_ceil v.1 (by rw [← C.leftPt_eq_floor_head]; exact h1)
              (by rw [← C.rightPt_eq_floor_getLast]; exact h2)
            rw [← C.floorFun_mem hv_mem, ← ceilFun_eq_edge_line C hj hva hv.2.le]
            exact hfc
          set iv1 := if v.1 < a.1 then
              tightenLe iv.1 iv.2 (lineCrossDenom v g m) (lineCrossNum v g c)
            else if 0 < lineCrossDenom v g m then
              (iv.1, min iv.2 (lineCrossNum v g c / lineCrossDenom v g m))
            else iv
          have hstep : ∀ y, y ∈ Icc iv1.1 iv1.2 ↔
              y ∈ Icc iv.1 iv.2 ∧ (v.1 < y → rayHeightAt g.1 (y, m * y + c) v ≤ g.2) :=
            fun y ↦ floor_step_iff (x := y) hsub hv.1 hv_below
          have hsub1 : Icc iv1.1 iv1.2 ⊆ Icc (max a.1 g.1) b.1 :=
            fun y hy ↦ hsub ((hstep y).mp hy).1
          obtain ⟨hsub2, hiff2⟩ := ih iv1 htl_mem hsub1
          have hcond : (if g.1 < v.1 ∧ v.1 < b.1 then iv1 else iv) = iv1 := by simp [hv]
          refine ⟨by simpa only [hcond] using hsub2, fun y ↦ ?_⟩
          rw [hcond, hiff2 y, hstep y]
          constructor
          · rintro ⟨⟨hy, hvy⟩, htl⟩; exact ⟨hy, fun _ h2 ↦ hvy h2, htl⟩
          · rintro ⟨hy, hvy, htl⟩; exact ⟨⟨hy, fun h2 ↦ hvy hv.1 h2⟩, htl⟩
        · have hcond : (if g.1 < v.1 ∧ v.1 < b.1 then
              let A := lineCrossDenom v g m
              let B := lineCrossNum v g c
              if v.1 < a.1 then tightenLe iv.1 iv.2 A B
              else if 0 < A then (iv.1, min iv.2 (B / A))
              else iv
            else iv) = iv := by simp [hv]
          obtain ⟨hsub2, hiff2⟩ := ih iv htl_mem hsub
          refine ⟨by simpa [hcond] using hsub2, fun y ↦ ?_⟩
          rw [hcond, hiff2 y]
          constructor
          · rintro ⟨hy, htl⟩
            refine ⟨hy, fun h1 h2 ↦ ?_, htl⟩
            have hyb : y ≤ b.1 := (hsub hy).2
            exact absurd (lt_of_lt_of_le h2 hyb) (fun h ↦ hv ⟨h1, h⟩)
          · rintro ⟨hy, -, htl⟩; exact ⟨hy, htl⟩
    have hceil_fold : ∀ (l : List (ℝ × ℝ)) (iv : ℝ × ℝ),
        (∀ u ∈ l, u ∈ C.ceil) →
        Icc iv.1 iv.2 ⊆ Icc (max a.1 g.1) b.1 →
        let res := l.foldl (fun iv u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe iv.1 iv.2 A B
            else if A < 0 then (iv.1, min iv.2 a.1)
            else iv
          else iv) iv
        Icc res.1 res.2 ⊆ Icc (max a.1 g.1) b.1 ∧
        ∀ y, y ∈ Icc res.1 res.2 ↔ y ∈ Icc iv.1 iv.2 ∧
          ∀ u ∈ l, g.1 < u.1 → u.1 < y → g.2 ≤ rayHeightAt g.1 (y, m * y + c) u := by
      intro l
      induction l with
      | nil => intro iv _ hsub; exact ⟨hsub, fun y ↦ by simp⟩
      | cons u tl ih =>
        intro iv hmem hsub
        have hu_mem : u ∈ C.ceil := hmem u (by simp)
        have htl_mem : ∀ w ∈ tl, w ∈ C.ceil := fun w hw ↦ hmem w (List.mem_cons_of_mem u hw)
        simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
        by_cases hu : g.1 < u.1 ∧ u.1 < b.1
        · obtain ⟨k, hk, huk⟩ := List.getElem_of_mem hu_mem
          have hkj : k ≤ j := by
            by_contra hgt
            have hk_ge : j + 1 ≤ k := by omega
            have hle : b.1 ≤ u.1 := by
              rw [← huk]
              exact sorted_x_le_of_le C.ceil_sorted hj hk hk_ge
            linarith [hu.2]
          have hu_le_a : u.1 ≤ a.1 := by
            rw [← huk]
            exact sorted_x_le_of_le C.ceil_sorted hk (by omega) hkj
          have hu_eq_a : u.1 = a.1 → u.2 = a.2 := by
            intro heq'
            have h1 := C.ceilFun_mem hu_mem
            have h2 := C.ceilFun_mem (List.getElem_mem (show j < C.ceil.length by omega))
            rw [heq'] at h1
            exact h1.symm.trans h2
          set iv1 := if u.1 < a.1 then
              tightenGe iv.1 iv.2 (lineCrossDenom u g m) (lineCrossNum u g c)
            else if lineCrossDenom u g m < 0 then (iv.1, min iv.2 a.1) else iv
          have hstep : ∀ y, y ∈ Icc iv1.1 iv1.2 ↔
              y ∈ Icc iv.1 iv.2 ∧ (u.1 < y → g.2 ≤ rayHeightAt g.1 (y, m * y + c) u) :=
            fun y ↦ ceil_step_iff (x := y) hsub hu_le_a hu_eq_a
          have hsub1 : Icc iv1.1 iv1.2 ⊆ Icc (max a.1 g.1) b.1 :=
            fun y hy ↦ hsub ((hstep y).mp hy).1
          obtain ⟨hsub2, hiff2⟩ := ih iv1 htl_mem hsub1
          have hcond : (if g.1 < u.1 ∧ u.1 < b.1 then iv1 else iv) = iv1 := by simp [hu]
          refine ⟨by simpa only [hcond] using hsub2, fun y ↦ ?_⟩
          rw [hcond, hiff2 y, hstep y]
          constructor
          · rintro ⟨⟨hy, huy⟩, htl⟩; exact ⟨hy, fun _ h2 ↦ huy h2, htl⟩
          · rintro ⟨hy, huy, htl⟩; exact ⟨⟨hy, fun h2 ↦ huy hu.1 h2⟩, htl⟩
        · have hcond : (if g.1 < u.1 ∧ u.1 < b.1 then
              let A := lineCrossDenom u g m
              let B := lineCrossNum u g c
              if u.1 < a.1 then tightenGe iv.1 iv.2 A B
              else if A < 0 then (iv.1, min iv.2 a.1)
              else iv
            else iv) = iv := by simp [hu]
          obtain ⟨hsub2, hiff2⟩ := ih iv htl_mem hsub
          refine ⟨by simpa [hcond] using hsub2, fun y ↦ ?_⟩
          rw [hcond, hiff2 y]
          constructor
          · rintro ⟨hy, htl⟩
            refine ⟨hy, fun h1 h2 ↦ ?_, htl⟩
            have hyb : y ≤ b.1 := (hsub hy).2
            exact absurd (lt_of_lt_of_le h2 hyb) (fun h ↦ hu ⟨h1, h⟩)
          · rintro ⟨hy, -, htl⟩; exact ⟨hy, htl⟩
    obtain ⟨hsub1, hiff1⟩ := hfloor_fold C.floor (max a.1 g.1, b.1) (fun _ h ↦ h) Subset.rfl
    obtain ⟨-, hiff2⟩ := hceil_fold C.ceil _ (fun _ h ↦ h) hsub1
    dsimp only at hiff1 hiff2 ⊢
    rw [hiff2 x, hiff1 x]
    simp only [mem_Icc, max_le_iff]
    constructor
    · rintro ⟨⟨⟨⟨ha1, hg1⟩, hb1⟩, hfl⟩, hcl⟩
      refine ⟨⟨ha1, hb1⟩, ?_⟩
      have hqx : mkPlane x (C.ceilFun x) ∈ C.region :=
        C.mem_region_iff.mpr ⟨hxL_le_a.trans ha1, hb1.trans hb_le_xR,
          C.floorFun_le_ceilFun (hxL_le_a.trans ha1) (hb1.trans hb_le_xR), le_rfl⟩
      rcases eq_or_lt_of_le hg1 with heqg | hltg
      · exact halfSees_same_x hM (by rw [hreg]; exact hg) (by rw [hreg]; exact hqx) (by simp [heqg])
      · have hceq := ceilFun_eq_edge_line C hj ha1 hb1
        have hgr := C.mem_region_iff.mp hg
        simp only [mkPlane_zero, mkPlane_one] at hgr
        rw [halfSees_vertical_interval_iff C (xp := g.1) (y := g.2) (q := (x, C.ceilFun x))
          hgr.1 hgr.2.1 hqx hltg, visLowerBound_le_iff, le_visUpperBound_iff]
        refine ⟨⟨hgr.2.2.1, fun v hvf h1 h2 ↦ ?_⟩,
          ⟨hgr.2.2.2, fun u huc h1 h2 ↦ ?_⟩⟩
        · rw [hceq]; exact hfl v hvf h1 h2
        · rw [hceq]; exact hcl u huc h1 h2
    · rintro ⟨⟨ha1, hb1⟩, hsees⟩
      have hgx : g.1 ≤ x := by simpa using ((halfSees_iff _ _ _).mp hsees).2.2.1
      have hgr := C.mem_region_iff.mp hg
      simp only [mkPlane_zero, mkPlane_one] at hgr
      refine ⟨⟨⟨⟨ha1, hgx⟩, hb1⟩, ?_⟩, ?_⟩
      · intro v hvf h1 h2
        have hltg : g.1 < x := h1.trans h2
        have hqx : mkPlane x (C.ceilFun x) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hxL_le_a.trans ha1, hb1.trans hb_le_xR,
            C.floorFun_le_ceilFun (hxL_le_a.trans ha1) (hb1.trans hb_le_xR), le_rfl⟩
        have hv := (visLowerBound_le_iff C g.1 g.2 (x, C.ceilFun x)).mp
          ((halfSees_vertical_interval_iff C (xp := g.1) (y := g.2) (q := (x, C.ceilFun x))
            hgr.1 hgr.2.1 hqx hltg).mp hsees).1
        rw [← ceilFun_eq_edge_line C hj ha1 hb1]
        exact hv.2 v hvf h1 h2
      · intro u huc h1 h2
        have hltg : g.1 < x := h1.trans h2
        have hqx : mkPlane x (C.ceilFun x) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hxL_le_a.trans ha1, hb1.trans hb_le_xR,
            C.floorFun_le_ceilFun (hxL_le_a.trans ha1) (hb1.trans hb_le_xR), le_rfl⟩
        have hu := (le_visUpperBound_iff C g.1 g.2 (x, C.ceilFun x)).mp
          ((halfSees_vertical_interval_iff C (xp := g.1) (y := g.2) (q := (x, C.ceilFun x))
            hgr.1 hgr.2.1 hqx hltg).mp hsees).2
        rw [← ceilFun_eq_edge_line C hj ha1 hb1]
        exact hu.2 u huc h1 h2

/-- The ray-hit ceiling points `C(S)` from Section 2.1 (`main.tex:191`): intersections of rays
from guards `g ∈ S` through vertices `w ∈ C.floor ++ C.ceil` with ceiling edges `[a, b]`. -/
noncomputable def guardVertexRayHitsOnEdge (C : XMonotoneChains) (g a b : ℝ × ℝ) : List ℝ :=
  let m := edgeSlope a b
  let c := edgeIntercept a b
  (C.floor ++ C.ceil).map fun w ↦ lineCrossEdgeX w g m c

theorem guardEdgeInterval_endpoints_mem (C : XMonotoneChains) (g a b : ℝ × ℝ)
    (hle : (guardEdgeInterval C g a b).1 ≤ (guardEdgeInterval C g a b).2) :
    let iv := guardEdgeInterval C g a b
    let S_pts := [a.1, b.1, g.1] ++ guardVertexRayHitsOnEdge C g a b
    iv.1 ∈ S_pts ∧ iv.2 ∈ S_pts := by
  intro iv S_pts
  have htight_le : ∀ (lo hi A B : ℝ) (T : Set ℝ),
      lo ∈ T → hi ∈ T → B / A ∈ T →
      (tightenLe lo hi A B).1 ≤ (tightenLe lo hi A B).2 →
      (tightenLe lo hi A B).1 ∈ T ∧ (tightenLe lo hi A B).2 ∈ T := by
    intro lo hi A B T hlo hhi hBA hok
    unfold tightenLe at hok ⊢
    split_ifs at hok ⊢
    · exact ⟨hlo, by rcases min_choice hi (B / A) with h | h <;> rw [h] <;> assumption⟩
    · exact ⟨by rcases max_choice lo (B / A) with h | h <;> rw [h] <;> assumption, hhi⟩
    · exact ⟨hlo, hhi⟩
    · linarith
  have htight_ge : ∀ (lo hi A B : ℝ) (T : Set ℝ),
      lo ∈ T → hi ∈ T → B / A ∈ T →
      (tightenGe lo hi A B).1 ≤ (tightenGe lo hi A B).2 →
      (tightenGe lo hi A B).1 ∈ T ∧ (tightenGe lo hi A B).2 ∈ T := by
    intro lo hi A B T hlo hhi hBA hok
    have hdiv : (-B) / (-A) = B / A := neg_div_neg_eq B A
    exact htight_le lo hi (-A) (-B) T hlo hhi (hdiv ▸ hBA) hok
  have hmem_T : ∀ t : ℝ, t ∈ ({t | t ∈ S_pts} : Set ℝ) ↔ t ∈ S_pts := fun _ ↦ Iff.rfl
  dsimp only [iv] at hle ⊢
  unfold guardEdgeInterval at hle ⊢
  split_ifs at hle ⊢ with h1 h2
  · linarith
  · exact ⟨by simp [S_pts], by simp [S_pts]⟩
  · set m := edgeSlope a b
    set c := edgeIntercept a b
    set T : Set ℝ := {t | t ∈ S_pts}
    have haT : a.1 ∈ T := by simp [T, S_pts]
    have hbT : b.1 ∈ T := by simp [T, S_pts]
    have hgT : g.1 ∈ T := by simp [T, S_pts]
    have hmaxT : max a.1 g.1 ∈ T := by
      rcases max_choice a.1 g.1 with h | h <;> rw [h] <;> assumption
    have hfloor_step : ∀ (l : List (ℝ × ℝ)) (p : ℝ × ℝ),
        (∀ v ∈ l, v ∈ C.floor) → (p.1 ≤ p.2 → p.1 ∈ T ∧ p.2 ∈ T) →
        (l.foldl (fun p v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe p.1 p.2 A B
            else if 0 < A then (p.1, min p.2 (B / A))
            else p
          else p) p).1 ≤
        (l.foldl (fun p v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe p.1 p.2 A B
            else if 0 < A then (p.1, min p.2 (B / A))
            else p
          else p) p).2 →
        (l.foldl (fun p v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe p.1 p.2 A B
            else if 0 < A then (p.1, min p.2 (B / A))
            else p
          else p) p).1 ∈ T ∧
        (l.foldl (fun p v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe p.1 p.2 A B
            else if 0 < A then (p.1, min p.2 (B / A))
            else p
          else p) p).2 ∈ T := by
      intro l
      induction l with
      | nil => intro p _ hp h; exact hp h
      | cons v tl ih =>
        intro p hmem hp
        apply ih _ (fun w hw ↦ hmem w (List.mem_cons_of_mem v hw))
        intro hok
        dsimp only at hok ⊢
        split_ifs at hok ⊢ with hgv hva hA
        · have hvT : lineCrossNum v g c / lineCrossDenom v g m ∈ T := by
            simp only [T, S_pts, guardVertexRayHitsOnEdge, List.mem_append, List.mem_map]
            exact .inr ⟨v, .inl (hmem v (by simp)), rfl⟩
          have hp_le : p.1 ≤ p.2 := by
            have h2' := (mem_Icc_tightenLe_iff (x := (tightenLe p.1 p.2 (lineCrossDenom v g m)
              (lineCrossNum v g c)).1)).mp ⟨le_rfl, hok⟩
            linarith [h2'.1.1, h2'.1.2]
          exact htight_le p.1 p.2 _ _ T (hp hp_le).1 (hp hp_le).2 hvT hok
        · have hvT : lineCrossNum v g c / lineCrossDenom v g m ∈ T := by
            simp only [T, S_pts, guardVertexRayHitsOnEdge, List.mem_append, List.mem_map]
            exact .inr ⟨v, .inl (hmem v (by simp)), rfl⟩
          have hp_le : p.1 ≤ p.2 := hok.trans (min_le_left _ _)
          exact ⟨(hp hp_le).1, by
            rcases min_choice p.2 (lineCrossNum v g c / lineCrossDenom v g m) with h | h <;>
              rw [h]
            · exact (hp hp_le).2
            · exact hvT⟩
        · exact hp hok
        · exact hp hok
    have hceil_step : ∀ (l : List (ℝ × ℝ)) (p : ℝ × ℝ),
        (∀ u ∈ l, u ∈ C.ceil) → (p.1 ≤ p.2 → p.1 ∈ T ∧ p.2 ∈ T) →
        (l.foldl (fun p u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe p.1 p.2 A B
            else if A < 0 then (p.1, min p.2 a.1)
            else p
          else p) p).1 ≤
        (l.foldl (fun p u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe p.1 p.2 A B
            else if A < 0 then (p.1, min p.2 a.1)
            else p
          else p) p).2 →
        (l.foldl (fun p u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe p.1 p.2 A B
            else if A < 0 then (p.1, min p.2 a.1)
            else p
          else p) p).1 ∈ T ∧
        (l.foldl (fun p u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe p.1 p.2 A B
            else if A < 0 then (p.1, min p.2 a.1)
            else p
          else p) p).2 ∈ T := by
      intro l
      induction l with
      | nil => intro p _ hp h; exact hp h
      | cons u tl ih =>
        intro p hmem hp
        apply ih _ (fun w hw ↦ hmem w (List.mem_cons_of_mem u hw))
        intro hok
        dsimp only at hok ⊢
        split_ifs at hok ⊢ with hgu hua hA
        · have huT : lineCrossNum u g c / lineCrossDenom u g m ∈ T := by
            simp only [T, S_pts, guardVertexRayHitsOnEdge, List.mem_append, List.mem_map]
            exact .inr ⟨u, .inr (hmem u (by simp)), rfl⟩
          have hp_le : p.1 ≤ p.2 := by
            have h2' := (mem_Icc_tightenGe_iff (x := (tightenGe p.1 p.2 (lineCrossDenom u g m)
              (lineCrossNum u g c)).1)).mp ⟨le_rfl, hok⟩
            linarith [h2'.1.1, h2'.1.2]
          exact htight_ge p.1 p.2 _ _ T (hp hp_le).1 (hp hp_le).2 huT hok
        · have hp_le : p.1 ≤ p.2 := hok.trans (min_le_left _ _)
          exact ⟨(hp hp_le).1, by
            rcases min_choice p.2 a.1 with h | h <;> rw [h]
            · exact (hp hp_le).2
            · exact haT⟩
        · exact hp hok
        · exact hp hok
    exact hceil_step C.ceil _ (fun _ h ↦ h)
      (hfloor_step C.floor (max a.1 g.1, b.1) (fun _ h ↦ h) (fun _ ↦ ⟨hmaxT, hbT⟩)) hle

/-- Strict endpoint characterization of `guardEdgeInterval`: every non-trivial endpoint strictly
between `a.1` and `b.1` (and distinct from `g.1`) arises from a vertex `w` with `g.1 < w.1 < b.1`,
nonzero crossing denominator `lineCrossDenom w g m ≠ 0`, and `w.1 < a.1 ∨ w.1 < endpoint`. -/
theorem guardEdgeInterval_endpoints_strict (C : XMonotoneChains) {g : ℝ × ℝ}
    (hg : mkPlane g.1 g.2 ∈ C.region) {j : ℕ} (hj : j + 1 < C.ceil.length)
    (hle : (guardEdgeInterval C g C.ceil[j] C.ceil[j + 1]).1 ≤
      (guardEdgeInterval C g C.ceil[j] C.ceil[j + 1]).2) :
    let a := C.ceil[j]
    let b := C.ceil[j + 1]
    let m := edgeSlope a b
    let c := edgeIntercept a b
    let P : ℝ → Prop := fun t ↦
      t = a.1 ∨ t = b.1 ∨ t = g.1 ∨
      ∃ w ∈ C.floor ++ C.ceil, g.1 < w.1 ∧ w.1 < b.1 ∧ lineCrossDenom w g m ≠ 0 ∧
        t = lineCrossEdgeX w g m c ∧ (w.1 < a.1 ∨ w.1 < t)
    P (guardEdgeInterval C g a b).1 ∧ P (guardEdgeInterval C g a b).2 := by
  intro a b m c P
  have hb_le_xR : b.1 ≤ C.xR := by
    have h1 : b.1 ≤ C.ceil[C.ceil.length - 1].1 :=
      sorted_x_le_of_le C.ceil_sorted hj (by omega) (by omega)
    rwa [C.ceil_getElem_last_eq_rightPt] at h1
  have hgxL : C.xL ≤ g.1 := by simpa using (C.mem_region_iff.mp hg).1
  have htight_le : ∀ (lo hi A B : ℝ),
      P lo → P hi → (A ≠ 0 → P (B / A)) →
      (tightenLe lo hi A B).1 ≤ (tightenLe lo hi A B).2 →
      P (tightenLe lo hi A B).1 ∧ P (tightenLe lo hi A B).2 := by
    intro lo hi A B hlo hhi hBA hok
    unfold tightenLe at hok ⊢
    split_ifs at hok ⊢ with hpos hneg
    · refine ⟨hlo, ?_⟩
      rcases min_choice hi (B / A) with h | h <;> rw [h]
      · exact hhi
      · exact hBA hpos.ne'
    · refine ⟨?_, hhi⟩
      rcases max_choice lo (B / A) with h | h <;> rw [h]
      · exact hlo
      · exact hBA hneg.ne
    · exact ⟨hlo, hhi⟩
    · linarith
  have htight_ge : ∀ (lo hi A B : ℝ),
      P lo → P hi → (A ≠ 0 → P (B / A)) →
      (tightenGe lo hi A B).1 ≤ (tightenGe lo hi A B).2 →
      P (tightenGe lo hi A B).1 ∧ P (tightenGe lo hi A B).2 := by
    intro lo hi A B hlo hhi hBA hok
    have hdiv : (-B) / (-A) = B / A := neg_div_neg_eq B A
    exact htight_le lo hi (-A) (-B) hlo hhi
      (fun hne ↦ hdiv ▸ hBA (neg_ne_zero.mp hne)) hok
  unfold guardEdgeInterval at hle ⊢
  split_ifs at hle ⊢ with h1 h2
  · linarith
  · exact ⟨.inr (.inl rfl), .inr (.inl rfl)⟩
  · have haP : P a.1 := .inl rfl
    have hbP : P b.1 := .inr (.inl rfl)
    have hgP : P g.1 := .inr (.inr (.inl rfl))
    have hmaxP : P (max a.1 g.1) := by
      rcases max_choice a.1 g.1 with h | h <;> rw [h] <;> assumption
    have hfloor_step : ∀ (l : List (ℝ × ℝ)) (p : ℝ × ℝ),
        (∀ v ∈ l, v ∈ C.floor) → (p.1 ≤ p.2 → P p.1 ∧ P p.2) →
        let res := l.foldl (fun p v ↦
          if g.1 < v.1 ∧ v.1 < b.1 then
            let A := lineCrossDenom v g m
            let B := lineCrossNum v g c
            if v.1 < a.1 then tightenLe p.1 p.2 A B
            else if 0 < A then (p.1, min p.2 (B / A))
            else p
          else p) p
        res.1 ≤ res.2 → P res.1 ∧ P res.2 := by
      intro l
      induction l with
      | nil => intro p _ hp _ h; exact hp h
      | cons v tl ih =>
        intro p hmem hp
        apply ih _ (fun w hw ↦ hmem w (List.mem_cons_of_mem v hw))
        intro hok
        dsimp only at hok ⊢
        split_ifs at hok ⊢ with hgv hva hA
        · have hp_le : p.1 ≤ p.2 := by
            have h2' := (mem_Icc_tightenLe_iff (x := (tightenLe p.1 p.2 (lineCrossDenom v g m)
              (lineCrossNum v g c)).1)).mp ⟨le_rfl, hok⟩
            linarith [h2'.1.1, h2'.1.2]
          refine htight_le p.1 p.2 _ _ (hp hp_le).1 (hp hp_le).2 (fun hne ↦ ?_) hok
          exact .inr (.inr (.inr ⟨v, List.mem_append_left _ (hmem v (by simp)),
            hgv.1, hgv.2, hne, rfl, .inl hva⟩))
        · have hp_le : p.1 ≤ p.2 := hok.trans (min_le_left _ _)
          have hv_lt_x : v.1 < lineCrossNum v g c / lineCrossDenom v g m := by
            have hvf := hmem v (by simp)
            have hv1 : C.xL < v.1 := lt_of_le_of_lt hgxL hgv.1
            have hv2 : v.1 < C.xR := lt_of_lt_of_le hgv.2 hb_le_xR
            have hfc := C.floor_lt_ceil v.1 (by rw [← C.leftPt_eq_floor_head]; exact hv1)
              (by rw [← C.rightPt_eq_floor_getLast]; exact hv2)
            have hceil_v : C.ceilFun v.1 = m * v.1 + c :=
              ceilFun_eq_edge_line C hj (le_of_not_gt hva) hgv.2.le
            have hfl_v : v.2 = C.floorFun v.1 := (C.floorFun_mem hvf).symm
            have heval := lineCross_eval_at_first v g m c
            have hneg : (v.2 - (m * v.1 + c)) * (v.1 - g.1) < 0 :=
              mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hgv.1)
            exact (lt_div_iff₀ hA).mpr (by linarith)
          refine ⟨(hp hp_le).1, ?_⟩
          rcases min_choice p.2 (lineCrossNum v g c / lineCrossDenom v g m) with h | h <;> rw [h]
          · exact (hp hp_le).2
          · exact .inr (.inr (.inr ⟨v, List.mem_append_left _ (hmem v (by simp)),
              hgv.1, hgv.2, hA.ne', rfl, .inr hv_lt_x⟩))
        · exact hp hok
        · exact hp hok
    have hceil_step : ∀ (l : List (ℝ × ℝ)) (p : ℝ × ℝ),
        (∀ u ∈ l, u ∈ C.ceil) → (p.1 ≤ p.2 → P p.1 ∧ P p.2) →
        let res := l.foldl (fun p u ↦
          if g.1 < u.1 ∧ u.1 < b.1 then
            let A := lineCrossDenom u g m
            let B := lineCrossNum u g c
            if u.1 < a.1 then tightenGe p.1 p.2 A B
            else if A < 0 then (p.1, min p.2 a.1)
            else p
          else p) p
        res.1 ≤ res.2 → P res.1 ∧ P res.2 := by
      intro l
      induction l with
      | nil => intro p _ hp _ h; exact hp h
      | cons u tl ih =>
        intro p hmem hp
        apply ih _ (fun w hw ↦ hmem w (List.mem_cons_of_mem u hw))
        intro hok
        dsimp only at hok ⊢
        split_ifs at hok ⊢ with hgu hua hA
        · have hp_le : p.1 ≤ p.2 := by
            have h2' := (mem_Icc_tightenGe_iff (x := (tightenGe p.1 p.2 (lineCrossDenom u g m)
              (lineCrossNum u g c)).1)).mp ⟨le_rfl, hok⟩
            linarith [h2'.1.1, h2'.1.2]
          refine htight_ge p.1 p.2 _ _ (hp hp_le).1 (hp hp_le).2 (fun hne ↦ ?_) hok
          exact .inr (.inr (.inr ⟨u, List.mem_append_right _ (hmem u (by simp)),
            hgu.1, hgu.2, hne, rfl, .inl hua⟩))
        · have hp_le : p.1 ≤ p.2 := hok.trans (min_le_left _ _)
          refine ⟨(hp hp_le).1, ?_⟩
          rcases min_choice p.2 a.1 with h | h <;> rw [h]
          · exact (hp hp_le).2
          · exact haP
        · exact hp hok
        · exact hp hok
    exact hceil_step C.ceil _ (fun _ h ↦ h)
      (hfloor_step C.floor (max a.1 g.1, b.1) (fun _ h ↦ h) (fun _ ↦ ⟨hmaxP, hbP⟩)) hle

/-! ### Rightmost Contiguously Guarded Ceiling Point -/

/-- One pass of extending `cur` across any interval in `ivs` containing `cur`. -/
@[expose] noncomputable def advanceOnce (ivs : List (ℝ × ℝ)) (cur : ℝ) : ℝ :=
  ivs.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) cur

/-- Fixed-point contiguous reach from `cur` across a list of closed intervals `ivs`. -/
@[expose] noncomputable def advanceAlongIntervals (cur : ℝ) (ivs : List (ℝ × ℝ)) : ℝ :=
  (advanceOnce ivs)^[ivs.length] cur

theorem advanceOnce_eq (ivs : List (ℝ × ℝ)) (cur : ℝ) :
    advanceOnce ivs cur =
      ivs.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) cur := rfl

theorem advanceAlongIntervals_eq (cur : ℝ) (ivs : List (ℝ × ℝ)) :
    advanceAlongIntervals cur ivs = (advanceOnce ivs)^[ivs.length] cur := rfl

private theorem advanceOnce_le_self_or_gt (ivs : List (ℝ × ℝ)) (cur : ℝ) :
    cur ≤ advanceOnce ivs cur ∧
    (∀ x, cur < x → x ≤ advanceOnce ivs cur → ∃ iv ∈ ivs, x ∈ Icc iv.1 iv.2) ∧
    (∀ iv ∈ ivs, iv.1 ≤ cur → cur < iv.2 → cur < advanceOnce ivs cur) := by
  have hfold : ∀ (l : List (ℝ × ℝ)) (c : ℝ),
      let r := l.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) c
      c ≤ r ∧
      (∀ x, c < x → x ≤ r → ∃ iv ∈ l, x ∈ Icc iv.1 iv.2) ∧
      (∀ iv ∈ l, iv.1 ≤ c → c < iv.2 → c < r) := by
    intro l
    induction l with
    | nil => intro c; exact ⟨le_rfl, fun x h1 h2 ↦ by simp only [List.foldl_nil] at h2; linarith,
        fun _ h ↦ by simp at h⟩
    | cons iv tl ih =>
      intro c
      simp only [List.foldl_cons, List.mem_cons]
      set c1 := if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c
      have hc_le : c ≤ c1 := by
        dsimp only [c1]; split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      obtain ⟨h1, h2, h3⟩ := ih c1
      refine ⟨hc_le.trans h1, fun x hcx hxr ↦ ?_, fun w hw hw1 hw2 ↦ ?_⟩
      · by_cases hxc1 : x ≤ c1
        · dsimp only [c1] at hxc1
          split_ifs at hxc1 with hcond
          · refine ⟨iv, .inl rfl, hcond.1.trans hcx.le, ?_⟩
            rw [max_eq_right hcond.2.le] at hxc1
            exact hxc1
          · linarith
        · obtain ⟨w, hwtl, hxw⟩ := h2 x (lt_of_not_ge hxc1) hxr
          exact ⟨w, .inr hwtl, hxw⟩
      · rcases hw with rfl | hwtl
        · have hc1_eq : c1 = w.2 := by
            dsimp only [c1]
            simp only [hw1, hw2, and_self, ↓reduceIte, max_eq_right hw2.le]
          exact lt_of_lt_of_le (hc1_eq ▸ hw2) h1
        · rcases eq_or_lt_of_le hc_le with heq | hlt
          · exact heq ▸ h3 w hwtl (heq ▸ hw1) (heq ▸ hw2)
          · exact lt_of_lt_of_le hlt h1
  exact hfold ivs cur

private theorem advanceOnce_count_strict {ivs : List (ℝ × ℝ)} {cur : ℝ}
    (hlt : cur < advanceOnce ivs cur) :
    (ivs.countP fun iv ↦ decide (advanceOnce ivs cur < iv.2)) <
      (ivs.countP fun iv ↦ decide (cur < iv.2)) := by
  have hmem : ∃ iv ∈ ivs, cur < iv.2 ∧ iv.2 ≤ advanceOnce ivs cur := by
    have hfold : ∀ (l : List (ℝ × ℝ)) (c : ℝ),
        c < l.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) c →
        ∃ iv ∈ l, c < iv.2 ∧
          iv.2 ≤ l.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) c := by
      intro l
      induction l with
      | nil => intro c h; rw [List.foldl_nil] at h; linarith
      | cons iv tl ih =>
        intro c h
        rw [List.foldl_cons] at h ⊢
        set c1 := if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c
        have hc1_le := (advanceOnce_le_self_or_gt tl c1).1
        by_cases hcond : iv.1 ≤ c ∧ c < iv.2
        · have hc1_eq : c1 = iv.2 := by
            dsimp only [c1]; simp only [hcond, and_self, ↓reduceIte, max_eq_right hcond.2.le]
          exact ⟨iv, by simp, hcond.2, hc1_eq ▸ hc1_le⟩
        · have hc1_eq : c1 = c := by dsimp only [c1]; simp only [hcond, ↓reduceIte]
          change c < tl.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) c1 at h
          rw [hc1_eq] at h
          obtain ⟨w, hwtl, hw1, hw2⟩ := ih c h
          exact ⟨w, List.mem_cons_of_mem iv hwtl, hw1, hc1_eq ▸ hw2⟩
    exact hfold ivs cur hlt
  obtain ⟨w, hwm, hw1, hw2⟩ := hmem
  have hle_count : ∀ (l : List (ℝ × ℝ)),
      (l.countP fun iv ↦ decide (advanceOnce ivs cur < iv.2)) ≤
        (l.countP fun iv ↦ decide (cur < iv.2)) := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.countP_cons]
      by_cases h1 : advanceOnce ivs cur < a.2
      · have h2 : cur < a.2 := hlt.trans h1
        simp only [h1, h2, decide_true, ↓reduceIte]; omega
      · by_cases h2 : cur < a.2
        · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hstrict : ∀ (l : List (ℝ × ℝ)), w ∈ l →
      (l.countP fun iv ↦ decide (advanceOnce ivs cur < iv.2)) <
        (l.countP fun iv ↦ decide (cur < iv.2)) := by
    intro l hwl
    induction l with
    | nil => simp at hwl
    | cons a tl ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hwl with rfl | hwtl
      · have h1 : ¬ advanceOnce ivs cur < w.2 := not_lt.mpr hw2
        simp only [h1, hw1, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
        have := hle_count tl; omega
      · have hih := ih hwtl
        by_cases h1 : advanceOnce ivs cur < a.2
        · have h2 : cur < a.2 := hlt.trans h1
          simp only [h1, h2, decide_true, ↓reduceIte]; omega
        · by_cases h2 : cur < a.2
          · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  exact hstrict ivs hwm

theorem advanceAlongIntervals_spec (cur : ℝ) (ivs : List (ℝ × ℝ)) :
    let res := advanceAlongIntervals cur ivs
    cur ≤ res ∧
    (∀ x, cur < x → x ≤ res → ∃ iv ∈ ivs, x ∈ Icc iv.1 iv.2) ∧
    (∀ iv ∈ ivs, ¬ (iv.1 ≤ res ∧ res < iv.2)) ∧
    (res = cur ∨ ∃ iv ∈ ivs, res = iv.2) := by
  intro res
  have hstep_le : ∀ k, (advanceOnce ivs)^[k] cur ≤ (advanceOnce ivs)^[k + 1] cur := fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact (advanceOnce_le_self_or_gt ivs _).1
  have hmono : ∀ k, cur ≤ (advanceOnce ivs)^[k] cur := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep_le k)
  have hcov : ∀ k x, cur < x → x ≤ (advanceOnce ivs)^[k] cur → ∃ iv ∈ ivs, x ∈ Icc iv.1 iv.2 := by
    intro k
    induction k with
    | zero => intro x h1 h2; simp at h2; linarith
    | succ k ih =>
      intro x h1 h2
      rw [Function.iterate_succ_apply'] at h2
      by_cases hk : x ≤ (advanceOnce ivs)^[k] cur
      · exact ih x h1 hk
      · exact (advanceOnce_le_self_or_gt ivs _).2.1 x (lt_of_not_ge hk) h2
  have hmem_end : ∀ k, (advanceOnce ivs)^[k] cur = cur ∨
      ∃ iv ∈ ivs, (advanceOnce ivs)^[k] cur = iv.2 := by
    intro k
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hfold_end : ∀ (l : List (ℝ × ℝ)) (c : ℝ),
          let r := l.foldl (fun c iv ↦ if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c) c
          r = c ∨ ∃ iv ∈ l, r = iv.2 := by
        intro l
        induction l with
        | nil => intro c; exact .inl rfl
        | cons iv tl ihtl =>
          intro c
          simp only [List.foldl_cons]
          set c1 := if iv.1 ≤ c ∧ c < iv.2 then max c iv.2 else c
          rcases ihtl c1 with h | ⟨w, hwtl, hw⟩
          · by_cases hcond : iv.1 ≤ c ∧ c < iv.2
            · have hc1_eq : c1 = iv.2 := by
                dsimp only [c1]; simp only [hcond, and_self, ↓reduceIte, max_eq_right hcond.2.le]
              exact .inr ⟨iv, by simp, h.trans hc1_eq⟩
            · have hc1_eq : c1 = c := by dsimp only [c1]; simp only [hcond, ↓reduceIte]
              exact .inl (h.trans hc1_eq)
          · exact .inr ⟨w, List.mem_cons_of_mem iv hwtl, hw⟩
      rcases hfold_end ivs ((advanceOnce ivs)^[k] cur) with h | h
      · change advanceOnce ivs ((advanceOnce ivs)^[k] cur) = (advanceOnce ivs)^[k] cur at h
        rw [h]; exact ih
      · exact .inr h
  have hfix : advanceOnce ivs res = res := by
    by_contra hne
    have hlt_all : ∀ k ≤ ivs.length,
        (advanceOnce ivs)^[k] cur < (advanceOnce ivs)^[k + 1] cur := by
      intro k hk
      by_contra hnot
      have heq : (advanceOnce ivs)^[k + 1] cur = (advanceOnce ivs)^[k] cur :=
        le_antisymm (le_of_not_gt hnot) (hstep_le k)
      have hconst : ∀ d, (advanceOnce ivs)^[k + d] cur = (advanceOnce ivs)^[k] cur := by
        intro d; induction d with
        | zero => simp
        | succ d ihd =>
          rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ihd]
          rwa [Function.iterate_succ_apply'] at heq
      have h1 := hconst (ivs.length - k)
      rw [show k + (ivs.length - k) = ivs.length by omega] at h1
      have h2 := hconst (ivs.length - k + 1)
      rw [show k + (ivs.length - k + 1) = ivs.length + 1 by omega,
        Function.iterate_succ_apply'] at h2
      exact hne (h2.trans h1.symm)
    have hcount_drop : ∀ k ≤ ivs.length + 1,
        (ivs.countP fun iv ↦ decide ((advanceOnce ivs)^[k] cur < iv.2)) + k ≤
          (ivs.countP fun iv ↦ decide (cur < iv.2)) := by
      intro k hk
      induction k with
      | zero => simp only [Function.iterate_zero, id_eq, add_zero]; exact le_rfl
      | succ k ih =>
        have hlt_k : (advanceOnce ivs)^[k] cur < advanceOnce ivs ((advanceOnce ivs)^[k] cur) := by
          have := hlt_all k (by omega)
          rwa [Function.iterate_succ_apply'] at this
        have hstep := advanceOnce_count_strict hlt_k
        rw [← Function.iterate_succ_apply' (advanceOnce ivs) k cur, Nat.succ_eq_add_one] at hstep
        have := ih (by omega)
        omega
    have hbd := hcount_drop (ivs.length + 1) le_rfl
    have hle_len := List.countP_le_length (l := ivs) (p := fun iv ↦ decide (cur < iv.2))
    omega
  refine ⟨hmono ivs.length, hcov ivs.length, fun iv hiv ⟨h1, h2⟩ ↦ ?_, hmem_end ivs.length⟩
  have hgt := (advanceOnce_le_self_or_gt ivs res).2.2 iv hiv h1 h2
  linarith

/-- Rightmost ceiling `x`-coordinate such that every ceiling point in `[C.xL, x]` is seen by some
guard in `S`. -/
@[expose] noncomputable def rightmostContigSeen (C : XMonotoneChains) (S : List (ℝ × ℝ)) : ℝ :=
  (ceilEdges C).foldl (fun cur e ↦
    if cur < e.1.1 then cur
    else advanceAlongIntervals cur (S.map fun g ↦ guardEdgeInterval C g e.1 e.2)) C.xL

theorem rightmostContigSeen_eq (C : XMonotoneChains) (S : List (ℝ × ℝ)) :
    rightmostContigSeen C S =
      (ceilEdges C).foldl (fun cur e ↦
        if cur < e.1.1 then cur
        else advanceAlongIntervals cur (S.map fun g ↦ guardEdgeInterval C g e.1 e.2)) C.xL := rfl

/-- Full specification of `rightmostContigSeen`: when `S ⊆ C.region` contains `C.leftPt`, every
ceiling point up to `xp := rightmostContigSeen C S` is guarded, and if `xp < C.xR`, there is a
strictly positive open gap `(xp, x_gap)` immediately to the right of `xp` completely unseen by
`S`. -/
theorem rightmostContigSeen_spec (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S) :
    let xp := rightmostContigSeen C S
    C.xL ≤ xp ∧ xp ≤ C.xR ∧
    (∀ x ∈ Icc C.xL xp, ∃ g ∈ S,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) ∧
    (xp < C.xR → ∃ x_gap, xp < x_gap ∧ x_gap ≤ C.xR ∧
      ∀ x ∈ Ioo xp x_gap, ∀ g ∈ S,
        ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) := by
  intro xp
  have hM := C.toSimplePolygon_isXMonotone
  have hreg := C.polygonRegion_toSimplePolygon
  have hc := C.ceil_two_le
  have hpref : ∀ (k : ℕ) (hk : k ≤ C.ceil.length - 1),
      let cur := ((ceilEdges C).take k).foldl (fun cur e ↦
        if cur < e.1.1 then cur
        else advanceAlongIntervals cur (S.map fun g ↦ guardEdgeInterval C g e.1 e.2)) C.xL
      C.xL ≤ cur ∧ cur ≤ (C.ceil[k]'(by omega)).1 ∧
      (∀ x ∈ Icc C.xL cur, ∃ g ∈ S,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) ∧
      (cur < (C.ceil[k]'(by omega)).1 → ∃ x_gap, cur < x_gap ∧ x_gap ≤ (C.ceil[k]'(by omega)).1 ∧
        ∀ x ∈ Ioo cur x_gap, ∀ g ∈ S,
          ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (C.ceil[0]'(by omega)).1 = C.xL := congrArg Prod.fst C.ceil_getElem_zero_eq_leftPt
      refine ⟨le_rfl, h0.symm.le, fun x hx ↦ ?_,
        fun hlt ↦ by simp only [List.take_zero, List.foldl_nil] at hlt; linarith⟩
      have hxeq : x = C.xL := le_antisymm hx.2 hx.1
      refine ⟨C.leftPt, hL, ?_⟩
      rw [hxeq, C.ceilFun_xL]
      exact halfSees_self (by rw [hreg]; exact hS C.leftPt hL)
    | succ k ih =>
      intro hk
      have htake : (ceilEdges C).take (k + 1) =
          (ceilEdges C).take k ++ [(C.ceil[k], C.ceil[k + 1])] := by
        have hklt : k < (ceilEdges C).length := by rw [length_ceilEdges C]; omega
        rw [List.take_succ_eq_append_getElem hklt, ceilEdges_getElem C (by omega)]
      obtain ⟨h1, h2, hcov, hgap⟩ := ih (by omega)
      set prev := ((ceilEdges C).take k).foldl (fun cur e ↦
        if cur < e.1.1 then cur
        else advanceAlongIntervals cur (S.map fun g ↦ guardEdgeInterval C g e.1 e.2)) C.xL
      have hstep_eq : ((ceilEdges C).take (k + 1)).foldl (fun cur e ↦
          if cur < e.1.1 then cur
          else advanceAlongIntervals cur (S.map fun g ↦ guardEdgeInterval C g e.1 e.2)) C.xL =
          if prev < C.ceil[k].1 then prev
          else advanceAlongIntervals prev
            (S.map fun g ↦ guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]) := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hstep_eq]
      have hlt_edge : C.ceil[k].1 < C.ceil[k + 1].1 :=
        pairwise_lt_getElem C.ceil_sorted (by omega) (by omega) (by omega)
      by_cases hprev : prev < C.ceil[k].1
      · simp only [hprev, ↓reduceIte]
        refine ⟨h1, h2.trans hlt_edge.le, hcov, fun _ ↦ ?_⟩
        obtain ⟨xg, hxg1, hxg2, hxg3⟩ := hgap hprev
        exact ⟨xg, hxg1, hxg2.trans hlt_edge.le, hxg3⟩
      · simp only [hprev, ↓reduceIte]
        have hprev_eq : prev = C.ceil[k].1 := le_antisymm h2 (le_of_not_gt hprev)
        set ivs := S.map fun g ↦ guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]
        obtain ⟨ha1, ha2, ha3, ha4⟩ := advanceAlongIntervals_spec prev ivs
        set nxt := advanceAlongIntervals prev ivs
        have hnxt_le : nxt ≤ C.ceil[k + 1].1 := by
          rcases ha4 with h | ⟨iv, hiv, hne⟩
          · rw [h]; exact h2.trans hlt_edge.le
          · obtain ⟨g, hgS, rfl⟩ := List.mem_map.mp hiv
            rcases le_or_gt (guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]).1
                (guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]).2 with hle | hgt
            · have hmem := (mem_guardEdgeInterval_iff C (hS g hgS) (by omega)).mp ⟨hle, le_rfl⟩
              rw [hne]; exact hmem.1.2
            · by_cases hprev_lt : prev < nxt
              · obtain ⟨w, hw, hwm⟩ := ha2 nxt hprev_lt le_rfl
                obtain ⟨g', hg'S, rfl⟩ := List.mem_map.mp hw
                exact ((mem_guardEdgeInterval_iff C (hS g' hg'S) (by omega)).mp hwm).1.2
              · have : nxt = prev := le_antisymm (le_of_not_gt hprev_lt) ha1
                rw [this]; exact h2.trans hlt_edge.le
        refine ⟨h1.trans ha1, hnxt_le, fun x hx ↦ ?_, fun hlt_nxt ↦ ?_⟩
        · by_cases hxp : x ≤ prev
          · exact hcov x ⟨hx.1, hxp⟩
          · obtain ⟨iv, hiv, hxiv⟩ := ha2 x (lt_of_not_ge hxp) hx.2
            obtain ⟨g, hgS, rfl⟩ := List.mem_map.mp hiv
            exact ⟨g, hgS, ((mem_guardEdgeInterval_iff C (hS g hgS) (by omega)).mp hxiv).2⟩
        · let starts := (ivs.filter fun iv ↦ decide (nxt < iv.1 ∧ iv.1 ≤ iv.2)).map Prod.fst
          let xg := starts.foldl min C.ceil[k + 1].1
          have hxg_gt : nxt < xg := by
            have hfold : ∀ (l : List ℝ) (acc : ℝ), nxt < acc → (∀ y ∈ l, nxt < y) →
                nxt < l.foldl min acc := by
              intro l
              induction l with
              | nil => intro acc ha _; exact ha
              | cons y tl ihtl =>
                intro acc ha hyl
                exact ihtl (min acc y) (lt_min ha (hyl y (by simp)))
                  (fun z hz ↦ hyl z (List.mem_cons_of_mem y hz))
            refine hfold starts C.ceil[k + 1].1 hlt_nxt fun y hy ↦ ?_
            obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hy
            exact (of_decide_eq_true (List.mem_filter.mp hiv).2).1
          have hxg_le : xg ≤ C.ceil[k + 1].1 := by
            have hfold : ∀ (l : List ℝ) (acc : ℝ), l.foldl min acc ≤ acc := by
              intro l
              induction l with
              | nil => intro acc; exact le_rfl
              | cons y tl ihtl => intro acc; exact (ihtl (min acc y)).trans (min_le_left _ _)
            exact hfold starts C.ceil[k + 1].1
          have hxg_le_start : ∀ iv ∈ ivs, nxt < iv.1 → iv.1 ≤ iv.2 → xg ≤ iv.1 := by
            intro iv hiv h1' h2'
            have hmem_s : iv.1 ∈ starts :=
              List.mem_map.mpr ⟨iv, List.mem_filter.mpr ⟨hiv, decide_eq_true ⟨h1', h2'⟩⟩, rfl⟩
            have hfold : ∀ (l : List ℝ) (acc : ℝ), ∀ y ∈ l, l.foldl min acc ≤ y := by
              intro l
              induction l with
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
            exact hfold starts C.ceil[k + 1].1 iv.1 hmem_s
          refine ⟨xg, hxg_gt, hxg_le, fun x ⟨hx1, hx2⟩ g hgS hsees ↦ ?_⟩
          have hx_edge : x ∈ Icc C.ceil[k].1 C.ceil[k + 1].1 :=
            ⟨hprev_eq ▸ ha1.trans hx1.le, hx2.le.trans hxg_le⟩
          have hxiv : x ∈ Icc (guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]).1
              (guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]).2 :=
            (mem_guardEdgeInterval_iff C (hS g hgS) (by omega)).mpr ⟨hx_edge, hsees⟩
          set iv := guardEdgeInterval C g C.ceil[k] C.ceil[k + 1]
          have hiv_mem : iv ∈ ivs := List.mem_map.mpr ⟨g, hgS, rfl⟩
          have hnot_straddle := ha3 iv hiv_mem
          by_cases hle1 : iv.1 ≤ nxt
          · have hle2 : iv.2 ≤ nxt := le_of_not_gt (fun h ↦ hnot_straddle ⟨hle1, h⟩)
            linarith [hxiv.2]
          · have hlt1 : nxt < iv.1 := lt_of_not_ge hle1
            have hxg_iv : xg ≤ iv.1 := hxg_le_start iv hiv_mem hlt1 (hxiv.1.trans hxiv.2)
            linarith [hxiv.1]
  have hlast := hpref (C.ceil.length - 1) le_rfl
  have htake_all : (ceilEdges C).take (C.ceil.length - 1) = ceilEdges C :=
    List.take_of_length_le (by rw [length_ceilEdges C])
  have hlast_x : (C.ceil[C.ceil.length - 1]'(by omega)).1 = C.xR :=
    congrArg Prod.fst C.ceil_getElem_last_eq_rightPt
  simpa only [xp, rightmostContigSeen, htake_all, hlast_x] using hlast

theorem rightmostContigSeen_eq_xR_iff (C : XMonotoneChains) {S : List (ℝ × ℝ)}
    (hS : ∀ g ∈ S, mkPlane g.1 g.2 ∈ C.region) (hL : C.leftPt ∈ S) :
    rightmostContigSeen C S = C.xR ↔
      ∀ x ∈ Icc C.xL C.xR, ∃ g ∈ S,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
  obtain ⟨h1, h2, hcov, hgap⟩ := rightmostContigSeen_spec C hS hL
  constructor
  · intro heq x hx
    rw [← heq] at hx
    exact hcov x hx
  · intro hall
    by_contra hne
    obtain ⟨xg, hxg1, hxg2, hno⟩ := hgap (lt_of_le_of_ne h2 hne)
    set xm := (rightmostContigSeen C S + xg) / 2
    obtain ⟨g, hgS, hsees⟩ := hall xm ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
    exact hno xm ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩ g hgS hsees

end Papers.arxiv_2204_13143
