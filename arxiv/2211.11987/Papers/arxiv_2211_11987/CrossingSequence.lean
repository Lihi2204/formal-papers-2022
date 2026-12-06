module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrè van Renssen, Yuan Sha, Yucheng Sun,
   Sampson Wong, "The Tight Spanning Ratio of the Rectangle Delaunay Triangulation",
   arXiv:2211.11987v1, https://arxiv.org/abs/2211.11987. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11987.Defs

import Mathlib.Tactic.Linarith

/-!
# Crossing Triangle Sequence and Section 3 Predicates

This module defines the sequence of empty-homothet triangles `T₁, …, T_k` intersecting segment
`uv` (with associated homothets `R₁, …, R_k` and upper/lower vertices `h₀, …, h_k`, `l₀, …, l_k`),
together with the Section 3 predicates for inductive rectangles, potential, maximal high/low
paths, and side-classified edges (`main.tex:111-140, 212-217`).

The constructive existence proof `exists_crossingSequence` lives in `CrossingSweep.lean`.

## Main definitions

* `IsWNEdge`, `IsWSEdge`, `IsNEEdge`, `IsSEEdge` (`main.tex:120`).
* `CrossingSequence`: empty-homothet sequence `R₁, …, R_k` crossing `uv` (`main.tex:111-120`).
* `CrossingSequence.IsInductive`, `CrossingSequence.inductivePoint` (`main.tex:134-136`).
* `CrossingSequence.HasPotential` (`main.tex:138-140`).
* `CrossingSequence.IsMaximalHighPath`, `CrossingSequence.IsMaximalLowPath` (`main.tex:212-217`).
-/

public section

namespace Papers.arxiv_2211_11987

/-! ### Side-Classified Edges -/

/-- A WN edge in `H`: first endpoint on W side, second on N side (`main.tex:120`). -/
@[expose] public def IsWNEdge {L : ℝ} (H : Homothet L) (p q : Point2D) : Prop :=
  p ∈ H.sideW ∧ q ∈ H.sideN

/-- A WS edge in `H`: first endpoint on W side, second on S side (`main.tex:120`). -/
@[expose] public def IsWSEdge {L : ℝ} (H : Homothet L) (p q : Point2D) : Prop :=
  p ∈ H.sideW ∧ q ∈ H.sideS

/-- An NE edge in `H`: first endpoint on N side, second on E side (`main.tex:120`). -/
@[expose] public def IsNEEdge {L : ℝ} (H : Homothet L) (p q : Point2D) : Prop :=
  p ∈ H.sideN ∧ q ∈ H.sideE

/-- An SE edge in `H`: first endpoint on S side, second on E side (`main.tex:120`). -/
@[expose] public def IsSEEdge {L : ℝ} (H : Homothet L) (p q : Point2D) : Prop :=
  p ∈ H.sideS ∧ q ∈ H.sideE

/-! ### Crossing Triangle Sequence Structure -/

/-- The sequence of empty-homothet triangles `T₁, …, T_k` (`k ≥ 2`) intersecting segment `uv`
for normalized `u = (0, 0)` and `v = (x, y)` with `x > 0, y > 0, L x > y` (`main.tex:111-120`). -/
public structure CrossingSequence (L : ℝ) (P : Finset Point2D) (u v : P) where
  /-- Number of triangles intersecting `uv` (`k ≥ 2` since `(u, v)` is not an edge). -/
  k : ℕ
  /-- At least two triangles when `(u, v)` is not an edge. -/
  hk : 2 ≤ k
  /-- Associated empty homothet `R_i` for `1 ≤ i ≤ k`. -/
  rect : ℕ → Homothet L
  /-- Upper endpoint `h_i` (`h_0 = u`, `h_k = v`). -/
  h : ℕ → P
  /-- Lower endpoint `l_i` (`l_0 = u`, `l_k = l_{k-1}` per `main.tex:111` in
  `arXiv:2211.11987v1`). -/
  l : ℕ → P
  /-- Initial high vertex `h_0 = u`. -/
  h_zero : h 0 = u
  /-- Initial low vertex `l_0 = u`. -/
  l_zero : l 0 = u
  /-- Terminal high vertex `h_k = v`. -/
  h_last : h k = v
  /-- Terminal low vertex `l_k = l_{k-1}` (`main.tex:111` in `arXiv:2211.11987v1`). -/
  l_last : l k = l (k - 1)
  /-- Every homothet `R_i` (`1 ≤ i ≤ k`) contains no vertex of `P` in its interior. -/
  rect_empty : ∀ i, 1 ≤ i → i ≤ k → (rect i).IsEmpty P
  /-- `h_i` lies on `∂R_i` for `1 ≤ i ≤ k`. -/
  h_on_bdry : ∀ i, 1 ≤ i → i ≤ k → (h i).1 ∈ (rect i).boundarySet
  /-- `l_i` lies on `∂R_i` for `1 ≤ i ≤ k`. -/
  l_on_bdry : ∀ i, 1 ≤ i → i ≤ k → (l i).1 ∈ (rect i).boundarySet
  /-- `h_{i-1}` lies on `∂R_i` for `1 ≤ i ≤ k`. -/
  prev_h_on_bdry : ∀ i, 1 ≤ i → i ≤ k → (h (i - 1)).1 ∈ (rect i).boundarySet
  /-- `l_{i-1}` lies on `∂R_i` for `1 ≤ i ≤ k`. -/
  prev_l_on_bdry : ∀ i, 1 ≤ i → i ≤ k → (l (i - 1)).1 ∈ (rect i).boundarySet
  /-- Every intermediate high vertex lies in `(0, x_v) × (y_v, ∞)`. -/
  h_bounds : ∀ i, 1 ≤ i → i < k → 0 < (h i).1 0 ∧ (h i).1 0 < v.1 0 ∧ v.1 1 < (h i).1 1
  /-- Every intermediate low vertex lies in `(0, x_v) × (-∞, 0)`. -/
  l_bounds : ∀ i, 1 ≤ i → i < k → 0 < (l i).1 0 ∧ (l i).1 0 < v.1 0 ∧ (l i).1 1 < 0
  /-- Each transition `T_i → T_{i+1}` replaces either `h_i` or `l_i` by a new vertex strictly
  to the right of the directed line `l_i → h_i`. -/
  step_right : ∀ i, 1 ≤ i → i < k →
    (h (i + 1) ≠ h i ∧ l (i + 1) = l i ∧
      cross2D ((h i).1 - (l i).1) ((h (i + 1)).1 - (l i).1) < 0) ∨
    (h (i + 1) = h i ∧ l (i + 1) ≠ l i ∧
      cross2D ((h i).1 - (l i).1) ((l (i + 1)).1 - (l i).1) < 0)

namespace CrossingSequence

variable {L : ℝ} {P : Finset Point2D} {u v : P} (S : CrossingSequence L P u v)

/-- Definition (`main.tex:134-136`): rectangle `R_i` is inductive if edge `(l_i, h_i)` is gentle. -/
@[expose] public def IsInductive (i : ℕ) : Prop :=
  IsGentle L (S.l i).1 (S.h i).1

/-- Definition (`main.tex:135-136`): the inductive point of `R_i` is the endpoint of `(l_i, h_i)`
with larger `x`-coordinate. -/
@[expose] public noncomputable def inductivePoint (i : ℕ) : P :=
  if (S.l i).1 0 < (S.h i).1 0 then S.h i else S.l i

/-- Definition (`main.tex:138-140`): rectangle `R_i` has potential if
`d_t(u, h_i) + d_t(u, l_i) + d_{R_i}(h_i, l_i) ≤ (2 + 2 L) x_i`. -/
@[expose] public def HasPotential (i : ℕ) : Prop :=
  rectDelaunayDist L P u (S.h i) + rectDelaunayDist L P u (S.l i) +
    (S.rect i).cwDist (S.h i).1 (S.l i).1 ≤ (2 + 2 * L) * (S.rect i).xE

/-- Characterization of `IsInductive`. -/
theorem isInductive_iff (i : ℕ) : S.IsInductive i ↔ IsGentle L (S.l i).1 (S.h i).1 := Iff.rfl

/-- `inductivePoint i` equals `S.h i` when `x_{l_i} < x_{h_i}`. -/
theorem inductivePoint_eq_h {i : ℕ} (h : (S.l i).1 0 < (S.h i).1 0) :
    S.inductivePoint i = S.h i := by
  simp only [inductivePoint, h, ↓reduceIte]

/-- `inductivePoint i` equals `S.l i` when `¬ (x_{l_i} < x_{h_i})`. -/
theorem inductivePoint_eq_l {i : ℕ} (h : ¬ (S.l i).1 0 < (S.h i).1 0) :
    S.inductivePoint i = S.l i := by
  simp only [inductivePoint, h, ↓reduceIte]

/-- `inductivePoint i` is either `S.h i` or `S.l i`. -/
theorem inductivePoint_mem_pair (i : ℕ) :
    S.inductivePoint i = S.h i ∨ S.inductivePoint i = S.l i := by
  unfold inductivePoint
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Characterization of `HasPotential`. -/
theorem hasPotential_iff (i : ℕ) :
    S.HasPotential i ↔
      rectDelaunayDist L P u (S.h i) + rectDelaunayDist L P u (S.l i) +
        (S.rect i).cwDist (S.h i).1 (S.l i).1 ≤ (2 + 2 * L) * (S.rect i).xE := Iff.rfl

/-- Definition (`main.tex:212-215`): `h_i, …, h_j` is a maximal high path ending at `h_j` if
no `h_m` (`i < m ≤ j`) lies on the E side of `R_m` and either `i = 0` or `h_i` lies on the E
side of `R_i`. -/
@[expose] public def IsMaximalHighPath (i j : ℕ) : Prop :=
  i ≤ j ∧ j ≤ S.k ∧ (i = 0 ∨ (S.h i).1 ∈ (S.rect i).sideE) ∧
    ∀ m, i < m → m ≤ j → (S.h m).1 ∉ (S.rect m).sideE

/-- Definition (`main.tex:216-217`): `l_i, …, l_j` is a maximal low path ending at `l_j` if
no `l_m` (`i < m ≤ j`) lies on the E side of `R_m` and either `i = 0` or `l_i` lies on the E
side of `R_i`. -/
@[expose] public def IsMaximalLowPath (i j : ℕ) : Prop :=
  i ≤ j ∧ j ≤ S.k ∧ (i = 0 ∨ (S.l i).1 ∈ (S.rect i).sideE) ∧
    ∀ m, i < m → m ≤ j → (S.l m).1 ∉ (S.rect m).sideE

/-- For every `j ≤ S.k`, there exists a start index `i ≤ j` forming a maximal high path. -/
theorem exists_maximalHighPath {j : ℕ} (hj : j ≤ S.k) :
    ∃ i, S.IsMaximalHighPath i j := by
  classical
  induction j with
  | zero => exact ⟨0, le_rfl, hj, Or.inl rfl, fun m hm1 hm2 ↦ by omega⟩
  | succ j ih =>
    by_cases hE : (S.h (j + 1)).1 ∈ (S.rect (j + 1)).sideE
    · exact ⟨j + 1, le_rfl, hj, Or.inr hE, fun m hm1 hm2 ↦ by omega⟩
    · obtain ⟨i, hij, _, hiE, hnotE⟩ := ih (Nat.le_of_succ_le hj)
      refine ⟨i, hij.trans (Nat.le_succ j), hj, hiE, fun m hm1 hm2 ↦ ?_⟩
      by_cases hmj : m = j + 1
      · rwa [hmj]
      · exact hnotE m hm1 (by omega)

/-- For every `j ≤ S.k`, there exists a start index `i ≤ j` forming a maximal low path. -/
theorem exists_maximalLowPath {j : ℕ} (hj : j ≤ S.k) :
    ∃ i, S.IsMaximalLowPath i j := by
  classical
  induction j with
  | zero => exact ⟨0, le_rfl, hj, Or.inl rfl, fun m hm1 hm2 ↦ by omega⟩
  | succ j ih =>
    by_cases hE : (S.l (j + 1)).1 ∈ (S.rect (j + 1)).sideE
    · exact ⟨j + 1, le_rfl, hj, Or.inr hE, fun m hm1 hm2 ↦ by omega⟩
    · obtain ⟨i, hij, _, hiE, hnotE⟩ := ih (Nat.le_of_succ_le hj)
      refine ⟨i, hij.trans (Nat.le_succ j), hj, hiE, fun m hm1 hm2 ↦ ?_⟩
      by_cases hmj : m = j + 1
      · rwa [hmj]
      · exact hnotE m hm1 (by omega)

/-- Every `h_i` and `l_i` are distinct (`1 ≤ i ≤ k`). -/
theorem h_ne_l {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k) (hvy : 0 < v.1 1) :
    S.h i ≠ S.l i := by
  intro heq
  by_cases hlt : i < S.k
  · have hh := (S.h_bounds i hi1 hlt).2.2
    have hl := (S.l_bounds i hi1 hlt).2.2
    rw [heq] at hh
    linarith
  · have hi_eq : i = S.k := by omega
    subst hi_eq
    have hk1 : 1 ≤ S.k - 1 := by have := S.hk; omega
    have hk2 : S.k - 1 < S.k := by have := S.hk; omega
    have hl := (S.l_bounds (S.k - 1) hk1 hk2).2.2
    rw [S.h_last, S.l_last] at heq
    rw [← heq] at hl
    linarith

/-- `(h_i, l_i)` is an edge of `rectDelaunayGraph L P` for all `1 ≤ i ≤ k`. -/
theorem adj_h_l {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k) (hvy : 0 < v.1 1) :
    (rectDelaunayGraph L P).Adj (S.h i) (S.l i) :=
  rectDelaunayGraph_adj.mpr
    ⟨S.h_ne_l hi1 hik hvy, S.rect i, S.rect_empty i hi1 hik, S.h_on_bdry i hi1 hik,
      S.l_on_bdry i hi1 hik⟩

/-- `(h_{i-1}, h_i)` is an edge whenever `h_{i-1} ≠ h_i` (`1 ≤ i ≤ k`). -/
theorem adj_prev_h {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k) (hne : S.h (i - 1) ≠ S.h i) :
    (rectDelaunayGraph L P).Adj (S.h (i - 1)) (S.h i) :=
  rectDelaunayGraph_adj.mpr
    ⟨hne, S.rect i, S.rect_empty i hi1 hik, S.prev_h_on_bdry i hi1 hik, S.h_on_bdry i hi1 hik⟩

/-- `(l_{i-1}, l_i)` is an edge whenever `l_{i-1} ≠ l_i` (`1 ≤ i ≤ k`). -/
theorem adj_prev_l {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k) (hne : S.l (i - 1) ≠ S.l i) :
    (rectDelaunayGraph L P).Adj (S.l (i - 1)) (S.l i) :=
  rectDelaunayGraph_adj.mpr
    ⟨hne, S.rect i, S.rect_empty i hi1 hik, S.prev_l_on_bdry i hi1 hik, S.l_on_bdry i hi1 hik⟩

/-- Every `h_i` and `l_i` (`0 ≤ i ≤ k`) is reachable from `u` in `rectDelaunayGraph L P`. -/
theorem reachable_h_and_l (i : ℕ) (hik : i ≤ S.k) :
    (rectDelaunayGraph L P).Reachable u (S.h i) ∧ (rectDelaunayGraph L P).Reachable u (S.l i) := by
  induction i with
  | zero =>
    rw [S.h_zero, S.l_zero]
    exact ⟨.rfl, .rfl⟩
  | succ i ih =>
    have ⟨hrh, hrl⟩ := ih (Nat.le_of_succ_le hik)
    constructor
    · by_cases heq : S.h i = S.h (i + 1)
      · rwa [← heq]
      · exact hrh.trans (S.adj_prev_h (Nat.succ_pos i) hik heq).reachable
    · by_cases heq : S.l i = S.l (i + 1)
      · rwa [← heq]
      · exact hrl.trans (S.adj_prev_l (Nat.succ_pos i) hik heq).reachable

/-- Every intermediate rectangle `R_i` (`1 ≤ i < k`) has a third vertex strictly left of
`l_i → h_i`. -/
theorem exists_prev_left {i : ℕ} (hi1 : 1 ≤ i) (hik : i < S.k) (hu0 : u.1 = 0) (hvy : 0 < v.1 1) :
    ∃ w : P, w ≠ S.h i ∧ w ≠ S.l i ∧ w.1 ∈ (S.rect i).boundarySet ∧
      0 < cross2D ((S.h i).1 - (S.l i).1) (w.1 - (S.l i).1) := by
  by_cases hi : i = 1
  · subst hi
    have hh := S.h_bounds 1 le_rfl hik
    have hl := S.l_bounds 1 le_rfl hik
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · intro h; rw [← h, hu0] at hh; simp at hh
    · intro h; rw [← h, hu0] at hl; simp at hl
    · have := S.prev_h_on_bdry 1 le_rfl (by omega)
      simpa [S.h_zero] using this
    · simp only [cross2D_eq_det, hu0, PiLp.sub_apply, PiLp.zero_apply]
      nlinarith
  · have him1 : 1 ≤ i - 1 := by omega
    have him2 : i - 1 < S.k := by omega
    have hstep := S.step_right (i - 1) him1 him2
    have hsucc : i - 1 + 1 = i := by omega
    rw [hsucc] at hstep
    rcases hstep with ⟨hne, hleq, hcr⟩ | ⟨hheq, hne, hcr⟩
    · refine ⟨S.h (i - 1), hne.symm, ?_, S.prev_h_on_bdry i hi1 (by omega), ?_⟩
      · intro h; rw [hleq] at h; exact S.h_ne_l him1 (by omega) hvy h
      · rw [hleq]
        simp only [cross2D_eq_det, PiLp.sub_apply] at hcr ⊢
        linarith
    · refine ⟨S.l (i - 1), ?_, hne.symm, S.prev_l_on_bdry i hi1 (by omega), ?_⟩
      · intro h; rw [hheq] at h; exact (S.h_ne_l him1 (by omega) hvy).symm h
      · rw [hheq]
        simp only [cross2D_eq_det, PiLp.sub_apply] at hcr ⊢
        linarith

/-- For every `1 ≤ i ≤ k`, `0 ≤ (rect i).xW` and `(rect i).xE ≤ v.1 0`. -/
theorem rect_x_bounds {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k)
    (hu0 : u.1 = 0) (hvy : 0 < v.1 1) :
    0 ≤ (S.rect i).xW ∧ (S.rect i).xE ≤ v.1 0 := by
  have hk1 : 1 ≤ S.k - 1 := by have := S.hk; omega
  have hk2 : S.k - 1 < S.k := by have := S.hk; omega
  have hmem_h : (S.h i).1 ∈ (S.rect i).closedSet := (S.h_on_bdry i hi1 hik).1
  have hmem_l : (S.l i).1 ∈ (S.rect i).closedSet := (S.l_on_bdry i hi1 hik).1
  have h_emp := S.rect_empty i hi1 hik
  have hyl : (S.l i).1 1 < 0 := by
    by_cases hlt : i < S.k
    · exact (S.l_bounds i hi1 hlt).2.2
    · have : i = S.k := by omega
      subst this; rw [S.l_last]; exact (S.l_bounds (S.k - 1) hk1 hk2).2.2
  have hyh : v.1 1 < (S.h i).1 1 ∨ (S.h (i - 1)).1 1 > v.1 1 := by
    by_cases hlt : i < S.k
    · exact Or.inl (S.h_bounds i hi1 hlt).2.2
    · have : i = S.k := by omega
      subst this; exact Or.inr (S.h_bounds (S.k - 1) hk1 hk2).2.2
  have hyS_lt_0 : (S.rect i).yS < 0 := lt_of_le_of_lt hmem_l.2.2.1 hyl
  have hy_lt_yN : v.1 1 < (S.rect i).yN := by
    rcases hyh with hh | hh
    · exact lt_of_lt_of_le hh hmem_h.2.2.2
    · exact lt_of_lt_of_le hh (S.prev_h_on_bdry i hi1 hik).1.2.2.2
  have hxE_pos : 0 < (S.rect i).xE := by
    have hxl : 0 < (S.l i).1 0 := by
      by_cases hlt : i < S.k
      · exact (S.l_bounds i hi1 hlt).1
      · have : i = S.k := by omega
        subst this; rw [S.l_last]; exact (S.l_bounds (S.k - 1) hk1 hk2).1
    exact lt_of_lt_of_le hxl hmem_l.2.1
  have hxW_lt_v : (S.rect i).xW < v.1 0 := by
    have hxl : (S.l i).1 0 < v.1 0 := by
      by_cases hlt : i < S.k
      · exact (S.l_bounds i hi1 hlt).2.1
      · have : i = S.k := by omega
        subst this; rw [S.l_last]; exact (S.l_bounds (S.k - 1) hk1 hk2).2.1
    exact lt_of_le_of_lt hmem_l.1 hxl
  constructor
  · by_contra hlt
    push Not at hlt
    refine h_emp u.1 u.2 ?_
    rw [hu0]
    exact ⟨by simpa using hlt, by simpa using hxE_pos,
      by simpa using hyS_lt_0, by simp; linarith⟩
  · by_contra hgt
    push Not at hgt
    refine h_emp v.1 v.2 ?_
    exact ⟨hxW_lt_v, hgt, by linarith, hy_lt_yN⟩

/-- In `R_1`, `u = (0, 0)` lies on the West side (`(rect 1).xW = 0`). -/
theorem u_on_sideW_one (hL : 0 < L) (hu0 : u.1 = 0) (hvy : 0 < v.1 1) :
    u.1 ∈ (S.rect 1).sideW := by
  have hk1 : 1 < S.k := by have := S.hk; omega
  have huB : u.1 ∈ (S.rect 1).boundarySet := by
    have := S.prev_h_on_bdry 1 le_rfl (by omega)
    simpa [S.h_zero] using this
  have hh := S.h_bounds 1 le_rfl hk1
  have hl := S.l_bounds 1 le_rfl hk1
  have hhc := (S.h_on_bdry 1 le_rfl (by omega)).1
  have hlc := (S.l_on_bdry 1 le_rfl (by omega)).1
  rcases ((S.rect 1).mem_boundarySet_iff hL u.1).mp huB with hW | hE | hS | hN
  · exact hW
  · exfalso; rw [hu0] at hE; simp only [Homothet.mem_sideE_iff, PiLp.zero_apply] at hE
    linarith [hh.1, hhc.2.1]
  · exfalso; rw [hu0] at hS; simp only [Homothet.mem_sideS_iff, PiLp.zero_apply] at hS
    linarith [hl.2.2, hlc.2.2.1]
  · exfalso; rw [hu0] at hN; simp only [Homothet.mem_sideN_iff, PiLp.zero_apply] at hN
    linarith [hh.2.2, hhc.2.2.2]

/-- In `R_k`, `v` lies on the East side (`(rect k).xE = v.1 0`). -/
theorem v_on_sideE_last (hL : 0 < L) (hvy : 0 < v.1 1) :
    v.1 ∈ (S.rect S.k).sideE := by
  have hk1 : 1 ≤ S.k - 1 := by have := S.hk; omega
  have hk2 : S.k - 1 < S.k := by have := S.hk; omega
  have hvB : v.1 ∈ (S.rect S.k).boundarySet := by
    have := S.h_on_bdry S.k (by omega) le_rfl
    simpa [S.h_last] using this
  have hh := S.h_bounds (S.k - 1) hk1 hk2
  have hl := S.l_bounds (S.k - 1) hk1 hk2
  have hhc := (S.prev_h_on_bdry S.k (by omega) le_rfl).1
  have hlc := (S.prev_l_on_bdry S.k (by omega) le_rfl).1
  rcases ((S.rect S.k).mem_boundarySet_iff hL v.1).mp hvB with hW | hE | hS | hN
  · exfalso; linarith [hW.1, hh.2.1, hhc.1]
  · exact hE
  · exfalso; linarith [hS.2.2, hl.2.2, hlc.2.2.1]
  · exfalso; linarith [hN.2.2, hh.2.2, hhc.2.2.2]

end CrossingSequence

end Papers.arxiv_2211_11987
