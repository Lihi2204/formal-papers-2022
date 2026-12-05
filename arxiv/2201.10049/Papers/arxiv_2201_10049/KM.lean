module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Wang, Jinyao Xie, Jiongzhi Zheng,
   Kun He, "An Efficient Algorithm for the Partitioning Min-Max Weighted Matching Problem",
   arXiv:2201.10049, https://arxiv.org/abs/2201.10049. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10049.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

/-!
# General Kuhn–Munkres (KM) Algorithm (`arXiv:2201.10049`, Section 5.1)

Pure executable formalization of the Kuhn–Munkres (KM) algorithm (Algorithms 1–3,
`main.tex:489-573`) for arbitrary finite square bipartite graphs `G : Fin n × Fin n → Bool`
(both complete and sparse, assuming `G` admits a perfect matching) and arbitrary linearly ordered
additive commutative groups `α` (covering `ℚ`, `ℤ`, and `ℝ` uniformly) in the paper's maximization
feasible-label convention `ex_u + ex_v ≥ w_{uv}`.

## Main definitions

* `kmMatching`: matching `Finset (Fin n × Fin n)` decoded from a right-vertex mate table.
* `kmSlack`, `kmRowMax`, `KMState`, `KMOutput`: slack, initial row maxima, phase state, and output.
* `kmArgmin`, `kmDual`, `kmRelax`, `kmInit`, `kmExtend`, `kmApplyEdges`, `kmLoop`, `kmMatch`:
  single-vertex slack-accelerated alternating-tree matching phase (Algorithms 2–3,
  `main.tex:517-573`).
* `kmRows`, `kmAlgorithm`, `kmMinCost`: full KM algorithm for maximum-weight and minimum-cost
  perfect matchings (Algorithm 1, `main.tex:489-503` and `main.tex:467`).
* `KMOuter`, `KMPath`, `KMInv`: between-phase and within-phase primal-dual invariants.

## Main results

* `kmDual_label_sum`: each dual adjustment by `δ` decreases `∑ exU + ∑ exV` by exactly `δ`
  (`main.tex:677`).
* `kmMatch_spec`: starting from any `KMOuter` state with an unmatched row `r` on a graph admitting
  a perfect matching, one `kmMatch` phase preserves `KMOuter`, adds `r` to the matched left
  vertices, and monotonically decreases `∑ exU + ∑ exV`.
* `kmAlgorithm_correct`: `kmAlgorithm G w` returns a maximum-weight perfect matching certified by
  a feasible label and tight equivalence subgraph (`main.tex:656-660`).
* `kmMinCost_correct`: negating edge costs `c ↦ -c` yields a minimum-cost perfect matching
  (`main.tex:467`).
-/

public section

namespace Papers.arxiv_2201_10049

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Mate-table matchings and edge updates -/

section MateTable

variable {n : ℕ}

/-- Matching encoded by a right-vertex mate map `mate : Fin n → Option (Fin n)`:
`(u, v) ∈ kmMatching mate` iff `mate v = some u`. -/
@[expose] def kmMatching (mate : Fin n → Option (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => mate e.2 = some e.1

@[simp]
theorem mem_kmMatching {mate : Fin n → Option (Fin n)} {e : Fin n × Fin n} :
    e ∈ kmMatching mate ↔ mate e.2 = some e.1 := by
  simp [kmMatching]

/-- Rematch the right endpoint of each edge in `es` to its left endpoint. -/
@[expose] def kmApplyEdges (mate : Fin n → Option (Fin n)) (es : List (Fin n × Fin n)) :
    Fin n → Option (Fin n) :=
  es.foldl (fun mt e => Function.update mt e.2 (some e.1)) mate

private theorem kmApplyEdges_eq_some {mate : Fin n → Option (Fin n)} {es : List (Fin n × Fin n)}
    (hnd : (es.map Prod.snd).Nodup) {i j : Fin n} :
    kmApplyEdges mate es j = some i ↔
      (i, j) ∈ es ∨ (j ∉ es.map Prod.snd ∧ mate j = some i) := by
  induction es generalizing mate with
  | nil => simp [kmApplyEdges]
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [kmApplyEdges, List.foldl_cons] at ih ⊢
    rw [ih hnd.2]
    rcases eq_or_ne j e.2 with rfl | hne
    · have hnot : e.2 ∉ es.map Prod.snd := hnd.1
      have hnot_pair : (i, e.2) ∉ es := fun h => hnot (List.mem_map.mpr ⟨(i, e.2), h, rfl⟩)
      rw [Function.update_self, Option.some.injEq]
      simp only [hnot_pair, false_or, hnot, not_false_eq_true, true_and, List.mem_cons,
        List.map_cons, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => Prod.ext h.symm rfl, fun h => (congrArg Prod.fst h).symm⟩
    · have hne_pair : (i, j) ≠ e := fun h => hne (congrArg Prod.snd h)
      rw [Function.update_of_ne hne]
      simp only [List.mem_cons, hne_pair, false_or, List.map_cons, hne]

private theorem kmMatching_applyEdges (mate : Fin n → Option (Fin n))
    (es : List (Fin n × Fin n)) (hnd : (es.map Prod.snd).Nodup)
    (hcompat : ∀ u v, (u, v) ∈ kmMatching mate →
      (u ∈ matchedLeft es.toFinset ↔ v ∈ matchedRight es.toFinset)) :
    kmMatching (kmApplyEdges mate es) = augment (kmMatching mate) es.toFinset := by
  ext ⟨u, v⟩
  rw [mem_kmMatching, kmApplyEdges_eq_some hnd, mem_augment, List.mem_toFinset]
  constructor
  · rintro (h | ⟨hv, hm⟩)
    · exact .inl h
    · refine .inr ⟨mem_kmMatching.mpr hm, fun hu => hv ?_⟩
      have hrv := (hcompat u v (mem_kmMatching.mpr hm)).mp hu
      obtain ⟨u', hu'⟩ := mem_matchedRight.mp hrv
      exact List.mem_map.mpr ⟨(u', v), List.mem_toFinset.mp hu', rfl⟩
  · rintro (h | ⟨hm, hu⟩)
    · exact .inl h
    · refine .inr ⟨fun hv => hu ?_, mem_kmMatching.mp hm⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      exact (hcompat u e.2 hm).mpr (mem_matchedRight.mpr ⟨e.1, List.mem_toFinset.mpr he⟩)

end MateTable

/-! ### Executable KM algorithm over an ordered abelian group -/

section Algorithm

variable {n : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Slack of edge `(u, v)` under labels `(exU, exV)` and weights `w`: `exU u + exV v - w (u, v)`. -/
@[expose] def kmSlack (w : Fin n × Fin n → α) (exU exV : Fin n → α) (u v : Fin n) : α :=
  exU u + exV v - w (u, v)

/-- One step scanning row `u` for the maximum weight among edges incident to `u`. -/
@[expose] def kmRowMaxStep (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (u : Fin n) (acc : Option α) (v : Fin n) : Option α :=
  if G (u, v) then
    match acc with
    | none => some (w (u, v))
    | some a => some (max a (w (u, v)))
  else acc

/-- Initial left label `ex_u = max_{v : G (u, v)} w (u, v)` (Algorithm 1, `main.tex:496`). -/
@[expose] def kmRowMax (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) (u : Fin n) : α :=
  ((List.finRange n).foldl (kmRowMaxStep G w u) none).getD 0

/-- State of one augmenting phase of the KM algorithm (Algorithms 2–3, `main.tex:517-573`). -/
structure KMState (n : ℕ) (α : Type*) where
  /-- Left vertex labels `ex_u`. -/
  exU : Fin n → α
  /-- Right vertex labels `ex_v`. -/
  exV : Fin n → α
  /-- Current matching stored as a right-to-left mate map. -/
  mate : Fin n → Option (Fin n)
  /-- Left vertices visited in the current alternating tree (`vis_u`). -/
  visU : Fin n → Bool
  /-- Right vertices visited in the current alternating tree (`vis_v`). -/
  visV : Fin n → Bool
  /-- Minimum slack `slack_v` from `visU` (`none` represents `∞`). -/
  slack : Fin n → Option α
  /-- Alternating path from the phase root to `v`, stored last-edge-first. -/
  path : Fin n → List (Fin n × Fin n)

/-- One argmin scan step selecting an unvisited column with smallest finite slack. -/
@[expose] def kmArgminStep (s : KMState n α) (best : Option (Fin n × α)) (j : Fin n) :
    Option (Fin n × α) :=
  if s.visV j then best
  else match s.slack j with
    | none => best
    | some d =>
      match best with
      | none => some (j, d)
      | some (k, dk) => if d < dk then some (j, d) else some (k, dk)

/-- Unvisited right vertex `j₁` attaining minimum finite slack `δ = min_{vis_v = false} slack_v`
(Algorithm 2 line 8, `main.tex:530`). -/
@[expose] def kmArgmin (s : KMState n α) : Option (Fin n × α) :=
  (List.finRange n).foldl (kmArgminStep s) none

/-- Dual label adjustment by `δ`: subtract `δ` from `ex_u` (`vis_u = true`), add `δ` to `ex_v`
(`vis_v = true`), and subtract `δ` from `slack_v` (`vis_v = false`) (Algorithm 2 lines 9–18,
`main.tex:531-540`). -/
@[expose] def kmDual (s : KMState n α) (δ : α) : KMState n α :=
  { s with
    exU := fun i => if s.visU i then s.exU i - δ else s.exU i
    exV := fun j => if s.visV j then s.exV j + δ else s.exV j
    slack := fun j => if s.visV j then s.slack j else (s.slack j).map (· - δ) }

/-- Relax slacks of unvisited right vertices using edges incident to the newly added tree row `i`
(Algorithm 3 line 11, `main.tex:567`). -/
@[expose] def kmRelax (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (s : KMState n α) (i j₁ : Fin n) : KMState n α :=
  { s with
    slack := fun j =>
      if s.visV j then s.slack j
      else if G (i, j) then
        let d := kmSlack w s.exU s.exV i j
        match s.slack j with
        | none => some d
        | some cur => if d < cur then some d else some cur
      else s.slack j
    path := fun j =>
      if !s.visV j && G (i, j) &&
          match s.slack j with
          | none => true
          | some cur => decide (kmSlack w s.exU s.exV i j < cur) then
        (i, j) :: s.path j₁
      else s.path j }

/-- Initialize a single-vertex matching phase rooted at free left vertex `r`. -/
@[expose] def kmInit (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (exU exV : Fin n → α) (mate : Fin n → Option (Fin n)) (r : Fin n) : KMState n α :=
  { exU := exU
    exV := exV
    mate := mate
    visU := fun i => decide (i = r)
    visV := fun _ => false
    slack := fun j => if G (r, j) then some (kmSlack w exU exV r j) else none
    path := fun j => if G (r, j) then [(r, j)] else [] }

/-- Add right vertex `j₁` and its mate `i₀` to the alternating tree, then relax slacks from `i₀`. -/
@[expose] def kmExtend (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (s : KMState n α) (j₁ i₀ : Fin n) : KMState n α :=
  kmRelax G w { s with
    visV := Function.update s.visV j₁ true
    visU := Function.update s.visU i₀ true } i₀ j₁

/-- Tree-growing and augmentation loop of one KM matching phase (Algorithms 2–3). -/
@[expose] def kmLoop (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) :
    ℕ → KMState n α → KMState n α
  | 0, s => s
  | fuel + 1, s =>
    match kmArgmin s with
    | none => s
    | some (j₁, δ) =>
      let s := kmDual s δ
      match s.mate j₁ with
      | none => { s with mate := kmApplyEdges s.mate (s.path j₁) }
      | some i₀ => kmLoop G w fuel (kmExtend G w s j₁ i₀)

/-- **Algorithm 2 (`MATCH`, `main.tex:517-545`)**: match one unmatched left vertex `r`, maintaining
dual feasibility and tightness of matched edges. -/
@[expose] def kmMatch (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (exU exV : Fin n → α) (mate : Fin n → Option (Fin n)) (r : Fin n) : KMState n α :=
  kmLoop G w n (kmInit G w exU exV mate r)

/-- Run one `kmMatch` phase for each left vertex in `rows`. -/
@[expose] def kmRows (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) :
    List (Fin n) → KMState n α → KMState n α
  | [], s => s
  | r :: rs, s => kmRows G w rs (kmMatch G w s.exU s.exV s.mate r)

/-- Output of the KM (or KM-M) algorithm: matched edge set, mate map, and certifying labels. -/
structure KMOutput (n : ℕ) (α : Type*) where
  /-- The computed matching `Π`. -/
  matching : Finset (Fin n × Fin n)
  /-- Right-to-left mate table encoding `matching`. -/
  mate : Fin n → Option (Fin n)
  /-- Left vertex labels `ex_u`. -/
  exU : Fin n → α
  /-- Right vertex labels `ex_v`. -/
  exV : Fin n → α

/-- **Algorithm 1 (`KM`, `main.tex:489-503`)**: compute a maximum-weight perfect matching together
with certifying feasible labels on `G : Fin n × Fin n → Bool`. -/
@[expose] def kmAlgorithm (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) : KMOutput n α :=
  let exU := kmRowMax G w
  let exV : Fin n → α := fun _ => 0
  let mate : Fin n → Option (Fin n) := fun _ => none
  let s₀ : KMState n α :=
    { exU := exU, exV := exV, mate := mate,
      visU := fun _ => false, visV := fun _ => false,
      slack := fun _ => none, path := fun _ => [] }
  let s := kmRows G w (List.finRange n) s₀
  { matching := kmMatching s.mate, mate := s.mate, exU := s.exU, exV := s.exV }

/-- Minimum-cost perfect matching via KM on negated weights `w = -c` (`main.tex:467`). -/
@[expose] def kmMinCost (G : Fin n × Fin n → Bool) (c : Fin n × Fin n → α) : KMOutput n α :=
  kmAlgorithm G (fun e => -c e)

end Algorithm

/-! ### Invariants and specification proofs -/

section Spec

variable {n : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
variable {G : Fin n × Fin n → Bool} {w : Fin n × Fin n → α}

/-! #### Argmin scan specification -/

private def KMArgminOK (s : KMState n α) (S : List (Fin n)) (b : Option (Fin n × α)) : Prop :=
  (b = none → ∀ j ∈ S, s.visV j = false → s.slack j = none) ∧
    ∀ k dk, b = some (k, dk) →
      s.visV k = false ∧ s.slack k = some dk ∧
        ∀ j ∈ S, ∀ d, s.visV j = false → s.slack j = some d → dk ≤ d

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem kmArgmin_foldl (s : KMState n α) (l : List (Fin n)) :
    ∀ (S : List (Fin n)) (b : Option (Fin n × α)), KMArgminOK s S b →
      KMArgminOK s (S ++ l) (l.foldl (kmArgminStep s) b) := by
  induction l with
  | nil => intro S b h; simpa using h
  | cons x l ih =>
    intro S b h
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    apply ih
    unfold kmArgminStep
    by_cases hx : s.visV x = true
    · rw [ite_eq_left hx]
      refine ⟨fun hb j hj hju => (List.mem_append.mp hj).elim (fun hS => h.1 hb j hS hju)
          (fun hmem => absurd (List.mem_singleton.mp hmem ▸ hju) (by simp [hx])),
        fun k dk hk => ?_⟩
      obtain ⟨hk1, hk2, hk3⟩ := h.2 k dk hk
      refine ⟨hk1, hk2, fun j hj d hju hsd => (List.mem_append.mp hj).elim
        (fun hS => hk3 j hS d hju hsd)
        (fun hmem => absurd (List.mem_singleton.mp hmem ▸ hju) (by simp [hx]))⟩
    · rw [ite_eq_right hx]
      have hx' : s.visV x = false := Bool.eq_false_iff.mpr hx
      cases hsx : s.slack x with
      | none =>
        refine ⟨fun hb j hj hju => (List.mem_append.mp hj).elim (fun hS => h.1 hb j hS hju)
            (fun hmem => List.mem_singleton.mp hmem ▸ hsx),
          fun k dk hk => ?_⟩
        obtain ⟨hk1, hk2, hk3⟩ := h.2 k dk hk
        refine ⟨hk1, hk2, fun j hj d hju hsd => (List.mem_append.mp hj).elim
          (fun hS => hk3 j hS d hju hsd)
          (fun hmem => by rw [List.mem_singleton.mp hmem, hsx] at hsd; cases hsd)⟩
      | some dx =>
        have hsome (m : Fin n) (dm : α) (hm1 : s.visV m = false) (hm2 : s.slack m = some dm)
            (hS : ∀ j ∈ S, ∀ d, s.visV j = false → s.slack j = some d → dm ≤ d)
            (hmx : dm ≤ dx) :
            KMArgminOK s (S ++ [x]) (some (m, dm)) := by
          refine ⟨(fun hb => nomatch hb), fun k dk hk => ?_⟩
          cases hk
          refine ⟨hm1, hm2, fun j hj d hju hsd => (List.mem_append.mp hj).elim
            (fun hS' => hS j hS' d hju hsd) (fun hmem => ?_)⟩
          rw [List.mem_singleton.mp hmem, hsx] at hsd
          cases hsd
          exact hmx
        cases b with
        | none =>
          exact hsome x dx hx' hsx (fun j hS d hju hsd => by
            have := h.1 rfl j hS hju; rw [this] at hsd; cases hsd) le_rfl
        | some p =>
          obtain ⟨k₀, dk₀⟩ := p
          obtain ⟨hk1, hk2, hk3⟩ := h.2 k₀ dk₀ rfl
          dsimp only
          split_ifs with hlt
          · exact hsome x dx hx' hsx (fun j hS d hju hsd => hlt.le.trans (hk3 j hS d hju hsd))
              le_rfl
          · exact hsome k₀ dk₀ hk1 hk2 hk3 (not_lt.mp hlt)

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
/-- If `kmArgmin s = none`, every unvisited right vertex has infinite (`none`) slack. -/
theorem kmArgmin_none {s : KMState n α} (h : kmArgmin s = none) :
    ∀ j, s.visV j = false → s.slack j = none := by
  have hok := kmArgmin_foldl s (List.finRange n) [] none ⟨by simp, by simp⟩
  exact fun j hj => hok.1 h j (by simp) hj

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
/-- If `kmArgmin s = some (j₁, δ)`, then `j₁` is unvisited with slack `some δ`, and `δ` is minimal
among all unvisited right vertices with finite slack. -/
theorem kmArgmin_some {s : KMState n α} {j₁ : Fin n} {δ : α} (h : kmArgmin s = some (j₁, δ)) :
    s.visV j₁ = false ∧ s.slack j₁ = some δ ∧
      ∀ j d, s.visV j = false → s.slack j = some d → δ ≤ d := by
  have hok := kmArgmin_foldl s (List.finRange n) [] none ⟨by simp, by simp⟩
  obtain ⟨h1, h2, h3⟩ := hok.2 j₁ δ h
  exact ⟨h1, h2, fun j d hj hd => h3 j (by simp) d hj hd⟩

/-! #### Row-maximum initialization specification -/

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem kmRowMax_foldl (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) (u : Fin n) :
    ∀ (l : List (Fin n)) (acc : Option α),
      (∀ a, acc = some a → ∃ m, l.foldl (kmRowMaxStep G w u) acc = some m ∧ a ≤ m) ∧
      (∀ v ∈ l, G (u, v) = true →
        ∃ m, l.foldl (kmRowMaxStep G w u) acc = some m ∧ w (u, v) ≤ m) := by
  intro l
  induction l with
  | nil =>
    intro acc
    exact ⟨fun a ha => ⟨a, ha, le_rfl⟩, fun _ hv => by simp at hv⟩
  | cons x l ih =>
    intro acc
    have hstep := ih (kmRowMaxStep G w u acc x)
    constructor
    · intro a ha
      by_cases hx : G (u, x) = true
      · have hacc : kmRowMaxStep G w u acc x = some (max a (w (u, x))) := by
          simp [kmRowMaxStep, hx, ha]
        obtain ⟨m, hm, hle⟩ := hstep.1 (max a (w (u, x))) hacc
        exact ⟨m, by simpa only [List.foldl_cons] using hm, (le_max_left a (w (u, x))).trans hle⟩
      · have hacc : kmRowMaxStep G w u acc x = some a := by
          simp [kmRowMaxStep, hx, ha]
        obtain ⟨m, hm, hle⟩ := hstep.1 a hacc
        exact ⟨m, by simpa only [List.foldl_cons] using hm, hle⟩
    · intro v hv hGv
      rcases List.mem_cons.mp hv with rfl | hv'
      · cases acc with
        | none =>
          have h1 := hstep.1 (w (u, v)) (by simp [kmRowMaxStep, hGv])
          obtain ⟨m, hm, hle⟩ := h1
          exact ⟨m, by simpa [List.foldl_cons] using hm, hle⟩
        | some a =>
          have h1 := hstep.1 (max a (w (u, v))) (by simp [kmRowMaxStep, hGv])
          obtain ⟨m, hm, hle⟩ := h1
          exact ⟨m, by simpa [List.foldl_cons] using hm, (le_max_right a (w (u, v))).trans hle⟩
      · obtain ⟨m, hm, hle⟩ := hstep.2 v hv' hGv
        exact ⟨m, by simpa [List.foldl_cons] using hm, hle⟩

omit [IsOrderedAddMonoid α] in
/-- For every edge `(u, v)` of `G`, `w (u, v) ≤ kmRowMax G w u`. -/
theorem kmRowMax_ge (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) (u v : Fin n)
    (hG : G (u, v) = true) :
    w (u, v) ≤ kmRowMax G w u := by
  obtain ⟨m, hm, hle⟩ := (kmRowMax_foldl G w u (List.finRange n) none).2 v (List.mem_finRange v) hG
  simpa [kmRowMax, hm] using hle

/-! #### Invariant structures -/

/-- Between-phase KM invariant (`KMOuter`): `mate` encodes a valid matching of `G`, `(exU, exV)`
is a feasible label for `(G, w)`, and every matched edge is tight (`kmSlack = 0`). -/
structure KMOuter (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (exU exV : Fin n → α) (mate : Fin n → Option (Fin n)) : Prop where
  /-- `mate` encodes a valid matching of `G`. -/
  matching : IsMatching G (kmMatching mate)
  /-- `(exU, exV)` is a feasible label (`ex_u + ex_v ≥ w_{uv}` on `G`). -/
  feas : IsFeasibleLabel G w exU exV
  /-- Every matched edge is tight (`ex_u + ex_v = w_{uv}`). -/
  tight : ∀ i j, mate j = some i → exU i + exV j = w (i, j)

/-- Tree path invariant `KMPath`: `q` is a stored alternating path (last edge first) from the
phase root `r` to column `j` with edges in `G`, head slack `d`, tight tail edges ending in `visV`,
and all left endpoints in `visU`. -/
structure KMPath (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (exU exV : Fin n → α) (mate : Fin n → Option (Fin n))
    (visU visV : Fin n → Bool) (r j : Fin n) (d : α) (q : List (Fin n × Fin n)) : Prop where
  /-- The path is nonempty. -/
  ne_nil : q ≠ []
  /-- Every forward edge lies in `G`. -/
  edge : ∀ e ∈ q, G e = true
  /-- The head edge ends at `j` and achieves slack `d`. -/
  head : ∀ e ∈ q.head?, e.2 = j ∧ kmSlack w exU exV e.1 e.2 = d
  /-- The last edge (first from the root) starts at `r`. -/
  last : ∀ e ∈ q.getLast?, e.1 = r
  /-- Consecutive forward edges alternate through matched edges of `mate`. -/
  chain : q.IsChain fun a b => mate b.2 = some a.1
  /-- Left endpoints are pairwise distinct. -/
  nodup_fst : (q.map Prod.fst).Nodup
  /-- Right endpoints are pairwise distinct. -/
  nodup_snd : (q.map Prod.snd).Nodup
  /-- Tail edges are tight and end at right vertices already in `visV`. -/
  tail : ∀ e ∈ q.tail, kmSlack w exU exV e.1 e.2 = 0 ∧ visV e.2 = true
  /-- Every left endpoint belongs to `visU`. -/
  tree : ∀ e ∈ q, visU e.1 = true

/-- Within-phase invariant `KMInv` of the alternating-tree loop rooted at unmatched `r`. -/
structure KMInv (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α)
    (r : Fin n) (s : KMState n α) : Prop extends KMOuter G w s.exU s.exV s.mate where
  /-- The phase root `r` is currently unmatched. -/
  root_free : ∀ j, s.mate j ≠ some r
  /-- Every right vertex in `visV` is matched. -/
  visV_mate : ∀ j, s.visV j = true → ∃ i, s.mate j = some i
  /-- A left vertex is in `visU` iff it is `r` or matched to a right vertex in `visV`. -/
  visU_iff : ∀ i, s.visU i = true ↔ i = r ∨ ∃ j, s.visV j = true ∧ s.mate j = some i
  /-- Every right vertex in `visV` has slack `some 0`. -/
  visV_slack : ∀ j, s.visV j = true → s.slack j = some 0
  /-- Every edge from `visU` to an unvisited column `j` has finite slack `≤ kmSlack`. -/
  slack_le : ∀ i j, s.visU i = true → s.visV j = false → G (i, j) = true →
    ∃ d, s.slack j = some d ∧ d ≤ kmSlack w s.exU s.exV i j
  /-- Every column with finite slack `some d` carries a valid alternating path witnessing `d`. -/
  path_ok : ∀ j d, s.slack j = some d →
    KMPath G w s.exU s.exV s.mate s.visU s.visV r j d (s.path j)

private theorem kmMate_inj {mate : Fin n → Option (Fin n)}
    (hM : IsMatching G (kmMatching mate)) {i j j' : Fin n}
    (h : mate j = some i) (h' : mate j' = some i) : j = j' :=
  hM.2.1 i j j' (mem_kmMatching.mpr h) (mem_kmMatching.mpr h')

omit [IsOrderedAddMonoid α] in
private theorem KMInv.visU_iff_visV {r : Fin n} {s : KMState n α} (h : KMInv G w r s)
    {i j : Fin n} (hm : s.mate j = some i) :
    s.visU i = true ↔ s.visV j = true := by
  rw [h.visU_iff]
  refine ⟨?_, fun hj => .inr ⟨j, hj, hm⟩⟩
  rintro (rfl | ⟨j', hj', hm'⟩)
  · exact absurd hm (h.root_free j)
  · rwa [kmMate_inj h.matching hm hm']

private theorem KMInv.slack_nonneg {r : Fin n} {s : KMState n α} (h : KMInv G w r s)
    {j : Fin n} {d : α} (hs : s.slack j = some d) : 0 ≤ d := by
  have hp := h.path_ok j d hs
  obtain ⟨e, l, hq⟩ := List.exists_cons_of_ne_nil hp.ne_nil
  have hhd := hp.head e (by simp [hq])
  have hG := hp.edge e (by simp [hq])
  rw [← hhd.2]
  exact sub_nonneg.mpr (h.feas e.1 e.2 hG)

omit [LinearOrder α] [IsOrderedAddMonoid α] in
private theorem KMPath.mem_cases {exU exV : Fin n → α} {mate : Fin n → Option (Fin n)}
    {visU visV : Fin n → Bool} {r j : Fin n} {d : α} {q : List (Fin n × Fin n)}
    (hp : KMPath G w exU exV mate visU visV r j d q) {e : Fin n × Fin n} (he : e ∈ q) :
    e.2 = j ∨ visV e.2 = true := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hp.ne_nil
  rcases List.mem_cons.mp he with rfl | he
  · exact .inl (hp.head e rfl).1
  · exact .inr (hp.tail e he).2

/-! #### Counting visited sets and dual-sum decrease (`main.tex:677`) -/

/-- Number of right vertices currently in `visV`. -/
@[expose] def visVCount (visV : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j => visV j = true).card

omit [IsOrderedAddMonoid α] in
private theorem card_visU_eq_visVCount_add_one {r : Fin n} {s : KMState n α}
    (h : KMInv G w r s) :
    (Finset.univ.filter fun i => s.visU i = true).card = visVCount s.visV + 1 := by
  let S := Finset.univ.filter fun i => s.visU i = true
  let T := Finset.univ.filter fun j => s.visV j = true
  have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, (h.visU_iff r).mpr (.inl rfl)⟩
  have hcard : (S.erase r).card = T.card := by
    refine Finset.card_bij' (fun i hi => by
        have hmem : s.visU i = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        have hex : ∃ j, s.visV j = true ∧ s.mate j = some i :=
          ((h.visU_iff i).mp hmem).resolve_left hne
        exact Classical.choose hex)
      (fun j hj => Classical.choose (h.visV_mate j (Finset.mem_filter.mp hj).2))
      (fun i hi => by
        have hmem : s.visU i = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        have hex : ∃ j, s.visV j = true ∧ s.mate j = some i :=
          ((h.visU_iff i).mp hmem).resolve_left hne
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec hex).1⟩)
      (fun j hj => by
        have hjT : s.visV j = true := (Finset.mem_filter.mp hj).2
        have hm := Classical.choose_spec (h.visV_mate j hjT)
        refine Finset.mem_erase.mpr ⟨fun heq => h.root_free j (heq ▸ hm),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.visU_iff _).mpr (.inr ⟨j, hjT, hm⟩)⟩⟩)
      (fun i hi => by
        have hmem : s.visU i = true := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        have hex : ∃ j, s.visV j = true ∧ s.mate j = some i :=
          ((h.visU_iff i).mp hmem).resolve_left hne
        have hj_spec := Classical.choose_spec hex
        have hm2 := Classical.choose_spec (h.visV_mate (Classical.choose hex) hj_spec.1)
        exact Option.some.inj (hm2.symm.trans hj_spec.2))
      (fun j hj => by
        have hjT : s.visV j = true := (Finset.mem_filter.mp hj).2
        have hm := Classical.choose_spec (h.visV_mate j hjT)
        set i := Classical.choose (h.visV_mate j hjT)
        have hne : i ≠ r := fun heq => h.root_free j (heq ▸ hm)
        have hmem : s.visU i = true := (h.visU_iff i).mpr (.inr ⟨j, hjT, hm⟩)
        have hex : ∃ j', s.visV j' = true ∧ s.mate j' = some i :=
          ((h.visU_iff i).mp hmem).resolve_left hne
        exact kmMate_inj h.matching (Classical.choose_spec hex).2 hm)
  have herase : (S.erase r).card + 1 = S.card := Finset.card_erase_add_one hrS
  change S.card = T.card + 1
  omega

omit [IsOrderedAddMonoid α] in
/-- **Dual-sum decrease (`main.tex:677`)**: one dual adjustment by `δ` in `kmDual` decreases the
total label sum `∑ exU + ∑ exV` by exactly `δ`. -/
theorem kmDual_label_sum {r : Fin n} {s : KMState n α} (h : KMInv G w r s) (δ : α) :
    (∑ i : Fin n, (kmDual s δ).exU i) + (∑ j : Fin n, (kmDual s δ).exV j) =
      (∑ i : Fin n, s.exU i) + (∑ j : Fin n, s.exV j) - δ := by
  have hU : ∑ i : Fin n, (kmDual s δ).exU i =
      (∑ i : Fin n, s.exU i) - (Finset.univ.filter fun i => s.visU i = true).card • δ := by
    have hsplit : ∀ i : Fin n, (kmDual s δ).exU i =
        s.exU i - if s.visU i = true then δ else 0 := by
      intro i
      dsimp only [kmDual]
      by_cases hi : s.visU i = true
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi, sub_zero]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  have hV : ∑ j : Fin n, (kmDual s δ).exV j =
      (∑ j : Fin n, s.exV j) + (Finset.univ.filter fun j => s.visV j = true).card • δ := by
    have hsplit : ∀ j : Fin n, (kmDual s δ).exV j =
        s.exV j + if s.visV j = true then δ else 0 := by
      intro j
      dsimp only [kmDual]
      by_cases hj : s.visV j = true
      · rw [ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj, add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
  rw [hU, hV, card_visU_eq_visVCount_add_one h]
  unfold visVCount
  rw [add_nsmul, one_nsmul]
  abel

/-! #### Preservation of `KMInv` across dual update, augmentation, and tree extension -/

omit [LinearOrder α] [IsOrderedAddMonoid α] in
private theorem kmSlack_dual (s : KMState n α) (δ : α) (i j : Fin n) :
    kmSlack w (kmDual s δ).exU (kmDual s δ).exV i j =
      kmSlack w s.exU s.exV i j - (if s.visU i = true then δ else 0) +
        (if s.visV j = true then δ else 0) := by
  simp only [kmSlack, kmDual]
  split_ifs <;> abel

private theorem kmInv_dual {r : Fin n} {s : KMState n α} (h : KMInv G w r s)
    {j₁ : Fin n} {δ : α} (hsj₁ : s.slack j₁ = some δ)
    (hmin : ∀ j d, s.visV j = false → s.slack j = some d → δ ≤ d) :
    KMInv G w r (kmDual s δ) := by
  have hδ : 0 ≤ δ := h.slack_nonneg hsj₁
  refine ⟨⟨h.matching, fun i j hG => ?_, fun i j hm => ?_⟩,
    h.root_free, h.visV_mate, h.visU_iff, fun j hj => ?_, fun i j hi hj hG => ?_,
    fun j d hsd => ?_⟩
  · have hfeas : 0 ≤ kmSlack w s.exU s.exV i j := sub_nonneg.mpr (h.feas i j hG)
    have hnew : 0 ≤ kmSlack w (kmDual s δ).exU (kmDual s δ).exV i j := by
      rw [kmSlack_dual]
      by_cases hi : s.visU i = true
      · by_cases hj : s.visV j = true
        · rw [ite_eq_left hi, ite_eq_left hj]; simpa using hfeas
        · rw [ite_eq_left hi, ite_eq_right hj, add_zero]
          obtain ⟨d, hsd, hdle⟩ := h.slack_le i j hi (Bool.eq_false_iff.mpr hj) hG
          exact sub_nonneg.mpr ((hmin j d (Bool.eq_false_iff.mpr hj) hsd).trans hdle)
      · by_cases hj : s.visV j = true
        · rw [ite_eq_right hi, ite_eq_left hj, sub_zero]
          exact add_nonneg hfeas hδ
        · rw [ite_eq_right hi, ite_eq_right hj, sub_zero, add_zero]
          exact hfeas
    exact sub_nonneg.mp hnew
  · have ht : kmSlack w s.exU s.exV i j = 0 := sub_eq_zero.mpr (h.tight i j hm)
    have ht' : kmSlack w (kmDual s δ).exU (kmDual s δ).exV i j = 0 := by
      rw [kmSlack_dual, ht]
      by_cases hj : s.visV j = true
      · rw [ite_eq_left ((h.visU_iff_visV hm).mpr hj), ite_eq_left hj]; abel
      · have hi : ¬ s.visU i = true := fun hi => hj ((h.visU_iff_visV hm).mp hi)
        rw [ite_eq_right hi, ite_eq_right hj]; abel
    exact sub_eq_zero.mp ht'
  · change s.visV j = true at hj
    dsimp only [kmDual]
    rw [ite_eq_left hj]
    exact h.visV_slack j hj
  · change s.visU i = true at hi
    change s.visV j = false at hj
    obtain ⟨d, hsd, hdle⟩ := h.slack_le i j hi hj hG
    refine ⟨d - δ, ?_, ?_⟩
    · dsimp only [kmDual]
      rw [ite_eq_right (by simp [hj]), hsd, Option.map_some]
    · rw [kmSlack_dual, ite_eq_left hi, ite_eq_right (by simp [hj]), add_zero]
      exact sub_le_sub_right hdle δ
  · simp only [kmDual] at hsd
    by_cases hj : s.visV j = true
    · rw [ite_eq_left hj] at hsd
      have hp := h.path_ok j d hsd
      refine ⟨hp.ne_nil, hp.edge, fun e he => ?_, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
        fun e he => ?_, hp.tree⟩
      · obtain ⟨h1, h2⟩ := hp.head e he
        refine ⟨h1, ?_⟩
        rw [kmSlack_dual, h2, ite_eq_left (hp.tree e (List.mem_of_mem_head? he)),
          ite_eq_left (h1 ▸ hj)]
        abel
      · obtain ⟨h1, h2⟩ := hp.tail e he
        refine ⟨?_, h2⟩
        rw [kmSlack_dual, h1, ite_eq_left (hp.tree e (List.mem_of_mem_tail he)), ite_eq_left h2]
        abel
    · rw [ite_eq_right hj] at hsd
      cases hsold : s.slack j with
      | none => rw [hsold] at hsd; cases hsd
      | some d₀ =>
        rw [hsold, Option.map_some, Option.some.injEq] at hsd
        subst hsd
        have hp := h.path_ok j d₀ hsold
        refine ⟨hp.ne_nil, hp.edge, fun e he => ?_, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
          fun e he => ?_, hp.tree⟩
        · obtain ⟨h1, h2⟩ := hp.head e he
          refine ⟨h1, ?_⟩
          rw [kmSlack_dual, h2, ite_eq_left (hp.tree e (List.mem_of_mem_head? he)),
            ite_eq_right (h1 ▸ hj), add_zero]
        · obtain ⟨h1, h2⟩ := hp.tail e he
          refine ⟨?_, h2⟩
          rw [kmSlack_dual, h1, ite_eq_left (hp.tree e (List.mem_of_mem_tail he)), ite_eq_left h2]
          abel

omit [IsOrderedAddMonoid α] in
private theorem kmAugment {r : Fin n} {s : KMState n α} (h : KMInv G w r s)
    {j₁ : Fin n} (hs0 : s.slack j₁ = some 0) (hfree : s.mate j₁ = none) :
    KMOuter G w s.exU s.exV (kmApplyEdges s.mate (s.path j₁)) ∧
      matchedLeft (kmMatching (kmApplyEdges s.mate (s.path j₁))) =
        insert r (matchedLeft (kmMatching s.mate)) := by
  have hq := h.path_ok j₁ 0 hs0
  have hp : IsAugmentingPath G (kmMatching s.mate) (s.path j₁).reverse := by
    refine ⟨List.reverse_ne_nil_iff.mpr hq.ne_nil,
      fun e he => hq.edge e (List.mem_reverse.mp he),
      by simpa only [List.map_reverse, List.nodup_reverse] using hq.nodup_fst,
      by simpa only [List.map_reverse, List.nodup_reverse] using hq.nodup_snd,
      fun e he hr => ?_, fun e he hv => ?_, ?_⟩
    · rw [List.head?_reverse] at he
      obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hq.last e he ▸ hr)
      exact h.root_free v (mem_kmMatching.mp hv)
    · rw [List.getLast?_reverse] at he
      obtain ⟨u, hu⟩ := mem_matchedRight.mp ((hq.head e he).1 ▸ hv)
      simp [mem_kmMatching, hfree] at hu
    · rw [List.isChain_reverse]
      exact hq.chain.imp fun a b hab => mem_kmMatching.mpr hab
  have hcompat : ∀ u v, (u, v) ∈ kmMatching s.mate →
      (u ∈ matchedLeft (s.path j₁).toFinset ↔ v ∈ matchedRight (s.path j₁).toFinset) := by
    simpa only [List.toFinset_reverse] using hp.compat_iff h.matching
  have hmatch : kmMatching (kmApplyEdges s.mate (s.path j₁)) =
      augment (kmMatching s.mate) (s.path j₁).toFinset :=
    kmMatching_applyEdges s.mate _ hq.nodup_snd hcompat
  have hM' : IsMatching G (augment (kmMatching s.mate) (s.path j₁).toFinset) := by
    simpa only [List.toFinset_reverse] using hp.isMatching_augment h.matching
  refine ⟨⟨hmatch ▸ hM', h.feas, fun i j hm => ?_⟩, ?_⟩
  · rw [kmApplyEdges_eq_some hq.nodup_snd] at hm
    rcases hm with hm | ⟨_, hm⟩
    · obtain ⟨e, l, hql⟩ := List.exists_cons_of_ne_nil hq.ne_nil
      rw [hql] at hm
      rcases List.mem_cons.mp hm with rfl | he
      · exact sub_eq_zero.mp (hq.head (i, j) (by simp [hql])).2
      · exact sub_eq_zero.mp (hq.tail (i, j) (by simp [hql, he])).1
    · exact h.tight i j hm
  · rw [hmatch, matchedLeft_augment]
    ext u
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hu | hu)
      · rcases hp.matchedLeft_toFinset_subset u (by rwa [List.toFinset_reverse]) with
          ⟨e, he, hue⟩ | hu
        · rw [List.head?_reverse] at he
          exact .inl (hue.symm.trans (hq.last e he))
        · exact .inr hu
      · exact .inr hu
    · rintro (rfl | hu)
      · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp
          (mt List.getLast?_eq_none_iff.mp hq.ne_nil)
        exact .inl (mem_matchedLeft.mpr ⟨e.2, List.mem_toFinset.mpr
          (hq.last e he ▸ List.mem_of_getLast? he)⟩)
      · exact .inr hu

private theorem update_bool_true {f : Fin n → Bool} {j i : Fin n} :
    Function.update f j true i = true ↔ i = j ∨ f i = true := by
  by_cases h : i = j
  · simp [h]
  · simp [h]

omit [IsOrderedAddMonoid α] in
private theorem kmInv_extend {r : Fin n} {s : KMState n α} (h : KMInv G w r s)
    {j₁ i₀ : Fin n} (hj₁ : s.visV j₁ = false) (hs0 : s.slack j₁ = some 0)
    (hm : s.mate j₁ = some i₀) :
    KMInv G w r (kmExtend G w s j₁ i₀) := by
  have hi₀ : s.visU i₀ = false := by
    simpa only [hj₁, Bool.false_eq_true, iff_false, Bool.not_eq_true] using h.visU_iff_visV hm
  have hp₁ := h.path_ok j₁ 0 hs0
  have htight : ∀ e ∈ s.path j₁,
      kmSlack w s.exU s.exV e.1 e.2 = 0 ∧ Function.update s.visV j₁ true e.2 = true := by
    intro e he
    obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
    rw [hql] at he
    rcases List.mem_cons.mp he with rfl | he
    · have hb := hp₁.head e (by simp [hql])
      exact ⟨hb.2, update_bool_true.mpr (.inl hb.1)⟩
    · have ht := hp₁.tail e (by simp [hql, he])
      exact ⟨ht.1, update_bool_true.mpr (.inr ht.2)⟩
  refine ⟨⟨h.matching, h.feas, h.tight⟩, h.root_free, fun j hj => ?_, fun i => ?_,
    fun j hj => ?_, fun i j hi hj hG => ?_, fun j d hsd => ?_⟩
  · simp only [kmExtend, kmRelax, update_bool_true] at hj
    rcases hj with rfl | hj
    · exact ⟨i₀, hm⟩
    · exact h.visV_mate j hj
  · simp only [kmExtend, kmRelax, update_bool_true, h.visU_iff, or_and_right, exists_or,
      exists_eq_left, hm, Option.some.injEq, @eq_comm _ i₀ i]
    exact or_left_comm
  · simp only [kmExtend, kmRelax] at hj ⊢
    rw [ite_eq_left hj]
    rcases update_bool_true.mp hj with rfl | hjold
    · exact hs0
    · exact h.visV_slack j hjold
  · simp only [kmExtend, kmRelax] at hi hj ⊢
    have hjj₁ : j ≠ j₁ := fun heq => by subst heq; simp at hj
    have hjold : s.visV j = false := by
      simpa [Function.update_of_ne hjj₁] using hj
    rw [ite_eq_right (by simp [hj])]
    rcases update_bool_true.mp hi with rfl | hiold
    · rw [ite_eq_left hG]
      cases hsj : s.slack j with
      | none => exact ⟨kmSlack w s.exU s.exV i j, rfl, le_rfl⟩
      | some cur =>
        dsimp only
        split_ifs with hlt
        · exact ⟨kmSlack w s.exU s.exV i j, rfl, le_rfl⟩
        · exact ⟨cur, rfl, not_lt.mp hlt⟩
    · obtain ⟨d₀, hsd₀, hd₀le⟩ := h.slack_le i j hiold hjold hG
      by_cases hGi₀ : G (i₀, j) = true
      · rw [ite_eq_left hGi₀, hsd₀]
        dsimp only
        split_ifs with hlt
        · exact ⟨kmSlack w s.exU s.exV i₀ j, rfl, hlt.le.trans hd₀le⟩
        · exact ⟨d₀, rfl, hd₀le⟩
      · rw [ite_eq_right hGi₀]
        exact ⟨d₀, hsd₀, hd₀le⟩
  · simp only [kmExtend, kmRelax] at hsd ⊢
    by_cases hj : Function.update s.visV j₁ true j = true
    · rw [ite_eq_left hj] at hsd
      have hp := h.path_ok j d hsd
      have hcond : (!Function.update s.visV j₁ true j && G (i₀, j) &&
          match s.slack j with
          | none => true
          | some cur => decide (kmSlack w s.exU s.exV i₀ j < cur)) = false := by
        simp [hj]
      rw [hcond, ite_eq_right Bool.false_ne_true]
      exact ⟨hp.ne_nil, hp.edge, hp.head, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
        fun e he => ⟨(hp.tail e he).1, update_bool_true.mpr (.inr (hp.tail e he).2)⟩,
        fun e he => update_bool_true.mpr (.inr (hp.tree e he))⟩
    · have hjj₁ : j ≠ j₁ := fun heq => hj (by simp [heq])
      have hjold : s.visV j = false := by
        have h' : Function.update s.visV j₁ true j = false := Bool.eq_false_iff.mpr hj
        rwa [Function.update_of_ne hjj₁] at h'
      rw [ite_eq_right hj] at hsd
      by_cases hGi₀ : G (i₀, j) = true
      · rw [ite_eq_left hGi₀] at hsd
        cases hsj : s.slack j with
        | none =>
          rw [hsj] at hsd
          cases hsd
          have hcond : (!Function.update s.visV j₁ true j && G (i₀, j) && true) = true := by
            simp [Bool.eq_false_iff.mpr hj, hGi₀]
          rw [hcond, ite_eq_left rfl]
          obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
          refine ⟨List.cons_ne_nil _ _, fun e he => ?_, fun e he => ?_, fun e he => ?_,
            ?_, ?_, ?_, fun e he => htight e he, fun e he => ?_⟩
          · rcases List.mem_cons.mp he with rfl | he'
            · exact hGi₀
            · exact hp₁.edge e he'
          · cases he; exact ⟨rfl, rfl⟩
          · exact hp₁.last e (by rwa [hql, List.getLast?_cons_cons, ← hql] at he)
          · rw [hql]
            exact List.IsChain.cons_cons ((hp₁.head b (by simp [hql])).1.symm ▸ hm)
              (hql ▸ hp₁.chain)
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, hp₁.nodup_fst⟩
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
            exact Bool.false_ne_true (hi₀.symm.trans (hp₁.tree e he))
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hmem => ?_, hp₁.nodup_snd⟩
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
            rcases hp₁.mem_cases he with h1 | h1
            · exact hjj₁ h1
            · exact Bool.false_ne_true (hjold.symm.trans h1)
          · exact update_bool_true.mpr ((List.mem_cons.mp he).imp (congrArg Prod.fst) (hp₁.tree e))
        | some cur =>
          rw [hsj] at hsd
          dsimp only at hsd
          by_cases hlt : kmSlack w s.exU s.exV i₀ j < cur
          · rw [ite_eq_left hlt] at hsd
            cases hsd
            have hcond : (!Function.update s.visV j₁ true j && G (i₀, j) &&
                decide (kmSlack w s.exU s.exV i₀ j < cur)) = true := by
              simp [Bool.eq_false_iff.mpr hj, hGi₀, hlt]
            rw [hcond, ite_eq_left rfl]
            obtain ⟨b, l, hql⟩ := List.exists_cons_of_ne_nil hp₁.ne_nil
            refine ⟨List.cons_ne_nil _ _, fun e he => ?_, fun e he => ?_, fun e he => ?_,
              ?_, ?_, ?_, fun e he => htight e he, fun e he => ?_⟩
            · rcases List.mem_cons.mp he with rfl | he'
              · exact hGi₀
              · exact hp₁.edge e he'
            · cases he; exact ⟨rfl, rfl⟩
            · exact hp₁.last e (by rwa [hql, List.getLast?_cons_cons, ← hql] at he)
            · rw [hql]
              exact List.IsChain.cons_cons ((hp₁.head b (by simp [hql])).1.symm ▸ hm)
                (hql ▸ hp₁.chain)
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, hp₁.nodup_fst⟩
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
              exact Bool.false_ne_true (hi₀.symm.trans (hp₁.tree e he))
            · rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, hp₁.nodup_snd⟩
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
              rcases hp₁.mem_cases he with h1 | h1
              · exact hjj₁ h1
              · exact Bool.false_ne_true (hjold.symm.trans h1)
            · exact update_bool_true.mpr
                ((List.mem_cons.mp he).imp (congrArg Prod.fst) (hp₁.tree e))
          · rw [ite_eq_right hlt] at hsd
            cases hsd
            have hcond : (!Function.update s.visV j₁ true j && G (i₀, j) &&
                decide (kmSlack w s.exU s.exV i₀ j < d)) = false := by
              simp [hlt]
            rw [hcond, ite_eq_right Bool.false_ne_true]
            have hp := h.path_ok j d hsj
            exact ⟨hp.ne_nil, hp.edge, hp.head, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
              fun e he => ⟨(hp.tail e he).1, update_bool_true.mpr (.inr (hp.tail e he).2)⟩,
              fun e he => update_bool_true.mpr (.inr (hp.tree e he))⟩
      · rw [ite_eq_right hGi₀] at hsd
        have hcond : (!Function.update s.visV j₁ true j && G (i₀, j) &&
            match s.slack j with
            | none => true
            | some cur => decide (kmSlack w s.exU s.exV i₀ j < cur)) = false := by
          simp [Bool.eq_false_iff.mpr hGi₀]
        rw [hcond, ite_eq_right Bool.false_ne_true]
        have hp := h.path_ok j d hsd
        exact ⟨hp.ne_nil, hp.edge, hp.head, hp.last, hp.chain, hp.nodup_fst, hp.nodup_snd,
          fun e he => ⟨(hp.tail e he).1, update_bool_true.mpr (.inr (hp.tail e he).2)⟩,
          fun e he => update_bool_true.mpr (.inr (hp.tree e he))⟩

/-! #### Non-emptiness of `kmArgmin` from existence of a perfect matching -/

omit [IsOrderedAddMonoid α] in
private theorem kmArgmin_ne_none_of_exists_perfectMatching
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀)
    {r : Fin n} {s : KMState n α} (h : KMInv G w r s) :
    kmArgmin s ≠ none := by
  intro hnone
  obtain ⟨M₀, hM₀⟩ := hPM
  obtain ⟨σ, rfl⟩ := exists_eq_permMatching hM₀
  let S := Finset.univ.filter fun i => s.visU i = true
  let T := Finset.univ.filter fun j => s.visV j = true
  have hS : S.card = T.card + 1 := card_visU_eq_visVCount_add_one h
  have hnot_sub : ¬ S.image σ ⊆ T := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective S σ.injective] at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨j, hjImg, hjNotT⟩ := hnot_sub
  obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hjImg
  have hiU : s.visU i = true := (Finset.mem_filter.mp hiS).2
  have hjV : s.visV (σ i) = false := by
    have : ¬ s.visV (σ i) = true := fun h1 => hjNotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    exact Bool.eq_false_iff.mpr this
  have hG : G (i, σ i) = true := hM₀.1.1 (i, σ i) (mem_permMatching.mpr rfl)
  obtain ⟨d, hsd, _⟩ := h.slack_le i (σ i) hiU hjV hG
  have hnil := kmArgmin_none hnone (σ i) hjV
  rw [hnil] at hsd
  cases hsd

private theorem visVCount_le {mate : Fin n → Option (Fin n)} {visV : Fin n → Bool}
    (hM : IsMatching G (kmMatching mate))
    (hv : ∀ j, visV j = true → ∃ i, mate j = some i) :
    visVCount visV ≤ (kmMatching mate).card := by
  rw [← card_matchedRight hM]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨i, hi⟩ := hv j (Finset.mem_filter.mp hj).2
  exact mem_matchedRight.mpr ⟨i, mem_kmMatching.mpr hi⟩

private theorem visVCount_update {visV : Fin n → Bool} {j₁ : Fin n} (hj₁ : visV j₁ = false) :
    visVCount (Function.update visV j₁ true) = visVCount visV + 1 := by
  unfold visVCount
  rw [← Finset.card_insert_of_notMem (s := Finset.univ.filter fun j => visV j = true)
    (a := j₁) (by simp [hj₁])]
  congr 1
  ext j
  simp [update_bool_true]

private theorem kmCard_lt_of_root_free {mate : Fin n → Option (Fin n)}
    (hM : IsMatching G (kmMatching mate)) {r : Fin n} (hr : ∀ j, mate j ≠ some r) :
    (kmMatching mate).card < n := by
  rw [← card_matchedLeft hM]
  have hnot : r ∉ matchedLeft (kmMatching mate) := fun h =>
    (mem_matchedLeft.mp h).elim fun v hv => hr v (mem_kmMatching.mp hv)
  simpa using Finset.card_lt_univ_of_notMem hnot

/-! #### Loop, single-phase `kmMatch`, and full `kmAlgorithm` correctness -/

private theorem kmLoop_spec
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀) {r : Fin n} :
    ∀ (fuel : ℕ) (s : KMState n α), KMInv G w r s →
      (kmMatching s.mate).card < fuel + visVCount s.visV →
      KMOuter G w (kmLoop G w fuel s).exU (kmLoop G w fuel s).exV (kmLoop G w fuel s).mate ∧
        matchedLeft (kmMatching (kmLoop G w fuel s).mate) =
          insert r (matchedLeft (kmMatching s.mate)) ∧
        (∑ i, (kmLoop G w fuel s).exU i) + (∑ j, (kmLoop G w fuel s).exV j) ≤
          (∑ i, s.exU i) + (∑ j, s.exV j) := by
  intro fuel s h hfuel
  induction fuel generalizing s with
  | zero =>
    have := visVCount_le h.matching h.visV_mate
    omega
  | succ fuel ih =>
    simp only [kmLoop]
    cases ha : kmArgmin s with
    | none =>
      exact absurd ha (kmArgmin_ne_none_of_exists_perfectMatching hPM h)
    | some p =>
      obtain ⟨j₁, δ⟩ := p
      dsimp only
      obtain ⟨hj₁, hsj₁, hmin⟩ := kmArgmin_some ha
      have hδ : 0 ≤ δ := h.slack_nonneg hsj₁
      have hD := kmInv_dual h hsj₁ hmin
      have hsum_le : (∑ i, (kmDual s δ).exU i) + (∑ j, (kmDual s δ).exV j) ≤
          (∑ i, s.exU i) + (∑ j, s.exV j) := by
        rw [kmDual_label_sum h δ]
        exact sub_le_self _ hδ
      have hs0 : (kmDual s δ).slack j₁ = some 0 := by
        simp [kmDual, hj₁, hsj₁]
      change KMOuter G w _ _ _ ∧ _ ∧ _
      cases hm : (kmDual s δ).mate j₁ with
      | none =>
        dsimp only
        obtain ⟨hO, hL⟩ := kmAugment hD hs0 hm
        exact ⟨hO, hL, hsum_le⟩
      | some i₀ =>
        dsimp only
        have hE := kmInv_extend hD hj₁ hs0 hm
        have hfuel' : (kmMatching (kmExtend G w (kmDual s δ) j₁ i₀).mate).card <
            fuel + visVCount (kmExtend G w (kmDual s δ) j₁ i₀).visV := by
          have hvc : visVCount (kmExtend G w (kmDual s δ) j₁ i₀).visV = visVCount s.visV + 1 :=
            visVCount_update hj₁
          rw [hvc]
          change (kmMatching s.mate).card < fuel + (visVCount s.visV + 1)
          omega
        obtain ⟨hO, hL, hsum'⟩ := ih (kmExtend G w (kmDual s δ) j₁ i₀) hE hfuel'
        refine ⟨hO, hL, hsum'.trans ?_⟩
        exact hsum_le

omit [IsOrderedAddMonoid α] in
private theorem kmInv_init {exU exV : Fin n → α} {mate : Fin n → Option (Fin n)} {r : Fin n}
    (h : KMOuter G w exU exV mate) (hr : r ∉ matchedLeft (kmMatching mate)) :
    KMInv G w r (kmInit G w exU exV mate r) := by
  refine ⟨h, fun j hj => hr (mem_matchedLeft.mpr ⟨j, mem_kmMatching.mpr hj⟩),
    fun j hj => by simp [kmInit] at hj,
    fun i => by simp [kmInit],
    fun j hj => by simp [kmInit] at hj,
    fun i j hi _ hG => ?_,
    fun j d hsd => ?_⟩
  · simp only [kmInit, decide_eq_true_eq] at hi ⊢
    subst hi
    exact ⟨kmSlack w exU exV i j, by simp [hG], le_rfl⟩
  · simp only [kmInit] at hsd ⊢
    by_cases hG : G (r, j) = true
    · rw [ite_eq_left hG] at hsd ⊢
      cases hsd
      refine ⟨List.cons_ne_nil _ _, fun e he => ?_, fun e he => ?_, fun e he => ?_,
        List.isChain_singleton _, by simp, by simp, fun e he => by simp at he, fun e he => ?_⟩
      · rcases List.mem_singleton.mp he with rfl; exact hG
      · cases he; exact ⟨rfl, rfl⟩
      · cases he; rfl
      · rcases List.mem_singleton.mp he with rfl; simp
    · rw [ite_eq_right hG] at hsd
      cases hsd

/-- **Single-phase specification (`Algorithm 2`, `main.tex:517-545`)**: starting from any `KMOuter`
state with unmatched row `r` on a square bipartite graph admitting a perfect matching, one
`kmMatch` phase produces a `KMOuter` state that additionally matches `r` and does not increase
the total label sum `∑ exU + ∑ exV` (`main.tex:677`). -/
theorem kmMatch_spec
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀)
    {exU exV : Fin n → α} {mate : Fin n → Option (Fin n)} {r : Fin n}
    (h : KMOuter G w exU exV mate) (hr : r ∉ matchedLeft (kmMatching mate)) :
    let res := kmMatch G w exU exV mate r
    KMOuter G w res.exU res.exV res.mate ∧
      matchedLeft (kmMatching res.mate) = insert r (matchedLeft (kmMatching mate)) ∧
      (∑ i, res.exU i) + (∑ j, res.exV j) ≤ (∑ i, exU i) + (∑ j, exV j) := by
  have hI := kmInv_init h hr
  have hlt := kmCard_lt_of_root_free h.matching (r := r)
    (fun j hj => hr (mem_matchedLeft.mpr ⟨j, mem_kmMatching.mpr hj⟩))
  have h0 : visVCount (kmInit G w exU exV mate r).visV = 0 := by simp [visVCount, kmInit]
  exact kmLoop_spec hPM n _ hI (by rw [h0]; exact hlt)

omit [IsOrderedAddMonoid α] in
/-- Initial state of `Algorithm 1` satisfies `KMOuter`. -/
theorem kmOuter_start (G : Fin n × Fin n → Bool) (w : Fin n × Fin n → α) :
    KMOuter G w (kmRowMax G w) (fun _ => 0) (fun _ => none) := by
  refine ⟨⟨fun e he => by simp [kmMatching] at he,
      fun u v₁ v₂ h₁ _ => by simp [kmMatching] at h₁,
      fun u₁ u₂ v h₁ _ => by simp [kmMatching] at h₁⟩,
    fun u v hG => ?_,
    fun i j hm => by cases hm⟩
  simpa only [add_zero] using kmRowMax_ge G w u v hG

private theorem kmRows_spec
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀) :
    ∀ (rows : List (Fin n)) (s : KMState n α), rows.Nodup →
      KMOuter G w s.exU s.exV s.mate →
      (∀ r ∈ rows, r ∉ matchedLeft (kmMatching s.mate)) →
      KMOuter G w (kmRows G w rows s).exU (kmRows G w rows s).exV (kmRows G w rows s).mate ∧
        matchedLeft (kmMatching (kmRows G w rows s).mate) =
          rows.toFinset ∪ matchedLeft (kmMatching s.mate) := by
  intro rows s hnd h hfree
  induction rows generalizing s with
  | nil => simpa [kmRows] using h
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hO, hL, _⟩ := kmMatch_spec hPM h (hfree r List.mem_cons_self)
    obtain ⟨hO', hL'⟩ := ih (kmMatch G w s.exU s.exV s.mate r) hnd.2 hO (by
      intro r' hr' hmem
      rw [hL, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hnd.1 hr'
      · exact hfree r' (List.mem_cons_of_mem _ hr') hmem)
    refine ⟨hO', ?_⟩
    simp only [kmRows]
    rw [hL', hL, List.toFinset_cons, Finset.union_insert, Finset.insert_union]

/-- Any `KMOuter` state whose matching covers every left vertex yields a maximum-weight perfect
matching certified by its feasible label and equivalence subgraph (`main.tex:658-660`). -/
theorem kmOuter_final {exU exV : Fin n → α} {mate : Fin n → Option (Fin n)}
    (h : KMOuter G w exU exV mate) (hL : matchedLeft (kmMatching mate) = Finset.univ) :
    IsMaxWeightPerfectMatching G w (kmMatching mate) ∧
      IsFeasibleLabel G w exU exV ∧
      IsPerfectMatching (equivalenceSubgraph G w exU exV) (kmMatching mate) ∧
      matchingWeight w (kmMatching mate) = (∑ u, exU u) + (∑ v, exV v) := by
  have hR : matchedRight (kmMatching mate) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [card_matchedRight h.matching, ← card_matchedLeft h.matching, hL, Finset.card_univ]
  have hMeq : IsPerfectMatching (equivalenceSubgraph G w exU exV) (kmMatching mate) := by
    refine ⟨⟨fun ⟨u, v⟩ he => ?_, h.matching.2.1, h.matching.2.2⟩, hL, hR⟩
    exact (equivalenceSubgraph_eq_true_iff G w exU exV (u, v)).mpr
      ⟨h.matching.1 (u, v) he, h.tight u v (mem_kmMatching.mp he)⟩
  obtain ⟨hopt, hsum⟩ := isMaxWeightPerfectMatching_of_equivalenceSubgraph h.feas hMeq
  exact ⟨hopt, h.feas, hMeq, hsum⟩

/-- **Correctness of Algorithm 1 (`KM`, `main.tex:489-503`, `656-660`)**: on any finite square
bipartite graph `G : Fin n × Fin n → Bool` admitting a perfect matching and any weight function
`w : Fin n × Fin n → α`, `kmAlgorithm G w` returns a maximum-weight perfect matching certified by
a feasible label and tight equivalence subgraph. -/
theorem kmAlgorithm_correct
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀) :
    let out := kmAlgorithm G w
    KMOuter G w out.exU out.exV out.mate ∧
      out.matching = kmMatching out.mate ∧
      IsMaxWeightPerfectMatching G w out.matching ∧
      IsFeasibleLabel G w out.exU out.exV ∧
      IsPerfectMatching (equivalenceSubgraph G w out.exU out.exV) out.matching ∧
      matchingWeight w out.matching = (∑ u, out.exU u) + (∑ v, out.exV v) := by
  let s₀ : KMState n α :=
    { exU := kmRowMax G w, exV := fun _ => 0, mate := fun _ => none,
      visU := fun _ => false, visV := fun _ => false,
      slack := fun _ => none, path := fun _ => [] }
  obtain ⟨hO, hL⟩ := kmRows_spec hPM (List.finRange n) s₀ (List.nodup_finRange n)
    (kmOuter_start G w) (fun r _ hr => by
      obtain ⟨v, hv⟩ := mem_matchedLeft.mp hr
      simp [s₀, kmMatching] at hv)
  have hLuniv : matchedLeft (kmMatching (kmRows G w (List.finRange n) s₀).mate) = Finset.univ := by
    rw [hL]
    exact Finset.eq_univ_of_forall fun u => Finset.mem_union_left _ (by simp)
  obtain ⟨hopt, hf, hMeq, hsum⟩ := kmOuter_final hO hLuniv
  exact ⟨hO, rfl, hopt, hf, hMeq, hsum⟩

/-- **Minimum-cost KM corollary (`main.tex:467`)**: running `kmAlgorithm` on negated costs `-c`
returns a minimum-cost perfect matching of `(G, c)`. -/
theorem kmMinCost_correct
    (hPM : ∃ M₀ : Finset (Fin n × Fin n), IsPerfectMatching G M₀)
    (c : Fin n × Fin n → α) :
    let out := kmMinCost G c
    KMOuter G (fun e => -c e) out.exU out.exV out.mate ∧
      IsMinCostPerfectMatching G c out.matching ∧
      IsFeasibleLabel G (fun e => -c e) out.exU out.exV ∧
      matchingCost c out.matching = -((∑ u, out.exU u) + (∑ v, out.exV v)) := by
  obtain ⟨hO, _, hmax, hf, _, hsum⟩ := kmAlgorithm_correct (w := fun e => -c e) hPM
  refine ⟨hO, (isMaxWeightPerfectMatching_neg_iff_isMinCostPerfectMatching G c _).mp hmax, hf, ?_⟩
  rw [matchingWeight_neg] at hsum
  exact neg_eq_iff_eq_neg.mp hsum

end Spec

end Papers.arxiv_2201_10049
