module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Meiburg, "Reduction Rules and ILP Are
   All You Need: Minimal Directed Feedback Vertex Set", arXiv:2208.01119,
   https://arxiv.org/abs/2208.01119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01119.Defs
public import Papers.arxiv_2208_01119.GeneralizedDesk

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Minimum Cover Reduction Rules for Mixed Cover + DFVS Problems (Section 3.3)

This module formalizes all nine minimum cover reduction rules of Section 3.3 (`main.tex:129-144`)
of Alex Meiburg, *Reduction Rules and ILP Are All You Need: Minimal Directed Feedback Vertex Set*
(`arXiv:2208.01119`), operating on a `MixedCoverProblem V` combining size-2 edges (`P.graph`),
larger cycle constraints (`P.bigSets`), and unreduced DFVS digraph constraints (`P.dfvsGraphs`).

## Main results

* `subsumption_bigSet_coverNum`, `subsumption_edge_coverNum`: **Rule 3.3.1 (`main.tex:135`)** —
  removing a superset `T` subsumed by another set `S ⊆ T` (or by a size-2 edge `{u, v} ⊆ T`)
  preserves feasible covers and `coverNum`.
* `dropDegreeZeroFromBigSet_coverNum`: **Rule 3.3.2 (`main.tex:136`)** — dropping a degree-0
  vertex belonging to no graphs and a unique big set `B₀` from `B₀` preserves `coverNum`.
* `bare_degree_one_coverNum`: **Rule 3.3.3 (`main.tex:137`)** — fixing the unique neighbor `u` of
  a bare degree-1 vertex `v` shifts `coverNum` by `1`.
* `bare_degree_two_simplicial_coverNum`, `bare_degree_two_fold_coverNum`:
  **Rule 3.3.4 (`main.tex:138`)** — simplicial degree-2 reduction and bare degree-2 vertex folding.
* `bare_simplicial_coverNum`: **Rule 3.3.5 (`main.tex:139`)** — dropping a bare simplicial vertex
  of arbitrary degree and adding its neighborhood (not required to be bare) to the cover shifts
  `coverNum` by `|N(v)|`.
* `mixed_domination_coverNum`: **Rule 3.3.6 (`main.tex:140`)** — mixed-problem vertex domination
  shifts `coverNum` by `1`.
* `funnel_reduction_coverNum`: **Rule 3.3.7 (`main.tex:141`)** — funnel reduction with big-set
  replication shifts `coverNum` by `1 + |N(u) ∩ N(v)|`.
* `bare_unconfined_coverNum`: **Rule 3.3.8 (`main.tex:142`)** — Xiao–Nagamochi unconfined vertex
  with bare witness set `S ∪ N(S)` shifts `coverNum` by `1`.
* `bare_generalizedDesk_coverNum`: **Rule 3.3.9 (`main.tex:143`)** — bare desk (and generalized
  desk) alternative-set reduction in a mixed cover problem shifts `coverNum` by `2 + |C|`.
-/

public section

namespace Papers.arxiv_2208_01119

variable {V : Type*}

/-! ### Helper lemma for single-vertex cardinality swaps -/

private theorem encard_diff_singleton_union_singleton_le {S : Set V} {v u : V} (hv : v ∈ S) :
    ((S \ {v}) ∪ {u}).encard ≤ S.encard := by
  have hsplit : (S \ {v}).encard + 1 = S.encard := by
    rw [← Set.encard_singleton v, ← Set.encard_union_eq disjoint_sdiff_self_left,
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hv)]
  calc
    ((S \ {v}) ∪ {u}).encard ≤ (S \ {v}).encard + ({u} : Set V).encard := Set.encard_union_le _ _
    _ = (S \ {v}).encard + 1 := by simp
    _ = S.encard := hsplit

private theorem coverNum_eq_fixInCover_of_infeasible {P : MixedCoverProblem V} {K : Set V}
    (hinf : ¬ ∃ S : Set V, P.IsCover S) :
    P.coverNum = (P.fixInCover K).coverNum + K.encard := by
  have hP : P.coverNum = ⊤ := MixedCoverProblem.coverNum_eq_top_of_not_exists hinf
  have hQ : (P.fixInCover K).coverNum = ⊤ :=
    MixedCoverProblem.coverNum_eq_top_of_not_exists fun ⟨S, hS⟩ ↦
      hinf ⟨S ∪ K, MixedCoverProblem.isCover_fixInCover_iff.mp hS⟩
  rw [hP, hQ, top_add]

/-! ### Rule 3.3.1 — Subsumption (`main.tex:135`) -/

/-- **Rule 3.3.1 (`main.tex:135`, big-set subsumption)**: if `S ∈ P.bigSets` and `S ⊆ T`, removing
`T` from `P.bigSets` (assuming `T ≠ S`) preserves feasible covers and `coverNum`. -/
theorem subsumption_bigSet_coverNum {P : MixedCoverProblem V} {S T : Set V}
    (hS : S ∈ P.bigSets) (hST : S ⊆ T) (hne : S ≠ T) :
    P.coverNum = (⟨P.graph, P.bigSets \ {T}, P.dfvsGraphs⟩ : MixedCoverProblem V).coverNum := by
  refine MixedCoverProblem.coverNum_congr fun X ↦ ?_
  simp only [MixedCoverProblem.isCover_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h B ⟨hB, _⟩
    exact h B hB
  · intro h B hB
    by_cases hBT : B = T
    · subst hBT
      obtain ⟨x, hxX, hxS⟩ := h S ⟨hS, hne⟩
      exact ⟨x, hxX, hST hxS⟩
    · exact h B ⟨hB, hBT⟩

/-- **Rule 3.3.1 (`main.tex:135`, edge subsumption)**: if `{u, v} ⊆ T` for a size-2 edge
`P.graph.Adj u v`, removing `T` from `P.bigSets` preserves feasible covers and `coverNum`. -/
theorem subsumption_edge_coverNum {P : MixedCoverProblem V} {u v : V} {T : Set V}
    (hadj : P.graph.Adj u v) (hu : u ∈ T) (hv : v ∈ T) :
    P.coverNum = (⟨P.graph, P.bigSets \ {T}, P.dfvsGraphs⟩ : MixedCoverProblem V).coverNum := by
  refine MixedCoverProblem.coverNum_congr fun X ↦ ?_
  simp only [MixedCoverProblem.isCover_iff]
  constructor
  · rintro ⟨hG, hB, hD⟩
    exact ⟨hG, fun B ⟨hm, _⟩ ↦ hB B hm, hD⟩
  · rintro ⟨hG, hB, hD⟩
    refine ⟨hG, fun B hm ↦ ?_, hD⟩
    by_cases hBT : B = T
    · subst hBT
      rcases hG hadj with huX | hvX
      · exact ⟨u, huX, hu⟩
      · exact ⟨v, hvX, hv⟩
    · exact hB B ⟨hm, hBT⟩

/-! ### Rule 3.3.2 — Degree-0 Vertex in a Single Big Set (`main.tex:136`) -/

/-- Replace big set `B₀` by `B₀ \ {v}` in `P.bigSets`. -/
def dropFromBigSet (P : MixedCoverProblem V) (v : V) (B₀ : Set V) : MixedCoverProblem V where
  graph := P.graph
  bigSets := (P.bigSets \ {B₀}) ∪ {B₀ \ {v}}
  dfvsGraphs := P.dfvsGraphs

/-- **Rule 3.3.2 (`main.tex:136`)**: if `v` has degree `0` in `P.graph`, belongs to no digraph
constraint, and belongs to a unique big set `B₀` with `(B₀ \ {v}).Nonempty`, then dropping `v`
from `B₀` preserves `coverNum`. -/
theorem dropDegreeZeroFromBigSet_coverNum {P : MixedCoverProblem V} {v : V} {B₀ : Set V}
    (hdeg0 : ∀ u : V, ¬ P.graph.Adj v u) (hnoG : P.NoGraph v)
    (hB₀ : B₀ ∈ P.bigSets) (huniq : ∀ B ∈ P.bigSets, v ∈ B → B = B₀)
    (hne : (B₀ \ {v}).Nonempty) :
    P.coverNum = (dropFromBigSet P v B₀).coverNum := by
  apply le_antisymm
  · by_cases hfeas : ∃ S, (dropFromBigSet P v B₀).IsCover S
    · obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
      rw [← hScard]
      have hPcov : P.IsCover S := by
        obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
        refine MixedCoverProblem.isCover_iff.mpr ⟨hG, fun B hm ↦ ?_, hD⟩
        by_cases hBB₀ : B = B₀
        · subst hBB₀
          obtain ⟨x, hxS, hxB, _⟩ := hB (B \ {v}) (Or.inr rfl)
          exact ⟨x, hxS, hxB⟩
        · exact hB B (Or.inl ⟨hm, hBB₀⟩)
      exact hPcov.coverNum_le
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas]; exact le_top
  · by_cases hfeas : ∃ S, P.IsCover S
    · obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
      rw [← hScard]
      obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
      by_cases hvS : v ∈ S
      · obtain ⟨w, hwB₀, hwv⟩ := hne
        let S' : Set V := (S \ {v}) ∪ {w}
        have hS'cov : (dropFromBigSet P v B₀).IsCover S' := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y hadj
            have hxv : x ≠ v := fun h ↦ hdeg0 y (h ▸ hadj)
            have hyv : y ≠ v := fun h ↦ hdeg0 x (h ▸ hadj.symm)
            rcases hG hadj with hxS | hyS
            · exact Or.inl (Or.inl ⟨hxS, hxv⟩)
            · exact Or.inr (Or.inl ⟨hyS, hyv⟩)
          · rintro B (⟨hm, hneB⟩ | rfl)
            · obtain ⟨x, hxS, hxB⟩ := hB B hm
              have hxv : x ≠ v := fun h ↦ hneB (huniq B hm (h ▸ hxB))
              exact ⟨x, Or.inl ⟨hxS, hxv⟩, hxB⟩
            · exact ⟨w, Or.inr rfl, hwB₀, hwv⟩
          · intro G hGmem
            exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph hnoG hGmem (hD G hGmem)).mono_set
              Set.subset_union_left
        exact hS'cov.coverNum_le.trans (encard_diff_singleton_union_singleton_le hvS)
      · have hScov' : (dropFromBigSet P v B₀).IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨hG, ?_, hD⟩
          rintro B (⟨hm, _⟩ | rfl)
          · exact hB B hm
          · obtain ⟨x, hxS, hxB₀⟩ := hB B₀ hB₀
            exact ⟨x, hxS, hxB₀, fun h ↦ hvS (h ▸ hxS)⟩
        exact hScov'.coverNum_le
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas]; exact le_top

/-! ### Rules 3.3.3 & 3.3.5 — Bare Simplicial Vertex (and Degree-1 / Degree-2 Special Cases) -/

/-- **Rule 3.3.5 (`main.tex:139`, bare simplicial vertex of arbitrary degree)**: if `v` is bare and
`N(v)` is a clique in `P.graph` (the neighbors of `v` need *not* be bare), then there is a minimum
cover containing `N(v)` (and excluding `v`), shifting `coverNum` by `|N(v)|`. -/
theorem bare_simplicial_coverNum {P : MixedCoverProblem V} {v : V}
    (hbare : P.IsBare v) (hcliq : P.graph.IsClique (P.graph.neighborSet v)) :
    P.coverNum =
      (P.fixInCover (P.graph.neighborSet v)).coverNum + (P.graph.neighborSet v).encard := by
  by_cases hfeas : ∃ S, P.IsCover S
  · refine MixedCoverProblem.coverNum_eq_fixInCover_add ?_
    obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
    by_cases hsub : P.graph.neighborSet v ⊆ S
    · exact ⟨S, hScov, hScard, hsub⟩
    · obtain ⟨u, huN, huS⟩ := Set.not_subset.mp hsub
      obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
      obtain ⟨hBbare, hGbare⟩ := MixedCoverProblem.isBare_iff.mp hbare
      have hvS : v ∈ S := (hG huN).resolve_right huS
      let S' : Set V := (S \ {v}) ∪ {u}
      have hNS' : P.graph.neighborSet v ⊆ S' := by
        intro w hwN
        by_cases hwu : w = u
        · exact Or.inr hwu
        · have huw : P.graph.Adj u w := hcliq huN hwN (Ne.symm hwu)
          have hwS : w ∈ S := (hG huw).resolve_left huS
          have hwv : w ≠ v := fun h ↦ P.graph.loopless.irrefl v (h ▸ hwN)
          exact Or.inl ⟨hwS, hwv⟩
      have hS'cov : P.IsCover S' := by
        refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
        · intro x y hadj
          by_cases hxv : x = v
          · subst hxv; exact Or.inr (hNS' hadj)
          · by_cases hyv : y = v
            · subst hyv; exact Or.inl (hNS' hadj.symm)
            · rcases hG hadj with hxS | hyS
              · exact Or.inl (Or.inl ⟨hxS, hxv⟩)
              · exact Or.inr (Or.inl ⟨hyS, hyv⟩)
        · intro B hm
          obtain ⟨x, hxS, hxB⟩ := hB B hm
          have hxv : x ≠ v := fun h ↦ hBbare B hm (h ▸ hxB)
          exact ⟨x, Or.inl ⟨hxS, hxv⟩, hxB⟩
        · intro G hGmem
          exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph hGbare hGmem (hD G hGmem)).mono_set
            Set.subset_union_left
      have hS'card : S'.encard = P.coverNum :=
        le_antisymm ((encard_diff_singleton_union_singleton_le hvS).trans_eq hScard)
          hS'cov.coverNum_le
      exact ⟨S', hS'cov, hS'card, hNS'⟩
  · exact coverNum_eq_fixInCover_of_infeasible hfeas

/-- **Rule 3.3.3 (`main.tex:137`, bare degree-1 vertex)**: if `v` is bare and has unique
size-2 neighbor `u`, adding `u` to the cover shifts `coverNum` by `1`. -/
theorem bare_degree_one_coverNum {P : MixedCoverProblem V} {v u : V}
    (hbare : P.IsBare v) (hvu : P.graph.Adj v u) (huniq : ∀ w : V, P.graph.Adj v w → w = u) :
    P.coverNum = (P.fixInCover {u}).coverNum + 1 := by
  have hN : P.graph.neighborSet v = {u} := by
    ext w
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hvu⟩
  have hcliq : P.graph.IsClique (P.graph.neighborSet v) := by
    rw [hN]; exact SimpleGraph.isClique_singleton u
  have h := bare_simplicial_coverNum hbare hcliq
  simpa [hN] using h

/-- **Rule 3.3.4, simplicial case (`main.tex:138`)**: if `v` is bare with degree-2 neighbors
`u, w` (`u ≠ w`) sharing edge `P.graph.Adj u w`, adding `{u, w}` to the cover shifts `coverNum`
by `2`. -/
theorem bare_degree_two_simplicial_coverNum {P : MixedCoverProblem V} {v u w : V}
    (hbare : P.IsBare v) (huw_ne : u ≠ w) (huw : P.graph.Adj u w)
    (hN : P.graph.neighborSet v = {u, w}) :
    P.coverNum = (P.fixInCover {u, w}).coverNum + 2 := by
  have hcliq : P.graph.IsClique (P.graph.neighborSet v) := by
    rw [hN]
    rintro x (rfl | rfl) y (rfl | rfl) hne
    · exact (hne rfl).elim
    · exact huw
    · exact huw.symm
    · exact (hne rfl).elim
  have h := bare_simplicial_coverNum hbare hcliq
  simpa [hN, Set.encard_pair huw_ne] using h

/-! ### Rule 3.3.4 — Bare Degree-2 Folding (`main.tex:138`) -/

/-- Fold a bare degree-2 vertex `v` with bare non-adjacent neighbors `u, w` into the single vertex
`v` adjacent to `(N(u) ∪ N(w)) \ {u, v, w}` (Fellows et al. 2018; `main.tex:138`). -/
def foldDegreeTwo (P : MixedCoverProblem V) (v u w : V) : MixedCoverProblem V where
  graph :=
    { Adj x y :=
        x ≠ y ∧ x ≠ u ∧ x ≠ w ∧ y ≠ u ∧ y ≠ w ∧
        ((x ≠ v ∧ y ≠ v ∧ P.graph.Adj x y) ∨
         (x = v ∧ (P.graph.Adj u y ∨ P.graph.Adj w y)) ∨
         (y = v ∧ (P.graph.Adj u x ∨ P.graph.Adj w x)))
      symm := ⟨by
        intro x y ⟨hne, hxu, hxw, hyu, hyw, h⟩
        refine ⟨hne.symm, hyu, hyw, hxu, hxw, ?_⟩
        rcases h with ⟨hxv, hyv, hadj⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
        · exact Or.inl ⟨hyv, hxv, hadj.symm⟩
        · exact Or.inr (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨rfl, h2⟩)⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  bigSets := P.bigSets
  dfvsGraphs := P.dfvsGraphs

/-- **Rule 3.3.4, folding case (`main.tex:138`)**: if `v, u, w` are bare, `N(v) = {u, w}` with
`u ≠ w` and `¬ P.graph.Adj u w`, then folding `{u, v, w}` shifts `coverNum` by `1`. -/
theorem bare_degree_two_fold_coverNum {P : MixedCoverProblem V} {v u w : V}
    (hbv : P.IsBare v) (hbu : P.IsBare u) (hbw : P.IsBare w)
    (huw_ne : u ≠ w) (hnuw : ¬ P.graph.Adj u w)
    (hN : P.graph.neighborSet v = {u, w}) :
    P.coverNum = (foldDegreeTwo P v u w).coverNum + 1 := by
  have hvu : P.graph.Adj v u := by
    have : u ∈ P.graph.neighborSet v := by rw [hN]; exact Or.inl rfl
    exact this
  have hvw : P.graph.Adj v w := by
    have : w ∈ P.graph.neighborSet v := by rw [hN]; exact Or.inr rfl
    exact this
  have hvu_ne : v ≠ u := hvu.ne
  have hvw_ne : v ≠ w := hvw.ne
  obtain ⟨hbvB, hbvG⟩ := MixedCoverProblem.isBare_iff.mp hbv
  obtain ⟨hbuB, hbuG⟩ := MixedCoverProblem.isBare_iff.mp hbu
  obtain ⟨hbwB, hbwG⟩ := MixedCoverProblem.isBare_iff.mp hbw
  apply le_antisymm
  · by_cases hfeas : ∃ T, (foldDegreeTwo P v u w).IsCover T
    · obtain ⟨T, hTcard, hTcov⟩ := MixedCoverProblem.coverNum_exists hfeas
      obtain ⟨hTG, hTB, hTD⟩ := MixedCoverProblem.isCover_iff.mp hTcov
      rw [← hTcard]
      by_cases hvT : v ∈ T
      · -- Lift `T` (containing folded vertex `v`) to `(T \ {v}) ∪ {u, w}`.
        let S : Set V := (T \ {v}) ∪ {u, w}
        have hScov : P.IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y hadj
            by_cases hxu : x = u
            · exact Or.inl (Or.inr (Or.inl hxu))
            · by_cases hxw : x = w
              · exact Or.inl (Or.inr (Or.inr hxw))
              · by_cases hyu : y = u
                · exact Or.inr (Or.inr (Or.inl hyu))
                · by_cases hyw : y = w
                  · exact Or.inr (Or.inr (Or.inr hyw))
                  · have hxv : x ≠ v := by
                      rintro rfl
                      have : y ∈ ({u, w} : Set V) := hN ▸ hadj
                      exact this.elim hyu hyw
                    have hyv : y ≠ v := by
                      rintro rfl
                      have : x ∈ ({u, w} : Set V) := hN ▸ hadj.symm
                      exact this.elim hxu hxw
                    rcases hTG ⟨hadj.ne, hxu, hxw, hyu, hyw, Or.inl ⟨hxv, hyv, hadj⟩⟩ with h | h
                    · exact Or.inl (Or.inl ⟨h, hxv⟩)
                    · exact Or.inr (Or.inl ⟨h, hyv⟩)
          · intro B hm
            obtain ⟨x, hxT, hxB⟩ := hTB B hm
            have hxv : x ≠ v := fun h ↦ hbvB B hm (h ▸ hxB)
            exact ⟨x, Or.inl ⟨hxT, hxv⟩, hxB⟩
          · intro G hGmem
            exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph hbvG hGmem (hTD G hGmem)).mono_set
              Set.subset_union_left
        have hsplit : (T \ {v}).encard + 1 = T.encard := by
          rw [← Set.encard_singleton v, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvT)]
        calc
          P.coverNum ≤ S.encard := hScov.coverNum_le
          _ ≤ (T \ {v}).encard + ({u, w} : Set V).encard := Set.encard_union_le _ _
          _ = (T \ {v}).encard + (1 + 1) := by rw [Set.encard_pair huw_ne]; norm_num
          _ = (T \ {v}).encard + 1 + 1 := by rw [add_assoc]
          _ = T.encard + 1 := by rw [hsplit]
      · -- Lift `T` (excluding folded vertex `v`) to `T ∪ {v}`.
        let S : Set V := T ∪ {v}
        have hScov : P.IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y hadj
            by_cases hxv : x = v
            · exact Or.inl (Or.inr hxv)
            · by_cases hyv : y = v
              · exact Or.inr (Or.inr hyv)
              · by_cases hxu : x = u
                · subst x
                  have hyu : y ≠ u := hadj.ne.symm
                  have hyw : y ≠ w := fun h ↦ hnuw (h ▸ hadj)
                  have hyT : y ∈ T := (hTG ⟨Ne.symm hyv, hvu_ne, hvw_ne, hyu, hyw,
                    Or.inr (Or.inl ⟨rfl, Or.inl hadj⟩)⟩).resolve_left hvT
                  exact Or.inr (Or.inl hyT)
                · by_cases hxw : x = w
                  · subst x
                    have hyu : y ≠ u := fun h ↦ hnuw (h ▸ hadj.symm)
                    have hyw : y ≠ w := hadj.ne.symm
                    have hyT : y ∈ T := (hTG ⟨Ne.symm hyv, hvu_ne, hvw_ne, hyu, hyw,
                      Or.inr (Or.inl ⟨rfl, Or.inr hadj⟩)⟩).resolve_left hvT
                    exact Or.inr (Or.inl hyT)
                  · by_cases hyu : y = u
                    · subst y
                      have hxT : x ∈ T := (hTG ⟨Ne.symm hxv, hvu_ne, hvw_ne, hxu, hxw,
                        Or.inr (Or.inl ⟨rfl, Or.inl hadj.symm⟩)⟩).resolve_left hvT
                      exact Or.inl (Or.inl hxT)
                    · by_cases hyw : y = w
                      · subst y
                        have hxT : x ∈ T := (hTG ⟨Ne.symm hxv, hvu_ne, hvw_ne, hxu, hxw,
                          Or.inr (Or.inl ⟨rfl, Or.inr hadj.symm⟩)⟩).resolve_left hvT
                        exact Or.inl (Or.inl hxT)
                      · rcases hTG ⟨hadj.ne, hxu, hxw, hyu, hyw, Or.inl ⟨hxv, hyv, hadj⟩⟩ with h | h
                        · exact Or.inl (Or.inl h)
                        · exact Or.inr (Or.inl h)
          · intro B hm
            obtain ⟨x, hxT, hxB⟩ := hTB B hm
            exact ⟨x, Or.inl hxT, hxB⟩
          · intro G hGmem
            exact (hTD G hGmem).mono_set Set.subset_union_left
        calc
          P.coverNum ≤ S.encard := hScov.coverNum_le
          _ ≤ T.encard + ({v} : Set V).encard := Set.encard_union_le _ _
          _ = T.encard + 1 := by simp
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas, top_add]
      exact le_top
  · by_cases hfeas : ∃ S, P.IsCover S
    · obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
      obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
      rw [← hScard]
      -- Normalize `S`: either `{u, w} ⊆ S` (fold to `(S \ {u, w}) ∪ {v}`), or `u, w ∉ S ∧ v ∈ S`
      -- (fold to `S \ {v}`), or exactly one of `u, w` is in `S` (swap `v` for the missing one!).
      by_cases huS : u ∈ S <;> by_cases hwS : w ∈ S
      · -- Both `u, w ∈ S`: fold to `T = (S \ {u, w}) ∪ {v}`.
        let T : Set V := (S \ {u, w}) ∪ {v}
        have hTcov : (foldDegreeTwo P v u w).IsCover T := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y ⟨_, hxu, hxw, hyu, hyw, hedge⟩
            rcases hedge with ⟨_, _, hadj⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rcases hG hadj with hxS | hyS
              · exact Or.inl (Or.inl ⟨hxS, by simp [hxu, hxw]⟩)
              · exact Or.inr (Or.inl ⟨hyS, by simp [hyu, hyw]⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (Or.inr rfl)
          · intro B hm
            obtain ⟨x, hxS, hxB⟩ := hB B hm
            have hxu : x ≠ u := fun h ↦ hbuB B hm (h ▸ hxB)
            have hxw : x ≠ w := fun h ↦ hbwB B hm (h ▸ hxB)
            exact ⟨x, Or.inl ⟨hxS, by simp [hxu, hxw]⟩, hxB⟩
          · intro G hGmem
            have h1 := MixedCoverProblem.isDFVS_sdiff_of_noGraph hbuG hGmem (hD G hGmem)
            have h2 := MixedCoverProblem.isDFVS_sdiff_of_noGraph hbwG hGmem h1
            have heq : (S \ {u}) \ {w} = S \ {u, w} := by ext x; simp; tauto
            rw [heq] at h2
            exact h2.mono_set Set.subset_union_left
        have hsplit : (S \ {u, w}).encard + 2 = S.encard := by
          rw [← Set.encard_pair huw_ne, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (by rintro x (rfl | rfl) <;> assumption)]
        calc
          (foldDegreeTwo P v u w).coverNum + 1 ≤ T.encard + 1 := add_le_add_left hTcov.coverNum_le 1
          _ ≤ ((S \ {u, w}).encard + ({v} : Set V).encard) + 1 :=
            add_le_add_left (Set.encard_union_le _ _) 1
          _ = (S \ {u, w}).encard + 2 := by simp [add_assoc]; norm_num
          _ = S.encard := hsplit
      · -- `u ∈ S, w ∉ S`: must have `v ∈ S`; take `T = S \ {u}` (wait: `v ∈ T`!).
        have hvS : v ∈ S := (hG hvw).resolve_right hwS
        let T : Set V := S \ {u}
        have hTcov : (foldDegreeTwo P v u w).IsCover T := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y ⟨_, hxu, _, hyu, _, hedge⟩
            rcases hedge with ⟨_, _, hadj⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rcases hG hadj with hxS | hyS
              · exact Or.inl ⟨hxS, hxu⟩
              · exact Or.inr ⟨hyS, hyu⟩
            · exact Or.inl ⟨hvS, hvu_ne⟩
            · exact Or.inr ⟨hvS, hvu_ne⟩
          · intro B hm
            obtain ⟨x, hxS, hxB⟩ := hB B hm
            exact ⟨x, ⟨hxS, fun h ↦ hbuB B hm (h ▸ hxB)⟩, hxB⟩
          · intro G hGmem
            exact MixedCoverProblem.isDFVS_sdiff_of_noGraph hbuG hGmem (hD G hGmem)
        have hsplit : (S \ {u}).encard + 1 = S.encard := by
          rw [← Set.encard_singleton u, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr huS)]
        exact (add_le_add_left hTcov.coverNum_le 1).trans_eq hsplit
      · -- `u ∉ S, w ∈ S`: symmetric, `v ∈ S`, take `T = S \ {w}`!
        have hvS : v ∈ S := (hG hvu).resolve_right huS
        let T : Set V := S \ {w}
        have hTcov : (foldDegreeTwo P v u w).IsCover T := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y ⟨_, _, hxw, _, hyw, hedge⟩
            rcases hedge with ⟨_, _, hadj⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rcases hG hadj with hxS | hyS
              · exact Or.inl ⟨hxS, hxw⟩
              · exact Or.inr ⟨hyS, hyw⟩
            · exact Or.inl ⟨hvS, hvw_ne⟩
            · exact Or.inr ⟨hvS, hvw_ne⟩
          · intro B hm
            obtain ⟨x, hxS, hxB⟩ := hB B hm
            exact ⟨x, ⟨hxS, fun h ↦ hbwB B hm (h ▸ hxB)⟩, hxB⟩
          · intro G hGmem
            exact MixedCoverProblem.isDFVS_sdiff_of_noGraph hbwG hGmem (hD G hGmem)
        have hsplit : (S \ {w}).encard + 1 = S.encard := by
          rw [← Set.encard_singleton w, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hwS)]
        exact (add_le_add_left hTcov.coverNum_le 1).trans_eq hsplit
      · -- `u ∉ S, w ∉ S`: must have `v ∈ S`, and all of `N(u) ∪ N(w)` is in `S`, so `T = S \ {v}`!
        have hvS : v ∈ S := (hG hvu).resolve_right huS
        let T : Set V := S \ {v}
        have hTcov : (foldDegreeTwo P v u w).IsCover T := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y ⟨hne, _, _, _, _, hedge⟩
            rcases hedge with ⟨hxv, hyv, hadj⟩ | ⟨rfl, hyN⟩ | ⟨rfl, hxN⟩
            · rcases hG hadj with hxS | hyS
              · exact Or.inl ⟨hxS, hxv⟩
              · exact Or.inr ⟨hyS, hyv⟩
            · have hyS : y ∈ S := hyN.elim (fun h ↦ (hG h).resolve_left huS)
                (fun h ↦ (hG h).resolve_left hwS)
              exact Or.inr ⟨hyS, hne.symm⟩
            · have hxS : x ∈ S := hxN.elim (fun h ↦ (hG h).resolve_left huS)
                (fun h ↦ (hG h).resolve_left hwS)
              exact Or.inl ⟨hxS, hne⟩
          · intro B hm
            obtain ⟨x, hxS, hxB⟩ := hB B hm
            exact ⟨x, ⟨hxS, fun h ↦ hbvB B hm (h ▸ hxB)⟩, hxB⟩
          · intro G hGmem
            exact MixedCoverProblem.isDFVS_sdiff_of_noGraph hbvG hGmem (hD G hGmem)
        have hsplit : (S \ {v}).encard + 1 = S.encard := by
          rw [← Set.encard_singleton v, ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hvS)]
        exact (add_le_add_left hTcov.coverNum_le 1).trans_eq hsplit
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas]
      exact le_top

/-! ### Rule 3.3.6 — Vertex Domination in Mixed Cover (`main.tex:140`) -/

/-- **Rule 3.3.6 (`main.tex:140`, mixed-cover vertex domination)**: if `v` dominates its neighbor
`u` (every neighbor `w ≠ v` of `u` is a neighbor of `v`, every big set containing `u` contains `v`,
and `u` belongs to no digraph constraint), then fixing `v` into the cover shifts `coverNum` by
`1`. -/
theorem mixed_domination_coverNum {P : MixedCoverProblem V} {u v : V}
    (huv : P.graph.Adj u v)
    (hNdom : ∀ w : V, P.graph.Adj u w → w ≠ v → P.graph.Adj v w)
    (hBdom : ∀ B ∈ P.bigSets, u ∈ B → v ∈ B)
    (hnoG : P.NoGraph u) :
    P.coverNum = (P.fixInCover {v}).coverNum + 1 := by
  by_cases hfeas : ∃ S, P.IsCover S
  · have h := MixedCoverProblem.coverNum_eq_fixInCover_add (P := P) (K := {v}) ?_
    · simpa using h
    · obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
      by_cases hvS : v ∈ S
      · exact ⟨S, hScov, hScard, Set.singleton_subset_iff.mpr hvS⟩
      · obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
        have huS : u ∈ S := (hG huv).resolve_right hvS
        let S' : Set V := (S \ {u}) ∪ {v}
        have hS'cov : P.IsCover S' := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y hadj
            by_cases hxu : x = u
            · subst hxu
              by_cases hyv : y = v
              · exact Or.inr (Or.inr hyv)
              · exact Or.inr (Or.inl ⟨(hG (hNdom y hadj hyv)).resolve_left hvS, hadj.ne.symm⟩)
            · by_cases hyu : y = u
              · subst hyu
                by_cases hxv : x = v
                · exact Or.inl (Or.inr hxv)
                · exact Or.inl (Or.inl ⟨(hG (hNdom x hadj.symm hxv)).resolve_left hvS, hadj.ne⟩)
              · rcases hG hadj with hxS | hyS
                · exact Or.inl (Or.inl ⟨hxS, hxu⟩)
                · exact Or.inr (Or.inl ⟨hyS, hyu⟩)
          · intro B hm
            obtain ⟨x, hxS, hxB⟩ := hB B hm
            by_cases hxu : x = u
            · subst hxu
              exact ⟨v, Or.inr rfl, hBdom B hm hxB⟩
            · exact ⟨x, Or.inl ⟨hxS, hxu⟩, hxB⟩
          · intro G hGmem
            exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph hnoG hGmem (hD G hGmem)).mono_set
              Set.subset_union_left
        have hS'card : S'.encard = P.coverNum :=
          le_antisymm ((encard_diff_singleton_union_singleton_le huS).trans_eq hScard)
            hS'cov.coverNum_le
        exact ⟨S', hS'cov, hS'card, Set.singleton_subset_iff.mpr (Or.inr rfl)⟩
  · simpa using coverNum_eq_fixInCover_of_infeasible (K := {v}) hfeas

/-! ### Rule 3.3.7 — Funnel Reduction with Big-Set Replication (`main.tex:141`) -/

/-- Reduced mixed cover problem for a funnel `u - v - N(v) \ {u}` (`main.tex:141`):
remove `{u, v} ∪ K` (where `K = N(u) ∩ N(v)`), add size-2 edges between
`Rv = N(v) \ (N(u) ∪ {u})` and `Ru = N(u) \ (N(v) ∪ {v})`, keep unaffected big sets disjoint from
`{u, v} ∪ K`, replicate each big set `C ∋ u` (disjoint from `K`) as `(C \ {u}) ∪ {w}` for every
`w ∈ Rv`, and delete `K` from every digraph constraint. -/
def reduceFunnel (P : MixedCoverProblem V) (u v : V) : MixedCoverProblem V :=
  let K := P.graph.neighborSet u ∩ P.graph.neighborSet v
  let Rv := P.graph.neighborSet v \ (P.graph.neighborSet u ∪ {u})
  let Ru := P.graph.neighborSet u \ (P.graph.neighborSet v ∪ {v})
  let R := {u, v} ∪ K
  { graph :=
      { Adj x y :=
          x ≠ y ∧ x ∉ R ∧ y ∉ R ∧
          (P.graph.Adj x y ∨ (x ∈ Rv ∧ y ∈ Ru) ∨ (x ∈ Ru ∧ y ∈ Rv))
        symm := ⟨by
          intro x y ⟨hne, hxR, hyR, h⟩
          refine ⟨hne.symm, hyR, hxR, ?_⟩
          rcases h with h1 | h2 | h3
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inr ⟨h2.2, h2.1⟩)
          · exact Or.inr (Or.inl ⟨h3.2, h3.1⟩)⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    bigSets :=
      {C ∈ P.bigSets | Disjoint R C} ∪
      {D : Set V | ∃ C ∈ P.bigSets, u ∈ C ∧ Disjoint K C ∧ ∃ w ∈ Rv, D = (C \ {u}) ∪ {w}}
    dfvsGraphs := (fun G ↦ deleteVerts G K) '' P.dfvsGraphs }

/-- **Rule 3.3.7 (`main.tex:141`, funnel reduction with big-set replication)**: if
`P.graph.Adj u v`, `N(v) \ {u}` is a clique, `v` is bare, and `u` belongs to no digraph constraint,
then `P.coverNum = (reduceFunnel P u v).coverNum + 1 + |N(u) ∩ N(v)|`. -/
theorem funnel_reduction_coverNum {P : MixedCoverProblem V} {u v : V}
    (huv : P.graph.Adj u v) (hcliq : P.graph.IsClique (P.graph.neighborSet v \ {u}))
    (hbv : P.IsBare v) (hnoGu : P.NoGraph u) :
    P.coverNum =
      (reduceFunnel P u v).coverNum + 1 +
        (P.graph.neighborSet u ∩ P.graph.neighborSet v).encard := by
  let K := P.graph.neighborSet u ∩ P.graph.neighborSet v
  let Rv := P.graph.neighborSet v \ (P.graph.neighborSet u ∪ {u})
  let Ru := P.graph.neighborSet u \ (P.graph.neighborSet v ∪ {v})
  let R := {u, v} ∪ K
  obtain ⟨hbvB, hbvG⟩ := MixedCoverProblem.isBare_iff.mp hbv
  have huK : u ∉ K := fun h ↦ P.graph.loopless.irrefl u h.1
  have hvK : v ∉ K := fun h ↦ P.graph.loopless.irrefl v h.2
  have huv_ne : u ≠ v := huv.ne
  have hRv_disj_R : Disjoint Rv R := by
    rw [Set.disjoint_left]
    rintro x ⟨hxNv, hxNuu⟩ ((hxu | hxv) | hxK)
    · exact hxNuu (Or.inr hxu)
    · exact P.graph.loopless.irrefl v (hxv ▸ hxNv)
    · exact hxNuu (Or.inl hxK.1)
  have hRu_disj_R : Disjoint Ru R := by
    rw [Set.disjoint_left]
    rintro x ⟨hxNu, hxNvv⟩ ((hxu | hxv) | hxK)
    · exact P.graph.loopless.irrefl u (hxu ▸ hxNu)
    · exact hxNvv (Or.inr hxv)
    · exact hxNvv (Or.inl hxK.2)
  have hRv_disj_Ru : Disjoint Rv Ru := by
    rw [Set.disjoint_left]
    rintro x ⟨hxNv, hxNuu⟩ ⟨hxNu, _⟩
    exact hxNuu (Or.inl hxNu)
  apply le_antisymm
  · -- Direction 1: `P.coverNum ≤ (reduceFunnel P u v).coverNum + 1 + K.encard`.
    by_cases hfeas : ∃ T, (reduceFunnel P u v).IsCover T
    · obtain ⟨T, hTcard, hTcov⟩ := MixedCoverProblem.coverNum_exists hfeas
      obtain ⟨hTG, hTB, hTD⟩ := MixedCoverProblem.isCover_iff.mp hTcov
      rw [← hTcard]
      by_cases hRvT : Rv ⊆ T
      · -- Lift `T` to `S = T ∪ {u} ∪ K`.
        let S : Set V := T ∪ {u} ∪ K
        have hScov : P.IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y hadj
            by_cases hxK : x ∈ K
            · exact Or.inl (Or.inr hxK)
            · by_cases hyK : y ∈ K
              · exact Or.inr (Or.inr hyK)
              · by_cases hxu : x = u
                · exact Or.inl (Or.inl (Or.inr hxu))
                · by_cases hyu : y = u
                  · exact Or.inr (Or.inl (Or.inr hyu))
                  · by_cases hxv : x = v
                    · subst hxv
                      have hyRv : y ∈ Rv := ⟨hadj, fun h ↦ h.elim (fun h1 ↦ hyK ⟨h1, hadj⟩) hyu⟩
                      exact Or.inr (Or.inl (Or.inl (hRvT hyRv)))
                    · by_cases hyv : y = v
                      · subst hyv
                        have hxRv : x ∈ Rv :=
                          ⟨hadj.symm, fun h ↦ h.elim (fun h1 ↦ hxK ⟨h1, hadj.symm⟩) hxu⟩
                        exact Or.inl (Or.inl (Or.inl (hRvT hxRv)))
                      · have hxR : x ∉ R := by rintro ((rfl | rfl) | h) <;> contradiction
                        have hyR : y ∉ R := by rintro ((rfl | rfl) | h) <;> contradiction
                        rcases hTG ⟨hadj.ne, hxR, hyR, Or.inl hadj⟩ with h | h
                        · exact Or.inl (Or.inl (Or.inl h))
                        · exact Or.inr (Or.inl (Or.inl h))
          · intro C hC
            by_cases huC : u ∈ C
            · exact ⟨u, Or.inl (Or.inr rfl), huC⟩
            · by_cases hKC : (K ∩ C).Nonempty
              · obtain ⟨x, hxK, hxC⟩ := hKC
                exact ⟨x, Or.inr hxK, hxC⟩
              · have hdisjRC : Disjoint R C := by
                  rw [Set.disjoint_left]
                  rintro x ((rfl | rfl) | hxK) hxC
                  · exact huC hxC
                  · exact hbvB C hC hxC
                  · exact hKC ⟨x, hxK, hxC⟩
                obtain ⟨x, hxT, hxC⟩ := hTB C (Or.inl ⟨hC, hdisjRC⟩)
                exact ⟨x, Or.inl (Or.inl hxT), hxC⟩
          · intro G hGmem
            have hDG := hTD (deleteVerts G K) ⟨G, hGmem, rfl⟩
            rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm] at hDG
            refine (isDFVS_iff_acyclic.mpr hDG).mono_set ?_
            rintro x (hxT | hxK)
            · exact Or.inl (Or.inl hxT)
            · exact Or.inr hxK
        calc
          P.coverNum ≤ S.encard := hScov.coverNum_le
          _ ≤ (T ∪ {u}).encard + K.encard := Set.encard_union_le _ _
          _ ≤ (T.encard + ({u} : Set V).encard) + K.encard :=
            add_le_add_left (Set.encard_union_le _ _) _
          _ = T.encard + 1 + K.encard := by simp
      · -- `¬ Rv ⊆ T`: pick `w₀ ∈ Rv \ T`, forcing `Ru ⊆ T` and `(C \ {u}) ∩ T ≠ ∅` for every
        -- big set `C ∋ u` disjoint from `K`; lift `T` to `S = T ∪ {v} ∪ K`!
        obtain ⟨w₀, hw₀Rv, hw₀T⟩ := Set.not_subset.mp hRvT
        have hRuT : Ru ⊆ T := by
          intro y hyRu
          have hne : w₀ ≠ y := fun heq ↦ Set.disjoint_left.mp hRv_disj_Ru hw₀Rv (heq ▸ hyRu)
          have hw₀R : w₀ ∉ R := Set.disjoint_left.mp hRv_disj_R hw₀Rv
          have hyR : y ∉ R := Set.disjoint_left.mp hRu_disj_R hyRu
          exact (hTG ⟨hne, hw₀R, hyR, Or.inr (Or.inl ⟨hw₀Rv, hyRu⟩)⟩).resolve_left hw₀T
        let S : Set V := T ∪ {v} ∪ K
        have hScov : P.IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y hadj
            by_cases hxK : x ∈ K
            · exact Or.inl (Or.inr hxK)
            · by_cases hyK : y ∈ K
              · exact Or.inr (Or.inr hyK)
              · by_cases hxv : x = v
                · exact Or.inl (Or.inl (Or.inr hxv))
                · by_cases hyv : y = v
                  · exact Or.inr (Or.inl (Or.inr hyv))
                  · by_cases hxu : x = u
                    · subst hxu
                      have hyRu : y ∈ Ru := ⟨hadj, fun h ↦ h.elim (fun h1 ↦ hyK ⟨hadj, h1⟩) hyv⟩
                      exact Or.inr (Or.inl (Or.inl (hRuT hyRu)))
                    · by_cases hyu : y = u
                      · subst hyu
                        have hxRu : x ∈ Ru :=
                          ⟨hadj.symm, fun h ↦ h.elim (fun h1 ↦ hxK ⟨hadj.symm, h1⟩) hxv⟩
                        exact Or.inl (Or.inl (Or.inl (hRuT hxRu)))
                      · have hxR : x ∉ R := by rintro ((rfl | rfl) | h) <;> contradiction
                        have hyR : y ∉ R := by rintro ((rfl | rfl) | h) <;> contradiction
                        rcases hTG ⟨hadj.ne, hxR, hyR, Or.inl hadj⟩ with h | h
                        · exact Or.inl (Or.inl (Or.inl h))
                        · exact Or.inr (Or.inl (Or.inl h))
          · intro C hC
            by_cases hKC : (K ∩ C).Nonempty
            · obtain ⟨x, hxK, hxC⟩ := hKC
              exact ⟨x, Or.inr hxK, hxC⟩
            · have hdisjKC : Disjoint K C :=
                Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hKC)
              by_cases huC : u ∈ C
              · have hDmem : (C \ {u}) ∪ {w₀} ∈ (reduceFunnel P u v).bigSets :=
                  Or.inr ⟨C, hC, huC, hdisjKC, w₀, hw₀Rv, rfl⟩
                obtain ⟨x, hxT, hxD⟩ := hTB _ hDmem
                rcases hxD with ⟨hxC, _⟩ | rfl
                · exact ⟨x, Or.inl (Or.inl hxT), hxC⟩
                · exact (hw₀T hxT).elim
              · have hdisjRC : Disjoint R C := by
                  rw [Set.disjoint_left]
                  rintro x ((rfl | rfl) | hxK) hxC
                  · exact huC hxC
                  · exact hbvB C hC hxC
                  · exact Set.disjoint_left.mp hdisjKC hxK hxC
                obtain ⟨x, hxT, hxC⟩ := hTB C (Or.inl ⟨hC, hdisjRC⟩)
                exact ⟨x, Or.inl (Or.inl hxT), hxC⟩
          · intro G hGmem
            have hDG := hTD (deleteVerts G K) ⟨G, hGmem, rfl⟩
            rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm] at hDG
            refine (isDFVS_iff_acyclic.mpr hDG).mono_set ?_
            rintro x (hxT | hxK)
            · exact Or.inl (Or.inl hxT)
            · exact Or.inr hxK
        calc
          P.coverNum ≤ S.encard := hScov.coverNum_le
          _ ≤ (T ∪ {v}).encard + K.encard := Set.encard_union_le _ _
          _ ≤ (T.encard + ({v} : Set V).encard) + K.encard :=
            add_le_add_left (Set.encard_union_le _ _) _
          _ = T.encard + 1 + K.encard := by simp
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas, top_add, top_add]
      exact le_top
  · -- Direction 2: `(reduceFunnel P u v).coverNum + 1 + K.encard ≤ P.coverNum`.
    by_cases hfeas : ∃ S, P.IsCover S
    · obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
      obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
      -- First normalize `S` into an optimal cover `S₁` satisfying EITHER
      -- `(u ∈ S₁ ∧ v ∉ S₁ ∧ N(v) ⊆ S₁)` OR `(v ∈ S₁ ∧ u ∉ S₁ ∧ N(u) ⊆ S₁)`.
      have hnorm : ∃ S₁ : Set V, P.IsCover S₁ ∧ S₁.encard = P.coverNum ∧
          ((u ∈ S₁ ∧ v ∉ S₁ ∧ P.graph.neighborSet v ⊆ S₁) ∨
           (v ∈ S₁ ∧ u ∉ S₁ ∧ P.graph.neighborSet u ⊆ S₁)) := by
        by_cases huS : u ∈ S
        · by_cases hvS : v ∈ S
          · -- Both `u, v ∈ S`: check whether `N(v) \ {u} ⊆ S`.
            by_cases hNsub : P.graph.neighborSet v \ {u} ⊆ S
            · -- `S \ {v}` is a cover with `encard ≤ S.encard`!
              let S₁ := S \ {v}
              have hN1 : P.graph.neighborSet v ⊆ S₁ := by
                intro w hwN
                have hwv : w ≠ v := fun h ↦ P.graph.loopless.irrefl v (h ▸ hwN)
                by_cases hwu : w = u
                · exact ⟨hwu ▸ huS, hwv⟩
                · exact ⟨hNsub ⟨hwN, hwu⟩, hwv⟩
              have hS₁cov : P.IsCover S₁ := by
                refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
                · intro x y hadj
                  by_cases hxv : x = v
                  · subst hxv; exact Or.inr (hN1 hadj)
                  · by_cases hyv : y = v
                    · subst hyv; exact Or.inl (hN1 hadj.symm)
                    · rcases hG hadj with hxS | hyS
                      · exact Or.inl ⟨hxS, hxv⟩
                      · exact Or.inr ⟨hyS, hyv⟩
                · intro C hC
                  obtain ⟨x, hxS, hxC⟩ := hB C hC
                  exact ⟨x, ⟨hxS, fun h ↦ hbvB C hC (h ▸ hxC)⟩, hxC⟩
                · intro G hGmem
                  exact MixedCoverProblem.isDFVS_sdiff_of_noGraph hbvG hGmem (hD G hGmem)
              have hS₁card : S₁.encard = P.coverNum :=
                le_antisymm ((Set.encard_le_encard Set.sdiff_subset).trans_eq hScard)
                  hS₁cov.coverNum_le
              exact ⟨S₁, hS₁cov, hS₁card, Or.inl ⟨⟨huS, huv_ne⟩, by simp [S₁], hN1⟩⟩
            · -- Unique `w₀ ∈ (N(v) \ {u}) \ S`: swap `v` for `w₀`!
              obtain ⟨w₀, ⟨hw₀N, hw₀u⟩, hw₀S⟩ := Set.not_subset.mp hNsub
              let S₁ := (S \ {v}) ∪ {w₀}
              have hN1 : P.graph.neighborSet v ⊆ S₁ := by
                intro w hwN
                have hwv : w ≠ v := fun h ↦ P.graph.loopless.irrefl v (h ▸ hwN)
                by_cases hwu : w = u
                · exact Or.inl ⟨hwu ▸ huS, hwv⟩
                · by_cases hww₀ : w = w₀
                  · exact Or.inr hww₀
                  · have hadj : P.graph.Adj w₀ w := hcliq ⟨hw₀N, hw₀u⟩ ⟨hwN, hwu⟩ (Ne.symm hww₀)
                    exact Or.inl ⟨(hG hadj).resolve_left hw₀S, hwv⟩
              have hS₁cov : P.IsCover S₁ := by
                refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
                · intro x y hadj
                  by_cases hxv : x = v
                  · subst hxv; exact Or.inr (hN1 hadj)
                  · by_cases hyv : y = v
                    · subst hyv; exact Or.inl (hN1 hadj.symm)
                    · rcases hG hadj with hxS | hyS
                      · exact Or.inl (Or.inl ⟨hxS, hxv⟩)
                      · exact Or.inr (Or.inl ⟨hyS, hyv⟩)
                · intro C hC
                  obtain ⟨x, hxS, hxC⟩ := hB C hC
                  exact ⟨x, Or.inl ⟨hxS, fun h ↦ hbvB C hC (h ▸ hxC)⟩, hxC⟩
                · intro G hGmem
                  exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph hbvG hGmem
                    (hD G hGmem)).mono_set Set.subset_union_left
              have hS₁card : S₁.encard = P.coverNum :=
                le_antisymm ((encard_diff_singleton_union_singleton_le hvS).trans_eq hScard)
                  hS₁cov.coverNum_le
              have hvS₁ : v ∉ S₁ := by
                rintro (⟨_, h⟩ | h)
                · exact h rfl
                · exact P.graph.loopless.irrefl v (h ▸ hw₀N)
              exact ⟨S₁, hS₁cov, hS₁card, Or.inl ⟨Or.inl ⟨huS, huv_ne⟩, hvS₁, hN1⟩⟩
          · -- `u ∈ S, v ∉ S`, so `N(v) ⊆ S`.
            exact ⟨S, hScov, hScard, Or.inl ⟨huS, hvS, fun w hw ↦ (hG hw).resolve_left hvS⟩⟩
        · -- `u ∉ S`, so `v ∈ S` and `N(u) ⊆ S`.
          have hvS : v ∈ S := (hG huv).resolve_left huS
          exact ⟨S, hScov, hScard, Or.inr ⟨hvS, huS, fun w hw ↦ (hG hw).resolve_left huS⟩⟩
      obtain ⟨S₁, hS₁cov, hS₁card, hcase⟩ := hnorm
      obtain ⟨hG₁, hB₁, hD₁⟩ := MixedCoverProblem.isCover_iff.mp hS₁cov
      rw [← hS₁card]
      rcases hcase with ⟨huS₁, hvS₁, hNvS₁⟩ | ⟨hvS₁, huS₁, hNuS₁⟩
      · -- Option 1: `u ∈ S₁, v ∉ S₁, N(v) ⊆ S₁` (so `K ⊆ S₁` and `Rv ⊆ S₁`).
        have hKS₁ : K ⊆ S₁ := fun x hx ↦ hNvS₁ hx.2
        have hRvS₁ : Rv ⊆ S₁ := fun x hx ↦ hNvS₁ hx.1
        let T := S₁ \ ({u} ∪ K)
        have hTcov : (reduceFunnel P u v).IsCover T := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y ⟨_, hxR, hyR, hedge⟩
            have hxuK : x ∉ ({u} ∪ K : Set V) := fun h ↦
              hxR (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr)
            have hyuK : y ∉ ({u} ∪ K : Set V) := fun h ↦
              hyR (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr)
            rcases hedge with hadj | ⟨hxRv, _⟩ | ⟨_, hyRv⟩
            · rcases hG₁ hadj with hxS | hyS
              · exact Or.inl ⟨hxS, hxuK⟩
              · exact Or.inr ⟨hyS, hyuK⟩
            · exact Or.inl ⟨hRvS₁ hxRv, hxuK⟩
            · exact Or.inr ⟨hRvS₁ hyRv, hyuK⟩
          · rintro D (⟨hD, hdisjRD⟩ | ⟨C, _, _, _, w, hwRv, rfl⟩)
            · obtain ⟨x, hxS, hxD⟩ := hB₁ D hD
              have hxuK : x ∉ ({u} ∪ K : Set V) := fun h ↦
                Set.disjoint_left.mp hdisjRD (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr) hxD
              exact ⟨x, ⟨hxS, hxuK⟩, hxD⟩
            · have hwuK : w ∉ ({u} ∪ K : Set V) := fun h ↦
                Set.disjoint_left.mp hRv_disj_R hwRv (h.elim (fun h1 ↦ Or.inl (Or.inl h1)) Or.inr)
              exact ⟨w, ⟨hRvS₁ hwRv, hwuK⟩, Or.inr rfl⟩
          · rintro _ ⟨G, hGmem, rfl⟩
            have h1 := MixedCoverProblem.isDFVS_sdiff_of_noGraph hnoGu hGmem (hD₁ G hGmem)
            rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm]
            have heq : T ∪ K = S₁ \ {u} := by
              ext x
              simp only [T, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro (⟨hxS, hx⟩ | hxK)
                · exact ⟨hxS, fun h ↦ hx (Or.inl h)⟩
                · exact ⟨hKS₁ hxK, fun h ↦ huK (h ▸ hxK)⟩
              · rintro ⟨hxS, hxu⟩
                by_cases hxK : x ∈ K
                · exact Or.inr hxK
                · exact Or.inl ⟨hxS, fun h ↦ h.elim hxu hxK⟩
            rw [heq]
            exact isDFVS_iff_acyclic.mp h1
        have hdisj_uK : Disjoint ({u} : Set V) K := Set.disjoint_singleton_left.mpr huK
        have hsum : T.encard + 1 + K.encard = S₁.encard := by
          rw [add_assoc, ← Set.encard_singleton u, ← Set.encard_union_eq hdisj_uK,
            ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.union_subset (Set.singleton_subset_iff.mpr huS₁) hKS₁)]
        exact (add_le_add_left (add_le_add_left hTcov.coverNum_le 1) _).trans_eq hsum
      · -- Option 2: `v ∈ S₁, u ∉ S₁, N(u) ⊆ S₁` (so `K ⊆ S₁` and `Ru ⊆ S₁`).
        have hKS₁ : K ⊆ S₁ := fun x hx ↦ hNuS₁ hx.1
        have hRuS₁ : Ru ⊆ S₁ := fun x hx ↦ hNuS₁ hx.1
        let T := S₁ \ ({v} ∪ K)
        have hTcov : (reduceFunnel P u v).IsCover T := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro x y ⟨_, hxR, hyR, hedge⟩
            have hxvK : x ∉ ({v} ∪ K : Set V) := fun h ↦
              hxR (h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr)
            have hyvK : y ∉ ({v} ∪ K : Set V) := fun h ↦
              hyR (h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr)
            rcases hedge with hadj | ⟨_, hyRu⟩ | ⟨hxRu, _⟩
            · rcases hG₁ hadj with hxS | hyS
              · exact Or.inl ⟨hxS, hxvK⟩
              · exact Or.inr ⟨hyS, hyvK⟩
            · exact Or.inr ⟨hRuS₁ hyRu, hyvK⟩
            · exact Or.inl ⟨hRuS₁ hxRu, hxvK⟩
          · rintro D (⟨hD, hdisjRD⟩ | ⟨C, hC, _, hdisjKC, _, _, rfl⟩)
            · obtain ⟨x, hxS, hxD⟩ := hB₁ D hD
              have hxvK : x ∉ ({v} ∪ K : Set V) := fun h ↦
                Set.disjoint_left.mp hdisjRD (h.elim (fun h1 ↦ Or.inl (Or.inr h1)) Or.inr) hxD
              exact ⟨x, ⟨hxS, hxvK⟩, hxD⟩
            · obtain ⟨x, hxS, hxC⟩ := hB₁ C hC
              have hxu : x ≠ u := fun h ↦ huS₁ (h ▸ hxS)
              have hxv : x ≠ v := fun h ↦ hbvB C hC (h ▸ hxC)
              have hxK : x ∉ K := fun h ↦ Set.disjoint_left.mp hdisjKC h hxC
              exact ⟨x, ⟨hxS, fun h ↦ h.elim hxv hxK⟩, Or.inl ⟨hxC, hxu⟩⟩
          · rintro _ ⟨G, hGmem, rfl⟩
            have h1 := MixedCoverProblem.isDFVS_sdiff_of_noGraph hbvG hGmem (hD₁ G hGmem)
            rw [isDFVS_iff_acyclic, deleteVerts_union, Set.union_comm]
            have heq : T ∪ K = S₁ \ {v} := by
              ext x
              simp only [T, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
              constructor
              · rintro (⟨hxS, hx⟩ | hxK)
                · exact ⟨hxS, fun h ↦ hx (Or.inl h)⟩
                · exact ⟨hKS₁ hxK, fun h ↦ hvK (h ▸ hxK)⟩
              · rintro ⟨hxS, hxv⟩
                by_cases hxK : x ∈ K
                · exact Or.inr hxK
                · exact Or.inl ⟨hxS, fun h ↦ h.elim hxv hxK⟩
            rw [heq]
            exact isDFVS_iff_acyclic.mp h1
        have hdisj_vK : Disjoint ({v} : Set V) K := Set.disjoint_singleton_left.mpr hvK
        have hsum : T.encard + 1 + K.encard = S₁.encard := by
          rw [add_assoc, ← Set.encard_singleton v, ← Set.encard_union_eq hdisj_vK,
            ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.union_subset (Set.singleton_subset_iff.mpr hvS₁) hKS₁)]
        exact (add_le_add_left (add_le_add_left hTcov.coverNum_le 1) _).trans_eq hsum
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas]
      exact le_top

/-! ### Rule 3.3.8 — Unconfined Vertex with Bare Witness Set (`main.tex:142`) -/

/-- Xiao–Nagamochi inductive confinement chain starting from `{v}` (`main.tex:142`):
a set `S` is reachable from `v` if `S = {v}`, or `S = S' ∪ {w}` where some `u ∈ N(S')` has
unique neighbor `s` in `S'` and unique neighbor `w` outside `N[S'] = S' ∪ N(S')`. -/
inductive IsUnconfinedChain (G : SimpleGraph V) (v : V) : Set V → Prop where
  | base : IsUnconfinedChain G v {v}
  | step {S : Set V} {u s w : V} :
      IsUnconfinedChain G v S →
      u ∈ setNeighborhood G S →
      s ∈ S →
      G.neighborSet u ∩ S = {s} →
      G.neighborSet u \ (S ∪ setNeighborhood G S) = {w} →
      IsUnconfinedChain G v (S ∪ {w})

/-- A vertex `v` is *unconfined* with implicated witness set `S` (Xiao–Nagamochi 2013;
`main.tex:142`) if `S` is reachable via `IsUnconfinedChain G v S` and there exists `u ∈ N(S)` with
unique neighbor `s ∈ S` and no neighbors outside `S ∪ N(S)`. -/
def IsUnconfined (G : SimpleGraph V) (v : V) (S : Set V) : Prop :=
  IsUnconfinedChain G v S ∧
    ∃ u s : V, u ∈ setNeighborhood G S ∧ s ∈ S ∧
      G.neighborSet u ∩ S = {s} ∧
      G.neighborSet u \ (S ∪ setNeighborhood G S) = ∅

/-- **Rule 3.3.8 (`main.tex:142`, unconfined vertex in a mixed cover problem)**: if `v` is
unconfined in `P.graph` with witness set `S` and every vertex of `S ∪ N(S)` is bare in `P`, then
there exists a minimum cover of `P` containing `v`, so `P.coverNum = (P.fixInCover {v}).coverNum +
1`. -/
theorem bare_unconfined_coverNum {P : MixedCoverProblem V} {v : V} {S : Set V}
    (hunc : IsUnconfined P.graph v S)
    (hbare : ∀ x ∈ S ∪ setNeighborhood P.graph S, P.IsBare x) :
    P.coverNum = (P.fixInCover {v}).coverNum + 1 := by
  by_cases hfeas : ∃ X, P.IsCover X
  · have h := MixedCoverProblem.coverNum_eq_fixInCover_add (P := P) (K := {v}) ?_
    · simpa using h
    · -- Prove by contradiction: if no minimum cover contains `v`, then by induction along
      -- `IsUnconfinedChain`, every minimum cover `X` is disjoint from `S`, contradicting the
      -- terminal witness `u ∈ N(S)`.
      by_contra hno
      push Not at hno
      have hno_v : ∀ X : Set V, P.IsCover X → X.encard = P.coverNum → v ∉ X := by
        intro X hXc hXe hvX
        exact hno X hXc hXe (Set.singleton_subset_iff.mpr hvX)
      -- Helper: if `S₀ ⊆ S` and every minimum cover is disjoint from `S₀`, then swapping a bare
      -- `u ∈ N(S₀)` for its unique `S₀`-neighbor `s` (when all other neighbors of `u` lie in `X`)
      -- yields a minimum cover intersecting `S₀`, contradiction!
      have hchain_disj : ∀ {T : Set V}, IsUnconfinedChain P.graph v T → T ⊆ S →
          ∀ X : Set V, P.IsCover X → X.encard = P.coverNum → Disjoint T X := by
        intro T hch
        induction hch with
        | base =>
          intro _ X hXc hXe
          exact Set.disjoint_singleton_left.mpr (hno_v X hXc hXe)
        | @step T₀ u s w hch₀ huN hsT₀ hcap hdiff ih =>
          intro hsub X hXc hXe
          have hT₀S : T₀ ⊆ S := Set.subset_union_left.trans hsub
          have hdisj₀ : Disjoint T₀ X := ih hT₀S X hXc hXe
          rw [Set.disjoint_union_left]
          refine ⟨hdisj₀, Set.disjoint_singleton_left.mpr fun hwX ↦ ?_⟩
          -- Since `Disjoint T₀ X`, all of `N(T₀)` lies in `X`, so `u ∈ X`.
          obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hXc
          have hNT₀X : setNeighborhood P.graph T₀ ⊆ X := by
            intro z hz
            obtain ⟨t, htT₀, hadj⟩ := mem_setNeighborhood_iff.mp hz
            exact (hG hadj).resolve_left (Set.disjoint_left.mp hdisj₀ htT₀)
          have huX : u ∈ X := hNT₀X huN
          -- `u ∈ N(T₀) ⊆ N(S)`, so `u` is bare in `P`!
          have huN_S : u ∈ setNeighborhood P.graph S := by
            obtain ⟨t, htT₀, hadj⟩ := mem_setNeighborhood_iff.mp huN
            exact mem_setNeighborhood_iff.mpr ⟨t, hT₀S htT₀, hadj⟩
          obtain ⟨huB, huG⟩ := MixedCoverProblem.isBare_iff.mp (hbare u (Or.inr huN_S))
          -- Swap `u` for `s`: `X' = (X \ {u}) ∪ {s}` is a minimum cover containing `s ∈ T₀`!
          let X' : Set V := (X \ {u}) ∪ {s}
          have hX'cov : P.IsCover X' := by
            refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
            · intro x y hadj
              by_cases hxu : x = u
              · subst hxu
                by_cases hyT₀ : y ∈ T₀
                · have hys : y = s := by
                    have : y ∈ ({s} : Set V) := hcap ▸ ⟨hadj, hyT₀⟩
                    exact this
                  exact Or.inr (Or.inr hys)
                · by_cases hyN : y ∈ setNeighborhood P.graph T₀
                  · exact Or.inr (Or.inl ⟨hNT₀X hyN, hadj.ne.symm⟩)
                  · have hyw : y = w := by
                      have : y ∈ ({w} : Set V) := hdiff ▸ ⟨hadj, fun h ↦ h.elim hyT₀ hyN⟩
                      exact this
                    exact Or.inr (Or.inl ⟨hyw ▸ hwX, hadj.ne.symm⟩)
              · by_cases hyu : y = u
                · subst hyu
                  by_cases hxT₀ : x ∈ T₀
                  · have hxs : x = s := by
                      have : x ∈ ({s} : Set V) := hcap ▸ ⟨hadj.symm, hxT₀⟩
                      exact this
                    exact Or.inl (Or.inr hxs)
                  · by_cases hxN : x ∈ setNeighborhood P.graph T₀
                    · exact Or.inl (Or.inl ⟨hNT₀X hxN, hadj.ne⟩)
                    · have hxw : x = w := by
                        have : x ∈ ({w} : Set V) := hdiff ▸ ⟨hadj.symm, fun h ↦ h.elim hxT₀ hxN⟩
                        exact this
                      exact Or.inl (Or.inl ⟨hxw ▸ hwX, hadj.ne⟩)
                · rcases hG hadj with hxX | hyX
                  · exact Or.inl (Or.inl ⟨hxX, hxu⟩)
                  · exact Or.inr (Or.inl ⟨hyX, hyu⟩)
            · intro B hm
              obtain ⟨x, hxX, hxB⟩ := hB B hm
              exact ⟨x, Or.inl ⟨hxX, fun h ↦ huB B hm (h ▸ hxB)⟩, hxB⟩
            · intro G hGmem
              exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph huG hGmem (hD G hGmem)).mono_set
                Set.subset_union_left
          have hX'card : X'.encard = P.coverNum :=
            le_antisymm ((encard_diff_singleton_union_singleton_le huX).trans_eq hXe)
              hX'cov.coverNum_le
          exact Set.disjoint_left.mp (ih hT₀S X' hX'cov hX'card) hsT₀ (Or.inr rfl)
      -- Now apply the terminal witness `u ∈ N(S)` to any minimum cover `X`.
      obtain ⟨X, hXcard, hXcov⟩ := MixedCoverProblem.coverNum_exists hfeas
      have hdisjS : Disjoint S X := hchain_disj hunc.1 Set.Subset.rfl X hXcov hXcard
      obtain ⟨u, s, huN, hsS, hcap, hdiff⟩ := hunc.2
      obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hXcov
      have hNSX : setNeighborhood P.graph S ⊆ X := by
        intro z hz
        obtain ⟨t, htS, hadj⟩ := mem_setNeighborhood_iff.mp hz
        exact (hG hadj).resolve_left (Set.disjoint_left.mp hdisjS htS)
      have huX : u ∈ X := hNSX huN
      obtain ⟨huB, huG⟩ := MixedCoverProblem.isBare_iff.mp (hbare u (Or.inr huN))
      let X' : Set V := (X \ {u}) ∪ {s}
      have hX'cov : P.IsCover X' := by
        refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
        · intro x y hadj
          by_cases hxu : x = u
          · subst hxu
            by_cases hyS : y ∈ S
            · have hys : y = s := by
                have : y ∈ ({s} : Set V) := hcap ▸ ⟨hadj, hyS⟩
                exact this
              exact Or.inr (Or.inr hys)
            · by_cases hyN : y ∈ setNeighborhood P.graph S
              · exact Or.inr (Or.inl ⟨hNSX hyN, hadj.ne.symm⟩)
              · exfalso
                have : y ∈ (∅ : Set V) := hdiff ▸ ⟨hadj, fun h ↦ h.elim hyS hyN⟩
                exact this
          · by_cases hyu : y = u
            · subst hyu
              by_cases hxS : x ∈ S
              · have hxs : x = s := by
                  have : x ∈ ({s} : Set V) := hcap ▸ ⟨hadj.symm, hxS⟩
                  exact this
                exact Or.inl (Or.inr hxs)
              · by_cases hxN : x ∈ setNeighborhood P.graph S
                · exact Or.inl (Or.inl ⟨hNSX hxN, hadj.ne⟩)
                · exfalso
                  have : x ∈ (∅ : Set V) := hdiff ▸ ⟨hadj.symm, fun h ↦ h.elim hxS hxN⟩
                  exact this
            · rcases hG hadj with hxX | hyX
              · exact Or.inl (Or.inl ⟨hxX, hxu⟩)
              · exact Or.inr (Or.inl ⟨hyX, hyu⟩)
        · intro B hm
          obtain ⟨x, hxX, hxB⟩ := hB B hm
          exact ⟨x, Or.inl ⟨hxX, fun h ↦ huB B hm (h ▸ hxB)⟩, hxB⟩
        · intro G hGmem
          exact (MixedCoverProblem.isDFVS_sdiff_of_noGraph huG hGmem (hD G hGmem)).mono_set
            Set.subset_union_left
      have hX'card : X'.encard = P.coverNum :=
        le_antisymm ((encard_diff_singleton_union_singleton_le huX).trans_eq hXcard)
          hX'cov.coverNum_le
      exact Set.disjoint_left.mp (hchain_disj hunc.1 Set.Subset.rfl X' hX'cov hX'card)
        hsS (Or.inr rfl)
  · simpa using coverNum_eq_fixInCover_of_infeasible (K := {v}) hfeas

/-! ### Rule 3.3.9 — Bare Desk / Generalized Desk Reduction in Mixed Cover (`main.tex:143`) -/

/-- Mixed-problem alternative-set reduction replacing `P.graph` by `alternativeReducedGraph`
(keeping `P.bigSets` and `P.dfvsGraphs` unchanged when `A ∪ B ∪ N(A) ∪ N(B)` is bare). -/
def reduceBareAlternative (P : MixedCoverProblem V) (A B : Set V) : MixedCoverProblem V where
  graph := alternativeReducedGraph P.graph A B
  bigSets := P.bigSets
  dfvsGraphs := P.dfvsGraphs

/-- **Rule 3.3.9 (`main.tex:143`, bare desk / generalized desk reduction in a mixed cover
problem)**: if `(a, b, c, d)` is a generalized desk (in particular a classical desk) in `P.graph`
and `{a, b, c, d}` together with its neighborhood is entirely bare in `P`, then reducing the
alternative sets `({a, c}, {b, d})` shifts `P.coverNum` by
`2 + |altCommonNeighbors P.graph {a, c} {b, d}|`. -/
theorem bare_generalizedDesk_coverNum {P : MixedCoverProblem V} {a b c d : V}
    (hgd : IsGeneralizedDesk P.graph a b c d)
    (hbare : ∀ x ∈ ({a, b, c, d} : Set V) ∪ setNeighborhood P.graph {a, b, c, d}, P.IsBare x) :
    P.coverNum =
      (reduceBareAlternative P {a, c} {b, d}).coverNum + 2 +
        (altCommonNeighbors P.graph {a, c} {b, d}).encard := by
  let A : Set V := {a, c}
  let B : Set V := {b, d}
  let C := altCommonNeighbors P.graph A B
  let X := altExclusiveNeighbors P.graph A B
  let Y := altExclusiveNeighbors P.graph B A
  let R := A ∪ B ∪ C
  have hR_sub : R ⊆ ({a, b, c, d} : Set V) ∪ setNeighborhood P.graph {a, b, c, d} := by
    rintro x (((rfl | rfl) | (rfl | rfl)) | hxC)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · obtain ⟨w, hwA, hadj⟩ := mem_setNeighborhood_iff.mp (mem_altCommonNeighbors_iff.mp hxC).1.1
      refine Or.inr (mem_setNeighborhood_iff.mpr ⟨w, ?_, hadj⟩)
      rcases hwA with rfl | rfl <;> simp
  have hR_bare : ∀ x ∈ R, P.IsBare x := fun x hx ↦ hbare x (hR_sub hx)
  have hAind : P.graph.IsIndepSet A := by
    rintro x (rfl | rfl) y (rfl | rfl) hne hadj
    · exact hne rfl
    · exact hgd.hnac hadj
    · exact hgd.hnac hadj.symm
    · exact hne rfl
  have hBind : P.graph.IsIndepSet B := by
    rintro x (rfl | rfl) y (rfl | rfl) hne hadj
    · exact hne rfl
    · exact hgd.hnbd hadj
    · exact hgd.hnbd hadj.symm
    · exact hne rfl
  have hX_disj_R : Disjoint X R := by
    rw [Set.disjoint_left]
    intro x hxX hxR
    obtain ⟨⟨hxNA, hxB⟩, hxC⟩ := mem_altExclusiveNeighbors_iff.mp hxX
    rcases hxR with (hxA | hxB') | hxC'
    · obtain ⟨w, hwA, hadj⟩ := mem_setNeighborhood_iff.mp hxNA
      exact hAind hwA hxA hadj.ne hadj
    · exact hxB hxB'
    · exact hxC hxC'
  have hY_disj_R : Disjoint Y R := by
    rw [Set.disjoint_left]
    intro x hxY hxR
    obtain ⟨⟨hxNB, hxA⟩, hxC⟩ := mem_altExclusiveNeighbors_iff.mp hxY
    rcases hxR with (hxA' | hxB) | hxC'
    · exact hxA hxA'
    · obtain ⟨w, hwB, hadj⟩ := mem_setNeighborhood_iff.mp hxNB
      exact hBind hwB hxB hadj.ne hadj
    · have hC' := mem_altCommonNeighbors_iff.mp hxC'
      exact hxC (mem_altCommonNeighbors_iff.mpr ⟨hC'.2, hC'.1⟩)
  have hX_disj_Y : Disjoint X Y := by
    rw [Set.disjoint_left]
    intro x hxX hxY
    obtain ⟨hx1, hxC⟩ := mem_altExclusiveNeighbors_iff.mp hxX
    obtain ⟨hy1, _⟩ := mem_altExclusiveNeighbors_iff.mp hxY
    exact hxC (mem_altCommonNeighbors_iff.mpr ⟨hx1, hy1⟩)
  have hDFVS_sdiff_R : ∀ (S : Set V) (K : Set V), K ⊆ R →
      (∀ G ∈ P.dfvsGraphs, IsDFVS G S) → ∀ G ∈ P.dfvsGraphs, IsDFVS G (S \ K) := by
    intro S K hKR hD G hGmem
    rw [isDFVS_iff_hits_cycles]
    intro cyc hcyc
    obtain ⟨w, hwc, hwS⟩ := isDFVS_iff_hits_cycles.mp (hD G hGmem) cyc hcyc
    refine ⟨w, hwc, hwS, fun hwK ↦ ?_⟩
    have hch := (cycle_chain_iff_forall_idx hcyc.ne_nil).mp hcyc.chain
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hwc
    have hadj := hch ⟨i, hi⟩
    rw [Fin.getElem_fin, heq] at hadj
    have hnoGw := MixedCoverProblem.noGraph_iff.mp
      (MixedCoverProblem.isBare_iff.mp (hR_bare w (hKR hwK))).2
    exact (hnoGw G hGmem _).1 hadj
  have hBig_sdiff_R : ∀ (S : Set V) (K : Set V), K ⊆ R →
      (∀ D ∈ P.bigSets, (S ∩ D).Nonempty) → ∀ D ∈ P.bigSets, ((S \ K) ∩ D).Nonempty := by
    intro S K hKR hB D hD
    obtain ⟨w, hwS, hwD⟩ := hB D hD
    exact ⟨w, ⟨hwS, fun hwK ↦ (MixedCoverProblem.isBare_iff.mp (hR_bare w (hKR hwK))).1 D hD hwD⟩,
      hwD⟩
  apply le_antisymm
  · -- Direction 1: lift a minimum cover `T` of `reduceBareAlternative P A B` to `P`.
    by_cases hfeas : ∃ T, (reduceBareAlternative P A B).IsCover T
    · obtain ⟨T, hTcard, hTcov⟩ := MixedCoverProblem.coverNum_exists hfeas
      obtain ⟨hTG, hTB, hTD⟩ := MixedCoverProblem.isCover_iff.mp hTcov
      rw [← hTcard]
      by_cases hXT : X ⊆ T
      · let S := T ∪ B ∪ C
        have hScov : P.IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro u v hadj
            by_cases huBC : u ∈ B ∪ C
            · exact huBC.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) (fun h ↦ Or.inl (Or.inr h))
            · by_cases hvBC : v ∈ B ∪ C
              · exact hvBC.elim (fun h ↦ Or.inr (Or.inl (Or.inr h))) (fun h ↦ Or.inr (Or.inr h))
              · by_cases huA : u ∈ A
                · have hvNA : v ∈ setNeighborhood P.graph A :=
                    mem_setNeighborhood_iff.mpr ⟨u, huA, hadj⟩
                  have hvX : v ∈ X := mem_altExclusiveNeighbors_iff.mpr
                    ⟨⟨hvNA, fun h ↦ hvBC (Or.inl h)⟩, fun h ↦ hvBC (Or.inr h)⟩
                  exact Or.inr (Or.inl (Or.inl (hXT hvX)))
                · by_cases hvA : v ∈ A
                  · have huNA : u ∈ setNeighborhood P.graph A :=
                      mem_setNeighborhood_iff.mpr ⟨v, hvA, hadj.symm⟩
                    have huX : u ∈ X := mem_altExclusiveNeighbors_iff.mpr
                      ⟨⟨huNA, fun h ↦ huBC (Or.inl h)⟩, fun h ↦ huBC (Or.inr h)⟩
                    exact Or.inl (Or.inl (Or.inl (hXT huX)))
                  · have huR : u ∉ R := by
                      rintro ((h | h) | h)
                      · exact huA h
                      · exact huBC (Or.inl h)
                      · exact huBC (Or.inr h)
                    have hvR : v ∉ R := by
                      rintro ((h | h) | h)
                      · exact hvA h
                      · exact hvBC (Or.inl h)
                      · exact hvBC (Or.inr h)
                    have hadj' : (reduceBareAlternative P A B).graph.Adj u v :=
                      alternativeReducedGraph_adj.mpr ⟨hadj.ne, huR, hvR, Or.inl hadj⟩
                    rcases hTG hadj' with h | h
                    · exact Or.inl (Or.inl (Or.inl h))
                    · exact Or.inr (Or.inl (Or.inl h))
          · intro D hD
            obtain ⟨w, hwT, hwD⟩ := hTB D hD
            exact ⟨w, Or.inl (Or.inl hwT), hwD⟩
          · intro G hGmem
            exact (hTD G hGmem).mono_set (fun _ hx ↦ Or.inl (Or.inl hx))
        calc
          P.coverNum ≤ S.encard := hScov.coverNum_le
          _ ≤ (T ∪ B).encard + C.encard := Set.encard_union_le _ _
          _ ≤ (T.encard + B.encard) + C.encard := add_le_add_left (Set.encard_union_le _ _) _
          _ = T.encard + 2 + C.encard := by rw [show B.encard = 2 from Set.encard_pair hgd.hbd_ne]
      · obtain ⟨x₀, hx₀X, hx₀T⟩ := Set.not_subset.mp hXT
        have hYT : Y ⊆ T := by
          intro y hyY
          have hne : x₀ ≠ y := fun h ↦ Set.disjoint_left.mp hX_disj_Y hx₀X (h ▸ hyY)
          have hadj' : (reduceBareAlternative P A B).graph.Adj x₀ y :=
            alternativeReducedGraph_adj.mpr ⟨hne, Set.disjoint_left.mp hX_disj_R hx₀X,
              Set.disjoint_left.mp hY_disj_R hyY, Or.inr (Or.inl ⟨hx₀X, hyY⟩)⟩
          exact (hTG hadj').resolve_left hx₀T
        let S := T ∪ A ∪ C
        have hScov : P.IsCover S := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, ?_, ?_⟩
          · intro u v hadj
            by_cases huAC : u ∈ A ∪ C
            · exact huAC.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) (fun h ↦ Or.inl (Or.inr h))
            · by_cases hvAC : v ∈ A ∪ C
              · exact hvAC.elim (fun h ↦ Or.inr (Or.inl (Or.inr h))) (fun h ↦ Or.inr (Or.inr h))
              · by_cases huB : u ∈ B
                · have hvNB : v ∈ setNeighborhood P.graph B :=
                    mem_setNeighborhood_iff.mpr ⟨u, huB, hadj⟩
                  have hvY : v ∈ Y := mem_altExclusiveNeighbors_iff.mpr
                    ⟨⟨hvNB, fun h ↦ hvAC (Or.inl h)⟩, fun h ↦
                      let h' := mem_altCommonNeighbors_iff.mp h
                      hvAC (Or.inr (mem_altCommonNeighbors_iff.mpr ⟨h'.2, h'.1⟩))⟩
                  exact Or.inr (Or.inl (Or.inl (hYT hvY)))
                · by_cases hvB : v ∈ B
                  · have huNB : u ∈ setNeighborhood P.graph B :=
                      mem_setNeighborhood_iff.mpr ⟨v, hvB, hadj.symm⟩
                    have huY : u ∈ Y := mem_altExclusiveNeighbors_iff.mpr
                      ⟨⟨huNB, fun h ↦ huAC (Or.inl h)⟩, fun h ↦
                        let h' := mem_altCommonNeighbors_iff.mp h
                        huAC (Or.inr (mem_altCommonNeighbors_iff.mpr ⟨h'.2, h'.1⟩))⟩
                    exact Or.inl (Or.inl (Or.inl (hYT huY)))
                  · have huR : u ∉ R := by
                      rintro ((h | h) | h)
                      · exact huAC (Or.inl h)
                      · exact huB h
                      · exact huAC (Or.inr h)
                    have hvR : v ∉ R := by
                      rintro ((h | h) | h)
                      · exact hvAC (Or.inl h)
                      · exact hvB h
                      · exact hvAC (Or.inr h)
                    have hadj' : (reduceBareAlternative P A B).graph.Adj u v :=
                      alternativeReducedGraph_adj.mpr ⟨hadj.ne, huR, hvR, Or.inl hadj⟩
                    rcases hTG hadj' with h | h
                    · exact Or.inl (Or.inl (Or.inl h))
                    · exact Or.inr (Or.inl (Or.inl h))
          · intro D hD
            obtain ⟨w, hwT, hwD⟩ := hTB D hD
            exact ⟨w, Or.inl (Or.inl hwT), hwD⟩
          · intro G hGmem
            exact (hTD G hGmem).mono_set (fun _ hx ↦ Or.inl (Or.inl hx))
        calc
          P.coverNum ≤ S.encard := hScov.coverNum_le
          _ ≤ (T ∪ A).encard + C.encard := Set.encard_union_le _ _
          _ ≤ (T.encard + A.encard) + C.encard := add_le_add_left (Set.encard_union_le _ _) _
          _ = T.encard + 2 + C.encard := by rw [show A.encard = 2 from Set.encard_pair hgd.hac_ne]
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas, top_add, top_add]
      exact le_top
  · -- Direction 2: project an alternative-respecting optimal cover of `P`.
    by_cases hfeas : ∃ S, P.IsCover S
    · obtain ⟨S, hScard, hScov⟩ := MixedCoverProblem.coverNum_exists hfeas
      obtain ⟨hG, hB, hD⟩ := MixedCoverProblem.isCover_iff.mp hScov
      obtain ⟨S₁, hG₁, hS₁le, hS₁sub, hcase⟩ := generalizedDesk_normalize_cover hgd hG
      have hsubR : ({a, b, c, d} : Set V) ⊆ R := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr (Or.inr rfl))
      have hS₁cov : P.IsCover S₁ := by
        refine MixedCoverProblem.isCover_iff.mpr ⟨hG₁, fun D hD' ↦ ?_, fun G hGmem ↦ ?_⟩
        · obtain ⟨w, hwS, hwD⟩ := hBig_sdiff_R S {a, b, c, d} hsubR hB D hD'
          exact ⟨w, hS₁sub hwS, hwD⟩
        · exact (hDFVS_sdiff_R S {a, b, c, d} hsubR hD G hGmem).mono_set hS₁sub
      have hS₁card : S₁.encard = P.coverNum :=
        le_antisymm (hS₁le.trans_eq hScard) hS₁cov.coverNum_le
      obtain ⟨_, hB₁, hD₁⟩ := MixedCoverProblem.isCover_iff.mp hS₁cov
      rw [← hS₁card]
      rcases hcase with ⟨hAS₁, hBS₁⟩ | ⟨hBS₁, hAS₁⟩
      · have hNBS₁ : setNeighborhood P.graph B ⊆ S₁ := by
          intro w hw
          obtain ⟨b', hb'B, hadj⟩ := mem_setNeighborhood_iff.mp hw
          exact (hG₁ hadj).resolve_left (Set.disjoint_left.mp hBS₁ hb'B)
        have hCS₁ : C ⊆ S₁ := fun w hw ↦ hNBS₁ (mem_altCommonNeighbors_iff.mp hw).2.1
        have hYS₁ : Y ⊆ S₁ := fun w hw ↦ hNBS₁ (mem_altExclusiveNeighbors_iff.mp hw).1.1
        have hAC_disj : Disjoint A C :=
          Set.disjoint_left.mpr fun x hxA hxC ↦ (mem_altCommonNeighbors_iff.mp hxC).2.2 hxA
        have hAC_R : A ∪ C ⊆ R := fun _ hx ↦ hx.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
        have hTcov : (reduceBareAlternative P A B).IsCover (S₁ \ (A ∪ C)) := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, hBig_sdiff_R S₁ (A ∪ C) hAC_R hB₁,
            hDFVS_sdiff_R S₁ (A ∪ C) hAC_R hD₁⟩
          intro u v hadj'
          obtain ⟨_, huR, hvR, hedge⟩ := alternativeReducedGraph_adj.mp hadj'
          have huAC : u ∉ A ∪ C := fun h ↦ huR (hAC_R h)
          have hvAC : v ∉ A ∪ C := fun h ↦ hvR (hAC_R h)
          rcases hedge with hadj | ⟨_, hvY⟩ | ⟨huY, _⟩
          · rcases hG₁ hadj with huS | hvS
            · exact Or.inl ⟨huS, huAC⟩
            · exact Or.inr ⟨hvS, hvAC⟩
          · exact Or.inr ⟨hYS₁ hvY, hvAC⟩
          · exact Or.inl ⟨hYS₁ huY, huAC⟩
        have hsum : (S₁ \ (A ∪ C)).encard + 2 + C.encard = S₁.encard := by
          rw [add_assoc, ← Set.encard_pair hgd.hac_ne, ← Set.encard_union_eq hAC_disj,
            ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.union_subset hAS₁ hCS₁)]
        exact (add_le_add_left (add_le_add_left hTcov.coverNum_le 2) _).trans_eq hsum
      · have hNAS₁ : setNeighborhood P.graph A ⊆ S₁ := by
          intro w hw
          obtain ⟨a', ha'A, hadj⟩ := mem_setNeighborhood_iff.mp hw
          exact (hG₁ hadj).resolve_left (Set.disjoint_left.mp hAS₁ ha'A)
        have hCS₁ : C ⊆ S₁ := fun w hw ↦ hNAS₁ (mem_altCommonNeighbors_iff.mp hw).1.1
        have hXS₁ : X ⊆ S₁ := fun w hw ↦ hNAS₁ (mem_altExclusiveNeighbors_iff.mp hw).1.1
        have hBC_disj : Disjoint B C :=
          Set.disjoint_left.mpr fun x hxB hxC ↦ (mem_altCommonNeighbors_iff.mp hxC).1.2 hxB
        have hBC_R : B ∪ C ⊆ R := fun _ hx ↦ hx.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
        have hTcov : (reduceBareAlternative P A B).IsCover (S₁ \ (B ∪ C)) := by
          refine MixedCoverProblem.isCover_iff.mpr ⟨?_, hBig_sdiff_R S₁ (B ∪ C) hBC_R hB₁,
            hDFVS_sdiff_R S₁ (B ∪ C) hBC_R hD₁⟩
          intro u v hadj'
          obtain ⟨_, huR, hvR, hedge⟩ := alternativeReducedGraph_adj.mp hadj'
          have huBC : u ∉ B ∪ C := fun h ↦ huR (hBC_R h)
          have hvBC : v ∉ B ∪ C := fun h ↦ hvR (hBC_R h)
          rcases hedge with hadj | ⟨huX, _⟩ | ⟨_, hvX⟩
          · rcases hG₁ hadj with huS | hvS
            · exact Or.inl ⟨huS, huBC⟩
            · exact Or.inr ⟨hvS, hvBC⟩
          · exact Or.inl ⟨hXS₁ huX, huBC⟩
          · exact Or.inr ⟨hXS₁ hvX, hvBC⟩
        have hsum : (S₁ \ (B ∪ C)).encard + 2 + C.encard = S₁.encard := by
          rw [add_assoc, ← Set.encard_pair hgd.hbd_ne, ← Set.encard_union_eq hBC_disj,
            ← Set.encard_union_eq disjoint_sdiff_self_left,
            Set.sdiff_union_of_subset (Set.union_subset hBS₁ hCS₁)]
        exact (add_le_add_left (add_le_add_left hTcov.coverNum_le 2) _).trans_eq hsum
    · rw [MixedCoverProblem.coverNum_eq_top_of_not_exists hfeas]
      exact le_top

/-! ### Non-Vacuity Witness for `MixedCoverProblem` & Funnel Replication -/

/-- Non-degenerate mixed-problem non-vacuity witness (`Fin 5`): combines a funnel `0 - 1 - {2}`
in the size-2 graph, a big set `{0, 3, 4}` containing `0`, and a directed 2-cycle `3 ↔ 4`
disjoint from `{0, 1}`. -/
theorem mixedCoverProblem_funnel_nonvacuity_witness :
    ∃ (P : MixedCoverProblem (Fin 5)) (u v : Fin 5),
      P.graph.Adj u v ∧
      P.graph.IsClique (P.graph.neighborSet v \ {u}) ∧
      P.IsBare v ∧
      P.NoGraph u ∧
      P.bigSets.Nonempty ∧
      P.dfvsGraphs.Nonempty ∧
      (∃ S : Set (Fin 5), P.IsCover S) := by
  let adj : Fin 5 → Fin 5 → Bool := fun x y ↦
    let a := min x.val y.val
    let b := max x.val y.val
    (a == 0 && b == 1) || (a == 1 && b == 2)
  let G : SimpleGraph (Fin 5) :=
    { Adj x y := adj x y = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let D : Digraph (Fin 5) := ⟨fun x y ↦ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)⟩
  let P : MixedCoverProblem (Fin 5) := ⟨G, {{0, 3, 4}}, {D}⟩
  have hN1 : G.neighborSet 1 = {0, 2} := by
    ext x
    change adj 1 x = true ↔ _
    fin_cases x <;> decide
  refine ⟨P, 0, 1, by decide, ?_, ?_, ?_, ⟨{0, 3, 4}, rfl⟩, ⟨D, rfl⟩, ⟨Set.univ, ?_⟩⟩
  · rw [hN1]
    rintro x ⟨hx, hne0⟩ y ⟨hy, hne0'⟩ hne
    have hx2 : x = 2 := hx.resolve_left hne0
    have hy2 : y = 2 := hy.resolve_left hne0'
    exact (hne (hx2.trans hy2.symm)).elim
  · refine MixedCoverProblem.isBare_iff.mpr ⟨?_, ?_⟩
    · rintro B rfl; decide
    · refine MixedCoverProblem.noGraph_iff.mpr ?_
      rintro H rfl x; simp [D]
  · refine MixedCoverProblem.noGraph_iff.mpr ?_
    rintro H rfl x; simp [D]
  · exact MixedCoverProblem.isCover_univ_of_nonempty (by rintro B rfl; exact ⟨0, Or.inl rfl⟩)

end Papers.arxiv_2208_01119
