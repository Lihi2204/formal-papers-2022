module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.Semigraphical

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2 Counterexamples and Paper Examples (`fig:1`–`fig:7`)

This module formalizes the concrete benchmark examples from Preliminaries and Section 2 of
Pralhad M. Shinde, *Adjacency Spectra of Semigraphs* (`arXiv:2205.00715`), together with
machine-checked counterexamples on connected semigraphs and matrices for the errata in Section 2:

- **Figure 1 (`fig1Semigraph`)**: 10-vertex semigraph verifying pure-end, pure-middle,
  middle-end, isolated vertex, full edge, half edge, and quarter edge classifications.
- **Figure 5 (`fig5Semigraph`)**: 9-vertex connected semigraph verifying the exact `9 × 9`
  adjacency matrix (`fig5_adjMatrix_eq`).
- **Figure 6 (`fig6Semigraph`)**: 6-vertex connected semigraph verifying `A = A^S + A^E`, the
  exact `6 × 6` adjacency, skeleton, and excess matrices, and `degree v₂ = 4.5` (`d^S = 3`,
  `d^E = 1.5`).
- **Figure 7 (`fig7LeftSemigraph`, `fig7RightSemigraph`)**: non-isomorphic connected 7-vertex
  semigraphs sharing the naive skeleton-distance matrix while having distinct adjacency matrices
  (`fig7_adjMatrix`).
- **Errata Counterexamples**:
  - `propFourForwardCounterexample`, `propFourForwardCounterexample_spec`: connected semigraph
    violating the verbatim Property 4 claim (`a_{ki} = 1` fails when `k` is middle-end).
  - `propFiveCounterexample`, `propFiveCounterexample_spec`: connected semigraph violating the
    verbatim Property 5 claim (a pure-end vertex satisfies verbatim 5(c)).
  - `nonUniqueSemigraph₁`, `nonUniqueSemigraph₂`, `nonUniqueSemigraph_counterexample`:
    non-identical connected 4-vertex semigraphs with identical `adjMatrix`, also violating the
    backward direction of Property 4 on a pure end vertex.
  - `thmOneCounterexampleMatrix`, `thmOneCounterexample_not_isSemigraphical`: `4 × 4` symmetric
    matrix satisfying the paper's local edge-submatrix cover condition without being semigraphical.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2205_00715

/-! ### 0. Fast Decision Helpers for Concrete Finite Semigraphs -/

private lemma subsingleton_inter_of_toFinset {n : ℕ} {e₁ e₂ : SemigraphEdge (Fin n)}
    {l₁ l₂ : List (Fin n)} {hn₁ : l₁.Nodup} {hl₁ : 2 ≤ l₁.length}
    {hn₂ : l₂.Nodup} {hl₂ : 2 ≤ l₂.length}
    (he₁ : e₁ = SemigraphEdge.mkEdge l₁ hn₁ hl₁)
    (he₂ : e₂ = SemigraphEdge.mkEdge l₂ hn₂ hl₂)
    (hcard : (l₁.toFinset ∩ l₂.toFinset).card ≤ 1) :
    ({v : Fin n | v ∈ e₁ ∧ v ∈ e₂} : Set (Fin n)).Subsingleton := by
  subst he₁; subst he₂
  intro u ⟨hu₁, hu₂⟩ v ⟨hv₁, hv₂⟩
  rw [SemigraphEdge.mem_mkEdge] at hu₁ hu₂ hv₁ hv₂
  exact Finset.card_le_one.mp hcard u
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hu₁, List.mem_toFinset.mpr hu₂⟩) v
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv₁, List.mem_toFinset.mpr hv₂⟩)

private def listIdx {n : ℕ} (l : List (Fin n)) (x : Fin n) : ℕ :=
  l.findIdx (· == x)

private def isListMid {n : ℕ} (l : List (Fin n)) (x : Fin n) : Bool :=
  x ∈ l && 0 < listIdx l x && listIdx l x + 1 < l.length

private def isListEnd {n : ℕ} (l : List (Fin n)) (x : Fin n) : Bool :=
  x ∈ l && (listIdx l x == 0 || listIdx l x + 1 == l.length)

private def isListMiddleEnd {n : ℕ} (L : List (List (Fin n))) (x : Fin n) : Bool :=
  (L.any fun l ↦ isListMid l x) && (L.any fun l ↦ isListEnd l x)

private def listAdj4Entry {n : ℕ} (L : List (List (Fin n))) (u v : Fin n) : ℤ :=
  if u == v then 0
  else
    match L.find? (fun l ↦ u ∈ l && v ∈ l) with
    | none => 0
    | some l =>
      let d := Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ))
      if l.length == 2 && isListMiddleEnd L u && isListMiddleEnd L v then 1
      else if d == 1 && ((isListEnd l u && isListMiddleEnd L u) ||
          (isListEnd l v && isListMiddleEnd L v)) then 2
      else 4 * (d : ℤ)

private def listSkelEntry {n : ℕ} (L : List (List (Fin n))) (u v : Fin n) : ℤ :=
  if u == v then 0
  else
    match L.find? (fun l ↦ u ∈ l && v ∈ l) with
    | none => 0
    | some l =>
      if Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) == 1 then 1 else 0

private lemma listIdx_lt_and_getElem {n : ℕ} {l : List (Fin n)} {x : Fin n} (hx : x ∈ l) :
    ∃ hlt : listIdx l x < l.length, l[listIdx l x]'hlt = x := by
  have hex : ∃ y ∈ l, (y == x) = true := ⟨x, hx, by simp⟩
  have hlt : listIdx l x < l.length := by
    change List.findIdx (· == x) l < l.length
    exact List.findIdx_lt_length_of_exists hex
  have hget : (l[listIdx l x]'hlt == x) = true := List.findIdx_getElem (w := hlt)
  exact ⟨hlt, by simpa using hget⟩

private lemma listIdx_unique {n : ℕ} {l : List (Fin n)} (hn : l.Nodup) {i : ℕ}
    (hi : i < l.length) : listIdx l l[i] = i := by
  have hmem : l[i] ∈ l := List.getElem_mem hi
  have ⟨hlt, hget⟩ := listIdx_lt_and_getElem hmem
  exact (hn.getElem_inj_iff).mp hget

private lemma isListEnd_iff {n : ℕ} {l : List (Fin n)} (hn : l.Nodup) (hl : 2 ≤ l.length)
    {x : Fin n} :
    isListEnd l x = true ↔ (SemigraphEdge.mkEdge l hn hl).IsEndVertex x := by
  rw [SemigraphEdge.isEndVertex_mkEdge]
  simp only [isListEnd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h0 | hlast⟩
    · left
      have ⟨hlt, hget⟩ := listIdx_lt_and_getElem hx
      rw [← hget]
      simp [h0]
    · right
      have ⟨hlt, hget⟩ := listIdx_lt_and_getElem hx
      have hidx : listIdx l x = l.length - 1 := by omega
      rw [← hget]
      simp [hidx]
  · rintro (rfl | rfl)
    · refine ⟨List.getElem_mem _, Or.inl ?_⟩
      exact listIdx_unique hn (by omega)
    · refine ⟨List.getElem_mem _, Or.inr ?_⟩
      rw [listIdx_unique hn (by omega)]
      omega

private lemma isListMid_iff {n : ℕ} {l : List (Fin n)} (hn : l.Nodup) (hl : 2 ≤ l.length)
    {x : Fin n} :
    isListMid l x = true ↔ (SemigraphEdge.mkEdge l hn hl).IsMiddleVertex x := by
  rw [SemigraphEdge.isMiddleVertex_iff, SemigraphEdge.mem_mkEdge, ← isListEnd_iff hn hl]
  simp only [isListMid, isListEnd, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, not_and, not_or]
  constructor
  · rintro ⟨⟨hx, h0⟩, hlast⟩
    exact ⟨hx, fun _ ↦ ⟨by omega, by omega⟩⟩
  · rintro ⟨hx, hne⟩
    have ⟨hlt, _⟩ := listIdx_lt_and_getElem hx
    have ⟨h1, h2⟩ := hne hx
    exact ⟨⟨hx, by omega⟩, by omega⟩

private lemma list_dist_eq {n : ℕ} {l : List (Fin n)} (hn : l.Nodup) (hl : 2 ≤ l.length)
    {u v : Fin n} (hu : u ∈ l) (hv : v ∈ l) :
    (SemigraphEdge.mkEdge l hn hl).dist u v =
      Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) := by
  let f : Fin l.length ↪ Fin n :=
    ⟨fun i ↦ l[i.1], fun i j hij ↦ Fin.ext ((hn.getElem_inj_iff).mp hij)⟩
  have hf : (SemigraphEdge.mkEdge l hn hl).HasOrder f := by
    rw [SemigraphEdge.hasOrder_iff]
    refine ⟨hl, ?_⟩
    congr 1
    exact List.ofFn_getElem.symm
  obtain ⟨hu_lt, hu_get⟩ := listIdx_lt_and_getElem hu
  obtain ⟨hv_lt, hv_get⟩ := listIdx_lt_and_getElem hv
  have hu_f : f ⟨listIdx l u, hu_lt⟩ = u := hu_get
  have hv_f : f ⟨listIdx l v, hv_lt⟩ = v := hv_get
  have hcalc := hf.dist_eq ⟨listIdx l u, hu_lt⟩ ⟨listIdx l v, hv_lt⟩
  rw [hu_f, hv_f] at hcalc
  exact hcalc

private lemma forall_of_finRange_all {n : ℕ} {f g : Fin n → Fin n → ℤ}
    (h : ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ f i j == g i j) = true)
    (i j : Fin n) : f i j = g i j := by
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact beq_iff_eq.mp hj

private lemma semigraph_adjMatrix_eq_listAdj4Entry {n : ℕ} (G : Semigraph (Fin n))
    (L : List (List (Fin n)))
    (hnd : ∀ l ∈ L, l.Nodup ∧ 2 ≤ l.length)
    (hedges : ∀ e : SemigraphEdge (Fin n), e ∈ G.edges ↔
      ∃ l ∈ L, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2)
    (u v : Fin n) :
    G.adjMatrix u v = ((listAdj4Entry L u v : ℤ) : ℝ) / 4 := by
  classical
  have hme_iff : ∀ x : Fin n, G.IsMiddleEndVertex x ↔ isListMiddleEnd L x = true := by
    intro x
    rw [Semigraph.IsMiddleEndVertex_def]
    simp only [isListMiddleEnd, Bool.and_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨⟨e₁, he₁, hm₁⟩, ⟨e₂, he₂, hend₂⟩⟩
      obtain ⟨l₁, hl₁, h₁, rfl⟩ := (hedges e₁).mp he₁
      obtain ⟨l₂, hl₂, h₂, rfl⟩ := (hedges e₂).mp he₂
      exact ⟨⟨l₁, hl₁, (isListMid_iff h₁.1 h₁.2).mpr hm₁⟩,
        ⟨l₂, hl₂, (isListEnd_iff h₂.1 h₂.2).mpr hend₂⟩⟩
    · rintro ⟨⟨l₁, hl₁, hm₁⟩, ⟨l₂, hl₂, hend₂⟩⟩
      have h₁ := hnd l₁ hl₁
      have h₂ := hnd l₂ hl₂
      exact ⟨⟨_, (hedges _).mpr ⟨l₁, hl₁, h₁, rfl⟩, (isListMid_iff h₁.1 h₁.2).mp hm₁⟩,
        ⟨_, (hedges _).mpr ⟨l₂, hl₂, h₂, rfl⟩, (isListEnd_iff h₂.1 h₂.2).mp hend₂⟩⟩
  by_cases huv : u = v
  · subst huv
    simp [listAdj4Entry]
  have huv_b : (u == v) = false := beq_false_of_ne huv
  simp only [listAdj4Entry, huv_b, Bool.false_eq_true, ↓reduceIte]
  cases hfind : L.find? (fun l ↦ u ∈ l && v ∈ l) with
  | none =>
    have hnot : ¬ G.Adj u v := by
      rintro ⟨_, e, he, hu, hv⟩
      obtain ⟨l, hl, h, rfl⟩ := (hedges e).mp he
      rw [SemigraphEdge.mem_mkEdge] at hu hv
      have := List.find?_eq_none.mp hfind l hl
      simp [hu, hv] at this
    rw [G.adjMatrix_eq_zero_of_not_adj hnot]
    simp
  | some l =>
    have hl_mem : l ∈ L := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hu_l, hv_l⟩ := hp
    have h := hnd l hl_mem
    let e := SemigraphEdge.mkEdge l h.1 h.2
    have he : e ∈ G.edges := (hedges e).mpr ⟨l, hl_mem, h, rfl⟩
    have hu_e : u ∈ e := SemigraphEdge.mem_mkEdge.mpr hu_l
    have hv_e : v ∈ e := SemigraphEdge.mem_mkEdge.mpr hv_l
    rw [G.adjMatrix_of_mem_edge he hu_e hv_e huv]
    have hdist : e.dist u v = Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) :=
      list_dist_eq h.1 h.2 hu_l hv_l
    have hq_iff : G.IsQuarterEdge e ↔
        (l.length == 2 && isListMiddleEnd L u && isListMiddleEnd L v) = true := by
      rw [Semigraph.IsQuarterEdge_def]
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨_, hlen2, hend⟩
        rw [SemigraphEdge.length_mkEdge] at hlen2
        have hu_end : e.IsEndVertex u :=
          (e.isEndVertex_or_isMiddleVertex_of_mem hu_e).resolve_right fun hm ↦
            SemigraphEdge.not_isMiddleVertex_of_length_eq_two (by simpa [e] using hlen2) u hm
        have hv_end : e.IsEndVertex v :=
          (e.isEndVertex_or_isMiddleVertex_of_mem hv_e).resolve_right fun hm ↦
            SemigraphEdge.not_isMiddleVertex_of_length_eq_two (by simpa [e] using hlen2) v hm
        exact ⟨⟨hlen2, (hme_iff u).mp (hend u hu_end)⟩, (hme_iff v).mp (hend v hv_end)⟩
      · rintro ⟨⟨hlen2, hmu⟩, hmv⟩
        refine ⟨he, by simpa [e] using hlen2, fun w hw ↦ ?_⟩
        obtain ⟨u', v', _, hiff⟩ := e.exists_two_endVertices
        have hu_end : e.IsEndVertex u :=
          (e.isEndVertex_or_isMiddleVertex_of_mem hu_e).resolve_right fun hm ↦
            SemigraphEdge.not_isMiddleVertex_of_length_eq_two (by simpa [e] using hlen2) u hm
        have hv_end : e.IsEndVertex v :=
          (e.isEndVertex_or_isMiddleVertex_of_mem hv_e).resolve_right fun hm ↦
            SemigraphEdge.not_isMiddleVertex_of_length_eq_two (by simpa [e] using hlen2) v hm
        rcases (hiff u).mp hu_end with rfl | rfl <;>
          rcases (hiff v).mp hv_end with rfl | rfl <;>
          rcases (hiff w).mp hw with rfl | rfl <;>
          first
          | exact (hme_iff _).mpr hmu
          | exact (hme_iff _).mpr hmv
          | exact False.elim (huv rfl)
    by_cases hq : G.IsQuarterEdge e
    · have hq' := hq_iff.mp hq
      simp only [hq, hq', ↓reduceIte]
      norm_num
    · have hq' : (l.length == 2 && isListMiddleEnd L u && isListMiddleEnd L v) ≠ true :=
        fun h ↦ hq (hq_iff.mpr h)
      have hp_iff : G.IsPartialHalfEdgeOf e u v ↔
          (Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) == 1 &&
            ((isListEnd l u && isListMiddleEnd L u) ||
              (isListEnd l v && isListMiddleEnd L v))) = true := by
        rw [Semigraph.IsPartialHalfEdgeOf_def]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hdist]
        constructor
        · rintro ⟨_, hd1, ⟨hu_end, hu_me⟩ | ⟨hv_end, hv_me⟩⟩
          · exact ⟨hd1, Or.inl ⟨(isListEnd_iff h.1 h.2).mpr hu_end, (hme_iff u).mp hu_me⟩⟩
          · exact ⟨hd1, Or.inr ⟨(isListEnd_iff h.1 h.2).mpr hv_end, (hme_iff v).mp hv_me⟩⟩
        · rintro ⟨hd1, ⟨hu_end, hu_me⟩ | ⟨hv_end, hv_me⟩⟩
          · have h_end := (isListEnd_iff h.1 h.2).mp hu_end
            have h_me := (hme_iff u).mpr hu_me
            have hhalf : G.IsHalfEdge e := by
              by_cases hl3 : 3 ≤ e.length
              · exact ⟨he, Or.inl ⟨hl3, u, h_end, h_me⟩⟩
              · have hl2 : e.length = 2 := by have := e.two_le_length; omega
                have hv_end : e.IsEndVertex v :=
                  (e.isEndVertex_or_isMiddleVertex_of_mem hv_e).resolve_right fun hm ↦
                    SemigraphEdge.not_isMiddleVertex_of_length_eq_two hl2 v hm
                have hvm : ¬ G.IsMiddleEndVertex v := fun hvme ↦ by
                  apply hq
                  apply hq_iff.mpr
                  simp only [Bool.and_eq_true, beq_iff_eq]
                  refine ⟨⟨by simpa [e] using hl2, (hme_iff u).mp h_me⟩, (hme_iff v).mp hvme⟩
                exact ⟨he, Or.inr ⟨hl2, ⟨u, h_end, h_me⟩, ⟨v, hv_end,
                  (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hv_end).resolve_right
                    hvm⟩⟩⟩
            exact ⟨hhalf, hd1, Or.inl ⟨h_end, h_me⟩⟩
          · have h_end := (isListEnd_iff h.1 h.2).mp hv_end
            have h_me := (hme_iff v).mpr hv_me
            have hhalf : G.IsHalfEdge e := by
              by_cases hl3 : 3 ≤ e.length
              · exact ⟨he, Or.inl ⟨hl3, v, h_end, h_me⟩⟩
              · have hl2 : e.length = 2 := by have := e.two_le_length; omega
                have hu_end : e.IsEndVertex u :=
                  (e.isEndVertex_or_isMiddleVertex_of_mem hu_e).resolve_right fun hm ↦
                    SemigraphEdge.not_isMiddleVertex_of_length_eq_two hl2 u hm
                have hum : ¬ G.IsMiddleEndVertex u := fun hume ↦ by
                  apply hq
                  apply hq_iff.mpr
                  simp only [Bool.and_eq_true, beq_iff_eq]
                  refine ⟨⟨by simpa [e] using hl2, (hme_iff u).mp hume⟩, (hme_iff v).mp h_me⟩
                exact ⟨he, Or.inr ⟨hl2, ⟨v, h_end, h_me⟩, ⟨u, hu_end,
                  (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hu_end).resolve_right
                    hum⟩⟩⟩
            exact ⟨hhalf, hd1, Or.inr ⟨h_end, h_me⟩⟩
      simp only [hq, hq', Bool.false_eq_true, ↓reduceIte]
      by_cases hp : G.IsPartialHalfEdgeOf e u v
      · have hp' := hp_iff.mp hp
        simp only [hp, hp', ↓reduceIte]
        norm_num
      · have hp' : (Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) == 1 &&
            ((isListEnd l u && isListMiddleEnd L u) ||
              (isListEnd l v && isListMiddleEnd L v))) ≠ true :=
          fun h ↦ hp (hp_iff.mpr h)
        simp only [hp, hp', Bool.false_eq_true, ↓reduceIte, hdist]
        have hmul :
            ((4 * (Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) : ℤ) : ℤ) : ℝ) =
              4 * (Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) : ℝ) := by norm_cast
        rw [hmul]
        ring

private lemma semigraph_skeletonAdjMatrix_eq_listSkelEntry {n : ℕ} (G : Semigraph (Fin n))
    (L : List (List (Fin n)))
    (hnd : ∀ l ∈ L, l.Nodup ∧ 2 ≤ l.length)
    (hedges : ∀ e : SemigraphEdge (Fin n), e ∈ G.edges ↔
      ∃ l ∈ L, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2)
    (u v : Fin n) :
    G.skeletonAdjMatrix u v = ((listSkelEntry L u v : ℤ) : ℝ) := by
  classical
  rw [Semigraph.skeletonAdjMatrix_def]
  by_cases huv : u = v
  · subst huv
    simp [listSkelEntry]
  have huv_b : (u == v) = false := beq_false_of_ne huv
  simp only [listSkelEntry, huv_b, Bool.false_eq_true, ↓reduceIte]
  cases hfind : L.find? (fun l ↦ u ∈ l && v ∈ l) with
  | none =>
    have hnc : ¬ G.ConsecAdj u v := by
      rintro ⟨e, he, hd⟩
      obtain ⟨l, hl, h, rfl⟩ := (hedges e).mp he
      have hu := SemigraphEdge.mem_left_of_dist_pos (hd ▸ Nat.zero_lt_one)
      have hv := SemigraphEdge.mem_right_of_dist_pos (hd ▸ Nat.zero_lt_one)
      rw [SemigraphEdge.mem_mkEdge] at hu hv
      have := List.find?_eq_none.mp hfind l hl
      simp [hu, hv] at this
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnc h)]
    simp
  | some l =>
    have hl_mem : l ∈ L := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hu_l, hv_l⟩ := hp
    have h := hnd l hl_mem
    let e := SemigraphEdge.mkEdge l h.1 h.2
    have he : e ∈ G.edges := (hedges e).mpr ⟨l, hl_mem, h, rfl⟩
    have hu_e : u ∈ e := SemigraphEdge.mem_mkEdge.mpr hu_l
    have hv_e : v ∈ e := SemigraphEdge.mem_mkEdge.mpr hv_l
    have hcon_iff : G.ConsecAdj u v ↔ e.dist u v = 1 := by
      constructor
      · rintro ⟨e', he', hd'⟩
        have hu' := SemigraphEdge.mem_left_of_dist_pos (hd' ▸ Nat.zero_lt_one)
        have hv' := SemigraphEdge.mem_right_of_dist_pos (hd' ▸ Nat.zero_lt_one)
        have heq : e' = e := G.eq_of_mem_edges_of_mem_of_mem he' he huv hu' hv' hu_e hv_e
        rwa [heq] at hd'
      · exact fun hd ↦ ⟨e, he, hd⟩
    rw [hcon_iff, list_dist_eq h.1 h.2 hu_l hv_l]
    by_cases h1 : Int.natAbs ((listIdx l u : ℤ) - (listIdx l v : ℤ)) = 1
    · simp [h1]
    · simp [h1]

/-! ### 1. Preliminaries & Section 2 Examples (`fig:1`, `fig:5`, `fig:6`, `fig:7`) -/

/-- Figure 1 semigraph on `Fin 10` (`v₁..v₁₀` indexed as `0..9`), with edges
`(v₁,v₂,v₃,v₄,v₅)`, `(v₁,v₇,v₈)`, `(v₂,v₆,v₈)`, `(v₁,v₉)`, `(v₆,v₇)` and isolated `v₁₀`. -/
def fig1Semigraph : Semigraph (Fin 10) where
  edges :=
    { SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide),
      SemigraphEdge.mkEdge [0, 6, 7] (by decide) (by decide),
      SemigraphEdge.mkEdge [1, 5, 7] (by decide) (by decide),
      SemigraphEdge.pairEdge 0 8 (by decide),
      SemigraphEdge.pairEdge 5 6 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases he₂ with rfl | rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      try rw [SemigraphEdge.pairEdge_def]
      try rw [SemigraphEdge.pairEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

/-- Edges of `fig1Semigraph` have explicit vertex/edge types matching Example 1 / Figure 1. -/
theorem fig1_classifications :
    let G := fig1Semigraph
    G.IsPureEndVertex 0 ∧ G.IsPureEndVertex 4 ∧ G.IsPureEndVertex 7 ∧ G.IsPureEndVertex 8 ∧
    G.IsPureMiddleVertex 2 ∧ G.IsPureMiddleVertex 3 ∧
    G.IsMiddleEndVertex 1 ∧ G.IsMiddleEndVertex 5 ∧ G.IsMiddleEndVertex 6 ∧
    G.IsIsolatedVertex 9 ∧
    G.IsFullEdge (SemigraphEdge.pairEdge (0 : Fin 10) 8 (by decide)) ∧
    G.IsFullEdge (SemigraphEdge.mkEdge [0, 6, 7] (by decide) (by decide)) ∧
    G.IsFullEdge (SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide)) ∧
    G.IsHalfEdge (SemigraphEdge.mkEdge [1, 5, 7] (by decide) (by decide)) ∧
    G.IsPartialHalfEdgeOf (SemigraphEdge.mkEdge [1, 5, 7] (by decide) (by decide)) 1 5 ∧
    G.IsQuarterEdge (SemigraphEdge.pairEdge (5 : Fin 10) 6 (by decide)) := by
  classical
  dsimp only
  have he01234 : SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide) ∈
      fig1Semigraph.edges := by simp [fig1Semigraph]
  have he067 : SemigraphEdge.mkEdge [0, 6, 7] (by decide) (by decide) ∈
      fig1Semigraph.edges := by simp [fig1Semigraph]
  have he157 : SemigraphEdge.mkEdge [1, 5, 7] (by decide) (by decide) ∈
      fig1Semigraph.edges := by simp [fig1Semigraph]
  have he08 : SemigraphEdge.pairEdge (0 : Fin 10) 8 (by decide) ∈ fig1Semigraph.edges := by
    simp [fig1Semigraph]
  have he56 : SemigraphEdge.pairEdge (5 : Fin 10) 6 (by decide) ∈ fig1Semigraph.edges := by
    simp [fig1Semigraph]
  have hpe_mem : ∀ v : Fin 10, (∀ e ∈ fig1Semigraph.edges, v ∈ e → e.IsEndVertex v) →
      v = 0 ∨ v = 4 ∨ v = 7 ∨ v = 8 → fig1Semigraph.IsPureEndVertex v := by
    intro v hall hv
    refine ⟨?_, hall⟩
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨_, he08, by simp⟩
    · exact ⟨_, he01234, by simp⟩
    · exact ⟨_, he067, by simp⟩
    · exact ⟨_, he08, by simp⟩
  have hp0 : fig1Semigraph.IsPureEndVertex 0 := by
    refine hpe_mem 0 ?_ (Or.inl rfl)
    intro e he hv
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [SemigraphEdge.pairEdge_def] at hv ⊢
  have hp4 : fig1Semigraph.IsPureEndVertex 4 := by
    refine hpe_mem 4 ?_ (Or.inr (Or.inl rfl))
    intro e he hv
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [SemigraphEdge.pairEdge_def] at hv ⊢
  have hp7 : fig1Semigraph.IsPureEndVertex 7 := by
    refine hpe_mem 7 ?_ (Or.inr (Or.inr (Or.inl rfl)))
    intro e he hv
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [SemigraphEdge.pairEdge_def] at hv ⊢
  have hp8 : fig1Semigraph.IsPureEndVertex 8 := by
    refine hpe_mem 8 ?_ (Or.inr (Or.inr (Or.inr rfl)))
    intro e he hv
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [SemigraphEdge.pairEdge_def] at hv ⊢
  have hpm2 : fig1Semigraph.IsPureMiddleVertex 2 := by
    refine ⟨⟨_, he01234, by simp⟩, fun e he hv ↦ ?_⟩
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rw [SemigraphEdge.isMiddleVertex_iff]; exact ⟨by simp, by simp⟩
    all_goals simp [SemigraphEdge.pairEdge_def] at hv
  have hpm3 : fig1Semigraph.IsPureMiddleVertex 3 := by
    refine ⟨⟨_, he01234, by simp⟩, fun e he hv ↦ ?_⟩
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rw [SemigraphEdge.isMiddleVertex_iff]; exact ⟨by simp, by simp⟩
    all_goals simp [SemigraphEdge.pairEdge_def] at hv
  have hme1 : fig1Semigraph.IsMiddleEndVertex 1 :=
    ⟨⟨_, he01234, SemigraphEdge.isMiddleVertex_iff.mpr ⟨by simp, by simp⟩⟩,
      ⟨_, he157, by simp⟩⟩
  have hme5 : fig1Semigraph.IsMiddleEndVertex 5 :=
    ⟨⟨_, he157, SemigraphEdge.isMiddleVertex_iff.mpr ⟨by simp, by simp⟩⟩,
      ⟨_, he56, by simp⟩⟩
  have hme6 : fig1Semigraph.IsMiddleEndVertex 6 :=
    ⟨⟨_, he067, SemigraphEdge.isMiddleVertex_iff.mpr ⟨by simp, by simp⟩⟩,
      ⟨_, he56, by simp⟩⟩
  have hiso9 : fig1Semigraph.IsIsolatedVertex 9 := by
    intro e he hv
    simp only [fig1Semigraph, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [SemigraphEdge.pairEdge_def] at hv
  have hf08 : fig1Semigraph.IsFullEdge (SemigraphEdge.pairEdge (0 : Fin 10) 8 (by decide)) := by
    refine ⟨he08, fun v hv ↦ ?_⟩
    simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.isEndVertex_mkEdge] at hv
    rcases hv with rfl | rfl <;> simp [hp0, hp8]
  have hf067 :
      fig1Semigraph.IsFullEdge (SemigraphEdge.mkEdge [0, 6, 7] (by decide) (by decide)) := by
    refine ⟨he067, fun v hv ↦ ?_⟩
    simp only [SemigraphEdge.isEndVertex_mkEdge] at hv
    rcases hv with rfl | rfl <;> simp [hp0, hp7]
  have hf01234 :
      fig1Semigraph.IsFullEdge (SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide)) := by
    refine ⟨he01234, fun v hv ↦ ?_⟩
    simp only [SemigraphEdge.isEndVertex_mkEdge] at hv
    rcases hv with rfl | rfl <;> simp [hp0, hp4]
  have hh157 :
      fig1Semigraph.IsHalfEdge (SemigraphEdge.mkEdge [1, 5, 7] (by decide) (by decide)) :=
    ⟨he157, Or.inl ⟨by simp, 1, by simp, hme1⟩⟩
  have hph157 : fig1Semigraph.IsPartialHalfEdgeOf
      (SemigraphEdge.mkEdge ([1, 5, 7] : List (Fin 10)) (by decide) (by decide)) 1 5 := by
    let f157 : Fin 3 ↪ Fin 10 := ⟨![1, 5, 7], by decide⟩
    have hf157 :
        (SemigraphEdge.mkEdge ([1, 5, 7] : List (Fin 10)) (by decide) (by decide)).HasOrder f157 :=
      SemigraphEdge.hasOrder_iff.mpr ⟨by decide, by simp [f157, List.ofFn_succ]⟩
    have hd :
        (SemigraphEdge.mkEdge ([1, 5, 7] : List (Fin 10)) (by decide) (by decide)).dist 1 5 = 1 :=
      by simpa [f157] using hf157.dist_eq 0 1
    exact ⟨hh157, hd, Or.inl ⟨by simp, hme1⟩⟩
  have hq56 :
      fig1Semigraph.IsQuarterEdge (SemigraphEdge.pairEdge (5 : Fin 10) 6 (by decide)) := by
    refine ⟨he56, by rw [SemigraphEdge.pairEdge_def, SemigraphEdge.length_mkEdge]; rfl,
      fun v hv ↦ ?_⟩
    simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.isEndVertex_mkEdge] at hv
    rcases hv with rfl | rfl <;> simp [hme5, hme6]
  exact ⟨hp0, hp4, hp7, hp8, hpm2, hpm3, hme1, hme5, hme6, hiso9,
    hf08, hf067, hf01234, hh157, hph157, hq56⟩

/-- Figure 5 connected 9-vertex semigraph (removing isolated vertex `v₁₀` from `fig:1`, with
edges `(v₁,v₂,v₃,v₄,v₅)`, `(v₁,v₆,v₈)`, `(v₂,v₇,v₈)`, `(v₃,v₉)`, `(v₆,v₇)`). -/
def fig5Semigraph : Semigraph (Fin 9) where
  edges :=
    { SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide),
      SemigraphEdge.mkEdge [0, 5, 7] (by decide) (by decide),
      SemigraphEdge.mkEdge [1, 6, 7] (by decide) (by decide),
      SemigraphEdge.pairEdge 2 8 (by decide),
      SemigraphEdge.pairEdge 5 6 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases he₂ with rfl | rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      try rw [SemigraphEdge.pairEdge_def]
      try rw [SemigraphEdge.pairEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

private def fig5Lists : List (List (Fin 9)) :=
  [[0, 1, 2, 3, 4], [0, 5, 7], [1, 6, 7], [2, 8], [5, 6]]

private lemma fig5_hedges (e : SemigraphEdge (Fin 9)) :
    e ∈ fig5Semigraph.edges ↔
      ∃ l ∈ fig5Lists, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [fig5Semigraph, fig5Lists, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons,
    List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨[0, 1, 2, 3, 4], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[0, 5, 7], Or.inr (Or.inl rfl), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[1, 6, 7], Or.inr (Or.inr (Or.inl rfl)), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[2, 8], Or.inr (Or.inr (Or.inr (Or.inl rfl))), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[5, 6], Or.inr (Or.inr (Or.inr (Or.inr rfl))), ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp

/-- Exact `9 × 9` adjacency matrix for Figure 5. -/
noncomputable def fig5ExpectedMatrix : Matrix (Fin 9) (Fin 9) ℝ :=
  !![0, 1, 2, 3, 4, 1, 0, 2, 0;
     1, 0, 1, 2, 3, 0, 1/2, 2, 0;
     2, 1, 0, 1, 2, 0, 0, 0, 1/2;
     3, 2, 1, 0, 1, 0, 0, 0, 0;
     4, 3, 2, 1, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 1/4, 1, 0;
     0, 1/2, 0, 0, 0, 1/4, 0, 1, 0;
     2, 2, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 1/2, 0, 0, 0, 0, 0, 0]

private def fig5Expected4 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 4, 8, 12, 16, 4, 0, 8, 0;
     4, 0, 4, 8, 12, 0, 2, 8, 0;
     8, 4, 0, 4, 8, 0, 0, 0, 2;
     12, 8, 4, 0, 4, 0, 0, 0, 0;
     16, 12, 8, 4, 0, 0, 0, 0, 0;
     4, 0, 0, 0, 0, 0, 1, 4, 0;
     0, 2, 0, 0, 0, 1, 0, 4, 0;
     8, 8, 0, 0, 0, 4, 4, 0, 0;
     0, 0, 2, 0, 0, 0, 0, 0, 0]

/-- Verification of the explicit `9 × 9` adjacency matrix of Figure 5. -/
theorem fig5_adjMatrix_eq : fig5Semigraph.adjMatrix = fig5ExpectedMatrix := by
  have h4 : ∀ i j : Fin 9, listAdj4Entry fig5Lists i j = fig5Expected4 i j :=
    forall_of_finRange_all (by decide)
  ext i j
  rw [semigraph_adjMatrix_eq_listAdj4Entry fig5Semigraph fig5Lists (by decide) fig5_hedges, h4 i j]
  fin_cases i <;> fin_cases j <;> norm_num [fig5Expected4, fig5ExpectedMatrix]

/-- Figure 6 connected 6-vertex semigraph (`v₁..v₆` indexed as `0..5`), with edges
`(v₁,v₂,v₃)`, `(v₁,v₄,v₅)`, `(v₂,v₆,v₅)`, and quarter edge `(v₄,v₆)`. -/
def fig6Semigraph : Semigraph (Fin 6) where
  edges :=
    { SemigraphEdge.mkEdge [0, 1, 2] (by decide) (by decide),
      SemigraphEdge.mkEdge [0, 3, 4] (by decide) (by decide),
      SemigraphEdge.mkEdge [1, 5, 4] (by decide) (by decide),
      SemigraphEdge.pairEdge 3 5 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      try simp only [SemigraphEdge.pairEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

private def fig6Lists : List (List (Fin 6)) :=
  [[0, 1, 2], [0, 3, 4], [1, 5, 4], [3, 5]]

private lemma fig6_hedges (e : SemigraphEdge (Fin 6)) :
    e ∈ fig6Semigraph.edges ↔
      ∃ l ∈ fig6Lists, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [fig6Semigraph, fig6Lists, Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons,
    List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[0, 1, 2], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[0, 3, 4], Or.inr (Or.inl rfl), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[1, 5, 4], Or.inr (Or.inr (Or.inl rfl)), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[3, 5], Or.inr (Or.inr (Or.inr rfl)), ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl | rfl | rfl <;> simp

private def fig6Adj4 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 4, 8, 4, 8, 0;
     4, 0, 4, 0, 8, 2;
     8, 4, 0, 0, 0, 0;
     4, 0, 0, 0, 4, 1;
     8, 8, 0, 4, 0, 4;
     0, 2, 0, 1, 4, 0]

private def fig6SkelInt : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 1, 0, 1, 0, 0;
     1, 0, 1, 0, 0, 1;
     0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 1, 1;
     0, 0, 0, 1, 0, 1;
     0, 1, 0, 1, 1, 0]

/-- Exact `6 × 6` adjacency, skeleton, and excess matrices and `degree v₂ = 4.5` for Figure 6. -/
theorem fig6_matrices_and_degree :
    let G := fig6Semigraph
    G.adjMatrix =
      !![0, 1, 2, 1, 2, 0;
         1, 0, 1, 0, 2, 1/2;
         2, 1, 0, 0, 0, 0;
         1, 0, 0, 0, 1, 1/4;
         2, 2, 0, 1, 0, 1;
         0, 1/2, 0, 1/4, 1, 0] ∧
    G.skeletonAdjMatrix =
      !![0, 1, 0, 1, 0, 0;
         1, 0, 1, 0, 0, 1;
         0, 1, 0, 0, 0, 0;
         1, 0, 0, 0, 1, 1;
         0, 0, 0, 1, 0, 1;
         0, 1, 0, 1, 1, 0] ∧
    G.excessAdjMatrix =
      !![0, 0, 2, 0, 2, 0;
         0, 0, 0, 0, 2, -1/2;
         2, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, -3/4;
         2, 2, 0, 0, 0, 0;
         0, -1/2, 0, -3/4, 0, 0] ∧
    G.skeletonDegree 1 = 3 ∧ G.excessDegree 1 = 3 / 2 ∧ G.degree 1 = 9 / 2 := by
  dsimp only
  have hadj_4 : ∀ i j : Fin 6, listAdj4Entry fig6Lists i j = fig6Adj4 i j :=
    forall_of_finRange_all (by decide)
  have hsk_int : ∀ i j : Fin 6, listSkelEntry fig6Lists i j = fig6SkelInt i j :=
    forall_of_finRange_all (by decide)
  have hadjM : fig6Semigraph.adjMatrix =
      !![0, 1, 2, 1, 2, 0;
         1, 0, 1, 0, 2, 1/2;
         2, 1, 0, 0, 0, 0;
         1, 0, 0, 0, 1, 1/4;
         2, 2, 0, 1, 0, 1;
         0, 1/2, 0, 1/4, 1, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry fig6Semigraph fig6Lists (by decide) fig6_hedges,
      hadj_4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [fig6Adj4]
  have hskM : fig6Semigraph.skeletonAdjMatrix =
      !![0, 1, 0, 1, 0, 0;
         1, 0, 1, 0, 0, 1;
         0, 1, 0, 0, 0, 0;
         1, 0, 0, 0, 1, 1;
         0, 0, 0, 1, 0, 1;
         0, 1, 0, 1, 1, 0] := by
    ext i j
    rw [semigraph_skeletonAdjMatrix_eq_listSkelEntry fig6Semigraph fig6Lists (by decide)
      fig6_hedges, hsk_int i j]
    fin_cases i <;> fin_cases j <;> norm_num [fig6SkelInt]
  have hexM : fig6Semigraph.excessAdjMatrix =
      !![0, 0, 2, 0, 2, 0;
         0, 0, 0, 0, 2, -1/2;
         2, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, -3/4;
         2, 2, 0, 0, 0, 0;
         0, -1/2, 0, -3/4, 0, 0] := by
    rw [Semigraph.excessAdjMatrix_def, hadjM, hskM]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hadjM, hskM, hexM, ?_, ?_, ?_⟩
  · rw [Semigraph.skeletonDegree_def, hskM, Fin.sum_univ_six]
    norm_num
  · rw [Semigraph.excessDegree_def, hexM, Fin.sum_univ_six]
    norm_num
  · rw [Semigraph.degree_def, Semigraph.skeletonDegree_def, Semigraph.excessDegree_def,
      hskM, hexM, Fin.sum_univ_six, Fin.sum_univ_six]
    norm_num

/-- Left 7-vertex semigraph in Figure 7 (`v₁..v₇` indexed as `0..6`), with edges
`(v₁,v₂,v₃,v₄,v₅)`, `(v₆,v₃,v₇)`, `(v₄,v₆)`, and `(v₄,v₇)`. -/
def fig7LeftSemigraph : Semigraph (Fin 7) where
  edges :=
    { SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide),
      SemigraphEdge.tripleEdge 5 2 6 (by decide) (by decide) (by decide),
      SemigraphEdge.pairEdge 3 5 (by decide),
      SemigraphEdge.pairEdge 3 6 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

/-- Right 7-vertex semigraph in Figure 7 (`u₁..u₇` indexed as `0..6`), with edges
`(u₁,u₂,u₃,u₄,u₅)`, `(u₆,u₄,u₇)`, `(u₃,u₆)`, and `(u₃,u₇)`. -/
def fig7RightSemigraph : Semigraph (Fin 7) where
  edges :=
    { SemigraphEdge.mkEdge [0, 1, 2, 3, 4] (by decide) (by decide),
      SemigraphEdge.tripleEdge 5 3 6 (by decide) (by decide) (by decide),
      SemigraphEdge.pairEdge 2 5 (by decide),
      SemigraphEdge.pairEdge 2 6 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

private def fig7LeftLists : List (List (Fin 7)) :=
  [[0, 1, 2, 3, 4], [5, 2, 6], [3, 5], [3, 6]]

private def fig7RightLists : List (List (Fin 7)) :=
  [[0, 1, 2, 3, 4], [5, 3, 6], [2, 5], [2, 6]]

private lemma fig7Left_hedges (e : SemigraphEdge (Fin 7)) :
    e ∈ fig7LeftSemigraph.edges ↔
      ∃ l ∈ fig7LeftLists, ∃ h : l.Nodup ∧ 2 ≤ l.length, e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [fig7LeftSemigraph, fig7LeftLists, Set.mem_insert_iff, Set.mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def,
    SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[0, 1, 2, 3, 4], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[5, 2, 6], Or.inr (Or.inl rfl), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[3, 5], Or.inr (Or.inr (Or.inl rfl)), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[3, 6], Or.inr (Or.inr (Or.inr rfl)), ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl | rfl | rfl <;> simp

private lemma fig7Right_hedges (e : SemigraphEdge (Fin 7)) :
    e ∈ fig7RightSemigraph.edges ↔
      ∃ l ∈ fig7RightLists, ∃ h : l.Nodup ∧ 2 ≤ l.length,
        e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [fig7RightSemigraph, fig7RightLists, Set.mem_insert_iff, Set.mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def,
    SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨[0, 1, 2, 3, 4], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[5, 3, 6], Or.inr (Or.inl rfl), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[2, 5], Or.inr (Or.inr (Or.inl rfl)), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[2, 6], Or.inr (Or.inr (Or.inr rfl)), ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl | rfl | rfl <;> simp

private def fig7Left4 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 4, 8, 12, 16, 0, 0;
     4, 0, 4, 8, 12, 0, 0;
     8, 4, 0, 4, 8, 4, 4;
     12, 8, 4, 0, 4, 2, 2;
     16, 12, 8, 4, 0, 0, 0;
     0, 0, 4, 2, 0, 0, 8;
     0, 0, 4, 2, 0, 8, 0]

private def fig7Right4 : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 4, 8, 12, 16, 0, 0;
     4, 0, 4, 8, 12, 0, 0;
     8, 4, 0, 4, 8, 2, 2;
     12, 8, 4, 0, 4, 4, 4;
     16, 12, 8, 4, 0, 0, 0;
     0, 0, 2, 4, 0, 0, 8;
     0, 0, 2, 4, 0, 8, 0]

/-- Exact adjacency matrices of `fig7LeftSemigraph` and `fig7RightSemigraph`, showing they are
distinct (and `fig7LeftSemigraph` and `fig7RightSemigraph` are non-isomorphic). -/
theorem fig7_adjMatrix :
    fig7LeftSemigraph.adjMatrix =
      !![0, 1, 2, 3, 4, 0, 0;
         1, 0, 1, 2, 3, 0, 0;
         2, 1, 0, 1, 2, 1, 1;
         3, 2, 1, 0, 1, 1/2, 1/2;
         4, 3, 2, 1, 0, 0, 0;
         0, 0, 1, 1/2, 0, 0, 2;
         0, 0, 1, 1/2, 0, 2, 0] ∧
    fig7RightSemigraph.adjMatrix =
      !![0, 1, 2, 3, 4, 0, 0;
         1, 0, 1, 2, 3, 0, 0;
         2, 1, 0, 1, 2, 1/2, 1/2;
         3, 2, 1, 0, 1, 1, 1;
         4, 3, 2, 1, 0, 0, 0;
         0, 0, 1/2, 1, 0, 0, 2;
         0, 0, 1/2, 1, 0, 2, 0] ∧
    fig7LeftSemigraph.adjMatrix ≠ fig7RightSemigraph.adjMatrix ∧
    IsEmpty (fig7LeftSemigraph.Iso fig7RightSemigraph) := by
  have hL_4 : ∀ i j : Fin 7, listAdj4Entry fig7LeftLists i j = fig7Left4 i j :=
    forall_of_finRange_all (by decide)
  have hR_4 : ∀ i j : Fin 7, listAdj4Entry fig7RightLists i j = fig7Right4 i j :=
    forall_of_finRange_all (by decide)
  have hL : fig7LeftSemigraph.adjMatrix =
      !![0, 1, 2, 3, 4, 0, 0;
         1, 0, 1, 2, 3, 0, 0;
         2, 1, 0, 1, 2, 1, 1;
         3, 2, 1, 0, 1, 1/2, 1/2;
         4, 3, 2, 1, 0, 0, 0;
         0, 0, 1, 1/2, 0, 0, 2;
         0, 0, 1, 1/2, 0, 2, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry fig7LeftSemigraph fig7LeftLists (by decide)
      fig7Left_hedges, hL_4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [fig7Left4]
  have hR : fig7RightSemigraph.adjMatrix =
      !![0, 1, 2, 3, 4, 0, 0;
         1, 0, 1, 2, 3, 0, 0;
         2, 1, 0, 1, 2, 1/2, 1/2;
         3, 2, 1, 0, 1, 1, 1;
         4, 3, 2, 1, 0, 0, 0;
         0, 0, 1/2, 1, 0, 0, 2;
         0, 0, 1/2, 1, 0, 2, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry fig7RightSemigraph fig7RightLists (by decide)
      fig7Right_hedges, hR_4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [fig7Right4]
  have hne : fig7LeftSemigraph.adjMatrix ≠ fig7RightSemigraph.adjMatrix := by
    intro heq
    have hval := congrFun (congrFun heq 3) 5
    rw [hL, hR] at hval
    norm_num at hval
  have hiso : IsEmpty (fig7LeftSemigraph.Iso fig7RightSemigraph) := by
    refine ⟨fun φ ↦ ?_⟩
    have hsum2 : (∑ j : Fin 7, fig7LeftSemigraph.adjMatrix 2 j) = 8 := by
      rw [hL, Fin.sum_univ_seven]
      norm_num
    have hdeg2 : fig7RightSemigraph.degree (φ.toEquiv 2) = 8 := by
      rw [fig7LeftSemigraph.degree_iso_eq φ 2, Semigraph.degree_eq_sum_adjMatrix]
      exact hsum2
    have hno8 : ∀ w : Fin 7, fig7RightSemigraph.degree w ≠ 8 := by
      intro w
      rw [Semigraph.degree_eq_sum_adjMatrix, hR, Fin.sum_univ_seven]
      fin_cases w <;> norm_num
    exact hno8 (φ.toEquiv 2) hdeg2
  exact ⟨hL, hR, hne, hiso⟩

/-! ### 2. Section 2 Counterexamples -/

/-- Connected 5-vertex semigraph with edges `(0, 1, 2)` and `(3, 0, 4)`:
vertex `1` is a pure middle vertex with `a_{12} = 1`, yet the unique vertex `k` with `a_{k2} = 2`
is `k = 0`, which satisfies `a_{01} = 1/2 ≠ 1`, refuting the forward claim of Property 4. -/
def propFourForwardCounterexample : Semigraph (Fin 5) where
  edges :=
    { SemigraphEdge.tripleEdge 0 1 2 (by decide) (by decide) (by decide),
      SemigraphEdge.tripleEdge 3 0 4 (by decide) (by decide) (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

private def propFourLists : List (List (Fin 5)) := [[0, 1, 2], [3, 0, 4]]

private lemma propFour_hedges (e : SemigraphEdge (Fin 5)) :
    e ∈ propFourForwardCounterexample.edges ↔
      ∃ l ∈ propFourLists, ∃ h : l.Nodup ∧ 2 ≤ l.length,
        e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [propFourForwardCounterexample, propFourLists, Set.mem_insert_iff,
    Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false, SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨[0, 1, 2], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[3, 0, 4], Or.inr rfl, ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl <;> simp

private def propFour4 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 2, 8, 4, 4;
     2, 0, 4, 0, 0;
     8, 4, 0, 0, 0;
     4, 0, 0, 0, 8;
     4, 0, 0, 8, 0]

/-- Connectedness and exact Property 4 refutation for `propFourForwardCounterexample`. -/
theorem propFourForwardCounterexample_spec :
    propFourForwardCounterexample.Connected ∧
    propFourForwardCounterexample.IsPureMiddleVertex 1 ∧
    propFourForwardCounterexample.adjMatrix 1 2 = 1 ∧
    ¬ ∃ k : Fin 5,
      propFourForwardCounterexample.adjMatrix k 2 = 2 ∧
      propFourForwardCounterexample.adjMatrix k 1 = 1 := by
  have he012 : SemigraphEdge.tripleEdge (0 : Fin 5) 1 2 (by decide) (by decide) (by decide) ∈
      propFourForwardCounterexample.edges := by simp [propFourForwardCounterexample]
  have he304 : SemigraphEdge.tripleEdge (3 : Fin 5) 0 4 (by decide) (by decide) (by decide) ∈
      propFourForwardCounterexample.edges := by simp [propFourForwardCounterexample]
  have hconn : propFourForwardCounterexample.Connected := by
    rw [propFourForwardCounterexample.connected_iff_skeleton_connected]
    refine ⟨fun u v ↦ ?_⟩
    have ha01 : propFourForwardCounterexample.skeleton.Adj 0 1 :=
      Semigraph.skeleton_adj.mpr ⟨_, he012, by simp⟩
    have ha12 : propFourForwardCounterexample.skeleton.Adj 1 2 :=
      Semigraph.skeleton_adj.mpr ⟨_, he012, by simp⟩
    have ha30 : propFourForwardCounterexample.skeleton.Adj 3 0 :=
      Semigraph.skeleton_adj.mpr ⟨_, he304, by simp⟩
    have ha04 : propFourForwardCounterexample.skeleton.Adj 0 4 :=
      Semigraph.skeleton_adj.mpr ⟨_, he304, by simp⟩
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact SimpleGraph.Reachable.refl _
      | exact ha01.reachable
      | exact ha01.symm.reachable
      | exact ha12.reachable
      | exact ha12.symm.reachable
      | exact ha30.reachable
      | exact ha30.symm.reachable
      | exact ha04.reachable
      | exact ha04.symm.reachable
      | exact (ha01.reachable.trans ha12.reachable)
      | exact (ha12.symm.reachable.trans ha01.symm.reachable)
      | exact (ha30.reachable.trans ha01.reachable)
      | exact (ha01.symm.reachable.trans ha30.symm.reachable)
      | exact (ha30.reachable.trans ha04.reachable)
      | exact (ha04.symm.reachable.trans ha30.symm.reachable)
      | exact (ha04.symm.reachable.trans ha01.reachable)
      | exact (ha01.symm.reachable.trans ha04.reachable)
      | exact ((ha30.reachable.trans ha01.reachable).trans ha12.reachable)
      | exact ((ha12.symm.reachable.trans ha01.symm.reachable).trans ha30.symm.reachable)
      | exact ((ha04.symm.reachable.trans ha01.reachable).trans ha12.reachable)
      | exact ((ha12.symm.reachable.trans ha01.symm.reachable).trans ha04.reachable)
  have hpm1 : propFourForwardCounterexample.IsPureMiddleVertex 1 := by
    refine ⟨⟨_, he012, by simp⟩, fun e he hv ↦ ?_⟩
    simp only [propFourForwardCounterexample, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · rw [SemigraphEdge.isMiddleVertex_iff]
      exact ⟨by simp, by simp [SemigraphEdge.tripleEdge_def]⟩
    · simp [SemigraphEdge.tripleEdge_def] at hv
  have h4 : ∀ i j : Fin 5, listAdj4Entry propFourLists i j = propFour4 i j :=
    forall_of_finRange_all (by decide)
  have hM : propFourForwardCounterexample.adjMatrix =
      !![0, 1/2, 2, 1, 1;
         1/2, 0, 1, 0, 0;
         2, 1, 0, 0, 0;
         1, 0, 0, 0, 2;
         1, 0, 0, 2, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry propFourForwardCounterexample propFourLists (by decide)
      propFour_hedges, h4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [propFour4]
  refine ⟨hconn, hpm1, by rw [hM]; norm_num, ?_⟩
  rintro ⟨k, hk2, hk1⟩
  rw [hM] at hk2 hk1
  fin_cases k <;> norm_num at hk2
  norm_num at hk1

/-- Connected 4-vertex semigraph with edges `(0, 1)` and `(2, 1, 3)`:
vertex `0` is a pure end vertex (NOT a middle-end vertex), yet it satisfies verbatim Property 5(c)
(`a_{01} = 1/2` and no `k` satisfies `a_{k0} = 2 ∧ a_{k1} = 1`). -/
def propFiveCounterexample : Semigraph (Fin 4) where
  edges :=
    { SemigraphEdge.pairEdge 0 1 (by decide),
      SemigraphEdge.tripleEdge 2 1 3 (by decide) (by decide) (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

private def propFiveLists : List (List (Fin 4)) := [[0, 1], [2, 1, 3]]

private lemma propFive_hedges (e : SemigraphEdge (Fin 4)) :
    e ∈ propFiveCounterexample.edges ↔
      ∃ l ∈ propFiveLists, ∃ h : l.Nodup ∧ 2 ≤ l.length,
        e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [propFiveCounterexample, propFiveLists, Set.mem_insert_iff, Set.mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def,
    SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨[0, 1], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[2, 1, 3], Or.inr rfl, ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl <;> simp

private def propFive4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 2, 0, 0;
     2, 0, 4, 4;
     0, 4, 0, 8;
     0, 4, 8, 0]

/-- Connectedness and exact Property 5 refutation for `propFiveCounterexample`. -/
theorem propFiveCounterexample_spec :
    propFiveCounterexample.Connected ∧
    ¬ propFiveCounterexample.IsMiddleEndVertex 0 ∧
    propFiveCounterexample.adjMatrix 0 1 = 1 / 2 ∧
    ¬ ∃ k : Fin 4,
      propFiveCounterexample.adjMatrix k 0 = 2 ∧
      propFiveCounterexample.adjMatrix k 1 = 1 := by
  have he01 : SemigraphEdge.pairEdge (0 : Fin 4) 1 (by decide) ∈
      propFiveCounterexample.edges := by simp [propFiveCounterexample]
  have he213 : SemigraphEdge.tripleEdge (2 : Fin 4) 1 3 (by decide) (by decide) (by decide) ∈
      propFiveCounterexample.edges := by simp [propFiveCounterexample]
  have hconn : propFiveCounterexample.Connected := by
    rw [propFiveCounterexample.connected_iff_skeleton_connected]
    refine ⟨fun u v ↦ ?_⟩
    have ha01 : propFiveCounterexample.skeleton.Adj 0 1 :=
      Semigraph.skeleton_adj.mpr ⟨_, he01, by simp⟩
    have ha21 : propFiveCounterexample.skeleton.Adj 2 1 :=
      Semigraph.skeleton_adj.mpr ⟨_, he213, by simp⟩
    have ha13 : propFiveCounterexample.skeleton.Adj 1 3 :=
      Semigraph.skeleton_adj.mpr ⟨_, he213, by simp⟩
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact SimpleGraph.Reachable.refl _
      | exact ha01.reachable
      | exact ha01.symm.reachable
      | exact ha21.reachable
      | exact ha21.symm.reachable
      | exact ha13.reachable
      | exact ha13.symm.reachable
      | exact (ha01.reachable.trans ha21.symm.reachable)
      | exact (ha21.reachable.trans ha01.symm.reachable)
      | exact (ha01.reachable.trans ha13.reachable)
      | exact (ha13.symm.reachable.trans ha01.symm.reachable)
      | exact (ha21.reachable.trans ha13.reachable)
      | exact (ha13.symm.reachable.trans ha21.symm.reachable)
  have hnme0 : ¬ propFiveCounterexample.IsMiddleEndVertex 0 := by
    rintro ⟨⟨e, he, hm⟩, _⟩
    rw [SemigraphEdge.isMiddleVertex_iff] at hm
    simp only [propFiveCounterexample, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;>
      simp [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def] at hm
  have h4 : ∀ i j : Fin 4, listAdj4Entry propFiveLists i j = propFive4 i j :=
    forall_of_finRange_all (by decide)
  have hM : propFiveCounterexample.adjMatrix =
      !![0, 1/2, 0, 0;
         1/2, 0, 1, 1;
         0, 1, 0, 2;
         0, 1, 2, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry propFiveCounterexample propFiveLists (by decide)
      propFive_hedges, h4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [propFive4]
  refine ⟨hconn, hnme0, by rw [hM]; norm_num, ?_⟩
  rintro ⟨k, hk2, _⟩
  rw [hM] at hk2
  fin_cases k <;> norm_num at hk2

/-- Connected 4-vertex semigraph `G₁ = {(0, 1, 2), (0, 3), (3, 2)}` and distinct semigraph
`G₂ = {(0, 3, 2), (0, 1), (1, 2)}` on `Fin 4`:
- `G₁` refutes the backward claim of Property 4 (pure end vertex `3` satisfies the condition).
- `G₁ ≠ G₂` while `G₁.adjMatrix = G₂.adjMatrix`, refuting the Section 2 uniqueness claim. -/
def nonUniqueSemigraph₁ : Semigraph (Fin 4) where
  edges :=
    { SemigraphEdge.tripleEdge 0 1 2 (by decide) (by decide) (by decide),
      SemigraphEdge.pairEdge 0 3 (by decide),
      SemigraphEdge.pairEdge 3 2 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

/-- Second 4-vertex semigraph `G₂ = {(0, 3, 2), (0, 1), (1, 2)}` sharing `adjMatrix` with `G₁`. -/
def nonUniqueSemigraph₂ : Semigraph (Fin 4) where
  edges :=
    { SemigraphEdge.tripleEdge 0 3 2 (by decide) (by decide) (by decide),
      SemigraphEdge.pairEdge 0 1 (by decide),
      SemigraphEdge.pairEdge 1 2 (by decide) }
  inter_subsingleton := by
    rintro e₁ he₁ e₂ he₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    all_goals try exact False.elim (hne rfl)
    all_goals
      simp only [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def]
      exact subsingleton_inter_of_toFinset rfl rfl (by decide)

private def nonUniq1Lists : List (List (Fin 4)) := [[0, 1, 2], [0, 3], [3, 2]]
private def nonUniq2Lists : List (List (Fin 4)) := [[0, 3, 2], [0, 1], [1, 2]]

private lemma nonUniq1_hedges (e : SemigraphEdge (Fin 4)) :
    e ∈ nonUniqueSemigraph₁.edges ↔
      ∃ l ∈ nonUniq1Lists, ∃ h : l.Nodup ∧ 2 ≤ l.length,
        e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [nonUniqueSemigraph₁, nonUniq1Lists, Set.mem_insert_iff, Set.mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def,
    SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨[0, 1, 2], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[0, 3], Or.inr (Or.inl rfl), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[3, 2], Or.inr (Or.inr rfl), ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl | rfl <;> simp

private lemma nonUniq2_hedges (e : SemigraphEdge (Fin 4)) :
    e ∈ nonUniqueSemigraph₂.edges ↔
      ∃ l ∈ nonUniq2Lists, ∃ h : l.Nodup ∧ 2 ≤ l.length,
        e = SemigraphEdge.mkEdge l h.1 h.2 := by
  simp only [nonUniqueSemigraph₂, nonUniq2Lists, Set.mem_insert_iff, Set.mem_singleton_iff,
    List.mem_cons, List.not_mem_nil, or_false, SemigraphEdge.pairEdge_def,
    SemigraphEdge.tripleEdge_def]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨[0, 3, 2], Or.inl rfl, ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[0, 1], Or.inr (Or.inl rfl), ⟨by decide, by decide⟩, rfl⟩
    · exact ⟨[1, 2], Or.inr (Or.inr rfl), ⟨by decide, by decide⟩, rfl⟩
  · rintro ⟨l, hl, h, rfl⟩
    rcases hl with rfl | rfl | rfl <;> simp

private def nonUniq4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 4, 8, 4;
     4, 0, 4, 0;
     8, 4, 0, 4;
     4, 0, 4, 0]

/-- Non-uniqueness and Property 4 backward refutation for
`nonUniqueSemigraph₁` and `nonUniqueSemigraph₂`. -/
theorem nonUniqueSemigraph_counterexample :
    nonUniqueSemigraph₁.Connected ∧
    nonUniqueSemigraph₁ ≠ nonUniqueSemigraph₂ ∧
    nonUniqueSemigraph₁.adjMatrix = nonUniqueSemigraph₂.adjMatrix ∧
    nonUniqueSemigraph₁.IsPureEndVertex 3 ∧
    (∀ j : Fin 4, nonUniqueSemigraph₁.adjMatrix 3 j = 1 →
      ∃ k : Fin 4, nonUniqueSemigraph₁.adjMatrix k j = 2 ∧
        nonUniqueSemigraph₁.adjMatrix k 3 = 1) := by
  have h1_012 : SemigraphEdge.tripleEdge (0 : Fin 4) 1 2 (by decide) (by decide) (by decide) ∈
      nonUniqueSemigraph₁.edges := by simp [nonUniqueSemigraph₁]
  have h1_03 : SemigraphEdge.pairEdge (0 : Fin 4) 3 (by decide) ∈
      nonUniqueSemigraph₁.edges := by simp [nonUniqueSemigraph₁]
  have h1_32 : SemigraphEdge.pairEdge (3 : Fin 4) 2 (by decide) ∈
      nonUniqueSemigraph₁.edges := by simp [nonUniqueSemigraph₁]
  have hconn : nonUniqueSemigraph₁.Connected := by
    rw [nonUniqueSemigraph₁.connected_iff_skeleton_connected]
    refine ⟨fun u v ↦ ?_⟩
    have ha03 : nonUniqueSemigraph₁.skeleton.Adj 0 3 :=
      Semigraph.skeleton_adj.mpr ⟨_, h1_03, by simp⟩
    have ha32 : nonUniqueSemigraph₁.skeleton.Adj 3 2 :=
      Semigraph.skeleton_adj.mpr ⟨_, h1_32, by simp⟩
    have ha01 : nonUniqueSemigraph₁.skeleton.Adj 0 1 :=
      Semigraph.skeleton_adj.mpr ⟨_, h1_012, by simp⟩
    have ha12 : nonUniqueSemigraph₁.skeleton.Adj 1 2 :=
      Semigraph.skeleton_adj.mpr ⟨_, h1_012, by simp⟩
    fin_cases u <;> fin_cases v
    all_goals
      first
      | exact SimpleGraph.Reachable.refl _
      | exact ha03.reachable
      | exact ha03.symm.reachable
      | exact ha32.reachable
      | exact ha32.symm.reachable
      | exact ha01.reachable
      | exact ha01.symm.reachable
      | exact ha12.reachable
      | exact ha12.symm.reachable
      | exact (ha01.reachable.trans ha12.reachable)
      | exact (ha12.symm.reachable.trans ha01.symm.reachable)
      | exact (ha01.symm.reachable.trans ha03.reachable)
      | exact (ha03.symm.reachable.trans ha01.reachable)
  have hne : nonUniqueSemigraph₁ ≠ nonUniqueSemigraph₂ := by
    intro heq
    have hmem :
        SemigraphEdge.tripleEdge (0 : Fin 4) 1 2 (by decide) (by decide) (by decide) ∈
          nonUniqueSemigraph₂.edges := heq ▸ h1_012
    simp only [nonUniqueSemigraph₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · have := congrArg SemigraphEdge.verts h
      have hv : (1 : Fin 4) ∈
          (SemigraphEdge.tripleEdge (0 : Fin 4) 3 2 (by decide) (by decide) (by decide)).verts :=
        by rw [← this]; simp [SemigraphEdge.tripleEdge_def]
      simp [SemigraphEdge.tripleEdge_def] at hv
    · have := congrArg SemigraphEdge.length h
      simp [SemigraphEdge.tripleEdge_def, SemigraphEdge.pairEdge_def] at this
    · have := congrArg SemigraphEdge.length h
      simp [SemigraphEdge.tripleEdge_def, SemigraphEdge.pairEdge_def] at this
  have h1_pe3 : nonUniqueSemigraph₁.IsPureEndVertex 3 := by
    refine ⟨⟨_, h1_03, by simp⟩, fun e he hv ↦ ?_⟩
    simp only [nonUniqueSemigraph₁, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;>
      simp [SemigraphEdge.pairEdge_def, SemigraphEdge.tripleEdge_def] at hv ⊢
  have h1_4 : ∀ i j : Fin 4, listAdj4Entry nonUniq1Lists i j = nonUniq4 i j :=
    forall_of_finRange_all (by decide)
  have h2_4 : ∀ i j : Fin 4, listAdj4Entry nonUniq2Lists i j = nonUniq4 i j :=
    forall_of_finRange_all (by decide)
  have hM1 : nonUniqueSemigraph₁.adjMatrix =
      !![0, 1, 2, 1;
         1, 0, 1, 0;
         2, 1, 0, 1;
         1, 0, 1, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry nonUniqueSemigraph₁ nonUniq1Lists (by decide)
      nonUniq1_hedges, h1_4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [nonUniq4]
  have hM2 : nonUniqueSemigraph₂.adjMatrix =
      !![0, 1, 2, 1;
         1, 0, 1, 0;
         2, 1, 0, 1;
         1, 0, 1, 0] := by
    ext i j
    rw [semigraph_adjMatrix_eq_listAdj4Entry nonUniqueSemigraph₂ nonUniq2Lists (by decide)
      nonUniq2_hedges, h2_4 i j]
    fin_cases i <;> fin_cases j <;> norm_num [nonUniq4]
  refine ⟨hconn, hne, hM1.trans hM2.symm, h1_pe3, fun j hj ↦ ?_⟩
  rw [hM1] at hj ⊢
  fin_cases j <;> norm_num at hj
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩

/-- Connected counterexample for Theorem 2.1's unguarded backward condition:
the `4 × 4` symmetric zero-diagonal matrix with entries in `{0, 1/4, 1, 2}` has an edge cover
`{(0, 1, 2), (1, 3)}` whose submatrices match local Property 1 templates, yet it is not
semigraphical. -/
noncomputable def thmOneCounterexampleMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 2, 0;
     1, 0, 1, 1/4;
     2, 1, 0, 0;
     0, 1/4, 0, 0]

theorem thmOneCounterexample_not_isSemigraphical :
    ¬ IsSemigraphical thmOneCounterexampleMatrix := by
  rintro ⟨G, hG⟩
  have h13 : G.adjMatrix 1 3 = 1 / 4 := by rw [hG]; norm_num [thmOneCounterexampleMatrix]
  obtain ⟨_, hq⟩ := (G.prop_two 1 3).mp h13
  have hme3 : G.IsMiddleEndVertex 3 := hq.2.2 3 (by simp)
  obtain ⟨⟨e, he, hm⟩, _⟩ := hme3
  have hlen3 : 3 ≤ e.length := e.three_le_length_of_isMiddleVertex hm
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  obtain ⟨i3, hi3⟩ := hf.mem_iff.mp hm.mem
  rw [← hi3] at hm
  have hmid3 := (hf.isMiddleVertex_iff i3).mp hm
  have hne_0 : (⟨0, by omega⟩ : Fin e.length) ≠ i3 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hne_last : (⟨e.length - 1, by omega⟩ : Fin e.length) ≠ i3 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hadj0 : G.Adj (f i3) (f ⟨0, by omega⟩) :=
    ⟨f.injective.ne hne_0.symm, e, he, hf.mem_iff.mpr ⟨i3, rfl⟩,
      hf.mem_iff.mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  have hadjL : G.Adj (f i3) (f ⟨e.length - 1, by omega⟩) :=
    ⟨f.injective.ne hne_last.symm, e, he, hf.mem_iff.mpr ⟨i3, rfl⟩,
      hf.mem_iff.mpr ⟨⟨e.length - 1, by omega⟩, rfl⟩⟩
  have hne0 : G.adjMatrix (f i3) (f ⟨0, by omega⟩) ≠ 0 :=
    (G.adjMatrix_ne_zero_iff_adj _ _).mpr hadj0
  have hneL : G.adjMatrix (f i3) (f ⟨e.length - 1, by omega⟩) ≠ 0 :=
    (G.adjMatrix_ne_zero_iff_adj _ _).mpr hadjL
  have h01_eq : f ⟨0, by omega⟩ = 1 := by
    have hmem : ∀ w : Fin 4, G.adjMatrix 3 w ≠ 0 → w = 1 := by
      intro w hw
      rw [hG] at hw
      fin_cases w <;> simp_all [thmOneCounterexampleMatrix]
    exact hmem (f ⟨0, by omega⟩) (hi3 ▸ hne0)
  have hL1_eq : f ⟨e.length - 1, by omega⟩ = 1 := by
    have hmem : ∀ w : Fin 4, G.adjMatrix 3 w ≠ 0 → w = 1 := by
      intro w hw
      rw [hG] at hw
      fin_cases w <;> simp_all [thmOneCounterexampleMatrix]
    exact hmem (f ⟨e.length - 1, by omega⟩) (hi3 ▸ hneL)
  have hidx_eq := congrArg Fin.val (f.injective (h01_eq.trans hL1_eq.symm))
  dsimp at hidx_eq
  omega

end Papers.arxiv_2205_00715
