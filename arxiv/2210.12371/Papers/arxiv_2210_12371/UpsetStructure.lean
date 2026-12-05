module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# Structural Properties of Upset Tournaments and Moon's Deletion Lemma

This module recalls the canonical structural properties of upset tournaments and Moon's strong
subtournament vertex-deletion lemma from `PaperLib.Combinatorics.Digraph.UpsetTournament` for
Section 1 and Section 3 of Matt Burnham, *Structure of singular and nonsingular tournament
matrices* (`arXiv:2210.12371v1`), together with paper-specific `Fin` path helpers, small-order
score vector specializations, and vertex-deletion `3`-cycle splitting.

## Main declarations

- `isUpsetTournament_reverse_iff`: converse invariance of `IsUpsetTournament`.
- `IsUpsetTournament.outDegree_score_seq`, `IsUpsetTournament.sortedOutDegreeSeq`,
  `IsUpsetTournament.sortedOutDegreeSeq_eq`, `IsUpsetTournament.sortedOutDegreeSeq_zero`,
  `IsUpsetTournament.sortedOutDegreeSeq_last`, `IsUpsetTournament.sortedOutDegreeSeq_of_pos_of_lt`,
  `IsUpsetTournament.sortedOutDegreeSeq_card_three`,
  `IsUpsetTournament.sortedOutDegreeSeq_card_four`,
  `IsUpsetTournament.sortedOutDegreeSeq_card_five`: score vectors
  `(1, 1, 2, ..., n - 2, n - 2)` (`main.tex:119, 353`).
- `IsUpsetTournament.threeCycleCount_eq`, `IsUpsetTournament.isStronglyConnected`:
  `C₃(D) = n - 2` (`main.tex:334`) and strong connectivity of upset tournaments.
- `exists_vertex_delete_isStronglyConnected`, `threeCycleCount_delete_vertex_eq`,
  `sum_outDegree_ge_of_isUpsetTournament`: Moon's strong subtournament deletion lemma and
  auxiliary counting/degree bounds.

## Source correspondence

- `main.tex`: Section 1 (`line 119`) and Section 3
  (`lines 334, 353`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12371

open Finset

/-! ### 1. Converse Invariance and Canonical `Fin` Representation of Upset Tournaments -/

/-- Two tournaments on the same vertex type with `D₁ ≤ D₂` are equal. -/
theorem isTournament_of_le_isTournament {V : Type*} {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsTournament) (h₂ : D₂.IsTournament) (hle : ∀ u v, D₁.Adj u v → D₂.Adj u v) :
    D₁ = D₂ := by
  ext u v; exact ⟨hle u v, fun huv ↦ (h₁.adj_or_adj (h₂.isLoopless.ne_of_adj huv)).resolve_right
    fun hvu ↦ h₂.isOriented.not_adj_symm huv (hle v u hvu)⟩

/-- Membership in `(P ++ [a]).zip (P ++ [a]).tail` splits into edges of `P` and `(last, a)`. -/
theorem mem_zip_append_singleton {V : Type*} (a last : V) :
    ∀ {P : List V}, P ≠ [] → P.getLast? = some last →
      ∀ p : V × V, p ∈ (P ++ [a]).zip (P ++ [a]).tail ↔ p ∈ P.zip P.tail ∨ p = (last, a)
  | [], hne, _, _ => absurd rfl hne
  | [x], _, hlast, _ => by
    obtain rfl : x = last := Option.some.inj (by simpa using hlast); simp [or_comm]
  | x :: y :: rest, _, hlast, p => by
    have ih := mem_zip_append_singleton a last (List.cons_ne_nil y rest)
      (by simpa [List.getLast?_cons_cons] using hlast) p
    change p ∈ (x, y) :: ((y :: rest ++ [a]).zip (rest ++ [a])) ↔
      p ∈ (x, y) :: ((y :: rest).zip rest) ∨ p = (last, a)
    simp only [List.mem_cons]; exact (or_congr_right ih).trans or_assoc.symm

/-- The converse `D.reverse` of a tournament `D` is an upset tournament iff `D` is an upset
tournament. -/
theorem isUpsetTournament_reverse_iff {V : Type*} [Fintype V] {D : Digraph V} :
    IsUpsetTournament D.reverse ↔ IsUpsetTournament D :=
  Digraph.isUpsetTournament_reverse_iff

private lemma reversePath_outDegree_aux {V : Type*} [Fintype V] :
    ∀ (P : List V) {D : Digraph V}, D.IsTournament → D.IsDirectedPath P →
      ∀ (s t : V), P.head? = some s → P.getLast? = some t → s ≠ t →
        (reversePath D P).outDegree s + 1 = D.outDegree s ∧
        (reversePath D P).outDegree t = D.outDegree t + 1 ∧
        (∀ v : V, v ≠ s → v ≠ t → (reversePath D P).outDegree v = D.outDegree v)
  | [], _, _, hP, _, _, _, _, _ => absurd rfl hP.ne_nil
  | [a], _, _, _, _, _, hs, ht, hne =>
    absurd ((by simpa using hs : a = _).symm.trans (by simpa using ht : a = _)) hne
  | a :: b :: rest, D, hD, hP, s, t, hs, ht, hne => by
    obtain rfl : a = s := by simpa using hs
    have hD1 : (D.reverseArc a b).IsTournament := Digraph.isOrientationOf_reverseArc_iff.mpr hD
    have hab : D.Adj a b := (List.isChain_cons_cons.mp hP.isChain).1
    have hba := hD.isOriented.not_adj_symm hab; have hanot := (List.nodup_cons.mp hP.nodup).1
    have hrp : reversePath D (a :: b :: rest) = reversePath (D.reverseArc a b) (b :: rest) := by
      change D.reversePath (a :: b :: rest) = (D.reverseArc a b).reversePath (b :: rest)
      rw [Digraph.reversePath_def, Digraph.reversePath_def]; rfl
    have hP1 : (D.reverseArc a b).IsDirectedPath (b :: rest) := Digraph.isDirectedPath_iff.mpr
      ⟨List.cons_ne_nil b rest, (List.nodup_cons.mp hP.nodup).2,
        List.isChain_iff_getElem.mpr fun i hi ↦ (Digraph.reverseArc_adj_of_ne
          (fun ⟨h, _⟩ ↦ hanot (h ▸ List.getElem_mem _))
          (fun ⟨_, h⟩ ↦ hanot (h ▸ List.getElem_mem _))).mpr
          (List.isChain_iff_getElem.mp (List.isChain_cons_cons.mp hP.isChain).2 i hi)⟩
    have hD1_o := fun v ↦ Digraph.outDegree_reverseArc_of_ne (D := D) (u := a) (v := b) (w := v)
    cases rest with
    | nil =>
      obtain rfl : b = t := by simpa using ht
      rw [hrp, show reversePath (D.reverseArc a b) [b] = D.reverseArc a b by
        change (D.reverseArc a b).reversePath [b] = D.reverseArc a b
        rw [Digraph.reversePath_def]; simp]
      exact ⟨Digraph.outDegree_reverseArc_left_add_one hab hba,
        Digraph.outDegree_reverseArc_right hab hba, hD1_o⟩
    | cons c rest' =>
      have hl1 : (b :: c :: rest').getLast? = some t := by
        simpa [List.getLast?_cons_cons] using ht
      have hbt : b ≠ t := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hP.nodup).2).1
        (h ▸ List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hl1))
      obtain ⟨_, iht, iho⟩ := reversePath_outDegree_aux (b :: c :: rest') hD1 hP1 b t rfl hl1 hbt
      rw [hrp]; refine ⟨iho a (hD.isLoopless.ne_of_adj hab) hne ▸
          Digraph.outDegree_reverseArc_left_add_one hab hba,
        iht.trans (congrArg (· + 1) (hD1_o t hne.symm hbt.symm)), fun v hva hvt ↦ ?_⟩
      by_cases hvb : v = b
      · subst hvb; have := Digraph.outDegree_reverseArc_right hab hba; omega
      · rw [iho v hvb hvt, hD1_o v hva hvb]

/-- Outdegree of vertex `v` in the standard transitive tournament on `Fin n`. -/
theorem ofLinearOrder_fin_outDegree {n : ℕ} (v : Fin n) :
    (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).outDegree v = n - 1 - v.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← Fintype.card_fin (n - 1 - v.1)]
  symm; refine Finset.card_bij (fun (k : Fin _) _ ↦ (⟨v.1 + 1 + k.1, by omega⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at *; omega)) fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.ofLinearOrder_adj,
    Fin.lt_def] at hj
  exact ⟨⟨j.1 - v.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private lemma transitive_tournament_equiv_fin {V : Type*} [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (htrans : IsTrans V T.Adj) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v : V, T.Adj u v ↔ e u < e v := by
  let l : LinearOrder V := hT.toLinearOrder htrans
  let e : V ≃o Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V l _ _ rfl).symm
  exact ⟨e.toEquiv, fun u v ↦ by
    rw [← hT.toLinearOrder_lt htrans u v]
    exact (@OrderIso.lt_iff_lt V (Fin (Fintype.card V)) l.toPreorder inferInstance e u v).symm⟩

/-- Every nonempty strictly increasing list in `Fin n` is a directed path in `ofLinearOrder`. -/
theorem isDirectedPath_fin_of_isChain {n : ℕ} {P : List (Fin n)} (hPne : P ≠ [])
    (hPch : P.IsChain (· < ·)) :
    (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).IsDirectedPath P :=
  Digraph.isDirectedPath_iff.mpr
    ⟨hPne, (List.isChain_iff_pairwise.mp hPch).imp fun h ↦ ne_of_lt h, hPch.imp fun _ _ h ↦ h⟩

/-- Characterization of adjacency in `reversePath` of the canonical transitive tournament on
`Fin n` along a directed path `P`. -/
theorem reversePath_fin_adj_iff {n : ℕ} {P : List (Fin n)}
    (hP : (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).IsDirectedPath P)
    (a b : Fin n) :
    (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P).Adj a b ↔
      ((∃ p ∈ P.zip P.tail, (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) ∧ b < a) ∨
      ((¬ ∃ p ∈ P.zip P.tail, (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a)) ∧ a < b) := by
  rw [(Digraph.isTournament_ofLinearOrder _).reversePath_adj_iff_of_isDirectedPath hP]
  simp only [Digraph.ofLinearOrder_adj]

/-- If `u ∉ P` or `v ∉ P`, then neither `(u, v)` nor `(v, u)` appears in `P.zip P.tail`. -/
theorem not_mem_zip_of_notMem {V : Type*} {P : List V} {u v : V} (h : u ∉ P ∨ v ∉ P) :
    ¬ ∃ p ∈ P.zip P.tail, (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) := by
  rintro ⟨p, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [h.elim (· (List.of_mem_zip hp).1) (· (List.mem_of_mem_tail (List.of_mem_zip hp).2)),
    h.elim (· (List.mem_of_mem_tail (List.of_mem_zip hp).2)) (· (List.of_mem_zip hp).1)]

/-- Compatibility of `P.zip P.tail` edge membership with injective maps. -/
theorem exists_zip_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (P : List α) (a b : α) :
    (∃ p ∈ (P.map f).zip (P.map f).tail, (p.1 = f a ∧ p.2 = f b) ∨ (p.1 = f b ∧ p.2 = f a)) ↔
      ∃ q ∈ P.zip P.tail, (q.1 = a ∧ q.2 = b) ∨ (q.1 = b ∧ q.2 = a) := by
  rw [← List.map_tail, List.zip_map]
  exact ⟨fun ⟨_, hp, h⟩ ↦ let ⟨q, hq, hqp⟩ := List.mem_map.mp hp; ⟨q, hq, by
      subst hqp; exact h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨hf h1, hf h2⟩)
        (fun ⟨h1, h2⟩ ↦ .inr ⟨hf h1, hf h2⟩)⟩,
    fun ⟨q, hq, h⟩ ↦ ⟨(f q.1, f q.2), List.mem_map.mpr ⟨q, hq, rfl⟩,
      h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨congrArg f h1, congrArg f h2⟩)
        (fun ⟨h1, h2⟩ ↦ .inr ⟨congrArg f h1, congrArg f h2⟩)⟩⟩

/-- Canonical `Fin`-valued upset tournament representation: every upset tournament `D` is
isomorphic to `reversePath` of the linear order on `Fin |V|` along a strictly increasing path from
`0` to `|V| - 1`, with explicit outdegrees. -/
theorem upset_fin_spec {V : Type*} [Fintype V] {D : Digraph V} (h : IsUpsetTournament D) :
    ∃ (e : V ≃ Fin (Fintype.card V)) (P : List (Fin (Fintype.card V))),
      P ≠ [] ∧ P.IsChain (· < ·) ∧ P.head? = some ⟨0, by have := h.three_le_card; omega⟩ ∧
      P.getLast? = some ⟨Fintype.card V - 1, by have := h.three_le_card; omega⟩ ∧
      D.mapEquiv e =
        reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin (Fintype.card V))))
          P ∧
      ∀ v : Fin (Fintype.card V), (D.mapEquiv e).outDegree v =
        if v.1 = 0 then Fintype.card V - 2
        else if v.1 = Fintype.card V - 1 then 1 else Fintype.card V - 1 - v.1 := by
  have h3 := h.three_le_card; have h' : D.IsUpsetTournament := h
  rw [Digraph.isUpsetTournament_def] at h'
  obtain ⟨_, T, s, t, P, hT, htrans, hs, ht, hP, rfl⟩ := h'
  obtain ⟨e, he⟩ := transitive_tournament_equiv_fin hT htrans
  have hTeq : T = (Digraph.ofLinearOrder
      (inferInstance : LinearOrder (Fin (Fintype.card V)))).mapEquiv e.symm := by
    ext a b; simp [he a b]
  have hTout : ∀ v : V, T.outDegree v = Fintype.card V - 1 - (e v).1 := fun v ↦ by
    simpa [Digraph.isoMapEquiv_apply, ← hTeq, ofLinearOrder_fin_outDegree] using
      ((Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin (Fintype.card V)))).isoMapEquiv
        e.symm).outDegree_eq (e v)
  have hes : (e s).1 = 0 := by have := hTout s; rw [hs] at this; omega
  have het : (e t).1 = Fintype.card V - 1 := by have := hTout t; rw [ht] at this; omega
  obtain ⟨_, hDt, hDother⟩ :=
    reversePath_outDegree_aux P hT hP.1 s t hP.2.1 hP.2.2 fun h ↦ by subst h; omega
  let P' := P.map e; have hP'ch : P'.IsChain (· < ·) := (List.isChain_map e).mpr
    (List.isChain_iff_getElem.mpr fun i hi ↦
      (he _ _).mp (List.isChain_iff_getElem.mp hP.1.isChain i hi))
  have hP'dir := isDirectedPath_fin_of_isChain (by simp [P', hP.1.ne_nil]) hP'ch
  refine ⟨e, P', by simp [P', hP.1.ne_nil], hP'ch,
    by rw [List.head?_map, hP.2.1]; exact congrArg some (Fin.ext (by simp [hes])),
    by rw [List.getLast?_map, hP.2.2]; exact congrArg some (Fin.ext (by simp [het])),
    ?_, fun v ↦ ?_⟩
  · ext a b; rw [Digraph.mapEquiv_adj, hT.reversePath_adj_iff_of_isDirectedPath hP.1,
      reversePath_fin_adj_iff hP'dir, he, he, e.apply_symm_apply, e.apply_symm_apply]
    have hz := exists_zip_map_iff e.injective P (e.symm a) (e.symm b)
    simp only [e.apply_symm_apply] at hz; rw [← hz]
  · have hdeg := ((reversePath T P).isoMapEquiv e).outDegree_eq (e.symm v)
    simp only [Digraph.isoMapEquiv_apply, Equiv.apply_symm_apply] at hdeg
    rw [hdeg]; split_ifs with h0 hl
    · rw [show e.symm v = s from e.injective (Fin.ext (by simp [h0, hes]))]; omega
    · rw [show e.symm v = t from e.injective (Fin.ext (by simp [hl, het])), hDt, ht]
    · have hT' := hTout (e.symm v); rw [e.apply_symm_apply] at hT'
      rw [hDother (e.symm v) (fun h ↦ h0 (by simpa [hes] using congrArg (fun z ↦ (e z).1) h))
        (fun h ↦ hl (by simpa [het] using congrArg (fun z ↦ (e z).1) h)), hT']

/-! ### 2. Score Vector, `3`-Cycle Count, and Strong Connectivity of Upset Tournaments -/

/-- Every upset tournament on `n ≥ 3` vertices admits a vertex enumeration realizing the score
sequence `(1, 1, 2, 3, ..., n - 3, n - 2, n - 2)` (`main.tex:119, 353`). -/
theorem IsUpsetTournament.outDegree_score_seq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) : ∃ e : Fin (Fintype.card V) ≃ V, ∀ i : Fin (Fintype.card V),
      D.outDegree (e i) =
        if i.1 = 0 then 1 else if i.1 = Fintype.card V - 1 then Fintype.card V - 2 else i.1 :=
  Digraph.IsUpsetTournament.outDegree_score_seq h

/-- The sorted outdegree sequence `D.sortedOutDegreeSeq` of an upset tournament of order `n ≥ 3`
equals `(1, 1, 2, 3, ..., n - 3, n - 2, n - 2)` (`main.tex:119, 353`). -/
theorem IsUpsetTournament.sortedOutDegreeSeq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) (i : Fin (Fintype.card V)) : D.sortedOutDegreeSeq i =
      if i.1 = 0 then 1 else if i.1 = Fintype.card V - 1 then Fintype.card V - 2 else i.1 :=
  Digraph.IsUpsetTournament.sortedOutDegreeSeq h i

/-- Sorted outdegree sequence parameterized by `hcard : Fintype.card V = n`. -/
theorem IsUpsetTournament.sortedOutDegreeSeq_eq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) {n : ℕ} (hcard : Fintype.card V = n) (i : Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq i = if i.1 = 0 then 1 else if i.1 = n - 1 then n - 2 else i.1 := by
  subst hcard; exact Digraph.IsUpsetTournament.sortedOutDegreeSeq h i

/-- At index `0`, the sorted outdegree sequence of an upset tournament equals `1`. -/
theorem IsUpsetTournament.sortedOutDegreeSeq_zero {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) :
    D.sortedOutDegreeSeq ⟨0, by have := h.three_le_card; omega⟩ = 1 := by
  rw [Digraph.IsUpsetTournament.sortedOutDegreeSeq h]; simp

/-- At index `Fintype.card V - 1`, the sorted outdegree sequence equals `Fintype.card V - 2`. -/
theorem IsUpsetTournament.sortedOutDegreeSeq_last {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) : D.sortedOutDegreeSeq
      ⟨Fintype.card V - 1, by have := h.three_le_card; omega⟩ = Fintype.card V - 2 := by
  have := h.three_le_card
  rw [Digraph.IsUpsetTournament.sortedOutDegreeSeq h]; dsimp only; split_ifs <;> omega

/-- At interior indices `0 < i < Fintype.card V - 1`, the sorted outdegree sequence equals `i`. -/
theorem IsUpsetTournament.sortedOutDegreeSeq_of_pos_of_lt {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) {i : Fin (Fintype.card V)} (hi0 : 0 < i.1)
    (hilast : i.1 < Fintype.card V - 1) : D.sortedOutDegreeSeq i = i.1 := by
  rw [Digraph.IsUpsetTournament.sortedOutDegreeSeq h]; split_ifs <;> omega

/-- Explicit sorted score vector `![1, 1, 1]` (`main.tex:353`). -/
theorem IsUpsetTournament.sortedOutDegreeSeq_card_three {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) (hcard : Fintype.card V = 3) :
    D.sortedOutDegreeSeq ∘ Fin.cast hcard.symm = ![1, 1, 1] := by
  ext i; rw [Function.comp_apply, h.sortedOutDegreeSeq_eq hcard]; fin_cases i <;> rfl

/-- Explicit sorted score vector `![1, 1, 2, 2]` (`main.tex:353`). -/
theorem IsUpsetTournament.sortedOutDegreeSeq_card_four {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) (hcard : Fintype.card V = 4) :
    D.sortedOutDegreeSeq ∘ Fin.cast hcard.symm = ![1, 1, 2, 2] := by
  ext i; rw [Function.comp_apply, h.sortedOutDegreeSeq_eq hcard]; fin_cases i <;> rfl

/-- Explicit sorted score vector `![1, 1, 2, 3, 3]` (`main.tex:353`). -/
theorem IsUpsetTournament.sortedOutDegreeSeq_card_five {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) (hcard : Fintype.card V = 5) :
    D.sortedOutDegreeSeq ∘ Fin.cast hcard.symm = ![1, 1, 2, 3, 3] := by
  ext i; rw [Function.comp_apply, h.sortedOutDegreeSeq_eq hcard]; fin_cases i <;> rfl

/-- **3-cycle count of upset tournaments (`main.tex:334`)**: every upset tournament `D` on `n ≥ 3`
vertices has exactly `n - 2` directed `3`-cycles. -/
theorem IsUpsetTournament.threeCycleCount_eq {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) : threeCycleCount D = Fintype.card V - 2 :=
  Digraph.IsUpsetTournament.cyclicTriangleCount_eq h

/-- Every upset tournament is strongly connected. -/
theorem IsUpsetTournament.isStronglyConnected {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsUpsetTournament D) : D.IsStronglyConnected :=
  Digraph.IsUpsetTournament.isStronglyConnected h

/-! ### 3. Moon's Strong Subtournament Lemma and Vertex-Deletion `3`-Cycle Splitting -/

/-- **Moon's strong subtournament deletion lemma**: every strongly connected tournament on
`n ≥ 4` vertices contains a vertex `x` whose deletion leaves a strongly connected subtournament.
-/
theorem exists_vertex_delete_isStronglyConnected {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hstrong : D.IsStronglyConnected) (hcard : 4 ≤ Fintype.card V) :
    ∃ x : V, (D.induce {w : V | w ≠ x}).IsStronglyConnected :=
  Digraph.IsTournament.exists_vertex_delete_isStronglyConnected hD hstrong hcard

/-- Splitting of `threeCycleCount D` upon deleting a vertex `x` into `3`-cycles avoiding `x` plus
directed `x`-triangles `(x → u → v → x)`. -/
theorem threeCycleCount_delete_vertex_eq {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (x : V) [Fintype {w : V | w ≠ x}] [DecidableRel D.Adj]
    [DecidableRel (D.induce {w : V | w ≠ x}).Adj] :
    threeCycleCount D = threeCycleCount (D.induce {w : V | w ≠ x}) +
      #(univ.filter fun p : {w : V | w ≠ x} × {w : V | w ≠ x} ↦
        D.Adj x p.1.1 ∧ D.Adj p.2.1 x ∧ (D.induce {w : V | w ≠ x}).Adj p.1 p.2) := by
  classical
  let S₀ := (Set.toFinite {C : Set V | D.IsCyclicTriangle C ∧ x ∉ C}).toFinset
  let S₁ := (Set.toFinite {C : Set V | D.IsCyclicTriangle C ∧ x ∈ C}).toFinset
  have hunion : (Set.toFinite {C : Set V | D.IsCyclicTriangle C}).toFinset = S₀ ∪ S₁ := by
    ext C; simp only [S₀, S₁, mem_union, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ if hx : x ∈ C then .inr ⟨h, hx⟩ else .inl ⟨h, hx⟩, (·.elim And.left And.left)⟩
  have hnc_all : threeCycleCount D = S₀.card + S₁.card := by
    change D.cyclicTriangleCount = S₀.card + S₁.card
    rw [Digraph.cyclicTriangleCount_eq_ncard,
      ← (Set.toFinite {C : Set V | D.IsCyclicTriangle C}).coe_toFinset,
      Set.ncard_coe_finset, hunion, card_union_of_disjoint (disjoint_left.mpr fun C h0 h1 ↦ by
        rw [Set.Finite.mem_toFinset] at h0 h1; exact h0.2 h1.2)]
  have hS0_eq : S₀.card = threeCycleCount (D.induce {w : V | w ≠ x}) := by
    change S₀.card = (D.induce {w : V | w ≠ x}).cyclicTriangleCount
    rw [Digraph.cyclicTriangleCount_eq_ncard, ← Set.ncard_coe_finset S₀]
    refine Set.ncard_congr (fun C _ ↦ Subtype.val ⁻¹' C)
      (fun C hC ↦ let h := (Set.Finite.mem_toFinset _).mp (mem_coe.mp hC)
        (Digraph.isCyclicTriangle_iff_induce_preimage (X := {w : V | w ≠ x})
          fun _ hw heq ↦ h.2 (heq ▸ hw)).mp h.1)
      (fun C₁ C₂ hC₁ hC₂ h ↦ by
        have hsub : ∀ C ∈ (S₀ : Set (Set V)), C ⊆ {w : V | w ≠ x} := fun C hC w hw heq ↦
          ((Set.Finite.mem_toFinset _).mp (mem_coe.mp hC)).2 (heq ▸ hw)
        have himg := congrArg (fun S : Set {w : V | w ≠ x} ↦ Subtype.val '' S) h
        rwa [Set.image_preimage_eq_iff.mpr (by simpa using hsub C₁ hC₁),
          Set.image_preimage_eq_iff.mpr (by simpa using hsub C₂ hC₂)] at himg)
      fun C' hC' ↦ ⟨Subtype.val '' C', by rw [mem_coe, Set.Finite.mem_toFinset]; exact
        ⟨Digraph.isCyclicTriangle_induce_iff.mp hC', by rintro ⟨w, _, hwx⟩; exact w.2 hwx⟩,
        Set.preimage_image_eq C' Subtype.val_injective⟩
  have hS1_eq : S₁.card = #(univ.filter fun p : {w : V | w ≠ x} × {w : V | w ≠ x} ↦
      D.Adj x p.1.1 ∧ D.Adj p.2.1 x ∧ (D.induce {w : V | w ≠ x}).Adj p.1 p.2) := by
    symm; refine card_bij (fun p _ ↦ ({x, p.1.1, p.2.1} : Set V))
      (fun ⟨u, v⟩ hp ↦ let ⟨huO, hvI, huv⟩ := (mem_filter.mp hp).2
        let huvD := Digraph.induce_adj.mp huv
        (Set.Finite.mem_toFinset _).mpr ⟨⟨x, u.1, v.1, u.2.symm, hD.isLoopless.ne_of_adj huvD,
          v.2.symm, rfl, huO, huvD, hvI⟩, by simp⟩)
      (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq ↦ by
        simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext
          ((heq ▸ by simp : u₁.1 ∈ ({x, u₂.1, v₂.1} : Set V)).elim (absurd · u₁.2) fun h ↦
            h.elim Subtype.ext fun h1 ↦
              absurd (h1 ▸ hp₁.1) (hD.isOriented.not_adj_symm hp₂.2.1))
          ((heq ▸ by simp : v₁.1 ∈ ({x, u₂.1, v₂.1} : Set V)).elim (absurd · v₁.2) fun h ↦
            h.elim (fun h1 ↦
              absurd (h1 ▸ hp₁.2.1) (hD.isOriented.not_adj_symm hp₂.1)) Subtype.ext))
      fun C hC ↦ by
        obtain ⟨hcyc, hxC⟩ := (Set.Finite.mem_toFinset _).mp hC
        obtain ⟨a, b, c, hab, hbc, hac, hCeq, ha, hb, hc⟩ := Digraph.isCyclicTriangle_iff.mp hcyc
        rcases (hCeq ▸ hxC : x ∈ ({a, b, c} : Set V)) with rfl | rfl | rfl
        exacts [⟨⟨⟨b, hab.symm⟩, ⟨c, hac.symm⟩⟩, by simp [Digraph.induce_adj, ha, hc, hb],
            hCeq.symm⟩,
          ⟨⟨⟨c, hbc.symm⟩, ⟨a, hab⟩⟩, by simp [Digraph.induce_adj, hb, ha, hc],
            by ext z; simp [hCeq]; tauto⟩,
          ⟨⟨⟨a, hac⟩, ⟨b, hbc⟩⟩, by simp [Digraph.induce_adj, hc, hb, ha],
            by ext z; simp [hCeq]; tauto⟩]
  rw [hnc_all, hS0_eq, hS1_eq]

/-- In an upset tournament `D`, every proper nonempty subset `S` of vertices has outdegree sum
at least `1 + S.card.choose 2`. -/
theorem sum_outDegree_ge_of_isUpsetTournament {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsUpsetTournament D) {S : Finset V} (hS1 : 1 ≤ S.card)
    (hSn : S.card ≤ Fintype.card V - 1) : 1 + S.card.choose 2 ≤ ∑ u ∈ S, D.outDegree u :=
  Digraph.IsUpsetTournament.sum_outDegree_ge hD hS1 hSn

end Papers.arxiv_2210_12371
