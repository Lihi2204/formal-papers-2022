module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fran Herr, Legrand Jones, "Iterated Jump
   Graphs", arXiv:2205.01796, https://arxiv.org/abs/2205.01796. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01796.DiameterThreeFin6

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

/-!
# Small-Edge Diameter-3 Classification (`#E ≤ 6`)

This module formalizes the `5`-vertex and `7`-vertex cases of the small-edge diameter-`3`
classification and combines them with `fin6_diam_three_classify` to obtain the full `#E = 6`
classification `diam_three_six_edges_classification` and `#E ≤ 6` dichotomy
`diam_three_le_six_edges_dichotomy` of Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"*
(`arXiv:2205.01796`), under standard Lean axioms.

## Source correspondence

- `Paper.tex` (`arXiv:2205.01796`, Section 4.3):
  - Figures `\ref{fig:diam=3,4edges}`, `\ref{fig: diam=3, 5 edges}`, and
    `\ref{fig:diam3-6edges}` (`(a)`–`(k)`): `diam_three_six_edges_classification`,
    `diam_three_le_six_edges_dichotomy`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01796

open SimpleGraph Finset
open PaperLib.Combinatorics.IntervalGraph (netGraph)

private def adjPairs {n : ℕ} (pairs : List (Bool × Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ p ∈ pairs, p.1 = true ∧ (p.2 = (u, v) ∨ p.2 = (v, u))
  symm := ⟨fun _ _ ⟨hne, p, hp, hb, h⟩ ↦ ⟨hne.symm, p, hp, hb, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private local instance instDecidableRelAdjPairs {n : ℕ} (pairs : List (Bool × Fin n × Fin n)) :
    DecidableRel (adjPairs pairs).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ p ∈ pairs, p.1 = true ∧ (p.2 = (u, v) ∨ p.2 = (v, u))))

private def Fin5Target : Fin 5 → SimpleGraph (Fin 5)
  | 0 => broomGraph 2 | 1 => almostPendant | 2 => diam3FiveEdgesB
  | 3 => diam3FiveEdgesC | 4 => diam3SixEdgesD

private local instance instDecidableRelFin5Target : ∀ k : Fin 5, DecidableRel (Fin5Target k).Adj
  | 0 => inferInstanceAs (DecidableRel (broomGraph 2).Adj)
  | 1 => inferInstanceAs (DecidableRel almostPendant.Adj)
  | 2 => inferInstanceAs (DecidableRel diam3FiveEdgesB.Adj)
  | 3 => inferInstanceAs (DecidableRel diam3FiveEdgesC.Adj)
  | 4 => inferInstanceAs (DecidableRel diam3SixEdgesD.Adj)

private abbrev fin5OfBools (b0 b1 b2 b3 : Bool) : SimpleGraph (Fin 5) :=
  adjPairs [(true, 0, 1), (true, 1, 2), (true, 2, 3),
    (b0, 0, 4), (b1, 1, 4), (b2, 2, 4), (b3, 3, 4)]

private lemma fin5_eq_bools {G : SimpleGraph (Fin 5)} (b0 b1 b2 b3 : Bool)
    (hP : ∀ i j : Fin 4, G.Adj i.castSucc j.castSucc ↔ (pathGraph 4).Adj i j)
    (h0 : G.Adj 0 4 ↔ b0 = true) (h1 : G.Adj 1 4 ↔ b1 = true)
    (h2 : G.Adj 2 4 ↔ b2 = true) (h3 : G.Adj 3 4 ↔ b3 = true) :
    G = fin5OfBools b0 b1 b2 b3 := by
  refine fin_graph_eq_of_lt fun a b hab ↦ ?_
  have hP' : ∀ i j : Fin 4,
      G.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔ (pathGraph 4).Adj i j := hP
  fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide))
  all_goals first
    | (rw [path4_fin_adj (by decide) hP' _ _ (by decide) (by decide)]
       simp [fin5OfBools, adjPairs, pathGraph_adj, Fin.ext_iff])
    | simp [fin5OfBools, adjPairs, Prod.mk.injEq, Fin.ext_iff, h0, h1, h2, h3]

private lemma fin5_iso_of_eq {G H : SimpleGraph (Fin 5)} (hG : G = H) (k : Fin 5)
    (p q : Fin 5 → Fin 5) (hL : ∀ i, q (p i) = i := by decide)
    (hR : ∀ i, p (q i) = i := by decide)
    (hM : ∀ u v : Fin 5, u < v → ((Fin5Target k).Adj (p u) (p v) ↔ H.Adj u v) := by decide) :
    ∃ k : Fin 5, Nonempty (G ≃g Fin5Target k) := ⟨k, hG ▸ finIso _ _ p q hL hR hM⟩

private lemma fin5_classify {G : SimpleGraph (Fin 5)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 5, G.dist u v ≤ 3) (hd03 : G.dist 0 3 = 3)
    (hP : ∀ i j : Fin 4, G.Adj i.castSucc j.castSucc ↔ (pathGraph 4).Adj i j) :
    ∃ k : Fin 5, Nonempty (G ≃g Fin5Target k) := by
  classical
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3⟩ :=
    bools4 (G.Adj 0 4) (G.Adj 1 4) (G.Adj 2 4) (G.Adj 3 4)
  have hG := fin5_eq_bools b0 b1 b2 b3 hP hb0 hb1 hb2 hb3
  obtain ⟨hne, h40, h43, h03⟩ := fin_four_nbrs_valid hconn hdist 0 1 2 3 4 hd03
    (by decide) (by decide) fun x hx ↦ by
      fin_cases x <;> first | exact (G.loopless.irrefl _ hx).elim | tauto
  simp only [hb0, hb1, hb2, hb3] at hne h40 h43 h03
  rcases Bool.dichotomy b0 with rfl | rfl <;> rcases Bool.dichotomy b1 with rfl | rfl <;>
    rcases Bool.dichotomy b2 with rfl | rfl <;> rcases Bool.dichotomy b3 with rfl | rfl
  all_goals try exact False.elim (by revert hne h40 h43 h03; decide)
  · exact fin5_iso_of_eq hG 0 ![2, 1, 0, 3, 4] ![2, 1, 0, 3, 4]
  · exact fin5_iso_of_eq hG 2 ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4]
  · exact fin5_iso_of_eq hG 0 ![3, 0, 1, 2, 4] ![1, 2, 3, 0, 4]
  · exact fin5_iso_of_eq hG 3 ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4]
  · exact fin5_iso_of_eq hG 1 id id
  · exact fin5_iso_of_eq hG 4 ![3, 2, 1, 0, 4] ![3, 2, 1, 0, 4]
  · exact fin5_iso_of_eq hG 3 id id
  · exact fin5_iso_of_eq hG 2 id id
  · exact fin5_iso_of_eq hG 4 id id

private abbrev fin7OfBools (b4 b5 b6 : Bool) : SimpleGraph (Fin 7) :=
  adjPairs [(true, 0, 1), (true, 1, 2), (true, 2, 3),
    (b4, 1, 4), (!b4, 2, 4), (b5, 1, 5), (!b5, 2, 5), (b6, 1, 6), (!b6, 2, 6)]

private lemma fin7_classify {G : SimpleGraph (Fin 7)}
    (hconn : G.Connected) (hdist : ∀ u v : Fin 7, G.dist u v ≤ 3)
    (hP : ∀ i j : Fin 4, G.Adj (i.castAdd 3) (j.castAdd 3) ↔ (pathGraph 4).Adj i j)
    [Fintype G.edgeSet] (hcard : #G.edgeFinset ≤ 6) :
    Nonempty (G ≃g broomGraph 4) ∨ Nonempty (G ≃g stickmanGraph) := by
  classical
  have hcard6 : #G.edgeFinset = 6 := by
    have := hconn.card_vert_le_card_edgeSet_add_one
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, G.card_edgeSet] at this; omega
  have htree : G.IsTree := isTree_iff_connected_and_card.mpr ⟨hconn, by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, G.card_edgeSet]; omega⟩
  have e01 : G.Adj 0 1 := (hP 0 1).2 (by decide)
  have e12 : G.Adj 1 2 := (hP 1 2).2 (by decide)
  have e23 : G.Adj 2 3 := (hP 2 3).2 (by decide)
  have hlen4 {x y : Fin 7} (p : G.Walk x y) (hp : p.IsPath) (hl : p.length = 4) : False := by
    obtain ⟨q, hqp, hql⟩ := hconn.exists_path_of_dist x y
    have : G.dist x y = 4 := by rw [← hql, (htree.existsUnique_path x y).unique hqp hp, hl]
    have := hdist x y; omega
  have huniq0 (x : Fin 7) (hx : G.Adj 0 x) : x = 1 := by
    by_contra hx1
    have hne : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 := by
      refine ⟨fun h ↦ G.loopless.irrefl 0 (h ▸ hx), hx1, fun h ↦ ?_, fun h ↦ ?_⟩
      · subst h; exact absurd ((hP 0 2).mp hx) (by decide)
      · subst h; exact absurd ((hP 0 3).mp hx) (by decide)
    refine hlen4 (Walk.cons hx.symm (Walk.cons e01 (Walk.cons e12 (Walk.cons e23 .nil)))) ?_ rfl
    rw [Walk.isPath_def]; simp [Walk.support_cons, List.nodup_cons, hne]
  have h12 (z : Fin 7) (hz : 3 < z.val) : G.Adj 1 z ∨ G.Adj 2 z := by
    by_contra! hnone
    have := le_dist_of_unique_adj hconn (Fin.ne_of_val_ne (by omega) : (0 : Fin 7) ≠ z) huniq0
    have := hdist 0 z; obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 z
    cases p with
    | nil => exact absurd hz (by decide)
    | @cons _ y _ h1y q => cases q with
      | nil => exact hnone.1 h1y
      | @cons _ w _ hyw r => cases r with
        | nil =>
          have hy1 : y ≠ 1 := fun h ↦ G.loopless.irrefl 1 (h ▸ h1y)
          have hy2 : y ≠ 2 := fun h ↦ hnone.2 (h ▸ hyw)
          have hy3 : y ≠ 3 := fun h ↦ by subst h; exact absurd ((hP 1 3).mp h1y) (by decide)
          refine hlen4
            (Walk.cons hyw.symm (Walk.cons h1y.symm (Walk.cons e12 (Walk.cons e23 .nil))))
            ?_ rfl
          have hz1 : z ≠ 1 := Fin.ne_of_val_ne (by omega)
          have hz2 : z ≠ 2 := Fin.ne_of_val_ne (by omega)
          have hz3 : z ≠ 3 := Fin.ne_of_val_ne (by omega)
          simp [Walk.isPath_def, Walk.support_cons, List.nodup_cons,
            hyw.ne.symm, hy1, hy2, hy3, hz1, hz2, hz3]
        | cons _ _ => simp only [Walk.length_cons] at hp; omega
  let b4 := decide (G.Adj 1 4); let b5 := decide (G.Adj 1 5); let b6 := decide (G.Adj 1 6)
  let mkS : Bool → Bool → Bool → Finset (Sym2 (Fin 7)) := fun a b c ↦
    {s(0, 1), s(1, 2), s(2, 3), if a then s(1, 4) else s(2, 4),
      if b then s(1, 5) else s(2, 5), if c then s(1, 6) else s(2, 6)}
  have hmem (k : Fin 7) (hk : 3 < k.val) :
      (if decide (G.Adj 1 k) then s(1, k) else s(2, k)) ∈ G.edgeFinset := by
    by_cases h : G.Adj 1 k <;> simp [h, G.mem_edgeFinset, (h12 k hk).resolve_left]
  have hS_sub : mkS b4 b5 b6 ⊆ G.edgeFinset := fun e he ↦ by
    simp only [mkS, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact G.mem_edgeFinset.mpr e01 | exact G.mem_edgeFinset.mpr e12
      | exact G.mem_edgeFinset.mpr e23 | exact hmem _ (by decide)
  have hS_card : ∀ a b c : Bool, (mkS a b c).card = 6 := by decide
  have hS_adj : ∀ a b c : Bool, ∀ u v : Fin 7,
      s(u, v) ∈ mkS a b c ↔ (fin7OfBools a b c).Adj u v := by decide
  have hG_eq : G = fin7OfBools b4 b5 b6 := by
    have hS_eq : G.edgeFinset = mkS b4 b5 b6 :=
      (Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card, hcard6])).symm
    ext u v; rw [← G.mem_edgeSet, ← G.mem_edgeFinset, hS_eq]; exact hS_adj b4 b5 b6 u v
  rw [hG_eq]
  rcases Bool.dichotomy b4 with r4 | r4 <;> rcases Bool.dichotomy b5 with r5 | r5 <;>
    rcases Bool.dichotomy b6 with r6 | r6 <;> rw [r4, r5, r6]
  · exact Or.inl <| finIso _ _ ![2, 1, 0, 3, 4, 5, 6] ![2, 1, 0, 3, 4, 5, 6] (hM := by decide)
  · exact Or.inr <| finIso _ _ ![5, 4, 1, 0, 2, 3, 6] ![3, 2, 4, 5, 1, 0, 6] (hM := by decide)
  · exact Or.inr <| finIso _ _ ![5, 4, 1, 0, 2, 6, 3] ![3, 2, 4, 6, 1, 0, 5] (hM := by decide)
  · exact Or.inr <| finIso _ _ ![0, 1, 4, 5, 6, 2, 3] ![0, 1, 5, 6, 2, 3, 4] (hM := by decide)
  · exact Or.inr <| finIso _ _ ![5, 4, 1, 0, 6, 2, 3] ![3, 2, 5, 6, 1, 0, 4] (hM := by decide)
  · exact Or.inr <| finIso _ _ ![0, 1, 4, 5, 2, 6, 3] ![0, 1, 4, 6, 2, 3, 5] (hM := by decide)
  · exact Or.inr <| finIso _ _ ![0, 1, 4, 5, 2, 3, 6] ![0, 1, 4, 5, 2, 3, 6] (hM := by decide)
  · exact Or.inl <| finIso _ _ ![3, 0, 1, 2, 4, 5, 6] ![1, 2, 3, 0, 4, 5, 6] (hM := by decide)

private lemma diam_three_le_six_raw {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hdiam : G.diam = 3) (hcard : #G.edgeFinset ≤ 6) :
    Nonempty (G ≃g pathGraph 4) ∨ (∃ k : Fin 5, Nonempty (G ≃g Fin5Target k)) ∨
      (Nonempty (G ≃g broomGraph 3) ∨ Nonempty (G ≃g hShape) ∨ Nonempty (G ≃g diam3SixEdgesB) ∨
        Nonempty (G ≃g diam3SixEdgesC) ∨ Nonempty (G ≃g bugGraph) ∨
        Nonempty (G ≃g pendulumGraph) ∨ Nonempty (G ≃g diam3SixEdgesH) ∨
        Nonempty (G ≃g netGraph) ∨ Nonempty (G ≃g diam3SixEdgesJ) ∨
        Nonempty (G ≃g cycleGraph 6)) ∨
      Nonempty (G ≃g broomGraph 4) ∨ Nonempty (G ≃g stickmanGraph) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨hconn, _, f, hfdist⟩ := connected_diam_three_facts hdiam
  have h4 : 4 ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective f f.injective
  have h7 : Fintype.card V ≤ 7 := by
    have := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.card_edgeSet] at this; omega
  have hed' := ediam_ne_top_of_diam_ne_zero (by omega : G.diam ≠ 0)
  rcases (by omega : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨
      Fintype.card V = 6 ∨ Fintype.card V = 7) with hV | hV | hV | hV
  · obtain ⟨G', e, hP, _⟩ := reindex_path4 f hV (by omega)
    exact Or.inl ⟨e.symm.trans ⟨Equiv.refl _, fun {i j} ↦ (hP i j).symm⟩⟩
  · obtain ⟨G', e, hP, hfe⟩ := reindex_path4 f hV (by omega)
    obtain ⟨k, ⟨g⟩⟩ := fin5_classify (e.connected_iff.mpr hconn)
      (fun u v ↦ by rw [← e.dist_eq]; exact hdiam ▸ dist_le_diam hed')
      (by erw [← e.dist_eq, hfe 0, hfe 3]; exact hfdist 0 3) (fun i j ↦ hP i j)
    exact Or.inr <| Or.inl ⟨k, ⟨e.symm.trans g⟩⟩
  · obtain ⟨G', e, hP, hfe⟩ := reindex_path4 f hV (by omega)
    have h6 := fin6_diam_three_classify (e.connected_iff.mpr hconn)
      (fun u v ↦ by rw [← e.dist_eq]; exact hdiam ▸ dist_le_diam hed')
      (by erw [← e.dist_eq, hfe 0, hfe 3]; exact hfdist 0 3) (fun i j ↦ hP i j)
      (by rw [e.card_edgeFinset_eq]; exact hcard)
    let lift {H : SimpleGraph (Fin 6)} (h : Nonempty (G' ≃g H)) : Nonempty (G ≃g H) :=
      h.elim fun g ↦ ⟨e.symm.trans g⟩
    rcases h6 with h | h | h | h | h | h | h | h | h | h <;>
      exact Or.inr <| Or.inr <| Or.inl (by have := lift h; tauto)
  · obtain ⟨G', e, hP, _⟩ := reindex_path4 f hV (by omega)
    rcases fin7_classify (e.connected_iff.mpr hconn)
        (fun u v ↦ by rw [← e.dist_eq]; exact hdiam ▸ dist_le_diam hed')
        (fun i j ↦ hP i j) (by rw [e.card_edgeFinset_eq]; exact hcard) with h | h
    · exact h.elim fun g ↦ Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨e.symm.trans g⟩
    · exact h.elim fun g ↦ Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨e.symm.trans g⟩

public section

/-- Any finite graph `G` with `G.diam = 3` and `#G.edgeFinset = 6` is isomorphic to one of the
eleven graphs `(a)`–`(k)` in Figure `fig:diam3-6edges`. -/
theorem diam_three_six_edges_classification {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hdiam : G.diam = 3) (hcard : #G.edgeFinset = 6) :
    Nonempty (G ≃g broomGraph 4) ∨ Nonempty (G ≃g diam3SixEdgesB) ∨
      Nonempty (G ≃g diam3SixEdgesC) ∨ Nonempty (G ≃g diam3SixEdgesD) ∨
      Nonempty (G ≃g stickmanGraph) ∨ Nonempty (G ≃g bugGraph) ∨
      Nonempty (G ≃g pendulumGraph) ∨ Nonempty (G ≃g diam3SixEdgesH) ∨
      Nonempty (G ≃g netGraph) ∨ Nonempty (G ≃g diam3SixEdgesJ) ∨
      Nonempty (G ≃g cycleGraph 6) := by
  classical
  let _ := Fintype.ofFinite V
  rcases diam_three_le_six_raw hdiam (le_of_eq hcard) with
      h | ⟨k, h⟩ | (h | h | h | h | h | h | h | h | h | h) | h | h
  · exact h.elim fun e ↦ absurd (e.card_edgeFinset_eq.symm.trans hcard) (by decide)
  · fin_cases k <;> dsimp only [Fin5Target] at h
    all_goals first
      | exact h.elim fun e ↦ absurd (e.card_edgeFinset_eq.symm.trans hcard) (by decide)
      | exact Or.inr <| Or.inr <| Or.inr <| Or.inl h
  · exact h.elim fun e ↦ absurd (e.card_edgeFinset_eq.symm.trans hcard) (by decide)
  · exact h.elim fun e ↦ absurd (e.card_edgeFinset_eq.symm.trans hcard) (by decide)
  · exact Or.inr <| Or.inl h
  · exact Or.inr <| Or.inr <| Or.inl h
  · (iterate 5 apply Or.inr); exact Or.inl h
  · (iterate 6 apply Or.inr); exact Or.inl h
  · (iterate 7 apply Or.inr); exact Or.inl h
  · (iterate 8 apply Or.inr); exact Or.inl h
  · (iterate 9 apply Or.inr); exact Or.inl h
  · (iterate 10 apply Or.inr); exact h
  · exact Or.inl h
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-- Every finite graph `G` with `G.diam = 3` and `#G.edgeFinset ≤ 6` either dissipates or has
infinite dissipation number and accumulates `cycleGraph 5` or `netGraph`. -/
theorem diam_three_le_six_edges_dichotomy {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hdiam : G.diam = 3) (hcard : #G.edgeFinset ≤ 6) :
    Dissipates G ∨
      (dissipationNumber G = ⊤ ∧
        (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph)) := by
  classical
  let _ := Fintype.ofFinite V
  let R := Dissipates G ∨
    (dissipationNumber G = ⊤ ∧ (Accumulates G (cycleGraph 5) ∨ Accumulates G netGraph))
  let dIso {W : Type} {H : SimpleGraph W} (he : Nonempty (G ≃g H))
      (h : dissipationNumber H ≠ ⊤) : R :=
    Or.inl <| he.elim fun e ↦ (dissipationNumber_ne_top_iff G).mp
      (by rwa [Papers.arxiv_2205_01796.Iso.dissipationNumber_eq e])
  let iIso {W : Type} {H : SimpleGraph W} (he : Nonempty (G ≃g H))
      (hd : dissipationNumber H = ⊤)
      (hacc : Accumulates H (cycleGraph 5) ∨ Accumulates H netGraph) : R :=
    Or.inr ⟨he.elim fun e ↦ by rw [Papers.arxiv_2205_01796.Iso.dissipationNumber_eq e, hd],
      he.elim fun e ↦ hacc.elim
        (fun h ↦ Or.inl (h.mono_left (SimpleGraph.Iso.isContained e.symm)))
        (fun h ↦ Or.inr (h.mono_left (SimpleGraph.Iso.isContained e.symm)))⟩
  let iIsoC5 {W : Type} {H : SimpleGraph W} (he : Nonempty (G ≃g H))
      (r : dissipationNumber H = ⊤ ∧ Accumulates H (cycleGraph 5)) : R := iIso he r.1 (Or.inl r.2)
  rcases diam_three_le_six_raw hdiam hcard with
      h | ⟨k, h⟩ | (h | h | h | h | h | h | h | h | h | h) | h | h
  · exact dIso h (by rw [dissipationNumber_pathGraph_four]; simp)
  · fin_cases k <;> dsimp only [Fin5Target] at h
    · exact dIso h (by rw [dissipationNumber_broomGraph_eq (n := 2) (by decide)]; simp)
    · exact dIso h (by rw [dissipationNumber_almostPendant]; simp)
    · exact dIso h (by rw [dissipationNumber_diam3FiveEdgesB]; simp)
    · exact dIso h (by rw [dissipationNumber_diam3FiveEdgesC]; simp)
    · exact dIso h (by rw [dissipationNumber_diam3SixEdgesD]; simp)
  · exact dIso h (by rw [dissipationNumber_broomGraph_eq (n := 3) (by decide)]; simp)
  · exact dIso h (by rw [dissipationNumber_hShape]; simp)
  · exact dIso h (by rw [dissipationNumber_diam3SixEdgesB]; simp)
  · exact dIso h (by rw [dissipationNumber_diam3SixEdgesC]; simp)
  · exact iIso h dissipationNumber_bugGraph (Or.inl accumulates_bugGraph_cycleFive)
  · exact iIso h dissipationNumber_pendulumGraph (Or.inl accumulates_pendulumGraph_cycleFive)
  · exact iIsoC5 h infinite_and_accumulates_diam3SixEdgesH
  · exact iIso h dissipationNumber_netGraph (Or.inr accumulates_netGraph_self)
  · exact iIsoC5 h infinite_and_accumulates_diam3SixEdgesJ
  · exact iIsoC5 h (infinite_and_accumulates_of_isSnipped_cycleGraph_of_le (n := 6) (by decide)
      (IsSnippedSubgraph.refl (cycleGraph 6)))
  · exact dIso h (by rw [dissipationNumber_broomGraph_eq (n := 4) (by decide)]; simp)
  · exact iIso h dissipationNumber_stickmanGraph (Or.inl accumulates_stickmanGraph_cycleFive)

end

end Papers.arxiv_2205_01796
