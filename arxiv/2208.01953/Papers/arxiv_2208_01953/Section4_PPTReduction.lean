module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2208_01953.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Papers.arxiv_2208_01953.Section2_Reductions
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 4: Polynomial Parameter Transformation (`MaxMinVC → MaxMinFVS`)

Formalizes the polynomial parameter transformation of Section 4 (`main.tex:868-870`) of
`arXiv:2208.01953` from **Max Min VC** parameterized by $\mathrm{vc}(G)$ to **Max Min FVS**
parameterized by $\mathrm{vc}(G)$:

* `pptToMaxMinFVS`: given `(G, k)` with $n = |V(G)|$, places original vertices at $2v$, apex $x$
  at $1$, $y$ at $3$, and $V_x = \{x_0, \dots, x_{n+2}\}$ at $2i + 5$, with target $k' = k + n + 2$.
* `pptToMaxMinFVS_vc_le`: $\mathrm{vc}(G') \le \mathrm{vc}(G) + 2$.
* `pptToMaxMinFVS_mem_iff`: `pptToMaxMinFVS inst ∈ MaxMinFVS ↔ inst ∈ MaxMinVC`.
* `computableInPolyTime_pptToMaxMinFVS`: polynomial-time computability of the reduction.

## Main definitions

* `Papers.arxiv_2208_01953.pptToMaxMinFVS`: the Section 4 polynomial parameter transformation.

## Main results

* `Papers.arxiv_2208_01953.pptToMaxMinFVS_vc_le`
* `Papers.arxiv_2208_01953.pptToMaxMinFVS_mem_iff`
* `Papers.arxiv_2208_01953.computableInPolyTime_pptToMaxMinFVS`
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section PPT

private lemma graph_induced_adj_iff {G : Graph} {u v : {x // x ∈ G.vertices}} :
    G.induced.Adj u v ↔ u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges) :=
  Iff.rfl

/-- The Section 4 polynomial parameter transformation (`main.tex:868-870`) from `MaxMinVC` to
`MaxMinFVS`: original vertices `v` are placed at `2 * v`, apex `x` at `1`, `y` at `3`, and
`V_x = {x₀, …, x_{n+2}}` at `2 * i + 5` for `i < |distinctVertices G| + 3`, with
`k' = k + n + 2`. -/
def pptToMaxMinFVS (inst : MaxMinVCInstance) : MaxMinFVSInstance :=
  let V0 := inst.graph.distinctVertices
  let n := V0.length
  let verts : List ℕ :=
    [1, 3] ++ V0.map (fun v => 2 * v) ++ (List.range (n + 3)).map fun i => 2 * i + 5
  let origEdges : List (ℕ × ℕ) := inst.graph.edges.map fun e => (2 * e.1, 2 * e.2)
  let xOrigEdges : List (ℕ × ℕ) := V0.map fun v => (1, 2 * v)
  let xyEdges : List (ℕ × ℕ) :=
    (List.range (n + 3)).flatMap fun i => [(1, 2 * i + 5), (3, 2 * i + 5)]
  { graph := { vertices := verts, edges := origEdges ++ xOrigEdges ++ xyEdges }
    k := inst.k + n + 2 }

private lemma ppt_mem_verts_iff (inst : MaxMinVCInstance) (w : ℕ) :
    w ∈ (pptToMaxMinFVS inst).graph.vertices ↔
      w = 1 ∨ w = 3 ∨
      (∃ v ∈ inst.graph.vertices, w = 2 * v) ∨
      (∃ i < inst.graph.distinctVertices.length + 3, w = 2 * i + 5) := by
  simp only [pptToMaxMinFVS, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, Graph.mem_distinctVertices, List.mem_range]
  constructor
  · rintro (((h1 | h3) | ⟨v, hv, h2v⟩) | ⟨i, hi, h2i⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hv, h2v.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, h2i.symm⟩))
  · rintro (h1 | h3 | ⟨v, hv, h2v⟩ | ⟨i, hi, h2i⟩)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h3))
    · exact Or.inl (Or.inr ⟨v, hv, h2v.symm⟩)
    · exact Or.inr ⟨i, hi, h2i.symm⟩

private lemma ppt_mem_edges_iff (inst : MaxMinVCInstance) (a b : ℕ) :
    (a, b) ∈ (pptToMaxMinFVS inst).graph.edges ↔
      (∃ u v, (u, v) ∈ inst.graph.edges ∧ a = 2 * u ∧ b = 2 * v) ∨
      (∃ v ∈ inst.graph.vertices, a = 1 ∧ b = 2 * v) ∨
      (∃ i < inst.graph.distinctVertices.length + 3,
        (a = 1 ∧ b = 2 * i + 5) ∨ (a = 3 ∧ b = 2 * i + 5)) := by
  simp only [pptToMaxMinFVS, List.mem_append, List.mem_map, Graph.mem_distinctVertices,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ((⟨⟨u, v⟩, he, ha, hb⟩ | ⟨v, hv, ha, hb⟩) | ⟨i, hi, h⟩)
    · exact Or.inl ⟨u, v, he, ha.symm, hb.symm⟩
    · exact Or.inr (Or.inl ⟨v, hv, ha.symm, hb.symm⟩)
    · exact Or.inr (Or.inr ⟨i, hi, by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto⟩)
  · rintro (⟨u, v, he, rfl, rfl⟩ | ⟨v, hv, rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl (Or.inl ⟨(u, v), he, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, hv, rfl, rfl⟩)
    · exact Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩

/-- The Section 4 PPT increases the vertex cover number by at most `2`:
`vc(G') ≤ vc(G) + 2` (`main.tex:869`). -/
theorem pptToMaxMinFVS_vc_le (inst : MaxMinVCInstance) :
    (pptToMaxMinFVS inst).graph.vertexCoverNum ≤ inst.graph.vertexCoverNum + 2 := by
  have hvc_mem := Graph.vertexCoverNum_mem_VertexCover inst.graph
  obtain ⟨C, hCV, hCcov, hCcard⟩ := mem_VertexCover_iff.mp hvc_mem
  dsimp only at hCcard
  let C' : Finset ℕ := insert 1 (insert 3 (C.image (fun v => 2 * v)))
  have hC'V : ∀ w ∈ C', w ∈ (pptToMaxMinFVS inst).graph.vertices := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact (ppt_mem_verts_iff inst 1).mpr (Or.inl rfl)
    · rcases Finset.mem_insert.mp hw1 with rfl | hw2
      · exact (ppt_mem_verts_iff inst 3).mpr (Or.inr (Or.inl rfl))
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw2
        exact (ppt_mem_verts_iff inst _).mpr (Or.inr (Or.inr (Or.inl ⟨v, hCV v hv, rfl⟩)))
  have hC'cov : ∀ a ∈ (pptToMaxMinFVS inst).graph.vertices,
      ∀ b ∈ (pptToMaxMinFVS inst).graph.vertices,
      (pptToMaxMinFVS inst).graph.toSimpleGraph.Adj a b → a ∈ C' ∨ b ∈ C' := by
    intro a ha b hb hab
    have hdir : ∀ x y, x ∈ (pptToMaxMinFVS inst).graph.vertices →
        y ∈ (pptToMaxMinFVS inst).graph.vertices → x ≠ y →
        (x, y) ∈ (pptToMaxMinFVS inst).graph.edges → x ∈ C' ∨ y ∈ C' := by
      intro x y hx hy hne hxy
      rw [ppt_mem_edges_iff] at hxy
      rcases hxy with ⟨u, v, he, rfl, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · have huV : u ∈ inst.graph.vertices := by
          rcases (ppt_mem_verts_iff inst (2 * u)).mp hx with h | h | ⟨u', hu', h⟩ | ⟨_, _, h⟩ <;>
            try omega
          have : u' = u := by omega
          exact this ▸ hu'
        have hvV : v ∈ inst.graph.vertices := by
          rcases (ppt_mem_verts_iff inst (2 * v)).mp hy with h | h | ⟨v', hv', h⟩ | ⟨_, _, h⟩ <;>
            try omega
          have : v' = v := by omega
          exact this ▸ hv'
        have hadj : inst.graph.toSimpleGraph.Adj u v := ⟨by omega, Or.inl he⟩
        rcases hCcov u huV v hvV hadj with huC | hvC
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨u, huC, rfl⟩)))
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨v, hvC, rfl⟩)))
      · exact Or.inl (Finset.mem_insert_self 1 _)
      · exact Or.inl (Finset.mem_insert_self 1 _)
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 _))
    rcases hab.2 with h | h
    · exact hdir a b ha hb hab.1 h
    · exact (hdir b a hb ha hab.1.symm h).symm
  have hmem' : (⟨(pptToMaxMinFVS inst).graph, C'.card⟩ : VertexCoverInstance) ∈ VertexCover :=
    mem_VertexCover_iff.mpr ⟨C', hC'V, hC'cov, rfl⟩
  have hle := Graph.vertexCoverNum_le_of_mem_VertexCover hmem'
  have hcard_le : C'.card ≤ C.card + 2 := by
    calc C'.card ≤ (insert 3 (C.image (fun v => 2 * v))).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((C.image (fun v => 2 * v)).card + 1) + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ C.card + 2 := by have := Finset.card_image_le (f := fun v => 2 * v) (s := C); omega
  omega

/-- Correctness of the Section 4 PPT (`main.tex:868-870`):
`pptToMaxMinFVS inst ∈ MaxMinFVS ↔ inst ∈ MaxMinVC`. -/
theorem pptToMaxMinFVS_mem_iff (inst : MaxMinVCInstance) :
    pptToMaxMinFVS inst ∈ MaxMinFVS ↔ inst ∈ MaxMinVC := by
  set G := inst.graph
  set G' := (pptToMaxMinFVS inst).graph
  set n := G.distinctVertices.length
  have hxV : 1 ∈ G'.vertices := (ppt_mem_verts_iff inst 1).mpr (Or.inl rfl)
  have hyV : 3 ∈ G'.vertices := (ppt_mem_verts_iff inst 3).mpr (Or.inr (Or.inl rfl))
  have hxiV : ∀ i < n + 3, 2 * i + 5 ∈ G'.vertices := fun i hi =>
    (ppt_mem_verts_iff inst _).mpr (Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
  have h2vV : ∀ {v}, v ∈ G.vertices → 2 * v ∈ G'.vertices := fun hv =>
    (ppt_mem_verts_iff inst _).mpr (Or.inr (Or.inr (Or.inl ⟨_, hv, rfl⟩)))
  have hcard_orig : (Finset.univ : Finset {v // v ∈ G.vertices}).card = n := by
    have hbij : (Finset.univ : Finset {v // v ∈ G.vertices}).card =
        G.distinctVertices.toFinset.card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x _; exact List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr x.2)
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro y hy
        exact ⟨⟨y, Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hy)⟩, Finset.mem_univ _, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup G.nodup_distinctVertices]
  have hxi_nbrs : ∀ i (hi : i < n + 3), ∀ w : {v // v ∈ G'.vertices},
      G'.induced.Adj ⟨2 * i + 5, hxiV i hi⟩ w → w.1 = 1 ∨ w.1 = 3 := by
    intro i hi w hadj
    rw [graph_induced_adj_iff] at hadj
    dsimp only at hadj
    rcases hadj.2 with h | h <;> rw [ppt_mem_edges_iff] at h
    · rcases h with ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> omega
    · rcases h with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
      · omega
      · omega
      · exact Or.inl h1
      · exact Or.inr h1
  have hy_nbrs : ∀ w : {v // v ∈ G'.vertices},
      G'.induced.Adj ⟨3, hyV⟩ w → ∃ i < n + 3, w.1 = 2 * i + 5 := by
    intro w hadj
    rw [graph_induced_adj_iff] at hadj
    dsimp only at hadj
    rcases hadj.2 with h | h <;> rw [ppt_mem_edges_iff] at h
    · rcases h with ⟨_, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i, hi, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · omega
      · omega
      · omega
      · exact ⟨i, hi, h2⟩
    · rcases h with ⟨_, _, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
  rw [mem_MaxMinFVS_iff, mem_MaxMinVC_iff]
  constructor
  · rintro ⟨S, hS, hScard⟩
    have hS_fvs := (isMinimalFeedbackVertexSet_iff.mp hS).1
    have hnot_xy : (⟨1, hxV⟩ : {v // v ∈ G'.vertices}) ∉ S ∧
        (⟨3, hyV⟩ : {v // v ∈ G'.vertices}) ∉ S := by
      have hcard_le_n1 : (∀ i (hi : i < n + 3),
          (⟨2 * i + 5, hxiV i hi⟩ : {v // v ∈ G'.vertices}) ∉ S) →
          ((⟨1, hxV⟩ : {v // v ∈ G'.vertices}) ∉ S ∨ (⟨3, hyV⟩ : {v // v ∈ G'.vertices}) ∉ S) →
          S.card ≤ n + 1 := by
        intro hno_xi hor
        let extra : Finset {v // v ∈ G'.vertices} :=
          if (⟨1, hxV⟩ : {v // v ∈ G'.vertices}) ∈ S then {⟨1, hxV⟩} else {⟨3, hyV⟩}
        have hsub : S ⊆ extra ∪
            (Finset.univ : Finset {v // v ∈ G.vertices}).image fun v => ⟨2 * v.1, h2vV v.2⟩ := by
          intro w hw
          rw [Finset.mem_union, Finset.mem_image]
          rcases (ppt_mem_verts_iff inst w.1).mp w.2 with h1 | h3 | ⟨v, hv, h2v⟩ | ⟨i, hi, hxi⟩
          · left
            have hw1 : w = ⟨1, hxV⟩ := Subtype.ext h1
            subst hw1
            simp [extra, hw]
          · left
            have hw3 : w = ⟨3, hyV⟩ := Subtype.ext h3
            subst hw3
            have h1not : (⟨1, hxV⟩ : {v // v ∈ G'.vertices}) ∉ S := by
              rcases hor with h | h
              · exact h
              · exact (h hw).elim
            simp [extra, h1not]
          · right
            exact ⟨⟨v, hv⟩, Finset.mem_univ _, Subtype.ext h2v.symm⟩
          · exact (hno_xi i hi ((show w = ⟨2 * i + 5, hxiV i hi⟩ from Subtype.ext hxi) ▸ hw)).elim
        let img : Finset {v // v ∈ G'.vertices} :=
          (Finset.univ : Finset {v // v ∈ G.vertices}).image fun v => ⟨2 * v.1, h2vV v.2⟩
        calc S.card ≤ (extra ∪ img).card := Finset.card_le_card hsub
          _ ≤ extra.card + img.card := Finset.card_union_le _ _
          _ ≤ 1 + (Finset.univ : Finset {v // v ∈ G.vertices}).card := by
              have hex : extra.card ≤ 1 := by dsimp only [extra]; split_ifs <;> simp
              have himg : img.card ≤ (Finset.univ : Finset {v // v ∈ G.vertices}).card :=
                Finset.card_image_le
              omega
          _ = n + 1 := by omega
      have hnot_both_xy : ¬ ((⟨1, hxV⟩ : {v // v ∈ G'.vertices}) ∈ S ∧
          (⟨3, hyV⟩ : {v // v ∈ G'.vertices}) ∈ S) := by
        rintro ⟨hxS, hyS⟩
        rw [isMinimalFeedbackVertexSet_iff] at hS
        refine hS.2 ⟨3, hyV⟩ hyS ?_
        rw [SimpleGraph.isFeedbackVertexSet_iff]
        have hcompl : ((S : Set {v // v ∈ G'.vertices}) \ {⟨3, hyV⟩})ᶜ =
            insert (⟨3, hyV⟩ : {v // v ∈ G'.vertices}) (S : Set {v // v ∈ G'.vertices})ᶜ := by
          ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_insert_iff]; tauto
        rw [hcompl, isAcyclic_induce_insert_iff hS.1 (fun h => h hyS)]
        rintro a ha b hb hne hya hyb ⟨p⟩
        obtain ⟨ia, hia, ha_eq⟩ := hy_nbrs a hya
        cases p with
        | nil => exact hne rfl
        | @cons _ w _ hadj _ =>
          have hwa := hxi_nbrs ia hia w.1 ((show a = ⟨2 * ia + 5, hxiV ia hia⟩ from
            Subtype.ext ha_eq) ▸ hadj)
          rcases hwa with hw1 | hw3
          · exact w.2 ((show w.1 = ⟨1, hxV⟩ from Subtype.ext hw1) ▸ hxS)
          · exact w.2 ((show w.1 = ⟨3, hyV⟩ from Subtype.ext hw3) ▸ hyS)
      constructor
      · intro hxS
        have hno_xi : ∀ i (hi : i < n + 3),
            (⟨2 * i + 5, hxiV i hi⟩ : {v // v ∈ G'.vertices}) ∉ S := by
          intro i hi hxiS
          rw [isMinimalFeedbackVertexSet_iff] at hS
          refine hS.2 ⟨2 * i + 5, hxiV i hi⟩ hxiS ?_
          rw [SimpleGraph.isFeedbackVertexSet_iff]
          have hcompl : ((S : Set {v // v ∈ G'.vertices}) \ {⟨2 * i + 5, hxiV i hi⟩})ᶜ =
              insert (⟨2 * i + 5, hxiV i hi⟩ : {v // v ∈ G'.vertices})
                (S : Set {v // v ∈ G'.vertices})ᶜ := by
            ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
              Set.mem_insert_iff]; tauto
          rw [hcompl]
          refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h hxiS)
            fun a ha b hb hia hib => ?_
          have ha3 : a.1 = 3 := (hxi_nbrs i hi a hia).resolve_left fun h =>
            ha ((show a = ⟨1, hxV⟩ from Subtype.ext h) ▸ hxS)
          have hb3 : b.1 = 3 := (hxi_nbrs i hi b hib).resolve_left fun h =>
            hb ((show b = ⟨1, hxV⟩ from Subtype.ext h) ▸ hxS)
          exact Subtype.ext (ha3.trans hb3.symm)
        have hle := hcard_le_n1 hno_xi (Or.inr fun hyS => hnot_both_xy ⟨hxS, hyS⟩)
        have hk : (pptToMaxMinFVS inst).k = inst.k + n + 2 := rfl
        omega
      · intro hyS
        have hno_xi : ∀ i (hi : i < n + 3),
            (⟨2 * i + 5, hxiV i hi⟩ : {v // v ∈ G'.vertices}) ∉ S := by
          intro i hi hxiS
          rw [isMinimalFeedbackVertexSet_iff] at hS
          refine hS.2 ⟨2 * i + 5, hxiV i hi⟩ hxiS ?_
          rw [SimpleGraph.isFeedbackVertexSet_iff]
          have hcompl : ((S : Set {v // v ∈ G'.vertices}) \ {⟨2 * i + 5, hxiV i hi⟩})ᶜ =
              insert (⟨2 * i + 5, hxiV i hi⟩ : {v // v ∈ G'.vertices})
                (S : Set {v // v ∈ G'.vertices})ᶜ := by
            ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
              Set.mem_insert_iff]; tauto
          rw [hcompl]
          refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h hxiS)
            fun a ha b hb hia hib => ?_
          have ha1 : a.1 = 1 := (hxi_nbrs i hi a hia).resolve_right fun h =>
            ha ((show a = ⟨3, hyV⟩ from Subtype.ext h) ▸ hyS)
          have hb1 : b.1 = 1 := (hxi_nbrs i hi b hib).resolve_right fun h =>
            hb ((show b = ⟨3, hyV⟩ from Subtype.ext h) ▸ hyS)
          exact Subtype.ext (ha1.trans hb1.symm)
        have hle := hcard_le_n1 hno_xi (Or.inl fun hxS => hnot_both_xy ⟨hxS, hyS⟩)
        have hk : (pptToMaxMinFVS inst).k = inst.k + n + 2 := rfl
        omega
    have hxi_exists_out : ∃ i, ∃ hi : i < n + 3,
        (⟨2 * i + 5, hxiV i hi⟩ : {v // v ∈ G'.vertices}) ∉ S := by
      by_contra hall
      push Not at hall
      have hx0S := hall 0 (by omega)
      rw [isMinimalFeedbackVertexSet_iff] at hS
      refine hS.2 ⟨5, hxiV 0 (by omega)⟩ hx0S ?_
      rw [SimpleGraph.isFeedbackVertexSet_iff]
      have hcompl : ((S : Set {v // v ∈ G'.vertices}) \ {⟨5, hxiV 0 (by omega)⟩})ᶜ =
          insert (⟨5, hxiV 0 (by omega)⟩ : {v // v ∈ G'.vertices})
            (S : Set {v // v ∈ G'.vertices})ᶜ := by
        ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff]; tauto
      rw [hcompl, isAcyclic_induce_insert_iff hS.1 (fun h => h hx0S)]
      rintro a ha b hb hne h5a h5b ⟨p⟩
      have ha13 := hxi_nbrs 0 (by omega) a h5a
      have hb13 := hxi_nbrs 0 (by omega) b h5b
      have hy_iso : ∀ w : {v // v ∈ G'.vertices}, w ∉ S → ¬ G'.induced.Adj ⟨3, hyV⟩ w := by
        intro w hw hadj
        obtain ⟨i, hi, hw_eq⟩ := hy_nbrs w hadj
        exact hw ((show w = ⟨2 * i + 5, hxiV i hi⟩ from Subtype.ext hw_eq) ▸ hall i hi)
      have hno_walk : ∀ (w z : {x // x ∈ (S : Set {v // v ∈ G'.vertices})ᶜ}), w.1.1 = 3 →
          (G'.induced.induce (S : Set {v // v ∈ G'.vertices})ᶜ).Walk w z → z.1.1 ≠ 3 → False := by
        intro w z hw3 q hz3
        cases q with
        | nil => exact hz3 hw3
        | @cons _ u _ hadj _ =>
          exact hy_iso u.1 u.2 ((show w.1 = ⟨3, hyV⟩ from Subtype.ext hw3) ▸ hadj)
      rcases ha13 with ha1 | ha3 <;> rcases hb13 with hb1 | hb3
      · exact hne (Subtype.ext (ha1.trans hb1.symm))
      · exact hno_walk ⟨b, hb⟩ ⟨a, ha⟩ hb3 p.reverse (by dsimp only; omega)
      · exact hno_walk ⟨a, ha⟩ ⟨b, hb⟩ ha3 p (by dsimp only; omega)
      · exact hne (Subtype.ext (ha3.trans hb3.symm))
    obtain ⟨i0, hi0, hi0_out⟩ := hxi_exists_out
    let C : Finset {v // v ∈ G.vertices} :=
      Finset.univ.filter fun v => (⟨2 * v.1, h2vV v.2⟩ : {w // w ∈ G'.vertices}) ∈ S
    have hmemC : ∀ v : {u // u ∈ G.vertices},
        v ∈ C ↔ (⟨2 * v.1, h2vV v.2⟩ : {w // w ∈ G'.vertices}) ∈ S := fun v => by simp [C]
    have hCcov : G.induced.IsVertexCover (C : Set _) := by
      intro u v huv
      rw [graph_induced_adj_iff] at huv
      by_contra hnot
      push Not at hnot
      have hu_out : (⟨2 * u.1, h2vV u.2⟩ : {w // w ∈ G'.vertices}) ∉ S := fun h =>
        hnot.1 ((hmemC u).mpr h)
      have hv_out : (⟨2 * v.1, h2vV v.2⟩ : {w // w ∈ G'.vertices}) ∉ S := fun h =>
        hnot.2 ((hmemC v).mpr h)
      have huv_edge : (2 * u.1, 2 * v.1) ∈ G'.edges ∨ (2 * v.1, 2 * u.1) ∈ G'.edges := by
        rcases huv.2 with h | h
        · exact Or.inl ((ppt_mem_edges_iff inst _ _).mpr (Or.inl ⟨u.1, v.1, h, rfl, rfl⟩))
        · exact Or.inr ((ppt_mem_edges_iff inst _ _).mpr (Or.inl ⟨v.1, u.1, h, rfl, rfl⟩))
      exact not_isAcyclic_induce_of_graph_triangle (G := G')
        hxV (h2vV u.2) (h2vV v.2) hnot_xy.1 hu_out hv_out
        (by omega) (by have := huv.1; omega) (by omega)
        (Or.inl ((ppt_mem_edges_iff inst _ _).mpr (Or.inr (Or.inl ⟨u.1, u.2, rfl, rfl⟩))))
        huv_edge
        (Or.inr ((ppt_mem_edges_iff inst _ _).mpr (Or.inr (Or.inl ⟨v.1, v.2, rfl, rfl⟩)))) hS_fvs
    refine ⟨C, ?_, ?_⟩
    · rw [isMinimalVertexCover_iff_private_edge]
      refine ⟨hCcov, fun v hvC => ?_⟩
      have hvS : (⟨2 * v.1, h2vV v.2⟩ : {w // w ∈ G'.vertices}) ∈ S := (hmemC v).mp hvC
      by_contra hnone
      push Not at hnone
      rw [isMinimalFeedbackVertexSet_iff] at hS
      refine hS.2 ⟨2 * v.1, h2vV v.2⟩ hvS ?_
      rw [SimpleGraph.isFeedbackVertexSet_iff]
      have hcompl : ((S : Set {w // w ∈ G'.vertices}) \ {⟨2 * v.1, h2vV v.2⟩})ᶜ =
          insert (⟨2 * v.1, h2vV v.2⟩ : {w // w ∈ G'.vertices})
            (S : Set {w // w ∈ G'.vertices})ᶜ := by
        ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff]; tauto
      rw [hcompl]
      refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h hvS)
        fun a ha b hb hva hvb => ?_
      have honly1 : ∀ w : {x // x ∈ G'.vertices}, w ∉ S →
          G'.induced.Adj ⟨2 * v.1, h2vV v.2⟩ w → w.1 = 1 := by
        intro w hwS hadj
        rw [graph_induced_adj_iff] at hadj
        dsimp only at hadj
        rcases hadj.2 with h | h <;> rw [ppt_mem_edges_iff] at h
        · rcases h with ⟨u1, u2, he, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩
          · have hu1 : u1 = v.1 := by omega
            have hu2V : u2 ∈ G.vertices := by
              rcases (ppt_mem_verts_iff inst w.1).mp w.2 with h | h | ⟨z, hz, hz2⟩ | ⟨_, _, h⟩ <;>
                try omega
              have : z = u2 := by omega
              exact this ▸ hz
            have hwC : (⟨u2, hu2V⟩ : {x // x ∈ G.vertices}) ∉ (C : Set _) := fun hc =>
              hwS ((show w = ⟨2 * u2, h2vV hu2V⟩ from Subtype.ext h2) ▸ (hmemC ⟨u2, hu2V⟩).mp hc)
            have hadjG : G.induced.Adj v ⟨u2, hu2V⟩ :=
              graph_induced_adj_iff.mpr ⟨by dsimp only; omega, Or.inl (hu1 ▸ he)⟩
            exact (hnone ⟨u2, hu2V⟩ hwC hadjG).elim
          · omega
          · omega
          · omega
        · rcases h with ⟨u1, u2, he, h1, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩
          · have hu2 : u2 = v.1 := by omega
            have hu1V : u1 ∈ G.vertices := by
              rcases (ppt_mem_verts_iff inst w.1).mp w.2 with h | h | ⟨z, hz, hz2⟩ | ⟨_, _, h⟩ <;>
                try omega
              have : z = u1 := by omega
              exact this ▸ hz
            have hwC : (⟨u1, hu1V⟩ : {x // x ∈ G.vertices}) ∉ (C : Set _) := fun hc =>
              hwS ((show w = ⟨2 * u1, h2vV hu1V⟩ from Subtype.ext h1) ▸ (hmemC ⟨u1, hu1V⟩).mp hc)
            have hadjG : G.induced.Adj v ⟨u1, hu1V⟩ :=
              graph_induced_adj_iff.mpr ⟨by dsimp only; omega, Or.inr (hu2 ▸ he)⟩
            exact (hnone ⟨u1, hu1V⟩ hwC hadjG).elim
          · exact h1
          · omega
          · omega
      exact Subtype.ext ((honly1 a ha hva).trans (honly1 b hb hvb).symm)
    · let S_xi : Finset {v // v ∈ G'.vertices} :=
        ((Finset.range (n + 3)).erase i0).attach.image fun i =>
          ⟨2 * i.1 + 5, hxiV i.1 (Finset.mem_range.mp (Finset.mem_erase.mp i.2).2)⟩
      let S_C : Finset {v // v ∈ G'.vertices} := C.image fun v => ⟨2 * v.1, h2vV v.2⟩
      have hS_sub : S ⊆ S_C ∪ S_xi := by
        intro w hw
        rw [Finset.mem_union]
        rcases (ppt_mem_verts_iff inst w.1).mp w.2 with h1 | h3 | ⟨v, hv, h2v⟩ | ⟨i, hi, hxi⟩
        · exact (hnot_xy.1 ((show w = ⟨1, hxV⟩ from Subtype.ext h1) ▸ hw)).elim
        · exact (hnot_xy.2 ((show w = ⟨3, hyV⟩ from Subtype.ext h3) ▸ hw)).elim
        · left
          exact Finset.mem_image.mpr
            ⟨⟨v, hv⟩, (hmemC ⟨v, hv⟩).mpr ((show w = ⟨2 * v, h2vV hv⟩ from Subtype.ext h2v) ▸ hw),
              Subtype.ext h2v.symm⟩
        · right
          have hine : i ≠ i0 := fun h =>
            hi0_out ((show w = ⟨2 * i0 + 5, hxiV i0 hi0⟩ from Subtype.ext (hxi.trans (by rw [h]))) ▸
              hw)
          exact Finset.mem_image.mpr
            ⟨⟨i, Finset.mem_erase.mpr ⟨hine, Finset.mem_range.mpr hi⟩⟩,
              Finset.mem_attach _ _, Subtype.ext hxi.symm⟩
      have hS_le : S.card ≤ C.card + (n + 2) := by
        calc S.card ≤ (S_C ∪ S_xi).card := Finset.card_le_card hS_sub
          _ ≤ S_C.card + S_xi.card := Finset.card_union_le _ _
          _ ≤ C.card + ((Finset.range (n + 3)).erase i0).attach.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = C.card + (n + 2) := by
              rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_range.mpr hi0),
                Finset.card_range]
              omega
      have hk : (pptToMaxMinFVS inst).k = inst.k + n + 2 := rfl
      omega
  · rintro ⟨C, hC, hCcard⟩
    let S_C : Finset {v // v ∈ G'.vertices} := C.image fun v => ⟨2 * v.1, h2vV v.2⟩
    let S_xi : Finset {v // v ∈ G'.vertices} :=
      ((Finset.range (n + 3)).erase 0).attach.image fun i =>
        ⟨2 * i.1 + 5, hxiV i.1 (Finset.mem_range.mp (Finset.mem_erase.mp i.2).2)⟩
    let S : Finset {v // v ∈ G'.vertices} := S_C ∪ S_xi
    have hx_notS : (⟨1, hxV⟩ : {v // v ∈ G'.vertices}) ∉ S := by
      simp only [S, S_C, S_xi, Finset.mem_union, Finset.mem_image, Subtype.ext_iff, not_or,
        not_exists, not_and]
      exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
    have hy_notS : (⟨3, hyV⟩ : {v // v ∈ G'.vertices}) ∉ S := by
      simp only [S, S_C, S_xi, Finset.mem_union, Finset.mem_image, Subtype.ext_iff, not_or,
        not_exists, not_and]
      exact ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
    have hx0_notS : (⟨5, hxiV 0 (by omega)⟩ : {v // v ∈ G'.vertices}) ∉ S := by
      simp only [S, S_C, S_xi, Finset.mem_union, Finset.mem_image, Subtype.ext_iff, not_or,
        not_exists, not_and]
      refine ⟨fun _ _ h => by omega, fun i _ h => ?_⟩
      have hi0 := (Finset.mem_erase.mp i.2).1
      omega
    have h2v_mem_S : ∀ v : {u // u ∈ G.vertices},
        (⟨2 * v.1, h2vV v.2⟩ : {w // w ∈ G'.vertices}) ∈ S ↔ v ∈ C := by
      intro v
      simp only [S, S_C, S_xi, Finset.mem_union, Finset.mem_image, Subtype.ext_iff]
      constructor
      · rintro (⟨u, hu, huv⟩ | ⟨_, _, hi⟩)
        · have : u = v := Subtype.ext (by omega)
          exact this ▸ hu
        · omega
      · intro hv; exact Or.inl ⟨v, hv, rfl⟩
    have hC_min := isMinimalVertexCover_iff_private_edge.mp hC
    refine ⟨S, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.isFeedbackVertexSet_iff]
        let rnk : ℕ → ℕ := fun w => if w = 1 then 0 else if w = 3 then 2 else 1
        refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => rnk a.1.1) ?_
        intro a b c hab hac hba hca
        have hnotS_class : ∀ w : {x // x ∈ G'.vertices}, w ∉ S →
            w.1 = 1 ∨ w.1 = 3 ∨ w.1 = 5 ∨
              ∃ v : {u // u ∈ G.vertices}, v ∉ C ∧ w.1 = 2 * v.1 := by
          intro w hw
          rcases (ppt_mem_verts_iff inst w.1).mp w.2 with h1 | h3 | ⟨v, hv, h2v⟩ | ⟨i, hi, hxi⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h3)
          · refine Or.inr (Or.inr (Or.inr ⟨⟨v, hv⟩, fun hvC =>
              hw ((show w = ⟨2 * v, h2vV hv⟩ from Subtype.ext h2v) ▸
                (h2v_mem_S ⟨v, hv⟩).mpr hvC), h2v⟩))
          · by_cases hi0 : i = 0
            · subst hi0; exact Or.inr (Or.inr (Or.inl hxi))
            · exact (hw (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr hi⟩⟩,
                  Finset.mem_attach _ _, Subtype.ext hxi.symm⟩))).elim
        have hparent : ∀ p q : {x // x ∈ (S : Set {v // v ∈ G'.vertices})ᶜ},
            (G'.induced.induce (S : Set {v // v ∈ G'.vertices})ᶜ).Adj p q →
            rnk q.1.1 ≤ rnk p.1.1 →
            (p.1.1 = 3 ∧ q.1.1 = 5) ∨ (rnk p.1.1 = 1 ∧ q.1.1 = 1) := by
          intro p q hpq hle
          have hpq' : p.1.1 ≠ q.1.1 ∧
              ((p.1.1, q.1.1) ∈ G'.edges ∨ (q.1.1, p.1.1) ∈ G'.edges) :=
            graph_induced_adj_iff.mp hpq
          have hne : p.1.1 ≠ q.1.1 := hpq'.1
          rcases hnotS_class p.1 p.2 with hp1 | hp3 | hp5 | ⟨vp, hvp, hp2⟩
          · rcases hnotS_class q.1 q.2 with hq1 | hq3 | hq5 | ⟨_, _, hq2⟩
            · exact (hne (hp1.trans hq1.symm)).elim
            · dsimp only [rnk] at hle; simp [hp1, hq3] at hle
            · dsimp only [rnk] at hle; simp [hp1, hq5] at hle
            · have hq_ne1 : q.1.1 ≠ 1 := by omega
              have hq_ne3 : q.1.1 ≠ 3 := by omega
              dsimp only [rnk] at hle; simp [hp1, hq_ne1, hq_ne3] at hle
          · left
            refine ⟨hp3, ?_⟩
            obtain ⟨i, hi, hqi⟩ := hy_nbrs q.1
              ((show (p.1 : {x // x ∈ G'.vertices}) = ⟨3, hyV⟩ from Subtype.ext hp3) ▸ hpq)
            rcases hnotS_class q.1 q.2 with h1 | h3 | h5 | ⟨_, _, h2⟩ <;> omega
          · right
            refine ⟨by dsimp only [rnk]; simp [hp5], ?_⟩
            have hp_eq : p.1 = (⟨5, hxiV 0 (by omega)⟩ : {x // x ∈ G'.vertices}) := Subtype.ext hp5
            have hpqG : G'.induced.Adj p.1 q.1 := hpq
            rcases hxi_nbrs 0 (by omega) q.1 (hp_eq ▸ hpqG) with hq1 | hq3
            · exact hq1
            · dsimp only [rnk] at hle; simp [hp5, hq3] at hle
          · right
            refine ⟨by dsimp only [rnk]; split_ifs <;> omega, ?_⟩
            rcases hnotS_class q.1 q.2 with hq1 | hq3 | hq5 | ⟨vq, hvq, hq2⟩
            · exact hq1
            · dsimp only [rnk] at hle; simp [hq3] at hle; split_ifs at hle <;> omega
            · have hq_eq : q.1 = (⟨5, hxiV 0 (by omega)⟩ : {x // x ∈ G'.vertices}) :=
                Subtype.ext hq5
              have hqpG : G'.induced.Adj q.1 p.1 := hpq.symm
              have hq13 := hxi_nbrs 0 (by omega) p.1 (hq_eq ▸ hqpG)
              omega
            · exfalso
              have hadjG : G.induced.Adj vp vq := by
                refine graph_induced_adj_iff.mpr ⟨by omega, ?_⟩
                rcases hpq'.2 with h | h <;> rw [ppt_mem_edges_iff] at h
                · rcases h with ⟨u1, u2, he, h1, h2⟩ | ⟨_, _, h1, _⟩ |
                      ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> try omega
                  have : u1 = vp.1 := by omega
                  have : u2 = vq.1 := by omega
                  exact Or.inl (by subst_vars; exact he)
                · rcases h with ⟨u1, u2, he, h1, h2⟩ | ⟨_, _, h1, _⟩ |
                      ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> try omega
                  have : u1 = vq.1 := by omega
                  have : u2 = vp.1 := by omega
                  exact Or.inr (by subst_vars; exact he)
              rcases hC_min.1 hadjG with h | h
              · exact hvp h
              · exact hvq h
        rcases hparent a b hab hba with ⟨ha3, hb5⟩ | ⟨ha1, hb1⟩
        · rcases hparent a c hac hca with ⟨_, hc5⟩ | ⟨ha1', _⟩
          · exact Subtype.ext (Subtype.ext (hb5.trans hc5.symm))
          · dsimp only [rnk] at ha1'; simp [ha3] at ha1'
        · rcases hparent a c hac hca with ⟨ha3, _⟩ | ⟨_, hc1⟩
          · dsimp only [rnk] at ha1; simp [ha3] at ha1
          · exact Subtype.ext (Subtype.ext (hb1.trans hc1.symm))
      · intro w hw hFVS
        rcases Finset.mem_union.mp hw with hwC | hwXi
        · obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hwC
          obtain ⟨u, huC, hvu⟩ := hC_min.2 v hvC
          rw [graph_induced_adj_iff] at hvu
          have hu_notS : (⟨2 * u.1, h2vV u.2⟩ : {x // x ∈ G'.vertices}) ∉ S := fun h =>
            huC ((h2v_mem_S u).mp h)
          have hvu_edge : (2 * u.1, 2 * v.1) ∈ G'.edges ∨ (2 * v.1, 2 * u.1) ∈ G'.edges := by
            rcases hvu.2 with h | h
            · exact Or.inr ((ppt_mem_edges_iff inst _ _).mpr (Or.inl ⟨v.1, u.1, h, rfl, rfl⟩))
            · exact Or.inl ((ppt_mem_edges_iff inst _ _).mpr (Or.inl ⟨u.1, v.1, h, rfl, rfl⟩))
          exact not_isAcyclic_induce_of_graph_triangle (G := G')
            (h2vV v.2) hxV (h2vV u.2) (by simp) (fun h => hx_notS h.1) (fun h => hu_notS h.1)
            (by omega) (by omega) (by have := hvu.1; omega)
            (Or.inr ((ppt_mem_edges_iff inst _ _).mpr (Or.inr (Or.inl ⟨v.1, v.2, rfl, rfl⟩))))
            (Or.inl ((ppt_mem_edges_iff inst _ _).mpr (Or.inr (Or.inl ⟨u.1, u.2, rfl, rfl⟩))))
            hvu_edge hFVS
        · obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hwXi
          obtain ⟨hi0, hi_lt⟩ := Finset.mem_erase.mp hi
          have hi_lt' : i < n + 3 := Finset.mem_range.mp hi_lt
          let A : Set {v // v ∈ G'.vertices} :=
            ((S : Set {v // v ∈ G'.vertices}) \ {⟨2 * i + 5, hxiV i hi_lt'⟩})ᶜ
          let H := G'.induced.induce A
          let v1 : {x // x ∈ A} := ⟨⟨1, hxV⟩, fun h => hx_notS h.1⟩
          let vi : {x // x ∈ A} := ⟨⟨2 * i + 5, hxiV i hi_lt'⟩, by simp [A]⟩
          let v3 : {x // x ∈ A} := ⟨⟨3, hyV⟩, fun h => hy_notS h.1⟩
          let v0 : {x // x ∈ A} := ⟨⟨5, hxiV 0 (by omega)⟩, fun h => hx0_notS h.1⟩
          have h1i : H.Adj v1 vi := graph_induced_adj_iff.mpr
            ⟨by dsimp [v1, vi]; omega, Or.inl ((ppt_mem_edges_iff inst _ _).mpr
              (Or.inr (Or.inr ⟨i, hi_lt', Or.inl ⟨rfl, rfl⟩⟩)))⟩
          have hi3 : H.Adj vi v3 := graph_induced_adj_iff.mpr
            ⟨by dsimp [vi, v3]; omega, Or.inr ((ppt_mem_edges_iff inst _ _).mpr
              (Or.inr (Or.inr ⟨i, hi_lt', Or.inr ⟨rfl, rfl⟩⟩)))⟩
          have h30 : H.Adj v3 v0 := graph_induced_adj_iff.mpr
            ⟨by dsimp [v3, v0]; omega, Or.inl ((ppt_mem_edges_iff inst _ _).mpr
              (Or.inr (Or.inr ⟨0, by omega, Or.inr ⟨rfl, rfl⟩⟩)))⟩
          have h01 : H.Adj v0 v1 := graph_induced_adj_iff.mpr
            ⟨by dsimp [v0, v1]; omega, Or.inr ((ppt_mem_edges_iff inst _ _).mpr
              (Or.inr (Or.inr ⟨0, by omega, Or.inl ⟨rfl, rfl⟩⟩)))⟩
          let rest : H.Walk vi v1 := .cons hi3 (.cons h30 (.cons h01 .nil))
          have hpath : rest.IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            simp only [rest, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
              and_true, Subtype.ext_iff, v1, vi, v3, v0]
            refine ⟨⟨by omega, by omega, by omega⟩, ⟨by decide, by decide⟩, by decide⟩
          have hnotmem : s(v1, vi) ∉ rest.edges := by
            simp only [rest, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
              List.not_mem_nil, or_false, Sym2.eq_iff, Subtype.ext_iff, not_or, not_and,
              v1, vi, v3, v0]
            refine ⟨⟨fun h => by omega, fun h => by omega⟩,
              ⟨fun h => by omega, fun h => by omega⟩,
              ⟨fun h => by omega, fun h => by omega⟩⟩
          exact hFVS (.cons h1i rest)
            ((SimpleGraph.Walk.cons_isCycle_iff rest h1i).mpr ⟨hpath, hnotmem⟩)
    · have hdisj : Disjoint S_C S_xi := by
        rw [Finset.disjoint_left]
        intro w hwC hwXi
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hwC
        obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hwXi
        have hval := congrArg Subtype.val hEq
        dsimp only at hval
        omega
      have hSC_card : S_C.card = C.card := by
        refine Finset.card_image_of_injective C fun a b h => ?_
        have hval := congrArg Subtype.val h
        dsimp only at hval
        exact Subtype.ext (by omega)
      have hSxi_card : S_xi.card = n + 2 := by
        have hinj : Function.Injective (fun i : {x // x ∈ (Finset.range (n + 3)).erase 0} =>
            (⟨2 * i.1 + 5, hxiV i.1 (Finset.mem_range.mp (Finset.mem_erase.mp i.2).2)⟩ :
              {v // v ∈ G'.vertices})) := by
          intro a b h
          have hval := congrArg Subtype.val h
          dsimp only at hval
          exact Subtype.ext (by omega)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
          Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
        omega
      rw [Finset.card_union_of_disjoint hdisj, hSC_card, hSxi_card]
      have hk : (pptToMaxMinFVS inst).k = inst.k + n + 2 := rfl
      omega

/-- The Section 4 PPT `pptToMaxMinFVS` is computable in polynomial time. -/
theorem computableInPolyTime_pptToMaxMinFVS :
    ComputableInPolyTime pptToMaxMinFVS encMaxMinVC encMaxMinFVS := by
  have hG : ComputableInPolyTime (fun x : MaxMinVCInstance => x.graph) encMaxMinVC encGraph :=
    encMaxMinVC_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : MaxMinVCInstance => x.k) encMaxMinVC encNat :=
    encMaxMinVC_k_polyTime id'
  have hV0 : ComputableInPolyTime (fun x : MaxMinVCInstance => x.graph.distinctVertices)
      encMaxMinVC (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hn : ComputableInPolyTime (fun x : MaxMinVCInstance => x.graph.distinctVertices.length)
      encMaxMinVC encUnary :=
    (length_list encNat).comp hV0
  have hn3 : ComputableInPolyTime (fun x : MaxMinVCInstance => x.graph.distinctVertices.length + 3)
      encMaxMinVC encUnary :=
    unary_add.comp (hn.prod (const 3))
  have hrange : ComputableInPolyTime
      (fun x : MaxMinVCInstance => List.range (x.graph.distinctVertices.length + 3))
      encMaxMinVC (encList encUnary) :=
    range.comp hn3
  have h2mul : ComputableInPolyTime (fun v : ℕ => 2 * v) encNat encNat := by
    have : (fun v : ℕ => 2 * v) = fun v => v + v := by funext v; omega
    rw [this]
    exact binary_add.comp (id'.prod id')
  have h2i5 : ComputableInPolyTime (fun i : ℕ => 2 * i + 5) encUnary encNat := by
    have hmul : ComputableInPolyTime (fun i : ℕ => 2 * i) encUnary encUnary :=
      unary_mul.comp ((const 2).prod id')
    exact unary_to_binary.comp (unary_add.comp (hmul.prod (const 5)))
  have hverts : ComputableInPolyTime (fun x : MaxMinVCInstance => (pptToMaxMinFVS x).graph.vertices)
      encMaxMinVC (encList encNat) := by
    unfold pptToMaxMinFVS
    dsimp only
    have hv1 : ComputableInPolyTime
        (fun x : MaxMinVCInstance => x.graph.distinctVertices.map fun v => 2 * v)
        encMaxMinVC (encList encNat) :=
      mapWithInput hV0 (h2mul.comp (snd encMaxMinVC encNat))
    have hv2 : ComputableInPolyTime
        (fun x : MaxMinVCInstance =>
          (List.range (x.graph.distinctVertices.length + 3)).map fun i => 2 * i + 5)
        encMaxMinVC (encList encNat) :=
      mapWithInput hrange (h2i5.comp (snd encMaxMinVC encUnary))
    exact listAppend' (listAppend' (const [1, 3]) hv1) hv2
  have hedges : ComputableInPolyTime (fun x : MaxMinVCInstance => (pptToMaxMinFVS x).graph.edges)
      encMaxMinVC (encList (encPair encNat encNat)) := by
    unfold pptToMaxMinFVS
    dsimp only
    have hGe : ComputableInPolyTime (fun x : MaxMinVCInstance => x.graph.edges)
        encMaxMinVC (encList (encPair encNat encNat)) :=
      encGraph_edges_polyTime hG
    have he1 : ComputableInPolyTime
        (fun x : MaxMinVCInstance => x.graph.edges.map fun e => (2 * e.1, 2 * e.2))
        encMaxMinVC (encList (encPair encNat encNat)) :=
      mapWithInput hGe
        ((h2mul.comp ((fst encNat encNat).comp (snd _ _))).prod
          (h2mul.comp ((snd encNat encNat).comp (snd _ _))))
    have he2 : ComputableInPolyTime
        (fun x : MaxMinVCInstance => x.graph.distinctVertices.map fun v => (1, 2 * v))
        encMaxMinVC (encList (encPair encNat encNat)) :=
      mapWithInput hV0 ((const 1).prod (h2mul.comp (snd encMaxMinVC encNat)))
    have he3 : ComputableInPolyTime
        (fun x : MaxMinVCInstance =>
          (List.range (x.graph.distinctVertices.length + 3)).flatMap fun i =>
            [(1, 2 * i + 5), (3, 2 * i + 5)])
        encMaxMinVC (encList (encPair encNat encNat)) := by
      refine flatMapWithInput hrange ?_
      have hi := h2i5.comp (snd encMaxMinVC encUnary)
      exact cons' ((const 1).prod hi) (cons' ((const 3).prod hi) (const []))
    exact listAppend' (listAppend' he1 he2) he3
  have hG' : ComputableInPolyTime (fun x : MaxMinVCInstance => (pptToMaxMinFVS x).graph)
      encMaxMinVC encGraph :=
    (encGraph_mk_polyTime hverts hedges).of_enc_eq fun _ => rfl
  have hk' : ComputableInPolyTime (fun x : MaxMinVCInstance => (pptToMaxMinFVS x).k)
      encMaxMinVC encNat := by
    unfold pptToMaxMinFVS
    dsimp only
    have hkn : ComputableInPolyTime
        (fun x : MaxMinVCInstance => x.k + x.graph.distinctVertices.length) encMaxMinVC encNat :=
      binary_add.comp (hk.prod (unary_to_binary.comp hn))
    exact binary_add.comp (hkn.prod (const 2))
  exact (encMaxMinFVS_mk_polyTime hG' hk').of_enc_eq fun _ => rfl

end PPT

end Papers.arxiv_2208_01953
