/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.LargeOrderBounds

/-!
# Outer Path-Component and Connected-Boundary Helpers

This module provides connectivity, `pathGraph` isomorphism, and outer-boundary cardinality helpers
used in the large-order (`n ≥ t + 2`) edge-rotation arguments (`lem-3.5'` and `lem::3.6`) of
Zhang–Lou (`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.rotateEdges_connected_of_secondNbrs`
- `Papers.arxiv_2202_09569.exists_secondNbr_reach_from_C_B`
- `Papers.arxiv_2202_09569.pathGraph_iso_single_secondNbr`
- `Papers.arxiv_2202_09569.neighborBoundary_ncard_le_split`
- `Papers.arxiv_2202_09569.Bnd_B_card_le_one_of_single_secondNbr`
- `Papers.arxiv_2202_09569.card_inter_outerVerts_le_two_of_secondNbrs_pair`

## Source correspondence

Supporting graph-connectivity and boundary-counting machinery for `lem-3.5'` and `lem::3.6` in
`main.tex` (`main.tex:374-548`).

## Formalization Notes

None for the declarations in this file.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2202_09569

open SimpleGraph

section OuterPathHelpers

/-- Sufficient criterion for `G'` to be connected when `B`-edges are preserved and every vertex in
`N_G(u)` and `N²(u)` remains reachable from `u`. -/
lemma rotateEdges_connected_of_secondNbrs {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u : V}
    (hB_edge : ∀ {x y : V}, x ∈ outerVerts G u → G.Adj x y → y ∈ outerVerts G u → G'.Adj x y)
    (hA_reach : ∀ a ∈ G.neighborFinset u, G'.Reachable u a)
    (hsec_reach : ∀ w ∈ secondNbrs G u, G'.Reachable u w) :
    G'.Connected := by
  have hwalk_B : ∀ {a b : (outerVerts G u : Set V)},
      (G.induce (outerVerts G u : Set V)).Walk a b → G'.Reachable a.1 b.1 := by
    intro a b p
    induction p with
    | nil => exact .refl _
    | @cons x y _ hxy _ ih => exact (Adj.reachable (hB_edge x.2 hxy y.2)).trans ih
  have hto_u : ∀ y : V, G'.Reachable y u := fun y ↦ by
    rcases mem_apex_trichotomy G u y with rfl | hyA | hyB
    · exact .refl _
    · exact (hA_reach y hyA).symm
    · obtain ⟨w', _, hw'_sec, ⟨p⟩⟩ := exists_secondNbr_reachable_in_outerVerts hconn hyB
      exact (hwalk_B p).symm.trans (hsec_reach w' hw'_sec).symm
  rw [connected_iff]
  exact ⟨fun a b ↦ (hto_u a).trans (hto_u b).symm, ⟨u⟩⟩

/-- From any vertex `b ∈ C ∩ B` of a `G'`-connected set `C` meeting `{u} ∪ N_G(u)`, walking to
`C ∩ ({u} ∪ N_G(u))` exits `C ∩ B` through a vertex `w ∈ N²(u)`. -/
lemma exists_secondNbr_reach_from_C_B {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] {u : V}
    (hB_edge : ∀ {x y : V}, x ∈ outerVerts G u → G'.Adj x y → G.Adj x y)
    {C : Finset V} (hCconn : (G'.induce (C : Set V)).Connected)
    (hCA_ne : (C ∩ insert u (G.neighborFinset u)).Nonempty)
    {b : V} (hb : b ∈ C ∩ outerVerts G u) :
    ∃ (w : V) (hw : w ∈ C ∩ outerVerts G u),
      w ∈ secondNbrs G u ∧
      (∃ c ∈ C ∩ insert u (G.neighborFinset u), G'.Adj c w) ∧
      (G.induce ((C ∩ outerVerts G u : Finset V) : Set V)).Reachable ⟨w, hw⟩ ⟨b, hb⟩ := by
  obtain ⟨a₀, ha₀⟩ := hCA_ne
  obtain ⟨p⟩ := hCconn.preconnected ⟨b, (Finset.mem_inter.mp hb).1⟩
    ⟨a₀, (Finset.mem_inter.mp ha₀).1⟩
  have hwalk : ∀ {x y : (C : Set V)} (q : (G'.induce (C : Set V)).Walk x y)
      (hxB : x.1 ∈ C ∩ outerVerts G u), y.1 ∈ C ∩ insert u (G.neighborFinset u) →
      ∃ (w : V) (hw : w ∈ C ∩ outerVerts G u),
        w ∈ secondNbrs G u ∧
        (∃ c ∈ C ∩ insert u (G.neighborFinset u), G'.Adj c w) ∧
        (G.induce ((C ∩ outerVerts G u : Finset V) : Set V)).Reachable
          ⟨x.1, Finset.mem_coe.mpr hxB⟩ ⟨w, hw⟩ := by
    intro x y q
    induction q with
    | @nil x =>
      intro hxB hyA
      exfalso
      have hx_out := (Finset.mem_inter.mp hxB).2
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hyA).2 with h1 | h2
      · exact (mem_outerVerts.mp hx_out).1 h1
      · exact (mem_outerVerts.mp hx_out).2 ((G.mem_neighborFinset u x.1).mp h2)
    | @cons x z y hxz _ ih =>
      intro hxB hyA
      have hx_out : x.1 ∈ outerVerts G u := (Finset.mem_inter.mp hxB).2
      have hGx_z : G.Adj x.1 z.1 := hB_edge hx_out hxz
      by_cases hzB : z.1 ∈ outerVerts G u
      · have hzCB : z.1 ∈ C ∩ outerVerts G u := Finset.mem_inter.mpr ⟨z.2, hzB⟩
        obtain ⟨w, hw, hw2, hcw, hr⟩ := ih hzCB hyA
        have hstep : (G.induce ((C ∩ outerVerts G u : Finset V) : Set V)).Adj
            ⟨x.1, hxB⟩ ⟨z.1, hzCB⟩ := hGx_z
        exact ⟨w, hw, hw2, hcw, hstep.reachable.trans hr⟩
      · have hzCA : z.1 ∈ C ∩ insert u (G.neighborFinset u) := by
          refine Finset.mem_inter.mpr ⟨z.2, ?_⟩
          rcases mem_apex_trichotomy G u z.1 with h1 | h2 | h3
          · exact Finset.mem_insert.mpr (Or.inl h1)
          · exact Finset.mem_insert_of_mem h2
          · exact absurd h3 hzB
        have hzA : z.1 ∈ G.neighborFinset u := by
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hzCA).2 with hz_u | hz_A
          · exact absurd (hz_u ▸ hGx_z.symm) (mem_outerVerts.mp hx_out).2
          · exact hz_A
        exact ⟨x.1, hxB, mem_secondNbrs.mpr ⟨hx_out, z.1, hzA, hGx_z.symm⟩,
          ⟨z.1, hzCA, hxz.symm⟩, .refl _⟩
  obtain ⟨w, hw, hw2, hcw, hr⟩ := hwalk p hb ha₀
  exact ⟨w, hw, hw2, hcw, hr.symm⟩

private lemma walk_induce_reachable {W : Type*} {H : SimpleGraph W} {r : W} :
    ∀ {a b : W} (p : H.Walk a b) (ha : H.Reachable r a),
      (H.induce {z : W | H.Reachable r z}).Reachable ⟨a, ha⟩ ⟨b, ha.trans p.reachable⟩
  | _, _, .nil, _ => .refl _
  | _, _, .cons hab q, ha =>
    (Adj.reachable (show (H.induce _).Adj ⟨_, ha⟩ ⟨_, ha.trans hab.reachable⟩ from hab)).trans
      (walk_induce_reachable q (ha.trans hab.reachable))

/-- A subset `R ⊆ B` consisting of vertices reachable from `r ∈ B` inside `G[B]` induces a
connected subgraph. -/
lemma reachComp_connected {V : Type*}
    {G : SimpleGraph V} {B : Finset V} {r : V} (hr : r ∈ B) {R : Finset V}
    (hR : ∀ b : V, b ∈ R ↔ ∃ hb : b ∈ B, (G.induce (B : Set V)).Reachable ⟨r, hr⟩ ⟨b, hb⟩) :
    (G.induce (R : Set V)).Connected := by
  classical
  have hrR : r ∈ R := (hR r).mpr ⟨hr, .refl _⟩
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, ⟨⟨r, hrR⟩⟩⟩
  have ha_reach : ∀ x : (R : Set V), (G.induce (R : Set V)).Reachable ⟨r, hrR⟩ x := fun x ↦ by
    obtain ⟨hxB, ⟨p⟩⟩ := (hR x.1).mp x.2
    have h1 := walk_induce_reachable p (SimpleGraph.Reachable.refl (⟨r, hr⟩ : (B : Set V)))
    let e : ((G.induce (B : Set V)).induce
        {z : (B : Set V) | (G.induce (B : Set V)).Reachable ⟨r, hr⟩ z}) ≃g
        G.induce (R : Set V) :=
      { toFun := fun z ↦ ⟨z.1.1, (hR z.1.1).mpr ⟨z.1.2, z.2⟩⟩
        invFun := fun z ↦ ⟨⟨z.1, ((hR z.1).mp z.2).choose⟩, ((hR z.1).mp z.2).choose_spec⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact h1.map e.toHom
  exact (ha_reach a).symm.trans (ha_reach b)

/-- Degree in `G[C₀]` is bounded by the intersection size `|N_G(x) ∩ D|` whenever `C₀ ⊆ D`. -/
lemma induce_degree_le_inter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C₀ D : Finset V} (hCD : C₀ ⊆ D)
    (x : (C₀ : Set V)) :
    (G.induce (C₀ : Set V)).degree x ≤ (G.neighborFinset x.1 ∩ D).card := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun y hy ↦ by
      rw [Finset.mem_coe, mem_neighborFinset, induce_adj] at hy
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hy, hCD y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)

/-- When `|N²(u)| ≤ 1` and `n ≥ t + 2`, `N²(u) = {w₀}` and `G[B]` is isomorphic to
`pathGraph (n - t)` sending `w₀` to `0`. -/
lemma pathGraph_iso_single_secondNbr {V : Type*} [Fintype V] [DecidableEq V]
    {t n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t) (hn : t + 2 ≤ n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    {u : V} (huA : (G.neighborFinset u).card = t - 1) (hsec : (secondNbrs G u).card ≤ 1) :
    ∃ (w₀ : V) (hw₀ : w₀ ∈ outerVerts G u),
      secondNbrs G u = {w₀} ∧
      (G.induce (outerVerts G u : Set V)).Connected ∧
      ∃ e : G.induce (outerVerts G u : Set V) ≃g pathGraph (n - t), (e ⟨w₀, hw₀⟩).val = 0 := by
  have hB_card : (outerVerts G u).card = n - t := card_outerVerts_eq hcard huA (by omega)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < (outerVerts G u).card)
  obtain ⟨w₀, hw₀, hw₀_sec, _⟩ := exists_secondNbr_reachable_in_outerVerts hconn hb₀
  have hsec_eq : secondNbrs G u = {w₀} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw₀_sec)
      (by simpa using hsec)).symm
  have hB_conn : (G.induce (outerVerts G u : Set V)).Connected := by
    rw [connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨w₀, hw₀⟩⟩⟩
    obtain ⟨wa, _, hwa_sec, hra⟩ := exists_secondNbr_reachable_in_outerVerts hconn a.2
    obtain ⟨wb, _, hwb_sec, hrb⟩ := exists_secondNbr_reachable_in_outerVerts hconn b.2
    have hwa_eq : wa = w₀ := by rw [hsec_eq, Finset.mem_singleton] at hwa_sec; exact hwa_sec
    have hwb_eq : wb = w₀ := by rw [hsec_eq, Finset.mem_singleton] at hwb_sec; exact hwb_sec
    subst hwa_eq; subst hwb_eq
    exact hra.symm.trans hrb
  have hdeg2 : ∀ x : (outerVerts G u : Set V), (G.induce (outerVerts G u : Set V)).degree x ≤ 2 :=
    fun x ↦ (induce_degree_le_inter Finset.Subset.rfl x).trans
      (card_neighborFinset_inter_outerVerts_le_two hconn hfree huA x.2).1
  have hw₀_deg1 : (G.induce (outerVerts G u : Set V)).degree ⟨w₀, hw₀⟩ ≤ 1 :=
    (induce_degree_le_inter Finset.Subset.rfl ⟨w₀, hw₀⟩).trans
      ((card_neighborFinset_inter_outerVerts_le_two hconn hfree huA hw₀).2 hw₀_sec)
  have hcard_coe : Fintype.card (outerVerts G u : Set V) = n - t := by
    simpa [hB_card] using Fintype.card_coe (outerVerts G u)
  obtain ⟨e, he0⟩ := exists_iso_pathGraph_of_connected_degree_le_two_degree_le_one (n - t)
    (G.induce (outerVerts G u : Set V)) hcard_coe hB_conn hdeg2 ⟨w₀, hw₀⟩ hw₀_deg1
  exact ⟨w₀, hw₀, hsec_eq, hB_conn, e, he0⟩

/-- Any vertex in `C \ (C ∩ outerVerts G u)` belongs to `C ∩ insert u (G.neighborFinset u)`. -/
lemma mem_CA_of_notMem_CB {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {C : Finset V} {c : V}
    (hcC : c ∈ C) (hcCB : c ∉ C ∩ outerVerts G u) :
    c ∈ C ∩ insert u (G.neighborFinset u) := by
  refine Finset.mem_inter.mpr ⟨hcC, ?_⟩
  rcases mem_apex_trichotomy G u c with hcu | hcA | hcB
  · rw [hcu]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem hcA
  · exact absurd (Finset.mem_inter.mpr ⟨hcC, hcB⟩) hcCB

/-- Splitting the external neighbor boundary `neighborBoundary G' Cfin` across `{u} ∪ A` and `B`. -/
lemma neighborBoundary_ncard_le_split {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj] {u : V}
    (huA : (G.neighborFinset u).card = t - 1) (ht : 1 ≤ t) (Cfin : Finset V) :
    (neighborBoundary G' (Cfin : Set V)).ncard ≤
      (t - (Cfin ∩ insert u (G.neighborFinset u)).card) +
        ((outerVerts G u \ Cfin).filter fun y ↦ ∃ c ∈ Cfin, G'.Adj c y).card := by
  classical
  let C_A := Cfin ∩ insert u (G.neighborFinset u)
  let Bnd_A := insert u (G.neighborFinset u) \ C_A
  let Bnd_B := (outerVerts G u \ Cfin).filter fun y ↦ ∃ c ∈ Cfin, G'.Adj c y
  have hsub : neighborBoundary G' (Cfin : Set V) ⊆ ((Bnd_A ∪ Bnd_B : Finset V) : Set V) := by
    intro y hy
    obtain ⟨hyC, c, hcC, hcy⟩ := mem_neighborBoundary_iff.mp hy
    have hyn : y ∉ Cfin := hyC
    have hc : c ∈ Cfin := hcC
    rw [Finset.mem_coe, Finset.mem_union]
    rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
    · rw [hyu] at hyn ⊢
      exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,
        fun h ↦ hyn (Finset.mem_inter.mp h).1⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hyA,
        fun h ↦ hyn (Finset.mem_inter.mp h).1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyB, hyn⟩, c, hc, hcy⟩)
  have hBndA : Bnd_A.card = t - C_A.card := by
    have hins : (insert u (G.neighborFinset u)).card = t := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), huA]; omega
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hins]
  have hle : (neighborBoundary G' (Cfin : Set V)).ncard ≤ Bnd_A.card + Bnd_B.card :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_union_le Bnd_A Bnd_B)
  rw [hBndA] at hle
  exact hle

/-- If `Cfin ∩ ({u} ∪ N_G(u)) = {c}` and `Cfin ∩ B = ∅`, then `Cfin = {c}`. -/
lemma eq_singleton_of_CA_eq_CB_empty {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u c : V} {Cfin : Finset V}
    (hCA : Cfin ∩ insert u (G.neighborFinset u) = {c})
    (hCB : Cfin ∩ outerVerts G u = ∅) :
    Cfin = {c} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rcases mem_apex_trichotomy G u y with hyu | hyA | hyB
    · have hmem : y ∈ Cfin ∩ insert u (G.neighborFinset u) :=
        Finset.mem_inter.mpr ⟨hy, hyu ▸ Finset.mem_insert_self _ _⟩
      rwa [hCA] at hmem
    · have hmem : y ∈ Cfin ∩ insert u (G.neighborFinset u) :=
        Finset.mem_inter.mpr ⟨hy, Finset.mem_insert_of_mem hyA⟩
      rwa [hCA] at hmem
    · have hmem : y ∈ Cfin ∩ outerVerts G u := Finset.mem_inter.mpr ⟨hy, hyB⟩
      rw [hCB] at hmem; exact absurd hmem (Finset.notMem_empty _)
  · rw [Finset.mem_singleton.mp hy]
    exact (Finset.mem_inter.mp (hCA ▸ Finset.mem_singleton_self c)).1

/-- A `G'`-neighbor `y ∈ B \ C` of `c ∈ C ∩ ({u} ∪ N_G(u))` lies in `N²(u)` when `B`-incident edges
of `G'` belong to `G`. -/
lemma mem_secondNbrs_of_CA_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] {u y c : V}
    (hB_edge : ∀ {x z : V}, x ∈ outerVerts G u → G'.Adj x z → G.Adj x z)
    {C : Finset V} (hyB : y ∈ outerVerts G u \ C)
    (hcA : c ∈ C ∩ insert u (G.neighborFinset u)) (hcy : G'.Adj c y) :
    y ∈ secondNbrs G u := by
  have hGy : G.Adj y c := hB_edge (Finset.mem_sdiff.mp hyB).1 hcy.symm
  have hcA' : c ∈ G.neighborFinset u := by
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hcA).2 with hcu | hm
    · exact absurd (hcu ▸ hGy.symm) (mem_outerVerts.mp (Finset.mem_sdiff.mp hyB).1).2
    · exact hm
  exact mem_secondNbrs.mpr ⟨(Finset.mem_sdiff.mp hyB).1, c, hcA', hGy.symm⟩

/-- Under `secondNbrs G u = {w₀}`, the outer boundary of any `G'`-connected `C` meeting
`{u} ∪ N_G(u)` has size at most `1`. -/
lemma Bnd_B_card_le_one_of_single_secondNbr {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hconn : G.Connected) (hfree : IsStarMinorFree t G) {u w₀ : V}
    (huA : (G.neighborFinset u).card = t - 1)
    (hB_edge : ∀ {x y : V}, x ∈ outerVerts G u → G'.Adj x y → G.Adj x y)
    (hsec : secondNbrs G u = {w₀}) {C : Finset V}
    (hCconn : (G'.induce (C : Set V)).Connected)
    (hCA_ne : (C ∩ insert u (G.neighborFinset u)).Nonempty) :
    ((outerVerts G u \ C).filter fun y ↦ ∃ c ∈ C, G'.Adj c y).card ≤ 1 := by
  classical
  let C_B := C ∩ outerVerts G u
  let Bnd_B := (outerVerts G u \ C).filter fun y ↦ ∃ c ∈ C, G'.Adj c y
  have hCA_mem : ∀ {y c : V}, y ∈ outerVerts G u \ C → c ∈ C → c ∉ C_B → G'.Adj c y → y = w₀ :=
    fun {y c} hy hc hcB hcy ↦ by
      have := mem_secondNbrs_of_CA_adj hB_edge hy (mem_CA_of_notMem_CB hc hcB) hcy
      rwa [hsec, Finset.mem_singleton] at this
  by_cases hCB_empty : C_B = ∅
  · have hsub1 : Bnd_B ⊆ {w₀} := fun y hy ↦ by
      obtain ⟨hyB, c, hcC, hcy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_singleton.mpr
        (hCA_mem hyB hcC (by rw [hCB_empty]; exact Finset.notMem_empty _) hcy)
    exact (Finset.card_le_card hsub1).trans (by simp)
  · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hCB_empty
    obtain ⟨w, hwCB, hw_sec, _, _⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hb
    have hw_eq : w = w₀ := by rw [hsec, Finset.mem_singleton] at hw_sec; exact hw_sec
    subst hw_eq
    have hCB_conn : (G.induce (C_B : Set V)).Connected := by
      rw [connected_iff]
      refine ⟨fun x y ↦ ?_, ⟨⟨w, hwCB⟩⟩⟩
      obtain ⟨wx, _, hwx_sec, _, hrx⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne x.2
      obtain ⟨wy, _, hwy_sec, _, hry⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne y.2
      have hx_eq : wx = w := by rw [hsec, Finset.mem_singleton] at hwx_sec; exact hwx_sec
      have hy_eq : wy = w := by rw [hsec, Finset.mem_singleton] at hwy_sec; exact hwy_sec
      subst hx_eq; subst hy_eq
      exact hrx.symm.trans hry
    have hCB_bnd := card_outerBoundary_add_card_inter_secondNbrs_le_two hconn hfree huA
      ⟨w, hwCB⟩ Finset.inter_subset_right hCB_conn
    have hw_in : 1 ≤ (C_B ∩ secondNbrs G u).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwCB, hsec ▸ Finset.mem_singleton_self w⟩⟩
    have hsub_out : Bnd_B ⊆ (outerVerts G u \ C_B).filter fun y ↦ ∃ d ∈ C_B, G.Adj d y :=
      fun y hy ↦ by
        obtain ⟨hyB, c, hcC, hcy⟩ := Finset.mem_filter.mp hy
        have hynCB : y ∉ C_B := fun h ↦ (Finset.mem_sdiff.mp hyB).2 (Finset.mem_inter.mp h).1
        have hcB : c ∈ C_B := by
          by_contra hc_not; exact hynCB ((hCA_mem hyB hcC hc_not hcy) ▸ hwCB)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyB).1, hynCB⟩,
          c, hcB, (hB_edge (Finset.mem_sdiff.mp hyB).1 hcy.symm).symm⟩
    have hle := Finset.card_le_card hsub_out
    dsimp only [C_B, Bnd_B] at hCB_bnd hw_in hle ⊢
    omega

/-- Under `secondNbrs G u = {w₁, w₂}` (`w₁ ≠ w₂`), the outer boundary of any `G'`-connected `C`
meeting `{u} ∪ N_G(u)` has size at most `2`, and if it equals `2`, then both `w₁` and `w₂` have
`G'`-neighbors in `C ∩ ({u} ∪ N_G(u))`. -/
lemma card_inter_outerVerts_le_two_of_secondNbrs_pair {V : Type*} [Fintype V]
    [DecidableEq V] {t : ℕ} {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hconn : G.Connected) (hfree : IsStarMinorFree t G) {u w₁ w₂ : V}
    (huA : (G.neighborFinset u).card = t - 1)
    (hB_edge : ∀ {x y : V}, x ∈ outerVerts G u → G'.Adj x y → G.Adj x y)
    (hsec : secondNbrs G u = {w₁, w₂}) (hw12 : w₁ ≠ w₂)
    {C : Finset V} (hCconn : (G'.induce (C : Set V)).Connected)
    (hCA_ne : (C ∩ insert u (G.neighborFinset u)).Nonempty) :
    let B_bnd := (outerVerts G u \ C).filter fun y ↦ ∃ c ∈ C, G'.Adj c y
    let S₂ := ({w₁, w₂} : Finset V).filter fun w ↦
      ∃ c ∈ C ∩ insert u (G.neighborFinset u), G'.Adj c w
    B_bnd.card ≤ 2 ∧ (2 ≤ B_bnd.card → w₁ ∈ S₂ ∧ w₂ ∈ S₂) := by
  classical
  intro B_bnd S₂
  let C_B := C ∩ outerVerts G u
  let outBnd : Finset V → Finset V :=
    fun D ↦ (outerVerts G u \ D).filter fun z ↦ ∃ b ∈ D, G.Adj b z
  have hbnd_CA : ∀ {y c : V}, y ∈ outerVerts G u \ C → c ∈ C ∩ insert u (G.neighborFinset u) →
      G'.Adj c y → y ∈ S₂ := fun {y c} hyB hcA hcy ↦ by
    have hy2 : y ∈ ({w₁, w₂} : Finset V) :=
      hsec ▸ mem_secondNbrs_of_CA_adj hB_edge hyB hcA hcy
    exact Finset.mem_filter.mpr ⟨hy2, c, hcA, hcy⟩
  have hsub_CB : B_bnd ⊆ outBnd C_B ∪ (S₂ \ C_B) := fun y hy ↦ by
    obtain ⟨hyB, c, hcC, hcy⟩ := Finset.mem_filter.mp hy
    have hynCB : y ∉ C_B := fun h ↦ (Finset.mem_sdiff.mp hyB).2 (Finset.mem_inter.mp h).1
    by_cases hcB : c ∈ C_B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hyB).1, hynCB⟩, c, hcB, hB_edge (Finset.mem_inter.mp hcB).2 hcy⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hbnd_CA hyB (mem_CA_of_notMem_CB hcC hcB) hcy, hynCB⟩)
  have hout_bound : ∀ (D : Finset V), D ⊆ C_B → (G.induce (D : Set V)).Connected →
      D.Nonempty → (outBnd D).card + (D ∩ {w₁, w₂}).card ≤ 2 := fun D hD hDc hDn ↦ by
    rw [← hsec]
    exact card_outerBoundary_add_card_inter_secondNbrs_le_two hconn hfree huA
      hDn (hD.trans Finset.inter_subset_right) hDc
  have hsingle : ∀ {w_in w_out : V}, secondNbrs G u = {w_in, w_out} → w_in ∈ C_B → w_out ∉ C_B →
      let S₂' := ({w_in, w_out} : Finset V).filter fun w ↦
        ∃ c ∈ C ∩ insert u (G.neighborFinset u), G'.Adj c w
      B_bnd.card ≤ 2 ∧ (2 ≤ B_bnd.card → w_in ∈ S₂' ∧ w_out ∈ S₂') :=
    fun {w_in w_out} hsec' hw_in hw_out ↦ by
      intro S₂'
      have hCB_conn : (G.induce (C_B : Set V)).Connected :=
        reachComp_connected hw_in fun b ↦ by
          refine ⟨fun hb ↦ ⟨hb, ?_⟩, fun ⟨hb, _⟩ ↦ hb⟩
          obtain ⟨w, _, hw2, _, hr⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hb
          rw [hsec', Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw2 with rfl | rfl
          · exact hr
          · exact absurd ‹_› hw_out
      have hle2 := card_outerBoundary_add_card_inter_secondNbrs_le_two hconn hfree huA
        ⟨w_in, hw_in⟩ Finset.inter_subset_right hCB_conn
      have h1_in : 1 ≤ (C_B ∩ secondNbrs G u).card :=
        Finset.card_pos.mpr ⟨w_in, Finset.mem_inter.mpr ⟨hw_in, hsec' ▸ Finset.mem_insert_self _ _⟩⟩
      have hS_eq : S₂' = S₂ := by
        have hp : ({w_in, w_out} : Finset V) = {w₁, w₂} := by
          have : ({w_in, w_out} : Finset V) = secondNbrs G u := hsec'.symm
          rwa [hsec] at this
        simp only [S₂', S₂, hp]
      have hSdiff_sub : S₂' \ C_B ⊆ {w_out} := fun z hz ↦ by
        obtain ⟨hzS, hznCB⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hzS).1 with rfl | hz2
        · exact absurd hw_in hznCB
        · exact hz2
      have hcard_Sdiff : (S₂' \ C_B).card ≤ 1 := (Finset.card_le_card hSdiff_sub).trans (by simp)
      have huni := (Finset.card_le_card (hS_eq ▸ hsub_CB)).trans (Finset.card_union_le _ _)
      dsimp only [outBnd, C_B] at hle2 h1_in hcard_Sdiff huni
      refine ⟨by omega, fun h2 ↦ ?_⟩
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (S₂' \ (C ∩ outerVerts G u)).card)
      have hw_out_S : w_out ∈ S₂' :=
        (Finset.mem_singleton.mp (hSdiff_sub hz)) ▸ (Finset.mem_sdiff.mp hz).1
      obtain ⟨w_a, _, hw_a2, ⟨c₁, hc₁, hc₁w⟩, _⟩ :=
        exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hw_in
      have hw_a_eq : w_a = w_in := by
        rw [hsec', Finset.mem_insert, Finset.mem_singleton] at hw_a2
        rcases hw_a2 with rfl | rfl
        · rfl
        · exact absurd ‹_› hw_out
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, c₁, hc₁, hw_a_eq ▸ hc₁w⟩, hw_out_S⟩
  by_cases hw₁ : w₁ ∈ C_B
  · by_cases hw₂ : w₂ ∈ C_B
    · let H_B := G.induce (C_B : Set V)
      by_cases h12 : H_B.Reachable ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
      · have hCB_conn : (G.induce (C_B : Set V)).Connected := by
          rw [connected_iff]
          refine ⟨fun a b ↦ ?_, ⟨⟨w₁, hw₁⟩⟩⟩
          have hreach : ∀ z : C_B, H_B.Reachable ⟨w₁, hw₁⟩ z := fun z ↦ by
            obtain ⟨w, _, hw2, _, hr⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne z.2
            rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw2
            rcases hw2 with rfl | rfl
            · exact hr
            · exact h12.trans hr
          exact (hreach a).symm.trans (hreach b)
        have hle2 := hout_bound C_B Finset.Subset.rfl hCB_conn ⟨w₁, hw₁⟩
        have hpair_in : (C_B ∩ {w₁, w₂}).card = 2 := by
          have heq : C_B ∩ {w₁, w₂} = {w₁, w₂} := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨And.right, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [heq, Finset.card_pair hw12]
        have hSdiff_empty : S₂ \ C_B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨hzS, hzn⟩ := Finset.mem_sdiff.mp hz
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hzS).1 with rfl | hz2
          · exact hzn hw₁
          · rw [Finset.mem_singleton.mp hz2] at hzn; exact hzn hw₂
        have huni := (Finset.card_le_card hsub_CB).trans (Finset.card_union_le _ _)
        rw [hSdiff_empty, Finset.card_empty] at huni
        omega
      · let R₁ := C_B.filter fun b ↦ ∃ hb : b ∈ C_B, H_B.Reachable ⟨w₁, hw₁⟩ ⟨b, hb⟩
        let R₂ := C_B.filter fun b ↦ ∃ hb : b ∈ C_B, H_B.Reachable ⟨w₂, hw₂⟩ ⟨b, hb⟩
        have hcover : C_B = R₁ ∪ R₂ := by
          ext b
          refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
          · obtain ⟨w, _, hw2, _, hr⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hb
            rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw2
            rcases hw2 with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hb, hr⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hb, hr⟩)
          · rcases Finset.mem_union.mp hb with h | h <;> exact (Finset.mem_filter.mp h).1
        have hdisj : Disjoint R₁ R₂ := by
          rw [Finset.disjoint_left]
          intro b hb1 hb2
          obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp hb1
          obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hb2
          exact h12 (hr1.trans hr2.symm)
        have hw₁_R1 : w₁ ∈ R₁ := Finset.mem_filter.mpr ⟨hw₁, hw₁, .refl _⟩
        have hw₂_R2 : w₂ ∈ R₂ := Finset.mem_filter.mpr ⟨hw₂, hw₂, .refl _⟩
        have hR1_conn : (G.induce (R₁ : Set V)).Connected :=
          reachComp_connected hw₁ fun b ↦ Finset.mem_filter.trans
            ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
        have hR2_conn : (G.induce (R₂ : Set V)).Connected :=
          reachComp_connected hw₂ fun b ↦ Finset.mem_filter.trans
            ⟨fun ⟨hb, _, hr⟩ ↦ ⟨hb, hr⟩, fun ⟨hb, hr⟩ ↦ ⟨hb, hb, hr⟩⟩
        have hle_R1 := hout_bound R₁ (Finset.filter_subset _ _) hR1_conn ⟨w₁, hw₁_R1⟩
        have hle_R2 := hout_bound R₂ (Finset.filter_subset _ _) hR2_conn ⟨w₂, hw₂_R2⟩
        have h1_in : 1 ≤ (R₁ ∩ {w₁, w₂}).card :=
          Finset.card_pos.mpr ⟨w₁, Finset.mem_inter.mpr ⟨hw₁_R1, Finset.mem_insert_self _ _⟩⟩
        have h2_in : 1 ≤ (R₂ ∩ {w₁, w₂}).card := Finset.card_pos.mpr ⟨w₂,
          Finset.mem_inter.mpr ⟨hw₂_R2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
        have hsub_bnd : B_bnd ⊆ outBnd R₁ ∪ outBnd R₂ := fun y hy ↦ by
          obtain ⟨hyB, c, hcC, hcy⟩ := Finset.mem_filter.mp hy
          have hynCB : y ∉ C_B := fun h ↦ (Finset.mem_sdiff.mp hyB).2 (Finset.mem_inter.mp h).1
          by_cases hcB : c ∈ C_B
          · have hby : G.Adj c y := hB_edge (Finset.mem_inter.mp hcB).2 hcy
            rcases Finset.mem_union.mp (hcover ▸ hcB) with hc1 | hc2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp hyB).1, fun h ↦ hynCB (Finset.filter_subset _ _ h)⟩,
                c, hc1, hby⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp hyB).1, fun h ↦ hynCB (Finset.filter_subset _ _ h)⟩,
                c, hc2, hby⟩)
          · exfalso
            rcases Finset.mem_insert.mp (Finset.mem_filter.mp
                (hbnd_CA hyB (mem_CA_of_notMem_CB hcC hcB) hcy)).1 with rfl | hy2
            · exact hynCB hw₁
            · rw [Finset.mem_singleton.mp hy2] at hynCB; exact hynCB hw₂
        have huni := (Finset.card_le_card hsub_bnd).trans (Finset.card_union_le _ _)
        refine ⟨by omega, fun _ ↦ ?_⟩
        obtain ⟨w_a, hw_aCB, hw_a2, ⟨c₁, hc₁, hc₁w⟩, hr_a⟩ :=
          exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hw₁
        have hw_a_eq1 : w_a = w₁ := by
          rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw_a2
          rcases hw_a2 with rfl | rfl
          · rfl
          · exact absurd hr_a.symm h12
        obtain ⟨w_b, hw_bCB, hw_b2, ⟨c₂, hc₂, hc₂w⟩, hr_b⟩ :=
          exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hw₂
        have hw_b_eq2 : w_b = w₂ := by
          rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw_b2
          rcases hw_b2 with rfl | rfl
          · exact absurd hr_b h12
          · rfl
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, c₁, hc₁, hw_a_eq1 ▸ hc₁w⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            c₂, hc₂, hw_b_eq2 ▸ hc₂w⟩⟩
    · exact hsingle hsec hw₁ hw₂
  · by_cases hw₂ : w₂ ∈ C_B
    · have hsec' : secondNbrs G u = {w₂, w₁} := by rw [hsec, Finset.pair_comm]
      have res := hsingle hsec' hw₂ hw₁
      have hS₂_eq : ({w₂, w₁} : Finset V).filter
          (fun w ↦ ∃ c ∈ C ∩ insert u (G.neighborFinset u), G'.Adj c w) = S₂ := by
        congr 1; exact Finset.pair_comm w₂ w₁
      rw [hS₂_eq] at res
      exact ⟨res.1, fun h2 ↦ (res.2 h2).symm⟩
    · have hCB_empty : C_B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        obtain ⟨w, hw, hw2, _, _⟩ := exists_secondNbr_reach_from_C_B hB_edge hCconn hCA_ne hb
        rw [hsec, Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with rfl | rfl
        · exact hw₁ hw
        · exact hw₂ hw
      have hsub : B_bnd ⊆ S₂ := fun y hy ↦ by
        obtain ⟨hyB, c, hcC, hcy⟩ := Finset.mem_filter.mp hy
        exact hbnd_CA hyB (mem_CA_of_notMem_CB hcC (fun h ↦ by
          dsimp only [C_B] at hCB_empty; rw [hCB_empty] at h; exact Finset.notMem_empty _ h)) hcy
      have hpair : ({w₁, w₂} : Finset V).card = 2 := Finset.card_pair hw12
      have hle_S2 : B_bnd.card ≤ S₂.card := Finset.card_le_card hsub
      have hle := hle_S2.trans (Finset.card_le_card (Finset.filter_subset _ _))
      refine ⟨hle.trans hpair.le, fun h2 ↦ ?_⟩
      have hS₂_eq : S₂ = {w₁, w₂} :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      rw [hS₂_eq]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

end OuterPathHelpers

end Papers.arxiv_2202_09569
