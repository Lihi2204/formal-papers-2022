module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Etgar, Nati Linial, "On the
   connectivity and diameter of geodetic graphs", arXiv:2208.06324,
   https://arxiv.org/abs/2208.06324, DOI: https://doi.org/10.1016/j.ejc.2023.103886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TravelGroupoid.Existence
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Basic Geodetic Characterizations, Claim 3 Counterexample, and Vertical Trees

This module formalizes the foundational geodetic graph characterizations, the counterexample and
sharp 2-connected repair for Claim 3, the vertical-edge spanning-tree characterization of Section 3,
and the metric/girth remarks of Section 4 from Asaf Etgar and Nati Linial, *On the Connectivity and
Diameter of Geodetic Graphs* (`arXiv:2208.06324`), building on `SimpleGraph.IsGeodetic` from
`PaperLib.Combinatorics.TravelGroupoid.Existence`.

## Main declarations

* `IsGeodetic.unique_isGeodesic`, `IsGeodetic.eq_of_isGeodesic`,
  `IsGeodetic.geodesicWalk_unique`, `Iso.isGeodetic_iff`, `isGeodetic_top`, `isGeodetic_of_isTree`:
  uniqueness, isomorphism invariance, and complete/tree benchmark instances for `IsGeodetic`.
* `not_isGeodetic_iff_exists_evenCycle`: a connected graph is not geodetic iff it contains an even
  cycle with an antipodal pair realizing the graph distance.
* `isGeodetic_induce_of_isBlock`, `isGeodetic_iff_forall_isBlock`: a connected graph is geodetic
  iff every block induces a geodetic graph (valid without finiteness assumptions).
* `finSevenCounterexample`, `finSevenCounterexample_connected`,
  `finSevenCounterexample_isGeodetic`, `finSevenCounterexample_minDegree`,
  `finSevenCounterexample_path_not_isGeodesic`: 7-vertex geodetic graph with minimum degree `2`
  refuting the unguarded literal statement of Claim 3.
* `isGeodetic_of_isVertexConnected_two_of_deg_two`,
  `isGeodetic_of_isVertexConnected_two_of_degree_eq_two`: sharp 2-connected Stemple--Watkins
  theorem showing any path from a vertex `u` of degree at least `3` to a vertex `v` whose
  internal vertices all have degree `2` is a geodesic.
* `verticalGraph`, `verticalGraph_def`, `verticalGraph_adj`, `verticalGraph_le`,
  `isGeodetic_iff_forall_verticalGraph_isTree`: a graph on a nonempty vertex type is geodetic iff
  the `v`-vertical subgraph forms a spanning tree for every root `v`.
* `girth_div_two_le_diam`, `antipodal_geodesic_not_subsubgraph_evenCycle`: diameter-girth bound
  and non-containment of antipodal geodesics in even cycles.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.06324`):
* Section 1 (`main.tex:54-60`): `IsGeodetic.unique_isGeodesic`, `IsGeodetic.eq_of_isGeodesic`,
  `IsGeodetic.geodesicWalk_unique`, `Iso.isGeodetic_iff`, `isGeodetic_top`,
  `isGeodetic_of_isTree`.
* Section 1, first claim (`main.tex:61-63`): `not_isGeodetic_iff_exists_evenCycle`.
* Section 1, second claim (`main.tex:64-66`, ):
  `isGeodetic_induce_of_isBlock`, `isGeodetic_iff_forall_isBlock`.
* Section 1, third claim (`main.tex:70-72`): `finSevenCounterexample` (counterexample without
  2-connectivity) and `isGeodetic_of_isVertexConnected_two_of_deg_two` (repaired 2-connected
  Stemple--Watkins theorem, which moreover requires `3 ≤ deg` only at the start vertex).
* Section 3, vertical-tree proposition (`main.tex:243-263`): `verticalGraph`,
  `isGeodetic_iff_forall_verticalGraph_isTree`.
* Section 4, discussion remarks (`main.tex:408-415`): `girth_div_two_le_diam`,
  `antipodal_geodesic_not_subsubgraph_evenCycle`.

## Formalization Notes

* Section 1, third claim (`main.tex:70-72`): stated for a general geodetic graph `G` (even after
  reducing to minimum degree `≥ 2`), the literal statement is false when `G` has cut vertices:
  `finSevenCounterexample` (three triangles `{0,1,2}`, `{2,3,4}`, `{4,5,6}` joined at `2` and `4`)
  is connected, geodetic, has minimum degree `2`, and has `deg 2 = 4`, `deg 4 = 4`, `deg 3 = 2`,
  yet the path `[2, 3, 4]` has length `2 > 1 = dist 2 4`. Adding the intended 2-connectivity
  hypothesis (`G.IsVertexConnected 2`) restores and generalizes the theorem
  (`isGeodetic_of_isVertexConnected_two_of_deg_two`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06324

open SimpleGraph

/-! ### 1. Additional API and Benchmarks for `SimpleGraph.IsGeodetic` -/

section GeodeticAPI

/-- In a geodetic graph, every pair of vertices is joined by a unique geodesic walk. -/
theorem IsGeodetic.unique_isGeodesic {V : Type*} {G : SimpleGraph V} (hG : G.IsGeodetic)
    (u v : V) : ∃! p : G.Walk u v, p.IsGeodesic :=
  hG.2 u v

/-- Any two geodesic walks between the same vertices in a geodetic graph are equal. -/
theorem IsGeodetic.eq_of_isGeodesic {V : Type*} {G : SimpleGraph V} (hG : G.IsGeodetic)
    {u v : V} {p q : G.Walk u v} (hp : p.IsGeodesic) (hq : q.IsGeodesic) : p = q :=
  (hG.2 u v).unique hp hq

/-- Every geodesic walk in a geodetic graph equals the canonical `Connected.geodesicWalk`. -/
theorem IsGeodetic.geodesicWalk_unique {V : Type*} {G : SimpleGraph V} (hG : G.IsGeodetic)
    {u v : V} {p : G.Walk u v} (hp : p.IsGeodesic) : p = hG.connected.geodesicWalk u v :=
  IsGeodetic.eq_of_isGeodesic hG hp (hG.connected.isGeodesic_geodesicWalk u v)

/-- Geodeticity is invariant under graph isomorphism. -/
theorem Iso.isGeodetic_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsGeodetic ↔ H.IsGeodetic := by
  rw [SimpleGraph.isGeodetic_iff, SimpleGraph.isGeodetic_iff, e.connected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨p, hp, huniq⟩ := h (e.symm u) (e.symm v)
    refine ⟨(p.map e.toHom).copy (by simp) (by simp), ?_, fun q hq ↦ ?_⟩
    · dsimp only
      rw [Walk.isGeodesic_iff, Walk.length_copy, Walk.length_map,
        Walk.isGeodesic_iff.mp hp, ← e.dist_eq, e.apply_symm_apply, e.apply_symm_apply]
    · have hq' : (q.map e.symm.toHom).IsGeodesic := hq.map_iso e.symm
      have heq := huniq _ hq'
      have hmap := congrArg (Walk.map e.toHom) heq
      have hid : ∀ {a b : W} (r : H.Walk a b),
          ((r.map e.symm.toHom).map e.toHom).copy (by simp) (by simp) = r := by
        intro a b r
        apply Walk.ext_support
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
        have hfn : ((⇑e.toHom) ∘ (⇑e.symm.toHom)) = id := funext e.apply_symm_apply
        rw [hfn, List.map_id]
      calc
        q = ((q.map e.symm.toHom).map e.toHom).copy (by simp) (by simp) := (hid q).symm
        _ = (p.map e.toHom).copy (by simp) (by simp) := by simp [hmap]
  · obtain ⟨q, hq, huniq⟩ := h (e u) (e v)
    refine ⟨(q.map e.symm.toHom).copy (by simp) (by simp), ?_, fun p hp ↦ ?_⟩
    · dsimp only
      rw [Walk.isGeodesic_iff, Walk.length_copy, Walk.length_map,
        Walk.isGeodesic_iff.mp hq, e.dist_eq]
    · have hp' : (p.map e.toHom).IsGeodesic := hp.map_iso e
      have heq := huniq _ hp'
      have hmap := congrArg (Walk.map e.symm.toHom) heq
      have hid : ∀ {a b : V} (r : G.Walk a b),
          ((r.map e.toHom).map e.symm.toHom).copy (by simp) (by simp) = r := by
        intro a b r
        apply Walk.ext_support
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
        have hfn : ((⇑e.symm.toHom) ∘ (⇑e.toHom)) = id := funext e.symm_apply_apply
        rw [hfn, List.map_id]
      calc
        p = ((p.map e.toHom).map e.symm.toHom).copy (by simp) (by simp) := (hid p).symm
        _ = (q.map e.symm.toHom).copy (by simp) (by simp) := by simp [hmap]

/-- Every nonempty complete graph is geodetic. -/
theorem isGeodetic_top {V : Type*} [Nonempty V] : (⊤ : SimpleGraph V).IsGeodetic := by
  classical
  refine ⟨connected_top, fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    refine ⟨Walk.nil, Walk.isGeodesic_nil, fun p hp ↦ ?_⟩
    have h0 : p.length = 0 := by simpa using Walk.isGeodesic_iff.mp hp
    exact (Walk.length_eq_zero_iff.mp h0).eq_nil
  · have hadj : (⊤ : SimpleGraph V).Adj u v := (top_adj u v).mpr huv
    refine ⟨Walk.cons hadj Walk.nil, Walk.isGeodesic_cons_nil hadj, fun p hp ↦ ?_⟩
    have h1 : p.length = 1 := by
      simpa [dist_top_of_ne huv] using Walk.isGeodesic_iff.mp hp
    cases p with
    | nil => simp at h1
    | cons h p' =>
      simp only [Walk.length_cons, Nat.add_eq_right] at h1
      cases p' with
      | nil => rfl
      | cons _ _ => simp at h1

/-- Every tree is geodetic. -/
theorem isGeodetic_of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) : G.IsGeodetic := by
  refine ⟨hT.connected, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isGeodesic u v
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  exact congrArg Subtype.val
    ((hT.isAcyclic.subsingleton_path u v).elim ⟨q, hq.isPath⟩ ⟨p, hp.isPath⟩)

end GeodeticAPI

/-! ### 2. Even-Cycle Characterization (Claim 1) -/

section EvenCycle

private lemma dist_le_dist_toSubgraph_coe {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support) :
    G.dist u v ≤
      (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
        ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ := by
  have hreach : (c.toSubgraph.coe).Reachable
      ⟨u, c.mem_verts_toSubgraph.mpr hu⟩ ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ :=
    c.toSubgraph_connected.coe _ _
  exact c.toSubgraph.hom.dist_le hreach

private lemma dist_toSubgraph_coe_le_of_toSubgraph_le {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) {u v : V} {w : G.Walk u v} (hw : w.toSubgraph ≤ c.toSubgraph) :
    (c.toSubgraph.coe).dist ⟨u, hw.1 w.start_mem_verts_toSubgraph⟩
      ⟨v, hw.1 w.end_mem_verts_toSubgraph⟩ ≤ w.length := by
  let w' := w.mapToSubgraph.map (Subgraph.inclusion hw)
  have hlen : w'.length = w.length := by
    dsimp [w']
    rw [Walk.length_map, ← Walk.length_map (f := w.toSubgraph.hom)]
    exact congrArg Walk.length w.map_mapToSubgraph_hom
  have hdist : (c.toSubgraph.coe).dist ⟨u, hw.1 w.start_mem_verts_toSubgraph⟩
      ⟨v, hw.1 w.end_mem_verts_toSubgraph⟩ ≤ w'.length :=
    (c.toSubgraph.coe).dist_le w'
  exact hdist.trans_eq hlen

/-- **Even-cycle characterization of non-geodetic graphs**: a connected graph `G` fails to be
geodetic if and only if it contains a cycle `c` of even length and vertices `u, v` on `c` whose
distance in `c` equals `G.dist u v` and `c.length / 2`. -/
theorem not_isGeodetic_iff_exists_evenCycle {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) :
    ¬ G.IsGeodetic ↔
      ∃ (x : V) (c : G.Walk x x) (u v : V) (hu : u ∈ c.support) (hv : v ∈ c.support),
        c.IsCycle ∧ Even c.length ∧
          (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
            ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ = G.dist u v ∧
          2 * G.dist u v = c.length := by
  classical
  constructor
  · intro hnot
    rw [SimpleGraph.isGeodetic_iff] at hnot
    push Not at hnot
    obtain ⟨a, b, ha⟩ := hnot hG
    obtain ⟨p, hp⟩ := hG.exists_isGeodesic a b
    have huniq : ¬ ∀ q : G.Walk a b, q.IsGeodesic → q = p := fun h ↦ ha ⟨p, hp, h⟩
    push Not at huniq
    obtain ⟨q, hq, hqp⟩ := huniq
    obtain ⟨u, v, p', q', hp'sub, hq'sub, hc⟩ :=
      hp.isPath.exists_isCycle_of_ne hq.isPath hqp.symm
    have hp' : p'.IsGeodesic := hp.subwalk hp'sub
    have hq' : q'.IsGeodesic := hq.subwalk hq'sub
    let c := p'.append q'.reverse
    have hu : u ∈ c.support := c.start_mem_support
    have hv : v ∈ c.support :=
      (Walk.mem_support_append_iff p' q'.reverse).mpr (.inl p'.end_mem_support)
    have hlen : c.length = 2 * G.dist u v := by
      rw [Walk.length_append, Walk.length_reverse, Walk.isGeodesic_iff.mp hp',
        Walk.isGeodesic_iff.mp hq', two_mul]
    have hp'subc : p'.toSubgraph ≤ c.toSubgraph := by
      simp [c, Walk.toSubgraph_append]
    have hdist : (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
        ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ = G.dist u v := by
      apply le_antisymm
      · calc
          (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
              ⟨v, c.mem_verts_toSubgraph.mpr hv⟩
            ≤ p'.length := dist_toSubgraph_coe_le_of_toSubgraph_le c hp'subc
          _ = G.dist u v := hp'
      · exact dist_le_dist_toSubgraph_coe c hu hv
    exact ⟨u, c, u, v, hu, hv, hc, ⟨G.dist u v, by omega⟩, hdist, hlen.symm⟩
  · rintro ⟨x, c, u, v, hu, hv, hc, heven, hcdist, h2⟩ hgeo
    let c' := c.rotate u hu
    have hc' : c'.IsCycle := hc.rotate hu
    have hc'sub : c'.toSubgraph = c.toSubgraph := c.toSubgraph_rotate hu
    have hv' : v ∈ c'.support := (c.mem_support_rotate_iff u hu).mpr hv
    let p : G.Walk u v := c'.takeUntil v hv'
    let q : G.Walk u v := (c'.dropUntil v hv').reverse
    have hspec : p.append (c'.dropUntil v hv') = c' := c'.take_spec hv'
    have hsum : p.length + q.length = 2 * G.dist u v := by
      calc
        p.length + q.length = p.length + (c'.dropUntil v hv').length := by simp [q]
        _ = c'.length := by rw [← Walk.length_append, hspec]
        _ = c.length := c.length_rotate u hu
        _ = 2 * G.dist u v := h2.symm
    have hpsubc : p.toSubgraph ≤ c.toSubgraph := by
      rw [← hc'sub, ← hspec, Walk.toSubgraph_append]
      exact le_sup_left
    have hqsubc : q.toSubgraph ≤ c.toSubgraph := by
      rw [← hc'sub, ← hspec, Walk.toSubgraph_append]
      simp only [q, Walk.toSubgraph_reverse]
      exact le_sup_right
    have hple : G.dist u v ≤ p.length := by
      simpa [hcdist] using dist_toSubgraph_coe_le_of_toSubgraph_le c hpsubc
    have hqle : G.dist u v ≤ q.length := by
      simpa [hcdist] using dist_toSubgraph_coe_le_of_toSubgraph_le c hqsubc
    have hpgeo : p.IsGeodesic := by rw [Walk.isGeodesic_iff]; omega
    have hqgeo : q.IsGeodesic := by rw [Walk.isGeodesic_iff]; omega
    have hpeq : p = q := IsGeodetic.eq_of_isGeodesic hgeo hpgeo hqgeo
    have hc3 : 3 ≤ c.length := hc.three_le_length
    have hppos : 0 < p.length := by
      rw [Walk.isGeodesic_iff.mp hpgeo]
      omega
    have hed_ne : p.edges ≠ [] := fun h ↦ by
      have h0 : p.edges.length = 0 := by simp [h]
      rw [Walk.length_edges] at h0
      omega
    let e := p.edges.head hed_ne
    have hep : e ∈ p.edges := List.head_mem hed_ne
    have heq : e ∈ (c'.dropUntil v hv').edges := by
      rw [← List.mem_reverse, ← Walk.edges_reverse]
      change e ∈ q.edges
      rw [← hpeq]
      exact hep
    have hnodup : c'.edges.Nodup := hc'.isTrail.edges_nodup
    rw [← hspec, Walk.edges_append, List.nodup_append'] at hnodup
    exact hnodup.2.2 hep heq

end EvenCycle

/-! ### 3. Block Characterization (Claim 2) -/

section Blocks

private lemma chain_three_subset {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    {s₁ s₂ s₃ : Set α} (h₁ : s₁ ∈ c) (h₂ : s₂ ∈ c) (h₃ : s₃ ∈ c) :
    ∃ s ∈ c, s₁ ⊆ s ∧ s₂ ⊆ s ∧ s₃ ⊆ s := by
  have h12 : ∃ s₁₂ ∈ c, s₁ ⊆ s₁₂ ∧ s₂ ⊆ s₁₂ := by
    by_cases hne : s₁ = s₂
    · exact ⟨s₁, h₁, subset_rfl, hne.symm.subset⟩
    · rcases hc h₁ h₂ hne with h | h
      · exact ⟨s₂, h₂, h, subset_rfl⟩
      · exact ⟨s₁, h₁, subset_rfl, h⟩
  obtain ⟨s₁₂, hs₁₂, hs1, hs2⟩ := h12
  by_cases hne : s₁₂ = s₃
  · exact ⟨s₁₂, hs₁₂, hs1, hs2, hne.symm.subset⟩
  · rcases hc hs₁₂ h₃ hne with h | h
    · exact ⟨s₃, h₃, hs1.trans h, hs2.trans h, subset_rfl⟩
    · exact ⟨s₁₂, hs₁₂, hs1, hs2, h⟩

private lemma exists_isBlock_superset_of_no_cut {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (hcut : ∀ v, ¬ (G.induce B).IsCutVertex v) :
    ∃ C, G.IsBlock C ∧ B ⊆ C := by
  let P : Set (Set V) := {C | (G.induce C).Connected ∧ ∀ v, ¬ (G.induce C).IsCutVertex v}
  have hBP : B ∈ P := ⟨hconn, hcut⟩
  have hzorn := zorn_subset_nonempty P (fun c hcP hc hcne ↦ ?_) B hBP
  · obtain ⟨C, hBC, hC⟩ := hzorn
    refine ⟨C, isBlock_iff.mpr ⟨hC.prop.1, hC.prop.2, fun D hconnD hcutD hCD ↦ ?_⟩, hBC⟩
    exact hC.eq_of_subset ⟨hconnD, hcutD⟩ hCD
  · refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · refine G.induce_sUnion_connected_of_pairwise_not_disjoint hcne ?_ fun hs ↦ (hcP hs).1
      intro s t hs ht
      by_cases hst : s = t
      · subst hst
        obtain ⟨x⟩ := (hcP hs).1.nonempty
        exact ⟨x.1, x.2, x.2⟩
      · rcases hc hs ht hst with h | h
        · obtain ⟨x⟩ := (hcP hs).1.nonempty
          exact ⟨x.1, x.2, h x.2⟩
        · obtain ⟨x⟩ := (hcP ht).1.nonempty
          exact ⟨x.1, h x.2, x.2⟩
    · apply not_isCutVertex_induce_of_exists_walk
      rintro x ⟨Cx, hCx, hxC⟩ a ⟨Ca, hCa, haC⟩ b ⟨Cb, hCb, hbC⟩ hax hbx
      obtain ⟨D, hD, hCxD, hCaD, hCbD⟩ := chain_three_subset hc hCx hCa hCb
      obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne (hcP hD).1 (hcP hD).2
        (hCaD haC) (hCbD hbC) hax hbx
      exact ⟨p, fun y hy ↦ ⟨Set.mem_sUnion.mpr ⟨D, hD, (hp y hy).1⟩, (hp y hy).2⟩⟩

private lemma length_induce {V : Type*} {G : SimpleGraph V} (B : Set V) {u v : V}
    (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ B) : (p.induce B hp).length = p.length := by
  rw [← Walk.length_map (f := (Embedding.induce B).toHom)]
  exact congrArg Walk.length (Walk.map_induce p hp)

private lemma mem_isBlock_of_isPath {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) {u v : V} (hu : u ∈ B) (hv : v ∈ B) {p : G.Walk u v} (hp : p.IsPath) :
    ∀ w ∈ p.support, w ∈ B := by
  have hconn : (G.induce (B ∪ {z | z ∈ p.support})).Connected :=
    induce_union_connected hB.connected.preconnected p.connected_induce_support.preconnected
      ⟨u, hu, p.start_mem_support⟩
  have hcut : ∀ x, ¬ (G.induce (B ∪ {z | z ∈ p.support})).IsCutVertex x :=
    hp.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex hu hv
  have hEq : B = B ∪ {z | z ∈ p.support} := hB.eq_of_subset hconn hcut Set.subset_union_left
  intro w hw
  rw [hEq]
  exact Or.inr hw

/-- Every block of a geodetic graph induces a geodetic graph. -/
theorem isGeodetic_induce_of_isBlock {V : Type*} {G : SimpleGraph V} (hgeo : G.IsGeodetic)
    {B : Set V} (hB : G.IsBlock B) : (G.induce B).IsGeodetic := by
  refine ⟨hB.connected, fun u v ↦ ?_⟩
  let p : G.Walk u.1 v.1 := hgeo.connected.geodesicWalk u.1 v.1
  have hp : p.IsGeodesic := hgeo.connected.isGeodesic_geodesicWalk u.1 v.1
  have hpB : ∀ w ∈ p.support, w ∈ B := mem_isBlock_of_isPath hB u.2 v.2 hp.isPath
  let pB : (G.induce B).Walk u v := p.induce B hpB
  have hdist : (G.induce B).dist u v = G.dist u.1 v.1 := by
    apply le_antisymm
    · calc
        (G.induce B).dist u v ≤ pB.length := (G.induce B).dist_le pB
        _ = p.length := length_induce B p hpB
        _ = G.dist u.1 v.1 := hp
    · exact (Embedding.induce B).toHom.dist_le (hB.connected.preconnected u v)
  have hpBgeo : pB.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hdist, length_induce]
    exact hp
  refine ⟨pB, hpBgeo, fun q hq ↦ ?_⟩
  have hqGgeo : (q.map (Embedding.induce B).toHom).IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_map, Walk.isGeodesic_iff.mp hq]
    exact hdist
  have hmap_eq : q.map (Embedding.induce B).toHom = p :=
    IsGeodetic.eq_of_isGeodesic hgeo hqGgeo hp
  have hp_map : pB.map (Embedding.induce B).toHom = p := Walk.map_induce p hpB
  exact Walk.map_injective_of_injective (f := (Embedding.induce (G := G) B).toHom)
    Subtype.coe_injective u v (hmap_eq.trans hp_map.symm)

/-- **Block characterization of geodetic graphs**: a connected graph `G` is geodetic if and only
if every block of `G` induces a geodetic graph. -/
theorem isGeodetic_iff_forall_isBlock {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    G.IsGeodetic ↔ ∀ B : Set V, G.IsBlock B → (G.induce B).IsGeodetic := by
  classical
  refine ⟨fun hgeo B hB ↦ isGeodetic_induce_of_isBlock hgeo hB, fun hblock ↦ ⟨hG, fun a b ↦ ?_⟩⟩
  obtain ⟨p, hp⟩ := hG.exists_isGeodesic a b
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  by_contra hne
  obtain ⟨u, v, p', q', hp'sub, hq'sub, hc⟩ :=
    hp.isPath.exists_isCycle_of_ne hq.isPath (Ne.symm hne)
  let c := p'.append q'.reverse
  have hc2 : c.toSubgraph.coe.IsVertexConnected 2 := hc.isVertexConnected_two_toSubgraph
  have hle : c.toSubgraph.coe ≤ G.induce c.toSubgraph.verts :=
    fun _ _ hadj ↦ c.toSubgraph.adj_sub hadj
  have h2ind : (G.induce c.toSubgraph.verts).IsVertexConnected 2 := hc2.mono hle
  obtain ⟨_, hconnS, hcutS⟩ := isVertexConnected_two_iff.mp h2ind
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset_of_no_cut hconnS hcutS
  have hp'B : ∀ w ∈ p'.support, w ∈ B := fun w hw ↦
    hSB (c.mem_verts_toSubgraph.mpr ((Walk.mem_support_append_iff p' q'.reverse).mpr (.inl hw)))
  have hq'B : ∀ w ∈ q'.support, w ∈ B := fun w hw ↦
    hSB (c.mem_verts_toSubgraph.mpr
      ((Walk.mem_support_append_iff p' q'.reverse).mpr (.inr (by simpa using hw))))
  have huB : u ∈ B := hp'B u p'.start_mem_support
  have hvB : v ∈ B := hp'B v p'.end_mem_support
  let p'B : (G.induce B).Walk ⟨u, huB⟩ ⟨v, hvB⟩ := p'.induce B hp'B
  let q'B : (G.induce B).Walk ⟨u, huB⟩ ⟨v, hvB⟩ := q'.induce B hq'B
  have hdist : (G.induce B).dist ⟨u, huB⟩ ⟨v, hvB⟩ = G.dist u v := by
    apply le_antisymm
    · calc
        (G.induce B).dist ⟨u, huB⟩ ⟨v, hvB⟩ ≤ p'B.length := (G.induce B).dist_le p'B
        _ = p'.length := length_induce B p' hp'B
        _ = G.dist u v := hp.subwalk hp'sub
    · exact (Embedding.induce B).toHom.dist_le (hB.connected.preconnected ⟨u, huB⟩ ⟨v, hvB⟩)
  have hp'Bgeo : p'B.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hdist, length_induce]
    exact hp.subwalk hp'sub
  have hq'Bgeo : q'B.IsGeodesic := by
    rw [Walk.isGeodesic_iff, hdist, length_induce]
    exact hq.subwalk hq'sub
  have hB_eq : p'B = q'B := IsGeodetic.eq_of_isGeodesic (hblock B hB) hp'Bgeo hq'Bgeo
  have hp'q' : p' = q' :=
    (Walk.map_induce p' hp'B).symm.trans
      ((congrArg (Walk.map (Embedding.induce B).toHom) hB_eq).trans (Walk.map_induce q' hq'B))
  have hpos : 0 < p'.length := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hlen : c.length = p'.length + q'.length := by simp [c]
    have hpq_len : p'.length = q'.length := congrArg Walk.length hp'q'
    omega
  have hed_ne : p'.edges ≠ [] := by
    cases p' with
    | nil => simp at hpos
    | cons _ _ => simp
  let e := p'.edges.head hed_ne
  have hep : e ∈ p'.edges := List.head_mem hed_ne
  have heq : e ∈ q'.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse, ← hp'q']
    exact hep
  have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
  rw [Walk.edges_append, List.nodup_append'] at hnodup
  exact hnodup.2.2 hep heq

end Blocks

/-! ### 4. Claim 3 Counterexample and Sharp 2-Connected Repair -/

section ClaimThreeCounterexample

/-- Three triangles `{0, 1, 2}`, `{2, 3, 4}`, and `{4, 5, 6}` glued at the cut vertices `2` and
`4`, forming a connected geodetic graph with minimum degree `2` that refutes the unguarded
claim that every path with internal vertices of degree `2` and endpoints of degree at least `3`
in a geodetic graph is a geodesic when 2-connectivity is omitted. -/
def finSevenCounterexample : SimpleGraph (Fin 7) where
  Adj u v :=
    u ≠ v ∧
      ((u.val ≤ 2 ∧ v.val ≤ 2) ∨
       (2 ≤ u.val ∧ u.val ≤ 4 ∧ 2 ≤ v.val ∧ v.val ≤ 4) ∨
       (4 ≤ u.val ∧ 4 ≤ v.val))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ <;> tauto⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Explicit adjacency characterization for `finSevenCounterexample`. -/
theorem finSevenCounterexample_adj_iff (u v : Fin 7) :
    finSevenCounterexample.Adj u v ↔
      u ≠ v ∧
        ((u.val ≤ 2 ∧ v.val ≤ 2) ∨
         (2 ≤ u.val ∧ u.val ≤ 4 ∧ 2 ≤ v.val ∧ v.val ≤ 4) ∨
         (4 ≤ u.val ∧ 4 ≤ v.val)) :=
  Iff.rfl

/-- Decidability of adjacency for `finSevenCounterexample`. -/
instance instDecidableRelAdjFinSevenCounterexample :
    DecidableRel finSevenCounterexample.Adj :=
  fun u v ↦ decidable_of_iff' _ (finSevenCounterexample_adj_iff u v)

/-- `finSevenCounterexample` is connected. -/
theorem finSevenCounterexample_connected : finSevenCounterexample.Connected := by
  refine (connected_iff_exists_forall_reachable finSevenCounterexample).2 ⟨2, fun v ↦ ?_⟩
  have h24 : finSevenCounterexample.Adj 2 4 := by decide
  have hreach : ∀ w : Fin 7, w = 2 ∨ finSevenCounterexample.Adj 2 w ∨
      finSevenCounterexample.Adj 4 w := by decide
  rcases hreach v with rfl | h2v | h4v
  · exact Reachable.refl 2
  · exact h2v.reachable
  · exact h24.reachable.trans h4v.reachable

private lemma finSevenCounterexample_cycle_not_mem_leaf {x : Fin 7}
    {c : finSevenCounterexample.Walk x x} (hc : c.IsCycle) (hc4 : 4 ≤ c.length)
    {u : Fin 7} (a b : Fin 7) (hu : u ∈ c.support)
    (huniq : ∀ y, finSevenCounterexample.Adj u y → y = a ∨ y = b)
    (ha : ∀ y, finSevenCounterexample.Adj a y → y ≠ u → y = b) : False := by
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hc'len : 4 ≤ c'.length := (c.length_rotate u hu).symm ▸ hc4
  have hsnd := huniq _ (c'.adj_snd hc'.not_nil)
  have hpen := huniq _ (c'.adj_penultimate hc'.not_nil).symm
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  rcases hsnd with hs | hs <;> rcases hpen with hp | hp
  · exact hne (hs.trans hp.symm)
  · have h2adj : finSevenCounterexample.Adj a (c'.getVert 2) :=
      hs ▸ c'.adj_getVert_succ (i := 1) (by omega)
    have h2ne : c'.getVert 2 ≠ u := fun h2u ↦ by
      have := (hc'.getVert_endpoint_iff (i := 2) (by omega)).mp h2u
      omega
    have h2eq : c'.getVert 2 = c'.getVert (c'.length - 1) :=
      (ha _ h2adj h2ne).trans hp.symm
    have hinj := hc'.getVert_injOn (by simp; omega) (by simp; omega) h2eq
    omega
  · have hadj : finSevenCounterexample.Adj (c'.getVert (c'.length - 2)) a := by
      have h := c'.adj_getVert_succ (i := c'.length - 2) (by omega)
      rw [show c'.length - 2 + 1 = c'.length - 1 by omega] at h
      exact hp ▸ h
    have hne_u : c'.getVert (c'.length - 2) ≠ u := fun hu2 ↦ by
      have := (hc'.getVert_endpoint_iff (i := c'.length - 2) (by omega)).mp hu2
      omega
    have heq : c'.getVert (c'.length - 2) = c'.getVert 1 :=
      (ha _ hadj.symm hne_u).trans hs.symm
    have hinj := hc'.getVert_injOn (by simp; omega) (by simp; omega) heq
    omega
  · exact hne (hs.trans hp.symm)

private lemma finSevenCounterexample_cycle_length_eq_three {x : Fin 7}
    {c : finSevenCounterexample.Walk x x} (hc : c.IsCycle) : c.length = 3 := by
  by_contra hlen
  have hc4 : 4 ≤ c.length := by have := hc.three_le_length; omega
  by_cases h0 : (0 : Fin 7) ∈ c.support
  · exact finSevenCounterexample_cycle_not_mem_leaf hc hc4 1 2 h0 (by decide) (by decide)
  by_cases h1 : (1 : Fin 7) ∈ c.support
  · exact finSevenCounterexample_cycle_not_mem_leaf hc hc4 0 2 h1 (by decide) (by decide)
  by_cases h5 : (5 : Fin 7) ∈ c.support
  · exact finSevenCounterexample_cycle_not_mem_leaf hc hc4 6 4 h5 (by decide) (by decide)
  by_cases h6 : (6 : Fin 7) ∈ c.support
  · exact finSevenCounterexample_cycle_not_mem_leaf hc hc4 5 4 h6 (by decide) (by decide)
  have hsub : ∀ v ∈ c.support.tail, v ∈ ({2, 3, 4} : Finset (Fin 7)) := by
    intro v hv
    have hv' : v ∈ c.support := List.mem_of_mem_tail hv
    fin_cases v <;> simp_all
  have hcard : c.support.tail.length ≤ ({2, 3, 4} : Finset (Fin 7)).card := by
    rw [← List.toFinset_card_of_nodup hc.support_nodup]
    exact Finset.card_le_card fun v hv ↦ hsub v (List.mem_toFinset.mp hv)
  have hlen_tail : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]; omega
  have h3 : ({2, 3, 4} : Finset (Fin 7)).card = 3 := by decide
  omega

/-- `finSevenCounterexample` is geodetic. -/
theorem finSevenCounterexample_isGeodetic : finSevenCounterexample.IsGeodetic := by
  by_contra hnot
  obtain ⟨x, c, _, _, _, _, hc, heven, -, -⟩ :=
    (not_isGeodetic_iff_exists_evenCycle finSevenCounterexample_connected).mp hnot
  have h3 := finSevenCounterexample_cycle_length_eq_three hc
  rw [h3] at heven
  exact (by decide : ¬ Even 3) heven

/-- Every vertex of `finSevenCounterexample` has degree at least `2`, with `deg 2 = 4`,
`deg 4 = 4`, and `deg 3 = 2`. -/
theorem finSevenCounterexample_minDegree :
    (∀ v : Fin 7, 2 ≤ finSevenCounterexample.degree v) ∧
      finSevenCounterexample.degree 2 = 4 ∧
      finSevenCounterexample.degree 4 = 4 ∧
      finSevenCounterexample.degree 3 = 2 := by
  decide

/-- The path `2 → 3 → 4` in `finSevenCounterexample` has internal vertex `3` of degree `2` and
endpoints `2, 4` of degree `4 ≥ 3`, yet is not a geodesic because `dist 2 4 = 1 < 2`. -/
theorem finSevenCounterexample_path_not_isGeodesic :
    ∃ p : finSevenCounterexample.Walk 2 4,
      p.IsPath ∧ p.length = 2 ∧
        (∀ w ∈ p.support, w ≠ 2 → w ≠ 4 → finSevenCounterexample.degree w = 2) ∧
        ¬ p.IsGeodesic := by
  have h23 : finSevenCounterexample.Adj 2 3 := by decide
  have h34 : finSevenCounterexample.Adj 3 4 := by decide
  have h24 : finSevenCounterexample.Adj 2 4 := by decide
  refine ⟨Walk.cons h23 (Walk.cons h34 Walk.nil), ?_, rfl, ?_, ?_⟩
  · simp [Walk.isPath_def]
  · intro w hw hw2 hw4
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hw2 rfl).elim
    · decide
    · exact (hw4 rfl).elim
  · intro hgeo
    rw [Walk.isGeodesic_iff, dist_eq_one_iff_adj.mpr h24] at hgeo
    simp at hgeo

end ClaimThreeCounterexample

section RepairedClaimThree

private lemma neighborSet_internal_eq_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i : ℕ} (hi0 : 0 < i) (him : i < p.length)
    (hdeg : (G.neighborSet (p.getVert i)).encard = 2) :
    G.neighborSet (p.getVert i) = {p.getVert (i - 1), p.getVert (i + 1)} := by
  have hadj1 : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have h := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    exact h.symm
  have hadj2 : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ him
  have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h
    omega
  have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Set V) ⊆
      G.neighborSet (p.getVert i) := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hadj1
    · exact hadj2
  have hfin : (G.neighborSet (p.getVert i)).Finite :=
    Set.encard_lt_top_iff.mp (by rw [hdeg]; exact ENat.natCast_lt_top 2)
  have hcard : (G.neighborSet (p.getVert i)).encard ≤
      ({p.getVert (i - 1), p.getVert (i + 1)} : Set V).encard := by
    rw [hdeg, Set.encard_pair hne]
  exact (hfin.eq_of_subset_of_encard_le' hsub hcard).symm

private lemma mem_support_of_adj_internal {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {w z : V} (hw : w ∈ p.support) (hwu : w ≠ u) (hwv : w ≠ v) (hadj : G.Adj w z) :
    z ∈ p.support := by
  obtain ⟨i, rfl, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hwu (by subst h0; simp)
  have him : i < p.length := Nat.lt_of_le_of_ne hil fun hm ↦ hwv (by subst hm; simp)
  have hns := neighborSet_internal_eq_pair hp hi0 him (hpint _ hw hwu hwv)
  have hz : z ∈ G.neighborSet (p.getVert i) := hadj
  rw [hns] at hz
  rcases hz with rfl | rfl <;> exact Walk.getVert_mem_support _ _

private lemma adj_start_mem_internal_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {x : V} (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) (hux : G.Adj u x) :
    x = p.getVert 1 := by
  obtain ⟨i, rfl, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hxu (by subst h0; simp)
  have him : i < p.length := Nat.lt_of_le_of_ne hil fun hm ↦ hxv (by subst hm; simp)
  have hns := neighborSet_internal_eq_pair hp hi0 him (hpint _ hx hxu hxv)
  have hu_mem : u ∈ G.neighborSet (p.getVert i) := hux.symm
  rw [hns] at hu_mem
  rcases hu_mem with h | h
  · have hi1 : i - 1 = 0 := (hp.getVert_eq_start_iff (by omega)).mp h.symm
    have : i = 1 := by omega
    subst this; rfl
  · have : i + 1 = 0 := (hp.getVert_eq_start_iff (by omega)).mp h.symm
    omega

private lemma mem_support_end_or_of_walk_from_internal {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {w z : V} (hw : w ∈ p.support ∧ w ≠ u ∧ w ≠ v)
    (hz : ¬ (z ∈ p.support ∧ z ≠ u ∧ z ≠ v)) (r : G.Walk w z) :
    u ∈ r.support ∨ v ∈ r.support := by
  let S : Set V := {x | x ∈ p.support ∧ x ≠ u ∧ x ≠ v}
  obtain ⟨d, hd, h1, h2⟩ := r.exists_boundary_dart S hw hz
  have hmem : d.snd ∈ p.support := mem_support_of_adj_internal hp hpint h1.1 h1.2.1 h1.2.2 d.adj
  have hsupp : d.snd ∈ r.support := Walk.dart_snd_mem_support_of_mem_darts r hd
  by_cases hdu : d.snd = u
  · exact .inl (hdu ▸ hsupp)
  · by_cases hdv : d.snd = v
    · exact .inr (hdv ▸ hsupp)
    · exact (h2 ⟨hmem, hdu, hdv⟩).elim

private lemma length_eq_of_isPath_notMem_end {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {i : ℕ} (hi0 : 0 < i) (him : i < p.length) {s : G.Walk u (p.getVert i)}
    (hs : s.IsPath) (hv : v ∉ s.support) : s.length = i := by
  have hint : ∀ k, 0 < k → k ≤ s.length →
      s.getVert k ∈ p.support ∧ s.getVert k ≠ u ∧ s.getVert k ≠ v := by
    suffices ∀ n : ℕ, n < s.length →
        s.getVert (s.length - n) ∈ p.support ∧
          s.getVert (s.length - n) ≠ u ∧ s.getVert (s.length - n) ≠ v by
      intro k hk0 hks
      have hk := this (s.length - k) (by omega)
      rwa [show s.length - (s.length - k) = k by omega] at hk
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.sub_zero, s.getVert_length]
      refine ⟨p.getVert_mem_support i, ?_, ?_⟩
      · intro hu; have := (hp.getVert_eq_start_iff him.le).mp hu; omega
      · intro hveq; have := (hp.getVert_eq_end_iff him.le).mp hveq; omega
    | succ n ih =>
      intro hn
      obtain ⟨hwp, hwu, hwv⟩ := ih (by omega)
      have hadj : G.Adj (s.getVert (s.length - n)) (s.getVert (s.length - (n + 1))) := by
        have h := s.adj_getVert_succ (i := s.length - (n + 1)) (by omega)
        rw [show s.length - (n + 1) + 1 = s.length - n by omega] at h
        exact h.symm
      refine ⟨mem_support_of_adj_internal hp hpint hwp hwu hwv hadj, ?_, ?_⟩
      · intro hu
        have := (hs.getVert_eq_start_iff (i := s.length - (n + 1)) (by omega)).mp hu
        omega
      · intro hveq
        have hmem := s.getVert_mem_support (s.length - (n + 1))
        rw [hveq] at hmem
        exact hv hmem
  have hstep : ∀ k ≤ s.length, k ≤ p.length ∧ s.getVert k = p.getVert k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hks
      match k with
      | 0 => exact ⟨Nat.zero_le _, by simp⟩
      | 1 =>
        obtain ⟨h1p, h1u, h1v⟩ := hint 1 (by omega) hks
        have hadj : G.Adj u (s.getVert 1) := by simpa using s.adj_getVert_succ (i := 0) (by omega)
        exact ⟨by omega, adj_start_mem_internal_eq hp hpint h1p h1u h1v hadj⟩
      | t + 2 =>
        obtain ⟨ht_le, ht_eq⟩ := ih t (by omega) (by omega)
        obtain ⟨ht1_le, ht1_eq⟩ := ih (t + 1) (by omega) (by omega)
        obtain ⟨ht1p, ht1u, ht1v⟩ := hint (t + 1) (by omega) (by omega)
        have ht1_lt : t + 1 < p.length := by
          refine Nat.lt_of_le_of_ne ht1_le fun heq ↦ ht1v ?_
          rw [ht1_eq, heq, p.getVert_length]
        have hadj : G.Adj (p.getVert (t + 1)) (s.getVert (t + 2)) := by
          rw [← ht1_eq]
          exact s.adj_getVert_succ (i := t + 1) (by omega)
        have hns := neighborSet_internal_eq_pair hp (by omega) ht1_lt
          (hpint _ (ht1_eq ▸ ht1p) (ht1_eq ▸ ht1u) (ht1_eq ▸ ht1v))
        have hmem : s.getVert (t + 2) ∈ G.neighborSet (p.getVert (t + 1)) := hadj
        rw [hns] at hmem
        rcases hmem with hback | hfwd
        · have hcontra : s.getVert (t + 2) = s.getVert t := by simpa [ht_eq] using hback
          have := hs.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) hcontra
          omega
        · exact ⟨by omega, hfwd⟩
  obtain ⟨hsl, hseq⟩ := hstep s.length le_rfl
  rw [s.getVert_length] at hseq
  exact (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
    (by rw [Set.mem_ofPred_eq]; omega) hseq).symm

private lemma length_eq_sub_of_isPath_notMem_start {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {i : ℕ} (hi0 : 0 < i) (him : i < p.length) {s : G.Walk v (p.getVert i)}
    (hs : s.IsPath) (hu : u ∉ s.support) : s.length = p.length - i := by
  have hrev_int : ∀ w ∈ p.reverse.support, w ≠ v → w ≠ u → (G.neighborSet w).encard = 2 := by
    intro w hw hwv hwu
    rw [Walk.support_reverse, List.mem_reverse] at hw
    exact hpint w hw hwu hwv
  have hget : p.reverse.getVert (p.length - i) = p.getVert i := by
    rw [Walk.getVert_reverse, show p.length - (p.length - i) = i by omega]
  have hlen := length_eq_of_isPath_notMem_end hp.reverse hrev_int (i := p.length - i)
    (by simp; omega) (by simp; omega) (s := s.copy rfl hget.symm)
    (by simpa using hs) (by simpa using hu)
  simpa using hlen

private lemma dist_internal_ge_of_abs_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {z : V} (hz : ¬ (z ∈ p.support ∧ z ≠ u ∧ z ≠ v)) {i : ℕ} (hi0 : 0 < i) (him : i < p.length)
    (hg : 2 * (i : ℤ) - (p.length : ℤ) = (G.dist v z : ℤ) - (G.dist u z : ℤ)) :
    i + G.dist u z ≤ G.dist (p.getVert i) z := by
  classical
  have htri1 : G.dist v z ≤ G.dist v u + G.dist u z := hconn.dist_triangle
  have htri2 : G.dist u z ≤ G.dist u v + G.dist v z := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (u := v) (v := u)] at htri1
  have hi_le : i ≤ (p.length - i) + G.dist u v := by omega
  have hmi_le : p.length - i ≤ i + G.dist u v := by omega
  obtain ⟨r, hr, hrl⟩ := hconn.exists_path_of_dist (p.getVert i) z
  rw [← hrl]
  have hw_int : p.getVert i ∈ p.support ∧ p.getVert i ≠ u ∧ p.getVert i ≠ v := by
    refine ⟨p.getVert_mem_support i, ?_, ?_⟩
    · intro hu; have := (hp.getVert_eq_start_iff him.le).mp hu; omega
    · intro hv; have := (hp.getVert_eq_end_iff him.le).mp hv; omega
  rcases mem_support_end_or_of_walk_from_internal hp hpint hw_int hz r with hu_r | hv_r
  · let r₁ : G.Walk u (p.getVert i) := (r.takeUntil u hu_r).reverse
    let r₂ : G.Walk u z := r.dropUntil u hu_r
    have hr_spec : r.length = r₁.length + r₂.length := by
      dsimp [r₁, r₂]
      rw [Walk.length_reverse, ← Walk.length_append, r.take_spec hu_r]
    by_cases hv_r₁ : v ∈ r₁.support
    · have hv_tu : v ∈ (r.takeUntil u hu_r).support := by simpa [r₁] using hv_r₁
      let r₁' : G.Walk v (p.getVert i) := ((r.takeUntil u hu_r).takeUntil v hv_tu).reverse
      have huv : u ≠ v := fun heq ↦ by
        subst heq
        have hp0 : p.length = 0 := by simpa using hp
        omega
      have hu_not : u ∉ r₁'.support := by
        simpa [r₁'] using Walk.endpoint_notMem_support_takeUntil (hr.takeUntil hu_r) hv_tu huv
      have hr₁'_len : r₁'.length = p.length - i :=
        length_eq_sub_of_isPath_notMem_start hp hpint hi0 him
          ((hr.takeUntil hu_r).takeUntil hv_tu).reverse hu_not
      let rmid : G.Walk v u := (r.takeUntil u hu_r).dropUntil v hv_tu
      have htu_spec : (r.takeUntil u hu_r).length = r₁'.length + rmid.length := by
        dsimp [r₁', rmid]
        rw [Walk.length_reverse, ← Walk.length_append, (r.takeUntil u hu_r).take_spec hv_tu]
      have hmid_le : G.dist u v ≤ rmid.length := by
        rw [SimpleGraph.dist_comm (u := u) (v := v)]
        exact G.dist_le rmid
      have hr₂_le : G.dist u z ≤ r₂.length := G.dist_le r₂
      have hr₁_len : r₁.length = (r.takeUntil u hu_r).length := by simp [r₁]
      omega
    · have hr₁_len : r₁.length = i :=
        length_eq_of_isPath_notMem_end hp hpint hi0 him (hr.takeUntil hu_r).reverse hv_r₁
      have hr₂_le : G.dist u z ≤ r₂.length := G.dist_le r₂
      omega
  · let r₁ : G.Walk v (p.getVert i) := (r.takeUntil v hv_r).reverse
    let r₂ : G.Walk v z := r.dropUntil v hv_r
    have hr_spec : r.length = r₁.length + r₂.length := by
      dsimp [r₁, r₂]
      rw [Walk.length_reverse, ← Walk.length_append, r.take_spec hv_r]
    by_cases hu_r₁ : u ∈ r₁.support
    · have hu_tu : u ∈ (r.takeUntil v hv_r).support := by simpa [r₁] using hu_r₁
      let r₁' : G.Walk u (p.getVert i) := ((r.takeUntil v hv_r).takeUntil u hu_tu).reverse
      have hvu : v ≠ u := fun heq ↦ by
        subst heq
        have hp0 : p.length = 0 := by simpa using hp
        omega
      have hv_not : v ∉ r₁'.support := by
        simpa [r₁'] using Walk.endpoint_notMem_support_takeUntil (hr.takeUntil hv_r) hu_tu hvu
      have hr₁'_len : r₁'.length = i :=
        length_eq_of_isPath_notMem_end hp hpint hi0 him
          ((hr.takeUntil hv_r).takeUntil hu_tu).reverse hv_not
      let rmid : G.Walk u v := (r.takeUntil v hv_r).dropUntil u hu_tu
      have htu_spec : (r.takeUntil v hv_r).length = r₁'.length + rmid.length := by
        dsimp [r₁', rmid]
        rw [Walk.length_reverse, ← Walk.length_append, (r.takeUntil v hv_r).take_spec hu_tu]
      have hmid_le : G.dist u v ≤ rmid.length := G.dist_le rmid
      have hr₂_le : G.dist v z ≤ r₂.length := G.dist_le r₂
      have hr₁_len : r₁.length = (r.takeUntil v hv_r).length := by simp [r₁]
      omega
    · have hr₁_len : r₁.length = p.length - i :=
        length_eq_sub_of_isPath_notMem_start hp hpint hi0 him (hr.takeUntil hv_r).reverse hu_r₁
      have hr₂_le : G.dist v z ≤ r₂.length := G.dist_le r₂
      omega

private lemma false_of_exists_two_mul_sub_eq {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    {z : V} (hz : ¬ (z ∈ p.support ∧ z ≠ u ∧ z ≠ v)) {i : ℕ} (hi0 : 0 < i) (him : i < p.length)
    (hg : 2 * (i : ℤ) - (p.length : ℤ) = (G.dist v z : ℤ) - (G.dist u z : ℤ)) : False := by
  have hge := dist_internal_ge_of_abs_le hgeo.connected hp hpint hz hi0 him hg
  let w₁ : G.Walk (p.getVert i) z :=
    (p.take i).reverse.append (hgeo.connected.geodesicWalk u z)
  let w₂ : G.Walk (p.getVert i) z :=
    ((p.drop i).copy rfl rfl).append (hgeo.connected.geodesicWalk v z)
  have hw₁_len : w₁.length = i + G.dist u z := by
    simp [w₁, Walk.take_length, Nat.min_eq_left him.le]
  have hw₂_len : w₂.length = (p.length - i) + G.dist v z := by
    simp [w₂]
  have hlen_eq : w₁.length = w₂.length := by omega
  have hw₁_geo : w₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff]
    exact le_antisymm (by rw [hw₁_len]; exact hge) (by simpa [hw₁_len] using G.dist_le w₁)
  have hw₂_geo : w₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, ← hlen_eq]
    exact hw₁_geo
  have hweq : w₁ = w₂ := IsGeodetic.eq_of_isGeodesic hgeo hw₁_geo hw₂_geo
  have hvert1 := congrArg (fun r : G.Walk (p.getVert i) z ↦ r.getVert 1) hweq
  have hv1 : w₁.getVert 1 = p.getVert (i - 1) := by
    simp only [w₁, Walk.getVert_append, Walk.length_reverse, Walk.take_length,
      Nat.min_eq_left him.le]
    by_cases h1 : 1 < i
    · simp only [h1, ↓reduceIte, Walk.getVert_reverse, Walk.take_length,
        Nat.min_eq_left him.le]
      rw [Walk.take_getVert]
      exact congrArg p.getVert (by omega)
    · have hi1 : i = 1 := by omega
      subst hi1
      simp
  have hv2 : w₂.getVert 1 = p.getVert (i + 1) := by
    simp only [w₂, Walk.getVert_append, Walk.length_copy, Walk.drop_length, Walk.getVert_copy]
    by_cases h2 : 1 < p.length - i
    · simp [h2, Walk.drop_getVert]
    · have hip : i + 1 = p.length := by omega
      simp [h2, show 1 - (p.length - i) = 0 by omega, hip]
  rw [hv1, hv2] at hvert1
  have hinj := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
    (by rw [Set.mem_ofPred_eq]; omega) hvert1
  omega

private lemma exists_adj_out_of_internal_eq_dist {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hqm : G.dist u v < p.length)
    (hpu : 3 ≤ (G.neighborSet u).encard)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2)
    (hpar : ∀ z, ¬ (z ∈ p.support ∧ z ≠ u ∧ z ≠ v) →
      ((G.dist v z : ℤ) - (G.dist u z : ℤ) - (G.dist u v : ℤ)) % 2 = 0) :
    ∃ a, G.Adj u a ∧ ¬ (a ∈ p.support ∧ a ≠ u ∧ a ≠ v) ∧
      (G.dist v a : ℤ) - (G.dist u a : ℤ) = G.dist u v := by
  let S : Set V := {w | w ∈ p.support ∧ w ≠ u ∧ w ≠ v}
  have hinter : G.neighborSet u ∩ S ⊆ {p.getVert 1} := by
    intro x ⟨hx_adj, hx_supp, hxu, hxv⟩
    exact adj_start_mem_internal_eq hp hpint hx_supp hxu hxv hx_adj
  have hinter_card : (G.neighborSet u ∩ S).encard ≤ 1 :=
    (Set.encard_le_encard hinter).trans (by simp)
  have hdiff_card : (2 : ℕ∞) ≤ (G.neighborSet u \ S).encard := by
    have hsplit : G.neighborSet u \ S ∪ (G.neighborSet u ∩ S) = G.neighborSet u := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hunion := Set.encard_union_le (G.neighborSet u \ S) (G.neighborSet u ∩ S)
    rw [hsplit] at hunion
    have h3 : (3 : ℕ∞) ≤ (G.neighborSet u \ S).encard + 1 :=
      hpu.trans (hunion.trans (add_le_add le_rfl hinter_card))
    have : (2 : ℕ∞) + 1 = 3 := by norm_num
    rw [← this] at h3
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h3
  have h1lt : 1 < (G.neighborSet u \ S).encard :=
    lt_of_lt_of_le (by norm_num) hdiff_card
  obtain ⟨a₁, a₂, ⟨ha₁u, ha₁S⟩, ⟨ha₂u, ha₂S⟩, ha₁₂⟩ := Set.one_lt_encard_iff.mp h1lt
  have hqpos : 0 < G.dist u v := hgeo.connected.pos_dist_of_ne fun heq ↦ by
    subst heq
    have h0 : p.length = 0 := by simpa using hp
    omega
  have hcase (a : V) (hau : G.Adj u a) (haS : a ∉ S) :
      (G.dist v a : ℤ) - (G.dist u a : ℤ) = G.dist u v ∨ G.dist v a = G.dist u v - 1 := by
    have hda : G.dist u a = 1 := dist_eq_one_iff_adj.mpr hau
    have hle1 : G.dist v a ≤ G.dist u v + 1 := by
      have := hgeo.connected.dist_triangle (u := v) (v := u) (w := a)
      rw [SimpleGraph.dist_comm (u := v) (v := u), hda] at this
      exact this
    have hle2 : G.dist u v ≤ G.dist v a + 1 := by
      have := hgeo.connected.dist_triangle (u := u) (v := a) (w := v)
      rw [hda, SimpleGraph.dist_comm (u := a) (v := v)] at this
      omega
    have hpz := hpar a haS
    rw [hda] at hpz ⊢
    omega
  rcases hcase a₁ ha₁u ha₁S with ha₁ | ha₁
  · exact ⟨a₁, ha₁u, ha₁S, ha₁⟩
  rcases hcase a₂ ha₂u ha₂S with ha₂ | ha₂
  · exact ⟨a₂, ha₂u, ha₂S, ha₂⟩
  exfalso
  let w₁ : G.Walk v u := (hgeo.connected.geodesicWalk v a₁).concat ha₁u.symm
  let w₂ : G.Walk v u := (hgeo.connected.geodesicWalk v a₂).concat ha₂u.symm
  have hw₁_geo : w₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_concat, hgeo.connected.geodesicWalk_length, ha₁,
      SimpleGraph.dist_comm (u := v) (v := u)]
    omega
  have hw₂_geo : w₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_concat, hgeo.connected.geodesicWalk_length, ha₂,
      SimpleGraph.dist_comm (u := v) (v := u)]
    omega
  have hweq := IsGeodetic.eq_of_isGeodesic hgeo hw₁_geo hw₂_geo
  have hpen := congrArg Walk.penultimate hweq
  exact ha₁₂ (by simpa [w₁, w₂] using hpen)

/-- **Sharp 2-connected Stemple--Watkins theorem**: in a 2-vertex-connected geodetic graph `G`,
any simple path `p` from a vertex `u` of degree at least `3` to a vertex `v` whose internal
vertices all have degree `2` is a geodesic (in particular, this holds when both endpoints `u` and
`v` have degree at least `3`). -/
theorem isGeodetic_of_isVertexConnected_two_of_deg_two {V : Type*} {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic) {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hpu : 3 ≤ (G.neighborSet u).encard)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → (G.neighborSet w).encard = 2) :
    p.IsGeodesic := by
  classical
  by_cases huv : u = v
  · subst huv
    have h0 : p.length = 0 := by simpa using hp
    rw [Walk.isGeodesic_iff, h0, G.dist_self]
  by_contra hnot
  have hqm : G.dist u v < p.length :=
    lt_of_le_of_ne (G.dist_le p) fun h ↦ hnot (Walk.isGeodesic_iff.mpr h.symm)
  have hqpos : 0 < G.dist u v := hgeo.connected.pos_dist_of_ne huv
  let S : Set V := {w | w ∈ p.support ∧ w ≠ u ∧ w ≠ v}
  have huS : u ∉ S := fun h ↦ h.2.1 rfl
  have hvS : v ∉ S := fun h ↦ h.2.2 rfl
  have hm_par : p.length % 2 ≠ G.dist u v % 2 := by
    intro hpar
    let i := (p.length + G.dist u v) / 2
    have hi0 : 0 < i := by omega
    have him : i < p.length := by omega
    have hg : 2 * (i : ℤ) - (p.length : ℤ) = (G.dist v u : ℤ) - (G.dist u u : ℤ) := by
      rw [SimpleGraph.dist_comm (u := v) (v := u), G.dist_self]
      omega
    exact false_of_exists_two_mul_sub_eq hgeo hp hpint huS hi0 him hg
  have hpar : ∀ z, z ∉ S →
      ((G.dist v z : ℤ) - (G.dist u z : ℤ) - (G.dist u v : ℤ)) % 2 = 0 := by
    intro z hzS
    by_contra hodd
    let g : ℤ := (G.dist v z : ℤ) - (G.dist u z : ℤ)
    have htri1 : G.dist v z ≤ G.dist v u + G.dist u z := hgeo.connected.dist_triangle
    have htri2 : G.dist u z ≤ G.dist u v + G.dist v z := hgeo.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := v) (v := u)] at htri1
    have hmod : (p.length + g) % 2 = 0 := by omega
    let i : ℕ := ((p.length : ℤ) + g).toNat / 2
    have hi_ge : 2 ≤ (p.length : ℤ) + g := by omega
    have hi_lt : (p.length : ℤ) + g < 2 * (p.length : ℤ) := by omega
    have hi0 : 0 < i := by omega
    have him : i < p.length := by omega
    have hg : 2 * (i : ℤ) - (p.length : ℤ) = g := by omega
    exact false_of_exists_two_mul_sub_eq hgeo hp hpint hzS hi0 him hg
  obtain ⟨a, hau, haS, ha_eq⟩ :=
    exists_adj_out_of_internal_eq_dist hgeo hp hqm hpu hpint hpar
  have hau_ne : a ≠ u := hau.ne'
  obtain ⟨w, hw_no_u⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable a v)
    (s := {u}) (by simp) (by simp [hau_ne]) (by simp [Ne.symm huv])
  let w' : G.Walk a v := w.takeUntil v w.end_mem_support
  have hw'_no_u : u ∉ w'.support := fun huw' ↦
    hw_no_u u (w.support_takeUntil_subset_support w.end_mem_support huw') rfl
  have hw'_no_S : ∀ z ∈ w'.support, z ∉ S := by
    intro y hyw' hyS
    have hyw'_ne : y ≠ v := fun hyv ↦ hvS (hyv ▸ hyS)
    have hyw : y ∈ (w.takeUntil v w.end_mem_support).support := hyw'
    rcases mem_support_end_or_of_walk_from_internal hp hpint hyS haS
        (w'.takeUntil y hyw').reverse with hu_sub | hv_sub
    · rw [Walk.support_reverse, List.mem_reverse] at hu_sub
      exact hw'_no_u (w'.support_takeUntil_subset_support hyw' hu_sub)
    · rw [Walk.support_reverse, List.mem_reverse] at hv_sub
      have hv_not := Walk.notMem_support_takeUntil_support_takeUntil_subset hyw'_ne
        w.end_mem_support hyw
      rw [← Walk.takeUntil_takeUntil w w.end_mem_support hyw] at hv_not
      exact hv_not hv_sub
  let R : Set V := {z | z ∉ S ∧ (G.dist v z : ℤ) - (G.dist u z : ℤ) = G.dist u v}
  have haR : a ∈ R := ⟨haS, ha_eq⟩
  have hvR : v ∉ R := by
    intro ⟨_, hveq⟩
    rw [G.dist_self] at hveq
    omega
  obtain ⟨d, hd_darts, hz₁R, hz₂R⟩ := w'.exists_boundary_dart R haR hvR
  let z₁ := d.fst
  let z₂ := d.snd
  have hz₁_supp : z₁ ∈ w'.support := Walk.dart_fst_mem_support_of_mem_darts w' hd_darts
  have hz₂_supp : z₂ ∈ w'.support := Walk.dart_snd_mem_support_of_mem_darts w' hd_darts
  have hz₁_ne_u : z₁ ≠ u := fun h ↦ hw'_no_u (h ▸ hz₁_supp)
  have hz₂_notS : z₂ ∉ S := hw'_no_S z₂ hz₂_supp
  have hz₂_par := hpar z₂ hz₂_notS
  have hz₂_ne : (G.dist v z₂ : ℤ) - (G.dist u z₂ : ℤ) ≠ G.dist u v :=
    fun h ↦ hz₂R ⟨hz₂_notS, h⟩
  have hdv_diff : G.dist v z₁ ≤ G.dist v z₂ + 1 ∧ G.dist v z₂ ≤ G.dist v z₁ + 1 := by
    have h1 : G.dist z₁ z₂ = 1 := dist_eq_one_iff_adj.mpr d.adj
    have t1 : G.dist v z₁ ≤ G.dist v z₂ + G.dist z₂ z₁ := hgeo.connected.dist_triangle
    have t2 : G.dist v z₂ ≤ G.dist v z₁ + G.dist z₁ z₂ := hgeo.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := z₂) (v := z₁), h1] at t1
    rw [h1] at t2
    exact ⟨t1, t2⟩
  have hdu_diff : G.dist u z₁ ≤ G.dist u z₂ + 1 ∧ G.dist u z₂ ≤ G.dist u z₁ + 1 := by
    have h1 : G.dist z₁ z₂ = 1 := dist_eq_one_iff_adj.mpr d.adj
    have t1 : G.dist u z₁ ≤ G.dist u z₂ + G.dist z₂ z₁ := hgeo.connected.dist_triangle
    have t2 : G.dist u z₂ ≤ G.dist u z₁ + G.dist z₁ z₂ := hgeo.connected.dist_triangle
    rw [SimpleGraph.dist_comm (u := z₂) (v := z₁), h1] at t1
    rw [h1] at t2
    exact ⟨t1, t2⟩
  have htri_z₂ : (G.dist v z₂ : ℤ) - (G.dist u z₂ : ℤ) ≤ G.dist u v := by
    have := hgeo.connected.dist_triangle (u := v) (v := u) (w := z₂)
    rw [SimpleGraph.dist_comm (u := v) (v := u)] at this
    omega
  have hz₁_eq : (G.dist v z₁ : ℤ) - (G.dist u z₁ : ℤ) = G.dist u v := hz₁R.2
  have hv_step : G.dist v z₁ = G.dist v z₂ + 1 := by omega
  have hu_step : G.dist u z₂ = G.dist u z₁ + 1 := by omega
  let geo₁ : G.Walk z₁ v := Walk.cons d.adj (hgeo.connected.geodesicWalk z₂ v)
  let geo₂ : G.Walk z₁ v :=
    (hgeo.connected.geodesicWalk z₁ u).append (hgeo.connected.geodesicWalk u v)
  have hgeo₁ : geo₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_cons, hgeo.connected.geodesicWalk_length,
      SimpleGraph.dist_comm (u := z₂) (v := v), SimpleGraph.dist_comm (u := z₁) (v := v), hv_step]
  have hgeo₂ : geo₂.IsGeodesic := by
    rw [Walk.isGeodesic_iff, Walk.length_append, hgeo.connected.geodesicWalk_length,
      hgeo.connected.geodesicWalk_length, SimpleGraph.dist_comm (u := z₁) (v := u),
      SimpleGraph.dist_comm (u := z₁) (v := v)]
    omega
  have hgeoeq := IsGeodetic.eq_of_isGeodesic hgeo hgeo₁ hgeo₂
  have hu_in_geo₂ : u ∈ geo₂.support :=
    (Walk.mem_support_append_iff _ _).mpr (.inr (Walk.start_mem_support _))
  have hu_in_geo₁ : u ∈ geo₁.support := hgeoeq ▸ hu_in_geo₂
  rw [Walk.support_cons, List.mem_cons] at hu_in_geo₁
  rcases hu_in_geo₁ with hu_eq | hu_sub
  · exact hz₁_ne_u hu_eq.symm
  · let q := hgeo.connected.geodesicWalk z₂ v
    have hq_spec : (q.takeUntil u hu_sub).append (q.dropUntil u hu_sub) = q :=
      q.take_spec hu_sub
    have hq_len := congrArg Walk.length hq_spec
    rw [Walk.length_append, hgeo.connected.geodesicWalk_length] at hq_len
    have hle1 : G.dist z₂ u ≤ (q.takeUntil u hu_sub).length := G.dist_le _
    have hle2 : G.dist u v ≤ (q.dropUntil u hu_sub).length := G.dist_le _
    rw [SimpleGraph.dist_comm (u := z₂) (v := u)] at hle1
    rw [SimpleGraph.dist_comm (u := z₂) (v := v)] at hq_len
    omega

/-- **Degree-form 2-connected Stemple--Watkins theorem**: specialization of
`isGeodetic_of_isVertexConnected_two_of_deg_two` using `SimpleGraph.degree` on locally finite
graphs. -/
theorem isGeodetic_of_isVertexConnected_two_of_degree_eq_two {V : Type*} {G : SimpleGraph V}
    [∀ x, Fintype (G.neighborSet x)] (h2 : G.IsVertexConnected 2) (hgeo : G.IsGeodetic)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hpu : 3 ≤ G.degree u)
    (hpint : ∀ w ∈ p.support, w ≠ u → w ≠ v → G.degree w = 2) : p.IsGeodesic := by
  refine isGeodetic_of_isVertexConnected_two_of_deg_two h2 hgeo hp ?_ fun w hw hwu hwv ↦ ?_
  · rw [G.encard_neighborSet u]; exact_mod_cast hpu
  · rw [G.encard_neighborSet w]; exact_mod_cast hpint w hw hwu hwv

end RepairedClaimThree

/-! ### 5. Vertical-Edge Spanning Trees (Section 3) -/

section VerticalGraph

/-- The **`v`-vertical subgraph** of `G`, retaining the edges `x ~ y` of `G` whose endpoints lie
at consecutive distances from the root `v` (`|G.dist v x - G.dist v y| = 1`). -/
def verticalGraph {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (G.dist v x + 1 = G.dist v y ∨ G.dist v y + 1 = G.dist v x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- Definitional expansion of `verticalGraph`. -/
theorem verticalGraph_def {V : Type*} (G : SimpleGraph V) (v : V) :
    verticalGraph G v =
      { Adj := fun x y ↦ G.Adj x y ∧ (G.dist v x + 1 = G.dist v y ∨ G.dist v y + 1 = G.dist v x)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.irrefl h.1⟩ } :=
  rfl

/-- Adjacency characterization in `verticalGraph G v`. -/
@[simp, grind =]
theorem verticalGraph_adj {V : Type*} (G : SimpleGraph V) (v x y : V) :
    (verticalGraph G v).Adj x y ↔
      G.Adj x y ∧ (G.dist v x + 1 = G.dist v y ∨ G.dist v y + 1 = G.dist v x) :=
  Iff.rfl

/-- Every `v`-vertical subgraph is a spanning subgraph of `G`. -/
theorem verticalGraph_le {V : Type*} (G : SimpleGraph V) (v : V) : verticalGraph G v ≤ G :=
  fun _ _ h ↦ h.1

private lemma geodesic_mem_edgeSet_verticalGraph {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsGeodesic) :
    ∀ e ∈ p.edges, e ∈ (verticalGraph G u).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨i, hi, he_eq⟩ := (Walk.mk_mem_edges_iff_exists p).mp he
    have hxy : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
    have hdi : G.dist u (p.getVert i) = i := by
      simpa using hp.dist_getVert (Nat.zero_le i) hi.le
    have hdi1 : G.dist u (p.getVert (i + 1)) = i + 1 := by
      simpa using hp.dist_getVert (Nat.zero_le (i + 1)) hi
    have hadj : (verticalGraph G u).Adj (p.getVert i) (p.getVert (i + 1)) :=
      ⟨hxy, Or.inl (by omega)⟩
    rw [← he_eq, mem_edgeSet]
    exact hadj

/-- **Vertical-tree characterization of geodetic graphs**: on a nonempty vertex type `V`, a graph
`G` is geodetic if and only if for every vertex `v : V`, the `v`-vertical edges form a spanning
tree of `G`. -/
theorem isGeodetic_iff_forall_verticalGraph_isTree {V : Type*} [Nonempty V]
    (G : SimpleGraph V) :
    G.IsGeodetic ↔ ∀ v : V, (verticalGraph G v).IsTree := by
  constructor
  · intro hgeo v
    refine ⟨?_, ?_⟩
    · refine (connected_iff_exists_forall_reachable (verticalGraph G v)).2 ⟨v, fun w ↦ ?_⟩
      let p : G.Walk v w := hgeo.connected.geodesicWalk v w
      have hp : p.IsGeodesic := hgeo.connected.isGeodesic_geodesicWalk v w
      exact ⟨p.transfer (verticalGraph G v) (geodesic_mem_edgeSet_verticalGraph hp)⟩
    · refine isAcyclic_of_forall_adj_le_eq (fun x ↦ G.dist v x) fun x u w hxu hxw hu hx ↦ ?_
      have hxu' : G.dist v u + 1 = G.dist v x := by
        rcases hxu.2 with h | h <;> omega
      have hxw' : G.dist v w + 1 = G.dist v x := by
        rcases hxw.2 with h | h <;> omega
      let pu : G.Walk v x := (hgeo.connected.geodesicWalk v u).concat hxu.1.symm
      let pw : G.Walk v x := (hgeo.connected.geodesicWalk v w).concat hxw.1.symm
      have hpu : pu.IsGeodesic := by
        rw [Walk.isGeodesic_iff, Walk.length_concat, hgeo.connected.geodesicWalk_length, hxu']
      have hpw : pw.IsGeodesic := by
        rw [Walk.isGeodesic_iff, Walk.length_concat, hgeo.connected.geodesicWalk_length, hxw']
      have hpeq := IsGeodetic.eq_of_isGeodesic hgeo hpu hpw
      have hpen := congrArg Walk.penultimate hpeq
      simpa [pu, pw] using hpen
  · intro htree
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hconn : G.Connected := (htree v₀).connected.mono (verticalGraph_le G v₀)
    refine ⟨hconn, fun u v ↦ ?_⟩
    obtain ⟨p, hp⟩ := hconn.exists_isGeodesic u v
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    let p' : (verticalGraph G u).Walk u v :=
      p.transfer (verticalGraph G u) (geodesic_mem_edgeSet_verticalGraph hp)
    let q' : (verticalGraph G u).Walk u v :=
      q.transfer (verticalGraph G u) (geodesic_mem_edgeSet_verticalGraph hq)
    have hp'_path : p'.IsPath := hp.isPath.transfer _
    have hq'_path : q'.IsPath := hq.isPath.transfer _
    have hsub : p' = q' :=
      congrArg Subtype.val (((htree u).isAcyclic.subsingleton_path u v).elim
        ⟨p', hp'_path⟩ ⟨q', hq'_path⟩)
    apply Walk.ext_support
    have hsupp := congrArg Walk.support hsub
    simpa [p', q', Walk.support_transfer] using hsupp.symm

end VerticalGraph

/-! ### 6. Discussion Remarks (Section 4) -/

section Discussion

/-- In any simple graph with finite diameter (`G.ediam ≠ ⊤`), half the girth is at most the
diameter: `G.girth / 2 ≤ G.diam`. -/
theorem girth_div_two_le_diam {V : Type*} {G : SimpleGraph V} (hG : G.ediam ≠ ⊤) :
    G.girth / 2 ≤ G.diam := by
  have h := SimpleGraph.girth_le_two_mul_diam_add_one hG
  omega

/-- If `c` is an even cycle in a geodetic graph `G` and `u, v` are antipodal vertices on `c`
(`dist_c(u, v) = c.length / 2`), then the unique `u, v`-geodesic `p` is not contained in `c`. -/
theorem antipodal_geodesic_not_subsubgraph_evenCycle {V : Type*} {G : SimpleGraph V}
    (hgeo : G.IsGeodetic) {x : V} {c : G.Walk x x} (hc : c.IsCycle) (heven : Even c.length)
    {u v : V} (hu : u ∈ c.support) (hv : v ∈ c.support)
    (hant : (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
      ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ = c.length / 2)
    {p : G.Walk u v} (hp : p.IsGeodesic) : ¬ p.toSubgraph ≤ c.toSubgraph := by
  intro hle
  have h1 : (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
      ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ ≤ G.dist u v := by
    simpa [Walk.isGeodesic_iff.mp hp] using dist_toSubgraph_coe_le_of_toSubgraph_le c hle
  have h2 : G.dist u v ≤ (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
      ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ :=
    dist_le_dist_toSubgraph_coe c hu hv
  have hdist : (c.toSubgraph.coe).dist ⟨u, c.mem_verts_toSubgraph.mpr hu⟩
      ⟨v, c.mem_verts_toSubgraph.mpr hv⟩ = G.dist u v := le_antisymm h1 h2
  obtain ⟨k, hk⟩ := heven
  have h2mul : 2 * G.dist u v = c.length := by
    rw [← hdist, hant]; omega
  exact ((not_isGeodetic_iff_exists_evenCycle hgeo.connected).mpr
    ⟨x, c, u, v, hu, hv, hc, ⟨k, hk⟩, hdist, h2mul⟩) hgeo

end Discussion

end Papers.arxiv_2208_06324

end
