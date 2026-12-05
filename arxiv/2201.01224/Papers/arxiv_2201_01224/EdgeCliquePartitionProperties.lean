module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01224.EdgeCliquePartition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Edge Clique Partition Properties: Example, Complete Graphs, Degrees, and Trees

This module formalizes the worked example and structural properties of edge clique partitions
(ECPs), graph content `C(G)`, and vertex/maximum clique degrees `m_v(P)` and `m_G(P)` on complete
graphs, general finite graphs, and trees, proved under standard Lean axioms.

## Main declarations

* **Concrete `5`-vertex content decomposition**: `ex1EdgeFinset`, `ex1EdgeFinset_def`,
  `ex1Graph`, `ex1Graph_def`, `ex1Graph_adj`, `instDecidableRelEx1GraphAdj`, `ex1ECP`,
  `ex1ECP_def`, `isEdgeCliquePartition_ex1ECP`, `edgeCliqueContent_ex1Graph`,
  `isContentDecomp_ex1ECP`, `ecpCliqueDegree_ex1ECP`, `maxEcpCliqueDegree_ex1ECP`.
* **Complete graphs, degree bounds, and trees**: `trivialTopECP`, `trivialTopECP_def`,
  `isEdgeCliquePartition_trivialTopECP`, `ecpCliqueDegree_trivialTopECP`,
  `maxEcpCliqueDegree_trivialTopECP`, `edgeCliqueContent_top`, `isContentDecomp_trivialTopECP`,
  `connected_isEdgeCliquePartition_singleton_edgeFinset_iff`,
  `connected_exists_isEdgeCliquePartition_card_eq_one_iff`,
  `IsEdgeCliquePartition.ecpCliqueDegree_le_degree`,
  `IsEdgeCliquePartition.maxEcpCliqueDegree_le_maxDegree`, `ecpCliqueDegree_singleEdgeECP`,
  `maxEcpCliqueDegree_singleEdgeECP`, `isTree_isEdgeCliquePartition_iff`,
  `isTree_isContentDecomp_singleEdgeECP`, `isTree_edgeCliqueContent_eq_card_edgeFinset`,
  `isTree_maxEcpCliqueDegree_eq_maxDegree`.

## Source correspondence

Corresponds to Section 2 (`main.tex:119-177`) of Domingos M. Cardoso, Inês Serôdio Costa, and
Rui Duarte, *Sharp bounds on the least eigenvalue of a graph determined from edge clique
partitions* (`arXiv:2201.01224`):
* Example 2.3 (, , `main.tex:119-172`): `ex1EdgeFinset`,
  `ex1Graph`, `ex1ECP`, `isEdgeCliquePartition_ex1ECP`, `edgeCliqueContent_ex1Graph`,
  `isContentDecomp_ex1ECP`, `ecpCliqueDegree_ex1ECP`, `maxEcpCliqueDegree_ex1ECP`.
* Unlabelled Section 2 remark (`main.tex:174-177`):
  - Complete graphs $K_n$: `trivialTopECP`, `isEdgeCliquePartition_trivialTopECP`,
    `ecpCliqueDegree_trivialTopECP`, `maxEcpCliqueDegree_trivialTopECP`, `edgeCliqueContent_top`,
    `isContentDecomp_trivialTopECP`, `connected_isEdgeCliquePartition_singleton_edgeFinset_iff`,
    `connected_exists_isEdgeCliquePartition_card_eq_one_iff`.
  - Maximum degree bound: `IsEdgeCliquePartition.ecpCliqueDegree_le_degree`,
    `IsEdgeCliquePartition.maxEcpCliqueDegree_le_maxDegree`.
  - Trees $T$: `ecpCliqueDegree_singleEdgeECP`, `maxEcpCliqueDegree_singleEdgeECP`,
    `isTree_isEdgeCliquePartition_iff`, `isTree_isContentDecomp_singleEdgeECP`,
    `isTree_edgeCliqueContent_eq_card_edgeFinset`, `isTree_maxEcpCliqueDegree_eq_maxDegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph

/-! ### 1. Concrete `5`-vertex content decomposition -/

section ConcreteExample

/-- Edge set of the `5`-vertex graph on `Fin 5` formed by two triangles `{0, 1, 2}` and
`{2, 3, 4}` joined by the cross-edge `{1, 3}`. -/
@[expose] def ex1EdgeFinset : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(3, 4), s(4, 2), s(1, 3)}

/-- Definitional expansion of `ex1EdgeFinset`. -/
theorem ex1EdgeFinset_def :
    ex1EdgeFinset = {s(0, 1), s(1, 2), s(2, 0), s(2, 3), s(3, 4), s(4, 2), s(1, 3)} := rfl

/-- The `5`-vertex graph on `Fin 5` consisting of triangles `{0, 1, 2}` and `{2, 3, 4}` sharing
vertex `2`, together with the edge `{1, 3}`. -/
@[expose] def ex1Graph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ ex1EdgeFinset
  symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `ex1Graph`. -/
theorem ex1Graph_def : ex1Graph = {
    Adj := fun u v ↦ u ≠ v ∧ s(u, v) ∈ ex1EdgeFinset
    symm := ⟨fun _ _ ⟨hne, hmem⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hmem⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Characterization of adjacency in `ex1Graph`. -/
@[simp, grind =] theorem ex1Graph_adj {u v : Fin 5} :
    ex1Graph.Adj u v ↔ u ≠ v ∧ s(u, v) ∈ ex1EdgeFinset := Iff.rfl

/-- Decidability instance for adjacency in `ex1Graph`. -/
instance instDecidableRelEx1GraphAdj : DecidableRel ex1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ ex1EdgeFinset))

/-- The `3`-part edge clique partition `{{01, 12, 20}, {23, 34, 42}, {13}}` of `ex1Graph`. -/
@[expose] def ex1ECP : Finset (Finset (Sym2 (Fin 5))) :=
  {{s(0, 1), s(1, 2), s(2, 0)}, {s(2, 3), s(3, 4), s(4, 2)}, {s(1, 3)}}

/-- Definitional expansion of `ex1ECP`. -/
theorem ex1ECP_def :
    ex1ECP = {{s(0, 1), s(1, 2), s(2, 0)}, {s(2, 3), s(3, 4), s(4, 2)}, {s(1, 3)}} := rfl

/-- `ex1ECP` is a valid edge clique partition of `ex1Graph`. -/
theorem isEdgeCliquePartition_ex1ECP : IsEdgeCliquePartition ex1Graph ex1ECP := by
  have hC : ex1Graph.IsEdgeDisjointCliqueDecomp {{0, 1, 2}, {2, 3, 4}, {1, 3}} := by decide
  have hEq :
      ({{0, 1, 2}, {2, 3, 4}, {1, 3}} : Finset (Finset (Fin 5))).image cliqueEdgeFinset =
        ex1ECP := by decide
  exact hEq ▸ isEdgeCliquePartition_image_cliqueEdgeFinset hC

private lemma card_ex1Graph_edgeFinset : #ex1Graph.edgeFinset = 7 := by decide

private lemma card_ex1ECP : #ex1ECP = 3 := by decide

private lemma ex1Graph_cliqueFree_four : ex1Graph.CliqueFree 4 := by
  intro K ⟨hClique, hcard⟩
  have hnot04 : ¬ ex1Graph.Adj 0 4 := by decide
  have hnot03 : ¬ ex1Graph.Adj 0 3 := by decide
  have hnot14 : ¬ ex1Graph.Adj 1 4 := by decide
  by_cases h0 : (0 : Fin 5) ∈ K
  · by_cases h4 : (4 : Fin 5) ∈ K
    · exact hnot04 (hClique h0 h4 (by decide))
    · have hsub : K ⊆ ({0, 1, 2, 3} : Finset (Fin 5)) := fun x hx ↦ by
        fin_cases x <;> simp_all
      rcases Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide) with rfl
      exact hnot03 (hClique (by decide) (by decide) (by decide))
  · have hsub : K ⊆ ({1, 2, 3, 4} : Finset (Fin 5)) := fun x hx ↦ by
      fin_cases x <;> simp_all
    rcases Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide) with rfl
    exact hnot14 (hClique (by decide) (by decide) (by decide))

/-- The content of `ex1Graph` equals `3`. -/
theorem edgeCliqueContent_ex1Graph : edgeCliqueContent ex1Graph = 3 := by
  apply le_antisymm (card_ex1ECP ▸ isEdgeCliquePartition_ex1ECP.edgeCliqueContent_le)
  rw [le_edgeCliqueContent_iff]; intro P hP
  have hbound : ∀ E' ∈ P, #E' ≤ 3 := fun E' hE' ↦ by
    have hcard_le : (edgeEndVerts E').card ≤ 3 := by
      by_contra! hlt
      obtain ⟨K, hKsub, hKcard⟩ :=
        Finset.exists_subset_card_eq (by omega : 4 ≤ #(edgeEndVerts E'))
      exact ex1Graph_cliqueFree_four K
        ⟨(hP.isClique_edgeEndVerts E' hE').subset (Finset.coe_subset.mpr hKsub), hKcard⟩
    rw [hP.eq_cliqueEdgeFinset_edgeEndVerts E' hE', card_cliqueEdgeFinset]
    match hc : (edgeEndVerts E').card with
    | 0 | 1 | 2 | 3 => decide
    | n + 4 => omega
  have hsum : 7 ≤ #P * 3 := by
    calc
      7 = #ex1Graph.edgeFinset := card_ex1Graph_edgeFinset.symm
      _ = ∑ E' ∈ P, #E' := hP.card_edgeFinset_eq_sum_card
      _ ≤ ∑ _ ∈ P, 3 := Finset.sum_le_sum hbound
      _ = #P * 3 := by simp
  omega

/-- `ex1ECP` is a content decomposition of `ex1Graph`. -/
theorem isContentDecomp_ex1ECP : IsContentDecomp ex1Graph ex1ECP :=
  isContentDecomp_def.mpr
    ⟨isEdgeCliquePartition_ex1ECP, card_ex1ECP.trans edgeCliqueContent_ex1Graph.symm⟩

/-- Vertex clique degrees of `ex1ECP`: vertices `1, 2, 3` have clique degree `2`, and vertices
`0, 4` have clique degree `1`. -/
theorem ecpCliqueDegree_ex1ECP :
    (∀ v ∈ ({1, 2, 3} : Finset (Fin 5)), ecpCliqueDegree ex1ECP v = 2) ∧
      (∀ v ∈ ({0, 4} : Finset (Fin 5)), ecpCliqueDegree ex1ECP v = 1) := by decide

/-- The maximum clique degree of `ex1ECP` is `2`. -/
theorem maxEcpCliqueDegree_ex1ECP : maxEcpCliqueDegree ex1ECP = 2 := by decide

end ConcreteExample

/-! ### 2. Complete graphs, maximum degree bound, and trees -/

section CompleteDegreeAndTrees

/-- The trivial `1`-part edge clique partition `{(⊤ : SimpleGraph V).edgeFinset}` of `⊤`. -/
def trivialTopECP (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset (Sym2 V)) :=
  {(⊤ : SimpleGraph V).edgeFinset}

/-- Definitional expansion of `trivialTopECP`. -/
theorem trivialTopECP_def (V : Type*) [Fintype V] [DecidableEq V] :
    trivialTopECP V = {(⊤ : SimpleGraph V).edgeFinset} := by rfl

private lemma edgeEndVerts_top_edgeFinset {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] :
    edgeEndVerts (⊤ : SimpleGraph V).edgeFinset = Finset.univ := by
  ext v; simp only [mem_edgeEndVerts, Finset.mem_univ, iff_true]
  obtain ⟨w, hvw⟩ := exists_ne v
  exact ⟨s(v, w), mem_edgeFinset.mpr hvw.symm, Sym2.mem_mk_left v w⟩

/-- On a nontrivial finite vertex type `V`, `trivialTopECP V` is an edge clique partition of
`⊤`. -/
theorem isEdgeCliquePartition_trivialTopECP (V : Type*) [Fintype V] [DecidableEq V]
    [Nontrivial V] : IsEdgeCliquePartition (⊤ : SimpleGraph V) (trivialTopECP V) := by
  rw [isEdgeCliquePartition_def, trivialTopECP_def]; refine ⟨fun E' hE' ↦ ?_, by simp, by simp⟩
  rw [Finset.mem_singleton.mp hE']; obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨⟨s(u, v), mem_edgeFinset.mpr huv⟩, Subset.rfl,
    fun {_ _} _ _ hab ↦ mem_edgeFinset.mpr hab⟩

/-- On a nontrivial finite vertex type `V`, every vertex has clique degree `1` in
`trivialTopECP V`. -/
@[simp] theorem ecpCliqueDegree_trivialTopECP {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (v : V) : ecpCliqueDegree (trivialTopECP V) v = 1 := by
  have hflt : (trivialTopECP V).filter (fun E' ↦ v ∈ edgeEndVerts E') = trivialTopECP V :=
    Finset.filter_true_of_mem fun E' hE' ↦ by
      rw [trivialTopECP_def, Finset.mem_singleton] at hE'
      rw [hE', edgeEndVerts_top_edgeFinset]; exact Finset.mem_univ v
  rw [ecpCliqueDegree_def, hflt, trivialTopECP_def, Finset.card_singleton]

/-- On a nontrivial finite vertex type `V`, `maxEcpCliqueDegree (trivialTopECP V) = 1`. -/
@[simp] theorem maxEcpCliqueDegree_trivialTopECP (V : Type*) [Fintype V] [DecidableEq V]
    [Nontrivial V] : maxEcpCliqueDegree (trivialTopECP V) = 1 := by
  rw [maxEcpCliqueDegree_eq_sup']; simp

/-- On a nontrivial finite vertex type `V`, the content of the complete graph `⊤` equals `1`. -/
@[simp] theorem edgeCliqueContent_top (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    edgeCliqueContent (⊤ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · simpa [trivialTopECP_def] using (isEdgeCliquePartition_trivialTopECP V).edgeCliqueContent_le
  · rw [le_edgeCliqueContent_iff]; intro P hP; by_contra! hlt
    rcases Finset.card_eq_zero.mp (by omega : #P = 0) with rfl
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have he : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset := mem_edgeFinset.mpr huv
    rw [← hP.biUnion_eq_edgeFinset] at he; simp at he

/-- On a nontrivial finite vertex type `V`, `trivialTopECP V` is a content decomposition of
`⊤`. -/
theorem isContentDecomp_trivialTopECP (V : Type*) [Fintype V] [DecidableEq V] [Nontrivial V] :
    IsContentDecomp (⊤ : SimpleGraph V) (trivialTopECP V) :=
  isContentDecomp_def.mpr
    ⟨isEdgeCliquePartition_trivialTopECP V, by simp [trivialTopECP_def]⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Among nontrivial connected finite graphs, `⊤` is the unique graph for which
`{G.edgeFinset}` is an edge clique partition. -/
theorem connected_isEdgeCliquePartition_singleton_edgeFinset_iff [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    IsEdgeCliquePartition G {G.edgeFinset} ↔ G = ⊤ := by
  refine ⟨fun hP ↦ ?_, fun hEq ↦ ?_⟩
  · have huniv : edgeEndVerts G.edgeFinset = Finset.univ := by
      ext v; simp only [mem_edgeEndVerts, Finset.mem_univ, iff_true]
      obtain ⟨w, hvw⟩ := exists_ne v; obtain ⟨p⟩ := hG v w
      cases p with
      | nil => exact False.elim (hvw rfl)
      | @cons _ u _ hadj _ => exact ⟨s(v, u), mem_edgeFinset.mpr hadj, Sym2.mem_mk_left v u⟩
    have hcl := hP.isClique_edgeEndVerts G.edgeFinset (Finset.mem_singleton_self _)
    rw [huniv, Finset.coe_univ] at hcl
    ext u v; simp only [top_adj]; exact ⟨Adj.ne, fun huv ↦ hcl trivial trivial huv⟩
  · subst hEq; convert isEdgeCliquePartition_trivialTopECP V
    rw [trivialTopECP_def]; congr; exact Subsingleton.elim _ _

/-- A nontrivial connected finite graph admits a `1`-part edge clique partition if and only if
`G = ⊤`. -/
theorem connected_exists_isEdgeCliquePartition_card_eq_one_iff [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (∃ P, IsEdgeCliquePartition G P ∧ #P = 1) ↔ G = ⊤ := by
  refine ⟨fun ⟨P, hP, hcard⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · obtain ⟨E', rfl⟩ := Finset.card_eq_one.mp hcard
    have hEqE : E' = G.edgeFinset := by simpa using hP.biUnion_eq_edgeFinset
    subst hEqE; exact (connected_isEdgeCliquePartition_singleton_edgeFinset_iff hG).mp hP
  · subst hEq; exact ⟨trivialTopECP V, by convert isEdgeCliquePartition_trivialTopECP V,
      by simp [trivialTopECP_def]⟩

/-- For any edge clique partition `P` of `G` and any vertex `v`, the clique degree
`ecpCliqueDegree P v` is at most the vertex degree `G.degree v`. -/
theorem IsEdgeCliquePartition.ecpCliqueDegree_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) (v : V) :
    ecpCliqueDegree P v ≤ G.degree v := by
  let S := P.filter fun E' ↦ v ∈ edgeEndVerts E'
  let N : Finset (Sym2 V) → Finset (Sym2 V) := fun E' ↦ E'.filter (v ∈ ·)
  have hdisj : (S : Set (Finset (Sym2 V))).PairwiseDisjoint N := fun E₁ h₁ E₂ h₂ hne ↦
    (hP.pairwiseDisjoint (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsub : S.biUnion N ⊆ G.incidenceFinset v := fun e he ↦ by
    obtain ⟨E', hE'S, heN⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heE', hve⟩ := Finset.mem_filter.mp heN
    exact mem_incidenceFinset.mpr
      ⟨mem_edgeFinset.mp (hP.subset_edgeFinset (Finset.mem_filter.mp hE'S).1 heE'), hve⟩
  have hone : ∀ E' ∈ S, 1 ≤ #(N E') := fun E' hE'S ↦ by
    obtain ⟨e, heE', hve⟩ := mem_edgeEndVerts.mp (Finset.mem_filter.mp hE'S).2
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heE', hve⟩⟩
  calc ecpCliqueDegree P v = ∑ _ ∈ S, 1 := by simp [S, ecpCliqueDegree_def]
    _ ≤ ∑ E' ∈ S, #(N E') := Finset.sum_le_sum hone
    _ = #(S.biUnion N) := (Finset.card_biUnion hdisj).symm
    _ ≤ #(G.incidenceFinset v) := Finset.card_le_card hsub
    _ = G.degree v := G.card_incidenceFinset_eq_degree v

/-- For any edge clique partition `P` of `G`, `maxEcpCliqueDegree P ≤ G.maxDegree`. -/
theorem IsEdgeCliquePartition.maxEcpCliqueDegree_le_maxDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition G P) :
    maxEcpCliqueDegree P ≤ G.maxDegree :=
  maxEcpCliqueDegree_le_iff.mpr fun v ↦
    (hP.ecpCliqueDegree_le_degree v).trans (G.degree_le_maxDegree v)

/-- Relative to the singleton-edge partition `singleEdgeECP G`, every vertex `v` has clique degree
equal to its graph degree `G.degree v`. -/
@[simp] theorem ecpCliqueDegree_singleEdgeECP (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ecpCliqueDegree (singleEdgeECP G) v = G.degree v := by
  have hfilter : ((singleEdgeECP G).filter fun E' ↦ v ∈ edgeEndVerts E') =
      (G.incidenceFinset v).image ({·}) := by
    ext E'; simp only [Finset.mem_filter, mem_singleEdgeECP, mem_edgeEndVerts, Finset.mem_image,
      mem_incidenceFinset, mem_edgeFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he, rfl⟩, ⟨e', he', hve'⟩⟩
      rw [Finset.mem_singleton.mp he'] at hve'; exact ⟨e, ⟨he, hve'⟩, rfl⟩
    · rintro ⟨e, ⟨he, hve⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, ⟨e, Finset.mem_singleton_self e, hve⟩⟩
  rw [ecpCliqueDegree_def, hfilter, Finset.card_image_of_injective _ Finset.singleton_injective,
    G.card_incidenceFinset_eq_degree v]

/-- Relative to `singleEdgeECP G`, the maximum clique degree equals `G.maxDegree`. -/
@[simp] theorem maxEcpCliqueDegree_singleEdgeECP (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxEcpCliqueDegree (singleEdgeECP G) = G.maxDegree :=
  le_antisymm (isEdgeCliquePartition_singleEdgeECP G).maxEcpCliqueDegree_le_maxDegree
    (G.maxDegree_le_of_forall_degree_le _ fun v ↦
      ecpCliqueDegree_singleEdgeECP G v ▸
        ecpCliqueDegree_le_maxEcpCliqueDegree (singleEdgeECP G) v)

/-- For a finite tree `T`, `singleEdgeECP T` is the unique edge clique partition of `T`. -/
theorem isTree_isEdgeCliquePartition_iff {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {P : Finset (Finset (Sym2 V))} : IsEdgeCliquePartition T P ↔ P = singleEdgeECP T := by
  refine ⟨fun hP ↦ ?_, fun hEq ↦ hEq ▸ isEdgeCliquePartition_singleEdgeECP T⟩
  have hcf : T.CliqueFree 3 := hT.isAcyclic.cliqueFree_three
  have hcard_one : ∀ E' ∈ P, #E' = 1 := fun E' hE' ↦ by
    have h2 : 2 ≤ (edgeEndVerts E').card := hP.two_le_card_edgeEndVerts E' hE'
    have hle2 : (edgeEndVerts E').card ≤ 2 := by
      by_contra! hgt
      obtain ⟨K, hKsub, hKcard⟩ :=
        Finset.exists_subset_card_eq (by omega : 3 ≤ #(edgeEndVerts E'))
      exact hcf K
        ⟨(hP.isClique_edgeEndVerts E' hE').subset (Finset.coe_subset.mpr hKsub), hKcard⟩
    rw [hP.eq_cliqueEdgeFinset_edgeEndVerts E' hE', card_cliqueEdgeFinset, le_antisymm hle2 h2]
    rfl
  ext E'; rw [mem_singleEdgeECP]
  refine ⟨fun hE' ↦ ?_, fun ⟨e, he, hEq⟩ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (hcard_one E' hE')
    exact ⟨e, hP.subset_edgeFinset hE' (Finset.mem_singleton_self e), rfl⟩
  · subst hEq
    obtain ⟨E₀, ⟨hE₀P, heE₀⟩, _⟩ := hP.unique_mem_of_mem_edgeFinset e he
    obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp (hcard_one E₀ hE₀P)
    rw [Finset.mem_singleton.mp heE₀]; exact hE₀P

/-- For a finite tree `T`, `singleEdgeECP T` is a content decomposition of `T`. -/
theorem isTree_isContentDecomp_singleEdgeECP {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : IsContentDecomp T (singleEdgeECP T) :=
  isContentDecomp_iff_forall_le.mpr ⟨isEdgeCliquePartition_singleEdgeECP T,
    fun _ hP' ↦ by rw [(isTree_isEdgeCliquePartition_iff hT).mp hP']⟩

/-- The content of a finite tree `T` equals `#T.edgeFinset`. -/
theorem isTree_edgeCliqueContent_eq_card_edgeFinset {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : edgeCliqueContent T = #T.edgeFinset := by
  rw [← (isTree_isContentDecomp_singleEdgeECP hT).card_eq_edgeCliqueContent, card_singleEdgeECP T]

/-- Every edge clique partition `P` of a finite tree `T` satisfies
`maxEcpCliqueDegree P = T.maxDegree`. -/
theorem isTree_maxEcpCliqueDegree_eq_maxDegree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {P : Finset (Finset (Sym2 V))} (hP : IsEdgeCliquePartition T P) :
    maxEcpCliqueDegree P = T.maxDegree := by
  rw [(isTree_isEdgeCliquePartition_iff hT).mp hP, maxEcpCliqueDegree_singleEdgeECP T]

end CompleteDegreeAndTrees

end Papers.arxiv_2201_01224
