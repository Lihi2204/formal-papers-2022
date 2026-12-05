module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04774.HypergraphShuffleProtocol
public import Papers.arxiv_2205_04774.GraphShuffleExamples

/-!
# Hypergraph Shuffle Protocol: Undirected-Graph Comparisons & Subsection 5.5 Execution

Concrete comparisons, illustrative execution, printed-trace disproof, and non-vacuity witnesses for
Section 5 of Shinagawa and Miyamoto (2022):

1. **Undirected-Graph Comparisons (Remark 5.3 & Table 1)**:
   - Degree equality `outDegree_simpleGraphToSymmQuiver`, `inDegree_simpleGraphToSymmQuiver`,
     card counts `graphProtocolCardCount_simpleGraph` (`2(n + m)`), card efficiency
     `hgProtocolCardCount_simpleGraph_le` (`n + 2m ≤ 2(n + m)`), raw PSS count
     `graphProtocolRawPSSCount_simpleGraph` (`2d + n`), and shuffle distribution equivalence
     `hypergraphShufflePMF_simpleGraph_eq_graphShufflePMF`.
2. **Subsection 5.5 Hypergraph & Remark 5.6**:
   - Five-vertex, three-hyperedge hypergraph `example5_5_hg` (`e₀ = {0, 1, 2}`, `e₁ = {1, 3}`,
     `e₂ = {1, 4}` in 0-indexed notation), card count `12`, nontrivial PSS count `3`, raw PSS
     count `9`, automorphism equality `example5_5_aut₀_eq_example3_4_quiverAut₀`, shuffle
     equality `example5_5_hypergraphShufflePMF_eq_example3_4`, and `remark5_6_resource_comparison`.
3. **Printed Step (6)–(7) Trace Disproof, Repaired Execution, Step (8), and Non-Vacuity**:
   - Exact printed trace `example5_5_printedTrace`, its reconstructed hyperedges
     `example5_5_printedTrace_opened_inc`, and unreachability proof
     `example5_5_printedTrace_unreachable`.
   - Swapped repaired trace `example5_5_repairedTrace`, reconstructed hyperedges
     `example5_5_repairedTrace_opened_inc`, explicit randomness `example5_5_rand` realizing
     `example5_5_repairedTrace` (`hgProtocolTrace_example5_5_repaired`), Step (8) isomorphism
     `example5_5_psi0` (valid for both repaired and printed hypergraphs), output sequence
     `example5_5_outCard`, and non-vacuity witnesses `example5_5_isCorrect` and
     `example5_5_isSecure`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

private lemma uniformSubgroupPMF_map_mulEquiv {α β : Type*} [Fintype α] [Fintype β]
    (H : Subgroup (Equiv.Perm α)) (φ : Equiv.Perm α ≃* Equiv.Perm β) :
    (uniformSubgroupPMF H).map φ = uniformSubgroupPMF (H.map φ.toMonoidHom) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite (H.map φ.toMonoidHom)
  have _ : Nonempty H := ⟨1⟩
  have _ : Nonempty (H.map φ.toMonoidHom) := ⟨1⟩
  let eH : H ≃ H.map φ.toMonoidHom :=
    { toFun := fun x ↦ ⟨φ x.1, Subgroup.mem_map_of_mem φ.toMonoidHom x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by
        rcases Subgroup.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        exact (φ.symm_apply_eq.mpr hxy.symm) ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  rw [← map_subtype_uniformFintypePMF H, ← map_subtype_uniformFintypePMF (H.map φ.toMonoidHom),
    PMF.map_comp]
  have hcomp : (⇑φ ∘ Subtype.val : H → Equiv.Perm β) = Subtype.val ∘ eH := rfl
  rw [hcomp, ← PMF.map_comp, uniformFintypePMF_map_equiv eH]

private lemma mem_map_permCongr_subtypeUnivEquiv_iff {V : Type*} {s : Finset V}
    (hs : ∀ v : V, v ∈ s) (K : Subgroup (Equiv.Perm s)) (π : Equiv.Perm V) :
    π ∈ K.map (Equiv.permCongrHom (Equiv.subtypeUnivEquiv hs)).toMonoidHom ↔
      (Equiv.permCongrHom (Equiv.subtypeUnivEquiv hs)).symm π ∈ K := by
  let φ := Equiv.permCongrHom (Equiv.subtypeUnivEquiv hs)
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ (φ.symm_apply_apply σ).symm ▸ hσ,
    fun h ↦ ⟨φ.symm π, h, φ.apply_symm_apply π⟩⟩

/-! ### 1. Undirected-graph comparisons -/

section UndirectedGraphComparisons

/-- Local `Fintype` instance for hom-types of `simpleGraphToSymmQuiver G`. -/
local instance instFintypeSimpleGraphToSymmQuiverHom {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    Fintype (@Quiver.Hom V (simpleGraphToSymmQuiver G) u v) :=
  inferInstanceAs (Fintype (PLift (G.Adj u v)))

/-- Outdegrees in the symmetric directed multigraph of a finite simple graph coincide with
its undirected vertex degrees. -/
theorem outDegree_simpleGraphToSymmQuiver {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    @outDegree V (simpleGraphToSymmQuiver G) _ _ v = G.degree v := by
  rw [@outDegree_eq_sum V (simpleGraphToSymmQuiver G) _ _ v,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
    Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with h
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun ⟨_⟩ ↦ rfl⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ ↦ h h'⟩

/-- Indegrees in the symmetric directed multigraph of a finite simple graph coincide with
its undirected vertex degrees. -/
theorem inDegree_simpleGraphToSymmQuiver {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    @inDegree V (simpleGraphToSymmQuiver G) _ _ v = G.degree v := by
  rw [@inDegree_eq_sum V (simpleGraphToSymmQuiver G) _ _ v,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
    Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs with h
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨(G.adj_comm _ _).mp h⟩, fun ⟨_⟩ ↦ rfl⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ ↦ h ((G.adj_comm _ _).mp h')⟩

/-- Card count of the graph shuffle protocol on the symmetric directed multigraph of a finite
simple graph is `2 * (|V| + |E|)`. -/
theorem graphProtocolCardCount_simpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @graphProtocolCardCount V (simpleGraphToSymmQuiver G) _ _ =
      2 * (Fintype.card V + G.edgeFinset.card) := by
  rw [@graphProtocolCardCount_eq V (simpleGraphToSymmQuiver G) _ _]
  have hedge : @edgeCount V (simpleGraphToSymmQuiver G) _ _ = 2 * G.edgeFinset.card := by
    convert edgeCount_simpleGraphToSymmQuiver G
  rw [hedge]
  omega

/-- For every finite simple graph, the hypergraph shuffle protocol uses at most as many cards
as the graph shuffle protocol on the corresponding symmetric directed multigraph. -/
theorem hgProtocolCardCount_simpleGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hgProtocolCardCount G.toMultiHypergraph ≤
      @graphProtocolCardCount V (simpleGraphToSymmQuiver G) _ _ := by
  rw [hgProtocolCardCount_simpleGraph G, graphProtocolCardCount_simpleGraph G]
  omega

/-- Raw pile-scramble shuffle count of the graph shuffle protocol on the symmetric directed
multigraph of a finite simple graph equals `2 * d + |V|`, where `d` is the number of distinct
vertex degrees. -/
theorem graphProtocolRawPSSCount_simpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @graphProtocolRawPSSCount V (simpleGraphToSymmQuiver G) _ _ =
      2 * genPileScrambleClassCount (fun v ↦ G.degree v) + Fintype.card V := by
  rw [@graphProtocolRawPSSCount_def V (simpleGraphToSymmQuiver G) _ _]
  have hin : (@inDegree V (simpleGraphToSymmQuiver G) _ _) = fun v ↦ G.degree v :=
    funext (inDegree_simpleGraphToSymmQuiver G)
  have hout : (@outDegree V (simpleGraphToSymmQuiver G) _ _) = fun v ↦ G.degree v :=
    funext (outDegree_simpleGraphToSymmQuiver G)
  rw [hin, hout]
  omega

/-- Table 1 card count of Miyamoto--Shinagawa's `2(n + m)`-card protocol applied to the
symmetric directed multigraph of a finite simple graph: `2 * (|V| + 2 * |E|)`. -/
theorem miyamotoShinagawaCardCount_simpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @miyamotoShinagawaCardCount V (simpleGraphToSymmQuiver G) _ _ =
      2 * (Fintype.card V + 2 * G.edgeFinset.card) := by
  rw [@miyamotoShinagawaCardCount_def V (simpleGraphToSymmQuiver G) _ _]
  have hedge : @edgeCount V (simpleGraphToSymmQuiver G) _ _ = 2 * G.edgeFinset.card := by
    convert edgeCount_simpleGraphToSymmQuiver G
  rw [hedge]

/-- Table 1 raw PSS count of Miyamoto--Shinagawa's `2(n + m)`-card protocol applied to the
symmetric directed multigraph of a finite simple graph: `d + 1`. -/
theorem miyamotoShinagawaRawPSSCount_simpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @miyamotoShinagawaRawPSSCount V (simpleGraphToSymmQuiver G) _ _ =
      genPileScrambleClassCount (fun v ↦ G.degree v) + 1 := by
  rw [@miyamotoShinagawaRawPSSCount_def V (simpleGraphToSymmQuiver G) _ _,
    genPileScrambleClassCount_def, genPileScrambleClassCount_def]
  have hin : (@inDegree V (simpleGraphToSymmQuiver G) _ _) = fun v ↦ G.degree v :=
    funext (inDegree_simpleGraphToSymmQuiver G)
  have hout : (@outDegree V (simpleGraphToSymmQuiver G) _ _) = fun v ↦ G.degree v :=
    funext (outDegree_simpleGraphToSymmQuiver G)
  rw [hin, hout]
  congr 1
  have hcomp : (fun v : V ↦ G.degree v + G.degree v + 1) =
      (fun d : ℕ ↦ d + d + 1) ∘ (fun v : V ↦ G.degree v) := rfl
  rw [hcomp, ← Finset.image_image]
  exact Finset.card_image_of_injective _ (fun a b h ↦ by omega)

/-- Pushing forward the hypergraph shuffle of a finite simple graph along the canonical vertex
identification yields the graph shuffle of its symmetric directed multigraph. -/
theorem hypergraphShufflePMF_simpleGraph_eq_graphShufflePMF {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (hypergraphShufflePMF G.toMultiHypergraph).map
        (Equiv.permCongrHom (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v)) =
      @graphShufflePMF V (simpleGraphToSymmQuiver G) _ := by
  rw [hypergraphShufflePMF_def, graphShufflePMF_def]
  exact (uniformSubgroupPMF_map_mulEquiv (MultiHypergraphAut₀ G.toMultiHypergraph)
    (Equiv.permCongrHom (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v))).trans
    (congrArg uniformSubgroupPMF (multiHypergraphAut₀_simpleGraph_eq_quiverAut₀ G))

end UndirectedGraphComparisons

/-! ### 2. Five-vertex, three-hyperedge illustrative hypergraph -/

section Example5_5Hypergraph

/-- Incidence map for the five-vertex, three-hyperedge illustrative hypergraph:
`e₀ = {0, 1, 2}`, `e₁ = {1, 3}`, `e₂ = {1, 4}` in 0-indexed coordinates. -/
def example5_5_inc : Fin 3 → Finset (Fin 5)
  | 0 => {0, 1, 2}
  | 1 => {1, 3}
  | 2 => {1, 4}

/-- Five-vertex, three-hyperedge multi-hypergraph `H` with `verts = Finset.univ`,
`edges = Finset.univ`, and incidence map `example5_5_inc`. -/
def example5_5_hg : MultiHypergraph (Fin 5) (Fin 3) where
  verts := Finset.univ
  edges := Finset.univ
  inc := example5_5_inc
  inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
  inc_eq_empty_of_notMem := fun e he ↦ absurd (Finset.mem_univ e) he

private lemma example5_5_incEdges_eq (v : Fin 5) :
    example5_5_hg.incEdges v = (![({0} : Finset (Fin 3)), {0, 1, 2}, {0}, {1}, {2}] : Fin 5 →
      _) v := by
  fin_cases v <;> (ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e <;> decide)

private lemma example5_5_degree_eq (v : Fin 5) :
    example5_5_hg.degree v = (![1, 3, 1, 1, 1] : Fin 5 → ℕ) v := by
  rw [MultiHypergraph.degree_def, example5_5_incEdges_eq]
  fin_cases v <;> decide

/-- The hypergraph shuffle protocol on `example5_5_hg` requires `12` cards. -/
theorem hgProtocolCardCount_example5_5 : hgProtocolCardCount example5_5_hg = 12 := by
  rw [hgProtocolCardCount_def]
  decide

/-- The hypergraph shuffle protocol on `example5_5_hg` requires `3` nontrivial PSSs. -/
theorem hgProtocolNontrivialPSSCount_example5_5 :
    hgProtocolNontrivialPSSCount example5_5_hg = 3 := by
  rw [hgProtocolNontrivialPSSCount_def]
  simp_rw [example5_5_degree_eq]
  decide

/-- The hypergraph shuffle protocol on `example5_5_hg` has raw PSS count `9`. -/
theorem hgProtocolRawPSSCount_example5_5 : hgProtocolRawPSSCount example5_5_hg = 9 := by
  rw [hgProtocolRawPSSCount_def]
  have hdeg : (fun v : example5_5_hg.verts ↦ example5_5_hg.degree v.1) =
      (fun v : example5_5_hg.verts ↦ (![1, 3, 1, 1, 1] : Fin 5 → ℕ) v.1) :=
    funext fun v ↦ example5_5_degree_eq v.1
  rw [hdeg]
  decide

private lemma example5_5_mem_aut₀_iff (π : Equiv.Perm (Fin 5)) :
    π ∈ (MultiHypergraphAut₀ example5_5_hg).map (Equiv.permCongrHom
        (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v)).toMonoidHom ↔
      π ∈ example3_4_autSet := by
  refine (mem_map_permCongr_subtypeUnivEquiv_iff (s := example5_5_hg.verts)
    (fun v ↦ Finset.mem_univ v) (MultiHypergraphAut₀ example5_5_hg) π).trans ?_
  rw [mem_multiHypergraphAut₀_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have hσ' : ∀ (e : Fin 3) (v : Fin 5),
        v ∈ example5_5_inc e ↔ π v ∈ example5_5_inc (σ ⟨e, Finset.mem_univ e⟩).1 := fun e v ↦
      hσ ⟨e, Finset.mem_univ e⟩ ⟨v, Finset.mem_univ v⟩
    have hcard0 : (example5_5_inc (σ ⟨0, Finset.mem_univ 0⟩).1).card = 3 := by
      have hsub : example5_5_inc (σ ⟨0, Finset.mem_univ 0⟩).1 =
          (example5_5_inc 0).image π := by
        ext x; simp only [Finset.mem_image]
        exact ⟨fun hx ↦ ⟨π.symm x, (hσ' 0 (π.symm x)).mpr (by simpa using hx),
            π.apply_symm_apply x⟩,
          fun ⟨u, hu, hux⟩ ↦ hux ▸ (hσ' 0 u).mp hu⟩
      rw [hsub, Finset.card_image_of_injective _ π.injective]
      decide
    have hσ0 : (σ ⟨0, Finset.mem_univ 0⟩).1 = 0 := by
      generalize (σ ⟨0, Finset.mem_univ 0⟩).1 = e at hcard0 ⊢
      fin_cases e
      · rfl
      · exact absurd hcard0 (by decide)
      · exact absurd hcard0 (by decide)
    have hπ1 : π 1 = 1 := by
      have h0 : π 1 ∈ example5_5_inc 0 := by
        have h := (hσ' 0 1).mp (by decide); rwa [hσ0] at h
      have h1mem : ∀ e : Fin 3, 1 ∈ example5_5_inc e := fun e ↦ by fin_cases e <;> decide
      have hall : ∀ e' : Fin 3, π 1 ∈ example5_5_inc e' := fun e' ↦ by
        have h := (hσ' (σ.symm ⟨e', Finset.mem_univ e'⟩).1 1).mp (h1mem _)
        change π 1 ∈ example5_5_inc (σ (σ.symm ⟨e', Finset.mem_univ e'⟩)).1 at h
        rwa [Equiv.apply_symm_apply] at h
      have h1 : π 1 ∈ example5_5_inc 1 := hall 1
      have h2 : π 1 ∈ example5_5_inc 2 := hall 2
      revert h0 h1 h2; generalize π 1 = x; fin_cases x <;> decide
    have hπ0 : π 0 = 0 ∨ π 0 = 2 := by
      have hmem : π 0 ∈ example5_5_inc 0 := by
        have h := (hσ' 0 0).mp (by decide); rwa [hσ0] at h
      have hne : π 0 ≠ 1 := fun h ↦ by
        have := π.injective (h.trans hπ1.symm); revert this; decide
      revert hmem hne; generalize π 0 = x; fin_cases x <;> decide
    have hπ2 : π 2 = 0 ∨ π 2 = 2 := by
      have hmem : π 2 ∈ example5_5_inc 0 := by
        have h := (hσ' 0 2).mp (by decide); rwa [hσ0] at h
      have hne : π 2 ≠ 1 := fun h ↦ by
        have := π.injective (h.trans hπ1.symm); revert this; decide
      revert hmem hne; generalize π 2 = x; fin_cases x <;> decide
    have hπ3 : π 3 = 3 ∨ π 3 = 4 := by
      have hnot0 : π 3 ∉ example5_5_inc 0 := fun h ↦ by
        have := (hσ' 0 3).mpr (by rwa [hσ0]); revert this; decide
      revert hnot0; generalize π 3 = x; fin_cases x <;> decide
    have hπ4 : π 4 = 3 ∨ π 4 = 4 := by
      have hnot0 : π 4 ∉ example5_5_inc 0 := fun h ↦ by
        have := (hσ' 0 4).mpr (by rwa [hσ0]); revert this; decide
      revert hnot0; generalize π 4 = x; fin_cases x <;> decide
    have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h34 : π 3 ≠ π 4 := π.injective.ne (by decide)
    have hperm : ∀ σ : Equiv.Perm (Fin 5),
        π 0 = σ 0 → π 1 = σ 1 → π 2 = σ 2 → π 3 = σ 3 → π 4 = σ 4 → π = σ :=
      fun σ k0 k1 k2 k3 k4 ↦ Equiv.ext fun i ↦ by
        fin_cases i <;> first | exact k0 | exact k1 | exact k2 | exact k3 | exact k4
    rcases hπ0 with h0 | h0 <;> rcases hπ2 with h2 | h2
    · exact absurd (h0.trans h2.symm) h02
    · rcases hπ3 with h3 | h3 <;> rcases hπ4 with h4 | h4
      · exact absurd (h3.trans h4.symm) h34
      · have hπ : π = 1 :=
          hperm 1 (by rw [h0]; decide) (by rw [hπ1]; decide) (by rw [h2]; decide)
            (by rw [h3]; decide) (by rw [h4]; decide)
        rw [hπ]; decide
      · have hπ : π = Equiv.swap 3 4 :=
          hperm (Equiv.swap 3 4) (by rw [h0]; decide) (by rw [hπ1]; decide)
            (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
        rw [hπ]; decide
      · exact absurd (h3.trans h4.symm) h34
    · rcases hπ3 with h3 | h3 <;> rcases hπ4 with h4 | h4
      · exact absurd (h3.trans h4.symm) h34
      · have hπ : π = Equiv.swap 0 2 :=
          hperm (Equiv.swap 0 2) (by rw [h0]; decide) (by rw [hπ1]; decide)
            (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
        rw [hπ]; decide
      · have hπ : π = Equiv.swap 0 2 * Equiv.swap 3 4 :=
          hperm (Equiv.swap 0 2 * Equiv.swap 3 4) (by rw [h0]; decide) (by rw [hπ1]; decide)
            (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
        rw [hπ]; decide
      · exact absurd (h3.trans h4.symm) h34
    · exact absurd (h0.trans h2.symm) h02
  · intro hπ
    have hcases : π = 1 ∨ π = Equiv.swap 0 2 ∨ π = Equiv.swap 3 4 ∨
        π = Equiv.swap 0 2 * Equiv.swap 3 4 := by
      simpa [example3_4_autSet_def] using hπ
    let eEdge : example5_5_hg.edges ≃ Fin 3 := Equiv.subtypeUnivEquiv fun e ↦ Finset.mem_univ e
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, fun _ _ ↦ Iff.rfl⟩
    · exact ⟨1, fun ⟨e, _⟩ ⟨v, _⟩ ↦ by
        change v ∈ example5_5_inc e ↔ Equiv.swap (0 : Fin 5) 2 v ∈ example5_5_inc e
        fin_cases e <;> fin_cases v <;> decide⟩
    · exact ⟨Equiv.permCongr eEdge.symm (Equiv.swap 1 2), fun ⟨e, _⟩ ⟨v, _⟩ ↦ by
        change v ∈ example5_5_inc e ↔
          Equiv.swap (3 : Fin 5) 4 v ∈ example5_5_inc (Equiv.swap (1 : Fin 3) 2 e)
        fin_cases e <;> fin_cases v <;> decide⟩
    · exact ⟨Equiv.permCongr eEdge.symm (Equiv.swap 1 2), fun ⟨e, _⟩ ⟨v, _⟩ ↦ by
        change v ∈ example5_5_inc e ↔
          ((Equiv.swap (0 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 : Equiv.Perm (Fin 5)) v) ∈
            example5_5_inc (Equiv.swap (1 : Fin 3) 2 e)
        fin_cases e <;> fin_cases v <;> decide⟩

/-- The automorphism group of `example5_5_hg` coincides with that of `example3_4_quiver`. -/
theorem example5_5_aut₀_eq_example3_4_quiverAut₀ :
    (MultiHypergraphAut₀ example5_5_hg).map (Equiv.permCongrHom
        (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v)).toMonoidHom =
      @QuiverAut₀ (Fin 5) example3_4_quiver := by
  ext π
  rw [example5_5_mem_aut₀_iff]
  exact (example3_4_mem_quiverAut₀_iff π).symm

/-- The hypergraph shuffle of `example5_5_hg` pushes forward to the graph shuffle of
`example3_4_quiver`. -/
theorem example5_5_hypergraphShufflePMF_eq_example3_4 :
    (hypergraphShufflePMF example5_5_hg).map
        (Equiv.permCongrHom (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v)) =
      @graphShufflePMF (Fin 5) example3_4_quiver _ := by
  rw [hypergraphShufflePMF_def, graphShufflePMF_def]
  exact (uniformSubgroupPMF_map_mulEquiv (MultiHypergraphAut₀ example5_5_hg)
    (Equiv.permCongrHom (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v))).trans
    (congrArg uniformSubgroupPMF example5_5_aut₀_eq_example3_4_quiverAut₀)

section Remark5_6Comparison
open scoped Example3_4

/-- Resource comparison between the hypergraph shuffle protocol on `example5_5_hg`
(`12` cards, `3` nontrivial PSSs) and the graph shuffle protocol on `example3_4_quiver`
(`16` cards, `6` nontrivial PSSs). -/
theorem remark5_6_resource_comparison :
    hgProtocolCardCount example5_5_hg = 12 ∧
      @graphProtocolCardCount (Fin 5) example3_4_quiver _ _ = 16 ∧
      hgProtocolNontrivialPSSCount example5_5_hg = 3 ∧
      @graphProtocolNontrivialPSSCount (Fin 5) example3_4_quiver _ _ = 6 :=
  ⟨hgProtocolCardCount_example5_5, example3_4_cardCount,
    hgProtocolNontrivialPSSCount_example5_5, example3_4_nontrivialPSSCount⟩

end Remark5_6Comparison

end Example5_5Hypergraph

/-! ### 3. Printed Step (6)–(7) trace disproof, repaired execution, Step (8), and non-vacuity -/

section Example5_5Execution

/-- Printed opened-card trace on `example5_5_hg` (0-indexed: vertex `0` opens `[1]`, vertex `1`
opens `[2, 1, 0]`, vertex `2` opens `[0]`, vertex `3` opens `[2]`, vertex `4` opens `[1]`). -/
def example5_5_printedTrace :
    ∀ w : example5_5_hg.verts, Fin (example5_5_hg.degree w.1) → example5_5_hg.edges
  | ⟨0, _⟩, _ => ⟨1, Finset.mem_univ _⟩
  | ⟨1, _⟩, r =>
    match r.1 with
    | 0 => ⟨2, Finset.mem_univ _⟩
    | 1 => ⟨1, Finset.mem_univ _⟩
    | _ => ⟨0, Finset.mem_univ _⟩
  | ⟨2, _⟩, _ => ⟨0, Finset.mem_univ _⟩
  | ⟨3, _⟩, _ => ⟨2, Finset.mem_univ _⟩
  | ⟨4, _⟩, _ => ⟨1, Finset.mem_univ _⟩

private lemma example5_5_deg0 : example5_5_hg.degree 0 = 1 := example5_5_degree_eq 0
private lemma example5_5_deg1 : example5_5_hg.degree 1 = 3 := example5_5_degree_eq 1
private lemma example5_5_deg2 : example5_5_hg.degree 2 = 1 := example5_5_degree_eq 2
private lemma example5_5_deg3 : example5_5_hg.degree 3 = 1 := example5_5_degree_eq 3
private lemma example5_5_deg4 : example5_5_hg.degree 4 = 1 := example5_5_degree_eq 4

private lemma example5_5_mem_opened_iff
    (t : ∀ w : example5_5_hg.verts, Fin (example5_5_hg.degree w.1) → example5_5_hg.edges)
    (e : Fin 3) (v : Fin 5) :
    v ∈ (openedMultiHypergraphOfTrace example5_5_hg t).inc e ↔
      ∃ r : Fin (example5_5_hg.degree v), t ⟨v, Finset.mem_univ v⟩ r = ⟨e, Finset.mem_univ e⟩ :=
  mem_openedMultiHypergraphOfTrace_inc_coe example5_5_hg t ⟨e, Finset.mem_univ e⟩
    ⟨v, Finset.mem_univ v⟩

/-- Reconstructed hyperedges from `example5_5_printedTrace`:
`e'₀ = {1, 2}`, `e'₁ = {0, 1, 4}`, `e'₂ = {1, 3}`. -/
theorem example5_5_printedTrace_opened_inc :
    let H' := openedMultiHypergraphOfTrace example5_5_hg example5_5_printedTrace
    H'.inc 0 = {1, 2} ∧ H'.inc 1 = {0, 1, 4} ∧ H'.inc 2 = {1, 3} := by
  dsimp only
  have hd0 : 0 < example5_5_hg.degree 0 := by rw [example5_5_deg0]; omega
  have hd1_0 : 0 < example5_5_hg.degree 1 := by rw [example5_5_deg1]; omega
  have hd1_1 : 1 < example5_5_hg.degree 1 := by rw [example5_5_deg1]; omega
  have hd1_2 : 2 < example5_5_hg.degree 1 := by rw [example5_5_deg1]; omega
  have hd2 : 0 < example5_5_hg.degree 2 := by rw [example5_5_deg2]; omega
  have hd3 : 0 < example5_5_hg.degree 3 := by rw [example5_5_deg3]; omega
  have hd4 : 0 < example5_5_hg.degree 4 := by rw [example5_5_deg4]; omega
  refine ⟨?_, ?_, ?_⟩ <;> (ext v; rw [example5_5_mem_opened_iff]; fin_cases v)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨2, hd1_2⟩, rfl⟩ (by decide)
  · exact iff_of_true ⟨⟨0, hd2⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd0⟩, rfl⟩ (by decide)
  · exact iff_of_true ⟨⟨1, hd1_1⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd4⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd1_0⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd3⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_printedTrace]; decide))
      (by decide)

/-- Every execution of the hypergraph shuffle protocol preserves the cardinality of each labeled
hyperedge. -/
private lemma card_openedMultiHypergraph_inc {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (j : H.edges) :
    ((openedMultiHypergraph H ω).inc j.1).card = (H.inc j.1).card := by
  classical
  have hbij : ((openedMultiHypergraph H ω).inc j.1).card = (H.inc (ω.1.1.symm j).1).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun v ↦
          let hvV := (openedMultiHypergraph H ω).inc_subset_verts j.2 v.2
          ⟨(ω.2.2.1 ⟨v.1, hvV⟩).1,
            (mem_openedMultiHypergraph_inc H ω j ⟨v.1, hvV⟩).mp v.2⟩
        invFun := fun u ↦
          let huV := H.inc_subset_verts (ω.1.1.symm j).2 u.2
          ⟨(ω.2.2.1.symm ⟨u.1, huV⟩).1,
            (mem_openedMultiHypergraph_inc H ω j (ω.2.2.1.symm ⟨u.1, huV⟩)).mpr
              (by simp [u.2])⟩
        left_inv := fun v ↦ Subtype.ext <| by simp
        right_inv := fun u ↦ Subtype.ext <| by
          change (ω.2.2.1 (ω.2.2.1.symm ⟨u.1, H.inc_subset_verts (ω.1.1.symm j).2 u.2⟩)).1 = u.1
          rw [Equiv.apply_symm_apply] }
  rw [hbij]
  exact ((hgEdgeSizeSubgroup H).inv_mem ω.1.2) j

/-- The printed opened-card trace `example5_5_printedTrace` is unreachable by any execution of the
hypergraph shuffle protocol on `example5_5_hg`: the Step (2) generalized pile-scramble shuffle
preserves hyperedge cardinalities, so hyperedge `0` must have cardinality `3`, not `2`. -/
theorem example5_5_printedTrace_unreachable :
    ∀ ω : HgProtocolRand example5_5_hg,
      hgProtocolTrace example5_5_hg ω ≠ example5_5_printedTrace := by
  intro ω htr
  have hcard := card_openedMultiHypergraph_inc example5_5_hg ω ⟨0, Finset.mem_univ 0⟩
  have hopened : (openedMultiHypergraph example5_5_hg ω).inc 0 = {1, 2} := by
    have h1 : openedMultiHypergraph example5_5_hg ω =
        openedMultiHypergraphOfTrace example5_5_hg example5_5_printedTrace := by
      change openedMultiHypergraphOfTrace example5_5_hg (hgProtocolTrace example5_5_hg ω) = _
      rw [htr]
    rw [h1]
    exact example5_5_printedTrace_opened_inc.1
  rw [hopened] at hcard
  have hlhs : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
  have hrhs : (example5_5_hg.inc 0).card = 3 := by decide
  rw [hlhs, hrhs] at hcard
  omega

/-- Repaired opened-card trace obtained by swapping hyperedge labels `0 ↔ 1` in
`example5_5_printedTrace` (0-indexed: vertex `0` opens `[0]`, vertex `1` opens `[2, 0, 1]`,
vertex `2` opens `[1]`, vertex `3` opens `[2]`, vertex `4` opens `[0]`). -/
def example5_5_repairedTrace :
    ∀ w : example5_5_hg.verts, Fin (example5_5_hg.degree w.1) → example5_5_hg.edges
  | ⟨0, _⟩, _ => ⟨0, Finset.mem_univ _⟩
  | ⟨1, _⟩, r =>
    match r.1 with
    | 0 => ⟨2, Finset.mem_univ _⟩
    | 1 => ⟨0, Finset.mem_univ _⟩
    | _ => ⟨1, Finset.mem_univ _⟩
  | ⟨2, _⟩, _ => ⟨1, Finset.mem_univ _⟩
  | ⟨3, _⟩, _ => ⟨2, Finset.mem_univ _⟩
  | ⟨4, _⟩, _ => ⟨0, Finset.mem_univ _⟩

/-- Reconstructed hyperedges from `example5_5_repairedTrace`:
`e'₀ = {0, 1, 4}`, `e'₁ = {1, 2}`, `e'₂ = {1, 3}`. -/
theorem example5_5_repairedTrace_opened_inc :
    let H' := openedMultiHypergraphOfTrace example5_5_hg example5_5_repairedTrace
    H'.inc 0 = {0, 1, 4} ∧ H'.inc 1 = {1, 2} ∧ H'.inc 2 = {1, 3} := by
  dsimp only
  have hd0 : 0 < example5_5_hg.degree 0 := by rw [example5_5_deg0]; omega
  have hd1_0 : 0 < example5_5_hg.degree 1 := by rw [example5_5_deg1]; omega
  have hd1_1 : 1 < example5_5_hg.degree 1 := by rw [example5_5_deg1]; omega
  have hd1_2 : 2 < example5_5_hg.degree 1 := by rw [example5_5_deg1]; omega
  have hd2 : 0 < example5_5_hg.degree 2 := by rw [example5_5_deg2]; omega
  have hd3 : 0 < example5_5_hg.degree 3 := by rw [example5_5_deg3]; omega
  have hd4 : 0 < example5_5_hg.degree 4 := by rw [example5_5_deg4]; omega
  refine ⟨?_, ?_, ?_⟩ <;> (ext v; rw [example5_5_mem_opened_iff]; fin_cases v)
  · exact iff_of_true ⟨⟨0, hd0⟩, rfl⟩ (by decide)
  · exact iff_of_true ⟨⟨1, hd1_1⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd4⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨2, hd1_2⟩, rfl⟩ (by decide)
  · exact iff_of_true ⟨⟨0, hd2⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd1_0⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)
  · exact iff_of_true ⟨⟨0, hd3⟩, rfl⟩ (by decide)
  · exact iff_of_false
      (fun ⟨_, h⟩ ↦ absurd (congrArg Subtype.val h) (by dsimp [example5_5_repairedTrace]; decide))
      (by decide)

/-- Explicit Step (8) vertex permutation `ψ₀` mapping `0 ↦ 0, 1 ↦ 1, 2 ↦ 4, 3 ↦ 2, 4 ↦ 3`. -/
def example5_5_psi0 : Equiv.Perm example5_5_hg.verts :=
  Equiv.permCongr (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v).symm
    (Equiv.swap (3 : Fin 5) 4 * Equiv.swap (2 : Fin 5) 3)

private lemma example5_5_psi0_val (i : Fin 5) :
    (example5_5_psi0 ⟨i, Finset.mem_univ i⟩).1 = (![0, 1, 4, 2, 3] : Fin 5 → Fin 5) i := by
  fin_cases i <;> decide

private lemma example5_5_beta_mem :
    example5_5_psi0.symm ∈ hgDegreeSubgroup example5_5_hg := by
  rw [mem_hgDegreeSubgroup]
  rintro ⟨v, _⟩
  have hval : (example5_5_psi0.symm ⟨v, Finset.mem_univ v⟩).1 =
      (![0, 1, 3, 4, 2] : Fin 5 → Fin 5) v := by
    fin_cases v <;> decide
  dsimp only
  rw [hval, example5_5_degree_eq, example5_5_degree_eq]
  fin_cases v <;> decide

private def example5_5_inc1DesiredEquiv : Fin 3 ≃ example5_5_hg.incEdges 1 where
  toFun
    | 0 => ⟨2, (MultiHypergraph.mem_incEdges_iff).mpr ⟨Finset.mem_univ _, by decide⟩⟩
    | 1 => ⟨0, (MultiHypergraph.mem_incEdges_iff).mpr ⟨Finset.mem_univ _, by decide⟩⟩
    | 2 => ⟨1, (MultiHypergraph.mem_incEdges_iff).mpr ⟨Finset.mem_univ _, by decide⟩⟩
  invFun e :=
    match e.1 with
    | 2 => 0
    | 0 => 1
    | 1 => 2
  left_inv k := by fin_cases k <;> rfl
  right_inv e := by
    rcases e with ⟨e, he⟩
    fin_cases e <;> rfl

private def example5_5_rho1 : Equiv.Perm (Fin (example5_5_hg.degree 1)) :=
  (finCongr example5_5_deg1).trans
    (example5_5_inc1DesiredEquiv.trans (incEdgeEquivFin example5_5_hg ⟨1, Finset.mem_univ 1⟩))

/-- Explicit randomness tuple `(α, ρ, β)` realizing `example5_5_repairedTrace` on `example5_5_hg`,
with `α = 1` and `β = example5_5_psi0.symm`. -/
def example5_5_rand : HgProtocolRand example5_5_hg :=
  let hdeg1 : example5_5_hg.degree 1 = 3 := by
    rw [MultiHypergraph.degree_def]
    have h : example5_5_hg.incEdges 1 = Finset.univ := by
      ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e <;> decide
    rw [h]; decide
  let inc1Equiv : Fin 3 ≃ example5_5_hg.incEdges 1 :=
    { toFun := fun k ↦ match k with
        | 0 => ⟨2, (MultiHypergraph.mem_incEdges_iff).mpr ⟨Finset.mem_univ _, by decide⟩⟩
        | 1 => ⟨0, (MultiHypergraph.mem_incEdges_iff).mpr ⟨Finset.mem_univ _, by decide⟩⟩
        | 2 => ⟨1, (MultiHypergraph.mem_incEdges_iff).mpr ⟨Finset.mem_univ _, by decide⟩⟩
      invFun := fun e ↦ match e.1 with
        | 2 => 0
        | 0 => 1
        | 1 => 2
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun e ↦ by rcases e with ⟨e, he⟩; fin_cases e <;> rfl }
  let rho1 : Equiv.Perm (Fin (example5_5_hg.degree 1)) :=
    (finCongr hdeg1).trans
      (inc1Equiv.trans (incEdgeEquivFin example5_5_hg ⟨1, Finset.mem_univ 1⟩))
  ⟨1,
    fun v ↦ match v with
      | ⟨1, _⟩ => rho1
      | ⟨0, _⟩ => 1
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => 1
      | ⟨4, _⟩ => 1,
    ⟨example5_5_psi0.symm, by
      rw [mem_hgDegreeSubgroup]
      rintro ⟨v, _⟩
      have hdeg : ∀ u : Fin 5,
          example5_5_hg.degree u = (![1, 3, 1, 1, 1] : Fin 5 → ℕ) u := fun u ↦ by
        rw [MultiHypergraph.degree_def]
        have h : example5_5_hg.incEdges u =
            (![({0} : Finset (Fin 3)), {0, 1, 2}, {0}, {1}, {2}] : Fin 5 → _) u := by
          fin_cases u <;> (ext e; rw [MultiHypergraph.mem_incEdges_iff]; fin_cases e <;> decide)
        rw [h]; fin_cases u <;> decide
      have hval : (example5_5_psi0.symm ⟨v, Finset.mem_univ v⟩).1 =
          (![0, 1, 3, 4, 2] : Fin 5 → Fin 5) v := by
        fin_cases v <;> decide
      dsimp only
      rw [hval, hdeg, hdeg]
      fin_cases v <;> decide⟩⟩

private lemma incEdge_val_eq_of_singleton {v : example5_5_hg.verts} {e₀ : Fin 3}
    (hinc : example5_5_hg.incEdges v.1 = {e₀}) (e : example5_5_hg.incEdges v.1) :
    e.1 = e₀ := by
  have he : e.1 ∈ ({e₀} : Finset (Fin 3)) := hinc ▸ e.2
  exact Finset.mem_singleton.mp he

/-- Executing Steps (2)–(6) on `example5_5_rand` reproduces `example5_5_repairedTrace`. -/
theorem hgProtocolTrace_example5_5_repaired :
    hgProtocolTrace example5_5_hg example5_5_rand = example5_5_repairedTrace := by
  funext w r
  rcases w with ⟨w, hw⟩
  rw [hgProtocolTrace_apply, incEdgeSymbols_def]
  have hα : example5_5_rand.1.1 = 1 := rfl
  rw [hα, Equiv.Perm.coe_one, id_eq]
  apply Subtype.ext
  fin_cases w <;> dsimp only
  · have hβ : example5_5_rand.2.2.1 ⟨0, hw⟩ = ⟨0, Finset.mem_univ 0⟩ :=
      Subtype.ext (show (example5_5_psi0.symm ⟨0, Finset.mem_univ 0⟩).1 = 0 by decide)
    exact incEdge_val_eq_of_singleton
      (by change example5_5_hg.incEdges (example5_5_rand.2.2.1 ⟨0, hw⟩).1 = _
          rw [hβ]; exact example5_5_incEdges_eq 0) _
  · have hβ : example5_5_rand.2.2.1 ⟨1, hw⟩ = ⟨1, Finset.mem_univ 1⟩ :=
      Subtype.ext (show (example5_5_psi0.symm ⟨1, Finset.mem_univ 1⟩).1 = 1 by decide)
    have hstep : ((incEdgeEquivFin example5_5_hg (example5_5_rand.2.2.1 ⟨1, hw⟩)).symm
        (example5_5_rand.2.1 (example5_5_rand.2.2.1 ⟨1, hw⟩)
          (Fin.cast (example5_5_rand.2.2.2 ⟨1, hw⟩).symm r))).1 =
        (example5_5_inc1DesiredEquiv (r.cast example5_5_deg1)).1 := by
      have hcast : ∀ {u : example5_5_hg.verts} (hu : u = ⟨1, Finset.mem_univ 1⟩)
          (hd : example5_5_hg.degree u.1 = example5_5_hg.degree 1),
          ((incEdgeEquivFin example5_5_hg u).symm
            (example5_5_rand.2.1 u (Fin.cast hd.symm r))).1 =
            (example5_5_inc1DesiredEquiv (r.cast example5_5_deg1)).1 := by
        rintro u rfl hd
        change ((incEdgeEquivFin example5_5_hg ⟨1, Finset.mem_univ 1⟩).symm
          (example5_5_rho1 (Fin.cast hd.symm r))).1 = _
        dsimp only [example5_5_rho1, Equiv.trans_apply, finCongr_apply]
        rw [Equiv.symm_apply_apply]
        rfl
      exact hcast hβ (example5_5_rand.2.2.2 ⟨1, hw⟩)
    change ((incEdgeEquivFin example5_5_hg (example5_5_rand.2.2.1 ⟨1, hw⟩)).symm
        (example5_5_rand.2.1 (example5_5_rand.2.2.1 ⟨1, hw⟩)
          (Fin.cast (example5_5_rand.2.2.2 ⟨1, hw⟩).symm r))).1 = _
    rw [hstep]
    rcases r with ⟨r, hr⟩
    have hr3 : r < 3 := example5_5_deg1 ▸ hr
    rcases r with _ | _ | _ | _ <;> first | rfl | omega
  · have hβ : example5_5_rand.2.2.1 ⟨2, hw⟩ = ⟨3, Finset.mem_univ 3⟩ :=
      Subtype.ext (show (example5_5_psi0.symm ⟨2, Finset.mem_univ 2⟩).1 = 3 by decide)
    exact incEdge_val_eq_of_singleton
      (by change example5_5_hg.incEdges (example5_5_rand.2.2.1 ⟨2, hw⟩).1 = _
          rw [hβ]; exact example5_5_incEdges_eq 3) _
  · have hβ : example5_5_rand.2.2.1 ⟨3, hw⟩ = ⟨4, Finset.mem_univ 4⟩ :=
      Subtype.ext (show (example5_5_psi0.symm ⟨3, Finset.mem_univ 3⟩).1 = 4 by decide)
    exact incEdge_val_eq_of_singleton
      (by change example5_5_hg.incEdges (example5_5_rand.2.2.1 ⟨3, hw⟩).1 = _
          rw [hβ]; exact example5_5_incEdges_eq 4) _
  · have hβ : example5_5_rand.2.2.1 ⟨4, hw⟩ = ⟨2, Finset.mem_univ 2⟩ :=
      Subtype.ext (show (example5_5_psi0.symm ⟨4, Finset.mem_univ 4⟩).1 = 2 by decide)
    exact incEdge_val_eq_of_singleton
      (by change example5_5_hg.incEdges (example5_5_rand.2.2.1 ⟨4, hw⟩).1 = _
          rw [hβ]; exact example5_5_incEdges_eq 2) _

/-- `example5_5_psi0` is a hypergraph isomorphism from `example5_5_hg` to the hypergraph
reconstructed from `example5_5_repairedTrace`. -/
theorem example5_5_psi0_mem_iso₀_repaired :
    example5_5_psi0 ∈
      MultiHypergraphIso₀ example5_5_hg
        (openedMultiHypergraphOfTrace example5_5_hg example5_5_repairedTrace) := by
  refine ⟨Equiv.refl _, fun ⟨e, _⟩ ⟨v, _⟩ ↦ ?_⟩
  rcases example5_5_repairedTrace_opened_inc with ⟨h0, h1, h2⟩
  have hψ := example5_5_psi0_val v
  change v ∈ example5_5_inc e ↔ (example5_5_psi0 ⟨v, Finset.mem_univ v⟩).1 ∈
    (openedMultiHypergraphOfTrace example5_5_hg example5_5_repairedTrace).inc e
  rw [hψ]
  fin_cases e
  · change v ∈ example5_5_inc 0 ↔ _ ∈ (openedMultiHypergraphOfTrace _ _).inc 0
    rw [h0]; fin_cases v <;> decide
  · change v ∈ example5_5_inc 1 ↔ _ ∈ (openedMultiHypergraphOfTrace _ _).inc 1
    rw [h1]; fin_cases v <;> decide
  · change v ∈ example5_5_inc 2 ↔ _ ∈ (openedMultiHypergraphOfTrace _ _).inc 2
    rw [h2]; fin_cases v <;> decide

/-- `example5_5_psi0` is also a hypergraph isomorphism from `example5_5_hg` to the hypergraph
reconstructed from `example5_5_printedTrace` (witnessed by swapping hyperedges `0` and `1`). -/
theorem example5_5_psi0_mem_iso₀_printed :
    example5_5_psi0 ∈
      MultiHypergraphIso₀ example5_5_hg
        (openedMultiHypergraphOfTrace example5_5_hg example5_5_printedTrace) := by
  let eEdge : example5_5_hg.edges ≃ Fin 3 := Equiv.subtypeUnivEquiv fun e ↦ Finset.mem_univ e
  refine ⟨Equiv.permCongr eEdge.symm (Equiv.swap (0 : Fin 3) 1), fun ⟨e, _⟩ ⟨v, _⟩ ↦ ?_⟩
  rcases example5_5_printedTrace_opened_inc with ⟨h0, h1, h2⟩
  have hψ := example5_5_psi0_val v
  change v ∈ example5_5_inc e ↔ (example5_5_psi0 ⟨v, Finset.mem_univ v⟩).1 ∈
    (openedMultiHypergraphOfTrace example5_5_hg example5_5_printedTrace).inc
      (Equiv.swap (0 : Fin 3) 1 e)
  rw [hψ]
  fin_cases e
  · change v ∈ example5_5_inc 0 ↔ _ ∈ (openedMultiHypergraphOfTrace _ _).inc 1
    rw [h1]; fin_cases v <;> decide
  · change v ∈ example5_5_inc 1 ↔ _ ∈ (openedMultiHypergraphOfTrace _ _).inc 0
    rw [h0]; fin_cases v <;> decide
  · change v ∈ example5_5_inc 2 ↔ _ ∈ (openedMultiHypergraphOfTrace _ _).inc 2
    rw [h2]; fin_cases v <;> decide

/-- Applying `example5_5_psi0.symm` to the card tuple `y` yields
`(y 0, y 1, y 4, y 2, y 3)`, matching `(y_1, y_2, y_5, y_3, y_4)` in 1-indexed notation. -/
theorem example5_5_outCard {Card : Type*} (y : example5_5_hg.verts → Card) :
    (fun i : Fin 5 ↦ permAction example5_5_psi0.symm y ⟨i, Finset.mem_univ i⟩) =
      ![y ⟨0, Finset.mem_univ 0⟩, y ⟨1, Finset.mem_univ 1⟩, y ⟨4, Finset.mem_univ 4⟩,
        y ⟨2, Finset.mem_univ 2⟩, y ⟨3, Finset.mem_univ 3⟩] := by
  funext i
  rw [permAction_apply, Equiv.symm_symm]
  have hval : ∀ j : Fin 5,
      example5_5_psi0 ⟨j, Finset.mem_univ j⟩ =
        ⟨(![0, 1, 4, 2, 3] : Fin 5 → Fin 5) j, Finset.mem_univ _⟩ := fun j ↦
    Subtype.ext (example5_5_psi0_val j)
  rw [hval i]
  fin_cases i <;> rfl

/-- Explicit non-vacuity witness instantiating hypergraph protocol correctness on
`example5_5_hg`. -/
theorem example5_5_isCorrect :
    (hgProtocolPMF example5_5_hg).map (fun ω ↦ (hgProtocolOutPerm example5_5_hg ω).1) =
      hypergraphShufflePMF example5_5_hg :=
  hgProtocol_isCorrect example5_5_hg

/-- Explicit non-vacuity witness instantiating hypergraph protocol security on
`example5_5_hg`. -/
theorem example5_5_isSecure :
    AreIndependentPMF (hgProtocolPMF example5_5_hg)
      (fun ω ↦ (hgProtocolOutPerm example5_5_hg ω).1) (hgProtocolTrace example5_5_hg) :=
  hgProtocol_isSecure example5_5_hg

end Example5_5Execution

end Papers.arxiv_2205_04774
