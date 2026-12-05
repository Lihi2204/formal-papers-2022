module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Morteza Hasanvand,
"The existence of m-tree-connected (g,f+f'-m)-factors using (g,f)-factors and
m-tree-connected (m,f')-factors", arXiv:2205.06717 (v1),
https://arxiv.org/abs/2205.06717. Original paper copyright (c) 2022 Morteza Hasanvand,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2205_06717.MatchingTreeExtension

/-!
# Connected Factors with Bounded Degrees for arXiv:2205.06717

This module formalizes the connected-factor and Hamiltonian-path consequences in Sections 1 and 2
of Morteza Hasanvand's paper *The existence of $m$-tree-connected $(g, f + f' - m)$-factors using
$(g, f)$-factors and $m$-tree-connected $(m, f')$-factors* (`arXiv:2205.06717v1`), building on
the matching--tree extension theorem (`Papers.arxiv_2205_06717.MatchingTreeExtension`).

From `exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree`, we deduce:
* **Corollary 2.2**: if every matching of `G` extends
  to a spanning $f'$-tree, then every $(g, f)$-factor (`0 < f` on `V(G)`) extends to a connected
  $(g, f + f' - 1)$-factor.
* **Unlabelled Corollary 2.3 / Theorem 1.2**: existence of a
  connected $(g, f + f' - 1)$-factor from a $(g, f)$-factor (`0 < f` on `V(G)`) and a spanning
  $f'$-tree.
* **Theorem 1.1**: refined Tokuda--Xu--Wang and
  Li--Xu--Chen--Liu connected $(g, f + 1)$-factor theorems from a $(g, f)$-factor (`0 < f` or
  `2 ≤ g`) and a Hamiltonian path.
* **The $k$-factor special case** (line 166): existence of a connected $\{k, k + 1\}$-factor
  (`0 < k`) from a $k$-factor (or `{k}`-factor) and a Hamiltonian path.
* **Four-vertex multigraph non-vacuity witness**: a loopless non-simple multigraph on `Fin 4` with
  parallel edges, a disconnected two-component $1$-factor, and a spanning $2$-tree.

## Main declarations

* `Papers.arxiv_2205_06717.exists_connected_isGFFactor_of_forall_isMatching_isSpanningFTree`
* `Papers.arxiv_2205_06717.exists_connected_isGFFactor_of_hasGFFactor_of_hasSpanningFTree`
* `Papers.arxiv_2205_06717.exists_connected_isGFFactor_add_one_of_hasHamiltonianPath`
* `Papers.arxiv_2205_06717.exists_connected_isGFFactor_add_one_of_two_le_of_hasHamiltonianPath`
* `Papers.arxiv_2205_06717.exists_connected_isSetFactor_pair_of_hasHamiltonianPath`
* `Papers.arxiv_2205_06717.exists_connected_isSetFactor_pair_of_isKFactor_of_hasHamiltonianPath`
* `Papers.arxiv_2205_06717.exists_disconnected_one_factor_fin4_connected_extension`

## Source correspondence

* Section 2,  (lines 321–337):
  `exists_connected_isGFFactor_of_forall_isMatching_isSpanningFTree`.
* Section 2, unlabelled corollary (lines 341–350) and Section 1,
  (lines 176–178): `exists_connected_isGFFactor_of_hasGFFactor_of_hasSpanningFTree`.
* Section 1,  (lines 168–171):
  `exists_connected_isGFFactor_add_one_of_hasHamiltonianPath`,
  `exists_connected_isGFFactor_add_one_of_two_le_of_hasHamiltonianPath`.
* Section 1, $k$-factor special case (line 166):
  `exists_connected_isSetFactor_pair_of_hasHamiltonianPath`,
  `exists_connected_isSetFactor_pair_of_isKFactor_of_hasHamiltonianPath`.

## Formalization notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v

namespace Papers.arxiv_2205_06717

/-! ### Private Union Helpers -/

section PrivateUnionHelpers

variable {α : Type u} {β : Type v}

private theorem compatible_union_isSpanningSubgraph {G H₁ H₂ : Graph α β}
    (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    (Graph.Compatible.of_le_le h₁.le h₂.le).union ≤s G := by
  let hc := Graph.Compatible.of_le_le h₁.le h₂.le
  have hV : V(hc.union) = V(G) := by
    rw [hc.vertexSet_union, h₁.vertexSet_eq, h₂.vertexSet_eq, union_self]
  exact ⟨⟨hV.le, fun _ _ _ h ↦ (hc.union_isLink.mp h).elim (·.mono h₁.le) (·.mono h₂.le)⟩, hV⟩

private theorem left_isSpanningSubgraph_union {G H₁ H₂ : Graph α β}
    (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    H₁ ≤s (Graph.Compatible.of_le_le h₁.le h₂.le).union := by
  let hc := Graph.Compatible.of_le_le h₁.le h₂.le
  have hV : V(H₁) = V(hc.union) := by
    rw [hc.vertexSet_union, h₁.vertexSet_eq, h₂.vertexSet_eq, union_self]
  exact ⟨⟨hV.le, fun _ _ _ h ↦ hc.union_isLink.mpr (Or.inl h)⟩, hV⟩

private theorem right_isSpanningSubgraph_union {G H₁ H₂ : Graph α β}
    (h₁ : H₁ ≤s G) (h₂ : H₂ ≤s G) :
    H₂ ≤s (Graph.Compatible.of_le_le h₁.le h₂.le).union := by
  let hc := Graph.Compatible.of_le_le h₁.le h₂.le
  have hV : V(H₂) = V(hc.union) := by
    rw [hc.vertexSet_union, h₁.vertexSet_eq, h₂.vertexSet_eq, union_self]
  exact ⟨⟨hV.le, fun _ _ _ h ↦ hc.union_isLink.mpr (Or.inr h)⟩, hV⟩

end PrivateUnionHelpers

/-! ### Connected-Factor Corollaries and Hamiltonian-Path Theorems -/

section ConnectedFactors

variable {α : Type u} {β : Type v}

/-- If every matching of a finite loopless multigraph `G` extends to a spanning $f'$-tree of `G`
and `f` is positive on `V(G)`, then every $(g, f)$-factor `F` of `G` extends to a connected
$(g, f + f' - 1)$-factor `H` of `G` (`F ≤ H`). -/
theorem exists_connected_isGFFactor_of_forall_isMatching_isSpanningFTree
    {G F : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)]
    {g f f' : V(G) → ℕ} (hf : ∀ v : V(G), 0 < f v)
    (hext : ∀ M : Set E(G), G.IsMatching M →
      ∃ T : Graph α β, G.IsSpanningFTree f' T ∧ Subtype.val '' M ⊆ E(T))
    (hF : G.IsGFFactor g f F) :
    ∃ H : Graph α β, F ≤ H ∧ H.Connected ∧ G.IsGFFactor g (fun v ↦ f v + f' v - 1) H := by
  have hFG : F ≤s G := hF.isSpanningSubgraph
  have : Finite V(F) := hFG.le.finite_vertexSet
  have : F.Loopless := Graph.Loopless.anti hFG.le
  have : Finite E(F) := hFG.le.finite_edgeSet
  obtain ⟨M, hM, hM_comp, hM_ncut⟩ := Graph.exists_isMatching_component_nonCutVertex (F := F)
  let MG : Set E(G) := Set.inclusion hFG.le.edgeSet_mono '' M
  have hMG_val : Subtype.val '' MG = Subtype.val '' M := by rw [← image_comp]; rfl
  obtain ⟨T, hTf', hMT⟩ := hext MG (hM.image_inclusion hFG.le)
  rw [hMG_val] at hMT
  have hT : T.IsSpanningTree G := hTf'.isSpanningTree
  have : T.Loopless := Graph.Loopless.anti hT.le
  have : Finite E(T) := hT.le.finite_edgeSet
  let hcTF := Graph.Compatible.of_le_le hT.le hFG.le
  set G₁ := hcTF.union
  have hG₁G : G₁ ≤s G := compatible_union_isSpanningSubgraph hT.isSpanningSubgraph hFG
  have hTG₁ : T ≤s G₁ := left_isSpanningSubgraph_union hT.isSpanningSubgraph hFG
  have hFG₁ : F ≤s G₁ := right_isSpanningSubgraph_union hT.isSpanningSubgraph hFG
  have : G₁.Loopless := Graph.Loopless.anti hG₁G.le
  have : Finite V(G₁) := hG₁G.le.finite_vertexSet
  have : Finite E(G₁) := hG₁G.le.finite_edgeSet
  obtain ⟨H₀, hH₀G₁, hH₀_conn, hFdel_le, hH₀_deg⟩ :=
    exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree
      hFG₁ hM hM_comp hM_ncut ((Graph.isSpanningTree_def T G₁).mpr ⟨hTG₁, hT.isTree⟩)
  let hcH₀F := Graph.Compatible.of_le_le hH₀G₁.le hFG₁.le
  set H := hcH₀F.union
  have hHG₁ : H ≤s G₁ := compatible_union_isSpanningSubgraph hH₀G₁ hFG₁
  have hH₀H : H₀ ≤s H := left_isSpanningSubgraph_union hH₀G₁ hFG₁
  have hFH : F ≤s H := right_isSpanningSubgraph_union hH₀G₁ hFG₁
  have : H₀.Loopless := Graph.Loopless.anti hH₀G₁.le
  have : H.Loopless := Graph.Loopless.anti (hHG₁.le.trans hG₁G.le)
  have : Finite E(H) := (hHG₁.le.trans hG₁G.le).finite_edgeSet
  have hH_conn : H.Connected :=
    Graph.isTreeConnected_one_iff_connected.mp
      ((Graph.isTreeConnected_one_iff_connected.mpr hH₀_conn).mono_spanning hH₀H)
  refine ⟨H, hFH.le, hH_conn, Graph.isGFFactor_iff_degree.mpr ⟨hHG₁.trans hG₁G, fun v ↦ ?_⟩⟩
  refine ⟨(hF.degree_ge v).trans (hFH.le.degree_mono v.1), ?_⟩
  have hvG₁ : v.1 ∈ V(G₁) := hG₁G.vertexSet_eq.symm ▸ v.2
  have hTf'_v : T.degree v.1 ≤ f' v := hTf'.degree_le v
  have hFf_v : F.degree v.1 ≤ f v := hF.degree_le v
  have hfv_pos : 0 < f v := hf v
  by_cases hinc_M : ∃ e ∈ M, F.Inc e.1 v.1
  · obtain ⟨e, heM, heFv⟩ := hinc_M
    have heT : e.1 ∈ E(T) := hMT ⟨e, heM, rfl⟩
    rcases heFv with ⟨w, heFw⟩
    have heTw : T.IsLink e.1 v.1 w := (hcTF.symm.isLink_congr e.2 heT).mp heFw
    have he_inf : e.1 ∈ (T ⊓ F).incidenceSet v.1 := by
      rw [hcTF.incidenceSet_inf v.1]; exact ⟨heTw.inc_left, heFw.inc_left⟩
    have hinf_pos : 1 ≤ (T ⊓ F).degree v.1 := by
      rw [(T ⊓ F).degree_eq_ncard_incidenceSet v.1]
      exact (ncard_pos ((T ⊓ F).finite_incidenceSet v.1)).mpr ⟨e.1, he_inf⟩
    have hHG₁_le : H.degree v.1 ≤ G₁.degree v.1 := hHG₁.le.degree_mono v.1
    have hmod : G₁.degree v.1 + (T ⊓ F).degree v.1 = T.degree v.1 + F.degree v.1 :=
      hcTF.degree_union_add_degree_inf v.1
    omega
  · push Not at hinc_M
    have hF_sub_H₀ : F.incidenceSet v.1 ⊆ H₀.incidenceSet v.1 := by
      intro g hgv
      have hg_not_M : g ∉ Subtype.val '' M := by rintro ⟨e, heM, rfl⟩; exact hinc_M e heM hgv
      exact hFdel_le.incidenceSet_mono v.1
        (by rw [Graph.incidenceSet_deleteEdges]; exact ⟨hgv, hg_not_M⟩)
    have hH_inc_eq : H.incidenceSet v.1 = H₀.incidenceSet v.1 := by
      rw [hcH₀F.incidenceSet_union v.1, union_eq_left.mpr hF_sub_H₀]
    have hH_deg_eq : H.degree v.1 = H₀.degree v.1 := by
      rw [H.degree_eq_ncard_incidenceSet v.1, hH_inc_eq, ← H₀.degree_eq_ncard_incidenceSet v.1]
    have hH₀_bound := (hH₀_deg v.1 hvG₁).2
    omega

/-- If a finite loopless multigraph `G` contains a $(g, f)$-factor and a spanning $f'$-tree with
`0 < f v` for all `v : V(G)`, then `G` contains a connected $(g, f + f' - 1)$-factor. -/
theorem exists_connected_isGFFactor_of_hasGFFactor_of_hasSpanningFTree
    {G : Graph α β} [G.Loopless] [Finite V(G)] [Finite E(G)]
    {g f f' : V(G) → ℕ} (hF : G.HasGFFactor g f) (hT : G.HasSpanningFTree f')
    (hf : ∀ v : V(G), 0 < f v) :
    ∃ H : Graph α β, H.Connected ∧ G.IsGFFactor g (fun v ↦ f v + f' v - 1) H := by
  obtain ⟨F, hF_fac⟩ := Graph.hasGFFactor_iff.mp hF
  obtain ⟨T, hT_ftree⟩ := Graph.hasSpanningFTree_iff.mp hT
  have : Finite V(F) := hF_fac.le.finite_vertexSet
  obtain ⟨M, hM, hM_comp, hM_ncut⟩ := Graph.exists_isMatching_component_nonCutVertex (F := F)
  obtain ⟨H, hHG, hH_conn, -, hH_deg⟩ :=
    exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree
      hF_fac.isSpanningSubgraph hM hM_comp hM_ncut hT_ftree.isSpanningTree
  refine ⟨H, hH_conn, Graph.isGFFactor_iff_degree.mpr ⟨hHG, fun v ↦ ?_⟩⟩
  have hgle := hF_fac.degree_ge v
  have hfle := hF_fac.degree_le v
  have hTle := hT_ftree.degree_le v
  have hfv := hf v
  obtain ⟨hFH, hHT⟩ := hH_deg v.1 v.2
  exact ⟨by omega, by omega⟩

/-- If a finite-edge loopless multigraph `G` contains a $(g, f)$-factor with `0 < f v` on `V(G)`
and a Hamiltonian path, then `G` contains a connected $(g, f + 1)$-factor. -/
theorem exists_connected_isGFFactor_add_one_of_hasHamiltonianPath
    {G : Graph α β} [G.Loopless] [Finite E(G)] {g f : V(G) → ℕ}
    (hF : G.HasGFFactor g f) (hp : G.HasHamiltonianPath) (hf : ∀ v : V(G), 0 < f v) :
    ∃ H : Graph α β, H.Connected ∧ G.IsGFFactor g (fun v ↦ f v + 1) H := by
  have : Finite V(G) := by
    obtain ⟨_, _, _, hp'⟩ := Graph.hasHamiltonianPath_iff.mp hp
    exact hp'.finite_vertexSet.to_subtype
  obtain ⟨H, hH_conn, hH_fac⟩ :=
    exists_connected_isGFFactor_of_hasGFFactor_of_hasSpanningFTree hF hp.hasSpanningFTree_two hf
  refine ⟨H, hH_conn, hH_fac.mono_bounds (fun _ ↦ le_rfl) fun v ↦ ?_⟩
  have := hf v
  omega

/-- If a finite-edge loopless multigraph `G` contains a $(g, f)$-factor with `2 ≤ g v` on `V(G)`
and a Hamiltonian path, then `G` contains a connected $(g, f + 1)$-factor. -/
theorem exists_connected_isGFFactor_add_one_of_two_le_of_hasHamiltonianPath
    {G : Graph α β} [G.Loopless] [Finite E(G)] {g f : V(G) → ℕ}
    (hF : G.HasGFFactor g f) (hp : G.HasHamiltonianPath) (hg : ∀ v : V(G), 2 ≤ g v) :
    ∃ H : Graph α β, H.Connected ∧ G.IsGFFactor g (fun v ↦ f v + 1) H := by
  obtain ⟨F, hF_fac⟩ := Graph.hasGFFactor_iff.mp hF
  exact exists_connected_isGFFactor_add_one_of_hasHamiltonianPath hF hp fun v ↦ by
    have := hg v
    have := hF_fac.le_bounds v
    omega

/-- If a finite-edge loopless multigraph `G` contains a `{k}`-factor (`0 < k`) and a Hamiltonian
path, then `G` contains a connected `{k, k + 1}`-factor. -/
theorem exists_connected_isSetFactor_pair_of_hasHamiltonianPath
    {G : Graph α β} [G.Loopless] [Finite E(G)] {k : ℕ} (hk : 0 < k)
    (hF : G.HasSetFactor {(k : ℤ)}) (hp : G.HasHamiltonianPath) :
    ∃ H : Graph α β, H.Connected ∧ G.IsSetFactor {(k : ℤ), (k : ℤ) + 1} H := by
  obtain ⟨F, hF_set⟩ := Graph.hasSetFactor_iff.mp hF
  have hF_gf : G.IsGFFactor (fun _ ↦ k) (fun _ ↦ k) F := by
    rw [G.isGFFactor_iff_isSetFactor_Icc k k F, Icc_self]
    exact hF_set
  obtain ⟨H, hH_conn, hH_gf⟩ :=
    exists_connected_isGFFactor_add_one_of_hasHamiltonianPath
      (Graph.hasGFFactor_iff.mpr ⟨F, hF_gf⟩) hp (fun _ ↦ hk)
  have hH_icc : G.IsSetFactor (Icc (k : ℤ) ((k + 1 : ℕ) : ℤ)) H :=
    (G.isGFFactor_iff_isSetFactor_Icc k (k + 1) H).mp hH_gf
  refine ⟨H, hH_conn, hH_icc.mono_set fun z hz ↦ ?_⟩
  rw [mem_Icc] at hz
  rw [mem_insert_iff, mem_singleton_iff]
  omega

/-- If a finite-edge loopless multigraph `G` contains a `k`-factor (`0 < k`) and a Hamiltonian
path, then `G` contains a connected `{k, k + 1}`-factor. -/
theorem exists_connected_isSetFactor_pair_of_isKFactor_of_hasHamiltonianPath
    {G : Graph α β} [G.Loopless] [Finite E(G)] {k : ℕ} (hk : 0 < k)
    (hF : ∃ F : Graph α β, G.IsKFactor k F) (hp : G.HasHamiltonianPath) :
    ∃ H : Graph α β, H.Connected ∧ G.IsSetFactor {(k : ℤ), (k : ℤ) + 1} H := by
  obtain ⟨F, hF_k⟩ := hF
  rw [G.isKFactor_def, G.isFFactor_def] at hF_k
  have hF_set : G.IsSetFactor {(k : ℤ)} F := by
    rw [← Icc_self, ← G.isGFFactor_iff_isSetFactor_Icc k k F]
    exact hF_k
  exact exists_connected_isSetFactor_pair_of_hasHamiltonianPath
    hk (Graph.hasSetFactor_iff.mpr ⟨F, hF_set⟩) hp

end ConnectedFactors

/-! ### Four-Vertex Multigraph Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

private def benchEnds : Fin 5 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 3)
  | 3 => s(3, 0)
  | 4 => s(1, 2)

private def benchGraph : Graph (Fin 4) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := s(x, y) = benchEnds e
  isLink_symm _ _ := { symm _ _ h := by rwa [Sym2.eq_swap] }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    (Sym2.eq_iff.mp (h₁.trans h₂.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
      obtain ⟨x, y⟩ := benchEnds e
      exact ⟨x, y, rfl⟩,
    fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

private instance instLooplessBenchGraph : benchGraph.Loopless where
  not_isLoopAt := by change ∀ (e : Fin 5) (x : Fin 4), s(x, x) ≠ benchEnds e; decide

private theorem benchGraph_not_simple : ¬ benchGraph.Simple := by
  intro hS
  have heq : (1 : Fin 5) = 4 := hS.eq_of_isLink (x := 1) (y := 2) rfl rfl
  omega

private theorem benchGraph_isLink_0 : benchGraph.IsLink 0 0 1 := rfl
private theorem benchGraph_isLink_1 : benchGraph.IsLink 1 1 2 := rfl
private theorem benchGraph_isLink_2 : benchGraph.IsLink 2 2 3 := rfl

private def benchHamWalk : benchGraph.Walk 0 3 :=
  Graph.Walk.cons 0 benchGraph_isLink_0
    (Graph.Walk.cons 1 benchGraph_isLink_1 (Graph.Walk.cons 2 benchGraph_isLink_2 Graph.Walk.nil))

private theorem benchHamWalk_support : benchHamWalk.support = [0, 1, 2, 3] := by
  rw [benchHamWalk, Graph.Walk.support_cons, Graph.Walk.support_cons,
    Graph.Walk.support_cons, Graph.Walk.support_nil]

private theorem benchHamWalk_isHamiltonianPath : benchHamWalk.IsHamiltonianPath := by
  rw [Graph.Walk.isHamiltonianPath_def]
  refine ⟨?_, ?_⟩
  · rw [Graph.Walk.isPath_def, benchHamWalk_support]; decide
  · ext w
    simp only [Graph.Walk.mem_vertexSet_iff, benchHamWalk_support, List.mem_cons,
      List.not_mem_nil, or_false]
    change _ ↔ w ∈ (Set.univ : Set (Fin 4))
    fin_cases w <;> decide

private theorem benchFactor_degree (v : Fin 4) :
    (benchGraph.restrict ({0, 2} : Set (Fin 5))).degree v = 1 := by
  classical
  rw [benchGraph.degree_restrict ({0, 2} : Set (Fin 5)) v]
  have hset : benchGraph.incidenceSet v ∩ ({0, 2} : Set (Fin 5)) =
      ((Finset.univ.filter fun e : Fin 5 ↦
        s(v, (0 : Fin 4)) = benchEnds e ∨ s(v, 1) = benchEnds e ∨
          s(v, 2) = benchEnds e ∨ s(v, 3) = benchEnds e) ∩ {0, 2} : Finset (Fin 5)) := by
    ext e
    simp only [mem_inter_iff, Graph.mem_incidenceSet, Finset.coe_inter, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff]
    refine and_congr_left fun _ ↦ ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ?_⟩
    · change s(v, w) = benchEnds e at hw
      fin_cases w
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr (Or.inl hw))
      · exact Or.inr (Or.inr (Or.inr hw))
    · rcases h with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  rw [hset, ncard_coe_finset]
  fin_cases v <;> decide

private theorem benchFactor_not_reachable_zero_two :
    ¬ (benchGraph.restrict ({0, 2} : Set (Fin 5))).Reachable 0 2 := by
  let F := benchGraph.restrict ({0, 2} : Set (Fin 5))
  intro hr
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  have hclosed : ∀ {a b : Fin 4}, F.Walk a b → (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons a₁ a₂ _ e h _ ih =>
      refine ih ?_
      obtain ⟨he02, hlink⟩ := h
      change s(a₁, a₂) = benchEnds e at hlink
      rcases he02 with rfl | rfl <;> fin_cases a₁ <;> fin_cases a₂ <;> simp_all [benchEnds]
  rcases hclosed p (Or.inl rfl) with h0 | h1 <;> omega

/-- Non-vacuity witness on four vertices (`Fin 4`): there exist a finite loopless multigraph
`G : Graph (Fin 4) (Fin 5)` with parallel edges (`¬ G.Simple`), a disconnected `(1, 1)`-factor `F`
of `G` having two distinct nontrivial connected components, a matching `M : Set E(F)` picking a
unique edge from each nontrivial connected component incident to a non-cut vertex of `F`, and a
spanning $2$-tree `T` of `G`, jointly inhabiting the hypotheses of
`exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree` and
`exists_connected_isGFFactor_of_hasGFFactor_of_hasSpanningFTree` and yielding a connected
`{1, 2}`-factor of `G`. -/
theorem exists_disconnected_one_factor_fin4_connected_extension :
    ∃ G F T : Graph (Fin 4) (Fin 5),
      V(G).Finite ∧ E(G).Finite ∧ G.Loopless ∧
      ∃ M : Set E(F),
        ¬ G.Simple ∧
        G.IsGFFactor (fun _ ↦ 1) (fun _ ↦ 1) F ∧
        ¬ F.Connected ∧
        (∃ C₁ C₂ : F.ConnectedComponent,
          C₁ ≠ C₂ ∧ V(C₁.1).Nontrivial ∧ V(C₂.1).Nontrivial) ∧
        F.IsMatching M ∧
        (∀ C : F.ConnectedComponent, V(C.1).Nontrivial →
          ∃! e : E(F), e ∈ M ∧ e.1 ∈ E(C.1)) ∧
        (∀ e ∈ M, ∃ x, F.Inc e.1 x ∧ ¬ F.IsCutVertex x) ∧
        G.IsSpanningFTree (fun _ ↦ 2) T ∧
        (∃ H : Graph (Fin 4) (Fin 5), H.Connected ∧ G.IsSetFactor {1, 2} H) := by
  let G := benchGraph
  let F := G.restrict ({0, 2} : Set (Fin 5))
  let T := G.restrict {e | e ∈ benchHamWalk.edges}
  have : Finite V(F) := Set.toFinite V(F)
  have hFG : F ≤s G := G.restrict_isSpanningSubgraph {0, 2}
  have hF_gf : G.IsGFFactor (fun _ ↦ 1) (fun _ ↦ 1) F :=
    Graph.isGFFactor_iff_degree.mpr ⟨hFG, fun v ↦ by
      rw [benchFactor_degree v.1]
      exact ⟨le_rfl, le_rfl⟩⟩
  have h0F : (0 : Fin 4) ∈ V(F) := trivial
  have h2F : (2 : Fin 4) ∈ V(F) := trivial
  have hF_nconn : ¬ F.Connected := fun hc ↦
    benchFactor_not_reachable_zero_two (hc.reachable h0F h2F)
  let C₁ := F.connectedComponentOf 0 h0F
  let C₂ := F.connectedComponentOf 2 h2F
  have hC12_ne : C₁ ≠ C₂ := fun heq ↦
    benchFactor_not_reachable_zero_two
      ((F.connectedComponentOf_eq_connectedComponentOf_iff h0F h2F).mp heq)
  have h01_link : F.IsLink 0 0 1 := ⟨Or.inl rfl, rfl⟩
  have h23_link : F.IsLink 2 2 3 := ⟨Or.inr rfl, rfl⟩
  have hC1_nt : V(C₁.1).Nontrivial :=
    ⟨0, F.mem_vertexSet_connectedComponentOf_self h0F,
      1, (F.mem_vertexSet_connectedComponentOf_iff h0F).mpr h01_link.reachable, by decide⟩
  have hC2_nt : V(C₂.1).Nontrivial :=
    ⟨2, F.mem_vertexSet_connectedComponentOf_self h2F,
      3, (F.mem_vertexSet_connectedComponentOf_iff h2F).mpr h23_link.reachable, by decide⟩
  obtain ⟨M, hM, hM_comp, hM_ncut⟩ := Graph.exists_isMatching_component_nonCutVertex (F := F)
  have hT_ftree : G.IsSpanningFTree (fun _ ↦ 2) T :=
    benchHamWalk_isHamiltonianPath.isSpanningFTree_two
  have hF_set : G.HasSetFactor {(1 : ℤ)} :=
    Graph.hasSetFactor_iff.mpr
      ⟨F, ((G.isGFFactor_iff_isSetFactor_Icc 1 1 F).mp hF_gf).mono_set (by simp)⟩
  have hex_H : ∃ H : Graph (Fin 4) (Fin 5), H.Connected ∧ G.IsSetFactor {1, 2} H := by
    simpa using exists_connected_isSetFactor_pair_of_hasHamiltonianPath
      Nat.one_pos hF_set benchHamWalk_isHamiltonianPath.hasHamiltonianPath
  exact ⟨G, F, T, Set.finite_univ, Set.finite_univ, inferInstance, M, benchGraph_not_simple,
    hF_gf, hF_nconn, ⟨C₁, C₂, hC12_ne, hC1_nt, hC2_nt⟩, hM, hM_comp, hM_ncut, hT_ftree, hex_H⟩

end BenchmarkWitness

end Papers.arxiv_2205_06717
