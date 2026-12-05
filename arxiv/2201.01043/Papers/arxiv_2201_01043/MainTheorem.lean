module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Hoang Ha, "Spanning trees of
   $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices", arXiv:2201.01043
   (v1), https://arxiv.org/abs/2201.01043. Original paper copyright (c) 2022 Pham Hoang Ha,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01043.Claim5
public import Papers.arxiv_2201_01043.Claim6
public import Papers.arxiv_2201_01043.BranchTree

/-!
# Main Theorem and Section 2 Applications (`arXiv:2201.01043v1`)

Completes the proof of Theorem 1.15 (`thm-main`) and its Section 2 applications from
Pham Hoang Ha, *Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves and branch
vertices* (`arXiv:2201.01043v1`), under standard Lean axioms:

- `claim7_exists_indep_and_edges_no_oblique`: Claim 4.7 (`claim17`) — existence of an independent
  set `S ⊆ L(T)` of size `m + 2` and at least `k` edges of `T` having no oblique neighbor in `S`.
- `exists_spanningTree_card_leaf_add_branch_le`: Theorem 1.15 (`thm-main`) — for a connected
  $K_{1,4}$-free graph `G` of order `n` and `m ≤ k + 1`, if `σ_{m+2}(G) ≥ n - k` then `G` has a
  spanning tree `T` with `|L(T)| + |B(T)| ≤ m + k + 2`.
- `corollary_sigma_two`: Corollary 2.1 (`m = 0`).
- `theorem_sigma_k_add_three`: Theorem 2.2 (`thm-main1`, `m = k + 1`).
- `theorem_kyaw_hamiltonian_path`: Theorem 1.8(i) (Kyaw) derived as a corollary of Theorem 2.2.
- `theorem_momege_hamiltonian_path`: Theorem 2.3 (`thm-main1a`, Momège) derived from Theorem 2.2.
- `card_branchVertexFinset_le_of_card_leaf_add_branch_le` and `theorem_hanh_branch_vertices`:
  Section 2 remark and Theorem 1.10 (Hanh) derived as a corollary of Theorem 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2201_01043

open SimpleGraph Finset

variable {V : Type*}

/-! ### 1. Claim 4.7 (`claim17`) -/

section Claim7

/-- For a leaf `x` of `T ≤ G`, the unique tree edge incident to `x` belongs to `T.edgeSet` and has
`x` as an oblique neighbor. -/
private theorem exists_incident_edge_oblique {G T : SimpleGraph V} (hT : T.IsTree) (hTG : T ≤ G)
    {x : V} (hx : T.IsLeaf x) :
    ∃ (y : V) (he : s(x, y) ∈ T.edgeSet),
      T.Adj x y ∧ IsObliqueNeighbor G T hT s(x, y) he x := by
  obtain ⟨y, hxy, _⟩ := hx
  have he : s(x, y) ∈ T.edgeSet := T.mem_edgeSet.mpr hxy
  refine ⟨y, he, hxy, ?_⟩
  rw [isObliqueNeighbor_iff, farEndpoint_eq_of_mem_splitSide hT he rfl (hT.self_mem_splitSide x y)]
  exact hTG hxy

/-- Claim 4.7 (`claim17`): in a connected $K_{1,4}$-free graph `G` with an optimal spanning tree
`T` satisfying `m ≤ k + 1` and `m + k + 3 ≤ |L(T)| + |B(T)|`, there exists an independent set
`S ⊆ L(T)` of size `m + 2` and a set `U ⊆ E(T)` of at least `k` edges having no oblique neighbor
in `S`. -/
theorem claim7_exists_indep_and_edges_no_oblique [Fintype V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hG4 : IsStarFree G 4) (hopt : OptimalSpanningTree G T)
    {k m : ℕ} (hmk : m ≤ k + 1)
    (hge : m + k + 3 ≤ T.leafFinset.card + T.branchVertexFinset.card) :
    ∃ S : Finset V,
      G.IsNIndepSet (m + 2) S ∧
      (S : Set V) ⊆ (T.leafFinset : Set V) ∧
      ∃ U : Finset (Sym2 V),
        (U : Set (Sym2 V)) ⊆ T.edgeSet ∧
        k ≤ U.card ∧
        ∀ e ∈ U, ∀ (he : e ∈ T.edgeSet), ∀ s ∈ S, ¬ IsObliqueNeighbor G T hT e he s := by
  classical
  have hTG : T ≤ G := ((optimalSpanningTree_def G T).mp hopt).2.1
  have hB : T.branchVertexSet.Nonempty := branchVertexSet_nonempty_of_sum_ge hT hge
  have hL_ge : m + 2 ≤ T.leafFinset.card := card_leafFinset_ge_of_sum_ge hT hmk hge
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hL_ge
  have hL_indep : G.IsIndepSet (T.leafFinset : Set V) := claim1_leaves_indep hopt hB
  have hL_pseudo : IsPseudoindependent G T hT (T.leafFinset : Set V) :=
    claim5_leaves_pseudoindependent hT hG4 hopt hB
  have hS_indep : G.IsNIndepSet (m + 2) S :=
    ⟨hL_indep.mono (Finset.coe_subset.mpr hS_sub), hS_card⟩
  -- Part 1: one incident tree edge per leaf in `L(T) \ S`
  let leafRem : Finset V := T.leafFinset \ S
  have hleaf_ex : ∀ x ∈ leafRem,
      ∃ (y : V) (he : s(x, y) ∈ T.edgeSet),
        T.Adj x y ∧ IsObliqueNeighbor G T hT s(x, y) he x := fun x hx ↦
    exists_incident_edge_oblique hT hTG (mem_leafFinset.mp (Finset.mem_sdiff.mp hx).1)
  let leafEdge : {x // x ∈ leafRem} → Sym2 V := fun x ↦ s(x.1, (hleaf_ex x.1 x.2).choose)
  have hleafEdge_mem : ∀ x : {x // x ∈ leafRem}, leafEdge x ∈ T.edgeSet := fun x ↦
    (hleaf_ex x.1 x.2).choose_spec.choose
  have hleafEdge_obl : ∀ x : {x // x ∈ leafRem},
      IsObliqueNeighbor G T hT (leafEdge x) (hleafEdge_mem x) x.1 := fun x ↦
    (hleaf_ex x.1 x.2).choose_spec.choose_spec.2
  have hleafEdge_inj : Function.Injective leafEdge := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    by_contra hne
    have hxne : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext h)
    have hadj₁ : T.Adj x₁ (hleaf_ex x₁ hx₁).choose :=
      (hleaf_ex x₁ hx₁).choose_spec.choose_spec.1
    have hmem : x₂ ∈ s(x₁, (hleaf_ex x₁ hx₁).choose) := by
      change s(x₁, (hleaf_ex x₁ hx₁).choose) = s(x₂, (hleaf_ex x₂ hx₂).choose) at heq
      rw [heq]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · exact hxne h1.symm
    · have hG12 : G.Adj x₁ x₂ := hTG (h2 ▸ hadj₁)
      exact hL_indep (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hx₁).1)
        (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hx₂).1) hxne hG12
  let U₁ : Finset (Sym2 V) := leafRem.attach.image leafEdge
  have hU₁_card : U₁.card = T.leafFinset.card - (m + 2) := by
    rw [Finset.card_image_of_injective _ hleafEdge_inj, Finset.card_attach,
      Finset.card_sdiff_of_subset hS_sub, hS_card]
  have hU₁_sub : (U₁ : Set (Sym2 V)) ⊆ T.edgeSet := by
    intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨x, _, rfl⟩
    exact hleafEdge_mem x
  have hU₁_no_obl : ∀ e ∈ U₁, ∀ (he : e ∈ T.edgeSet), ∀ s ∈ S,
      ¬ IsObliqueNeighbor G T hT e he s := by
    intro e he_mem he s hs hobl_s
    rcases Finset.mem_image.mp he_mem with ⟨x, _, rfl⟩
    have hxL : x.1 ∈ (T.leafFinset : Set V) := Finset.mem_coe.mpr (Finset.mem_sdiff.mp x.2).1
    have hsL : s ∈ (T.leafFinset : Set V) := Finset.mem_coe.mpr (hS_sub hs)
    have hne : x.1 ≠ s := fun h ↦ (Finset.mem_sdiff.mp x.2).2 (h ▸ hs)
    exact (isPseudoindependent_iff G T hT _).mp hL_pseudo hxL hsL hne
      ((pseudoadjacent_iff G T hT _ _).mpr ⟨leafEdge x, he, hleafEdge_obl x, hobl_s⟩)
  -- Part 2: one edge per edge of the contracted branch-vertex tree `H = branchTree hT`
  let H := branchTree hT
  have hbranch_ex : ∀ f ∈ H.edgeFinset,
      ∃ (b r : {b : V // T.IsBranchVertex b}) (e : Sym2 V) (he : e ∈ T.edgeSet),
        f = s(b, r) ∧ H.Adj b r ∧ e ∈ (hT.uniquePath b.1 r.1).edges ∧
        ∀ s : V, T.IsLeaf s → ¬ IsObliqueNeighbor G T hT e he s := by
    intro f hf
    have hfE : f ∈ H.edgeSet := mem_edgeFinset.mp hf
    induction f using Sym2.ind with
    | _ b r =>
      have hadj : H.Adj b r := hfE
      have hbr_prop := (branchTree_adj hT).mp hadj
      have hbr_ne : b.1 ≠ r.1 := fun h ↦ hbr_prop.1 (Subtype.ext h)
      obtain ⟨e, he, he_path, hno⟩ :=
        claim6_exists_edge_no_oblique_neighbor hT hG4 hopt hbr_ne b.2 r.2 hbr_prop.2
      exact ⟨b, r, e, he, rfl, hadj, he_path, hno⟩
  let branchEdge : {f // f ∈ H.edgeFinset} → Sym2 V := fun f ↦
    (hbranch_ex f.1 f.2).choose_spec.choose_spec.choose
  have hbranchEdge_mem : ∀ f : {f // f ∈ H.edgeFinset}, branchEdge f ∈ T.edgeSet := fun f ↦
    (hbranch_ex f.1 f.2).choose_spec.choose_spec.choose_spec.choose
  have hbranchEdge_no_leaf : ∀ f : {f // f ∈ H.edgeFinset}, ∀ s : V, T.IsLeaf s →
      ¬ IsObliqueNeighbor G T hT (branchEdge f) (hbranchEdge_mem f) s := fun f ↦
    (hbranch_ex f.1 f.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
  have hbranchEdge_inj : Function.Injective branchEdge := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    by_contra hne
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (Subtype.ext h)
    have hs₁ := (hbranch_ex f₁ hf₁).choose_spec.choose_spec.choose_spec.choose_spec
    have hs₂ := (hbranch_ex f₂ hf₂).choose_spec.choose_spec.choose_spec.choose_spec
    have hm1 : branchEdge ⟨f₁, hf₁⟩ ∈ (hT.uniquePath _ _).edges := hs₁.2.2.1
    have hm2 : branchEdge ⟨f₂, hf₂⟩ ∈ (hT.uniquePath _ _).edges := hs₂.2.2.1
    have hdisj := uniquePath_edges_disjoint_of_branchTree_adj hT hs₁.2.1 hs₂.2.1
      (by rw [← hs₁.1, ← hs₂.1]; exact hfne) hm1
    exact hdisj (heq ▸ hm2)
  let U₂ : Finset (Sym2 V) := H.edgeFinset.attach.image branchEdge
  have hU₂_card : U₂.card + 1 = T.branchVertexFinset.card := by
    rw [Finset.card_image_of_injective _ hbranchEdge_inj, Finset.card_attach]
    exact card_edgeFinset_branchTree hT hB
  have hU₂_sub : (U₂ : Set (Sym2 V)) ⊆ T.edgeSet := by
    intro e he
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨f, _, rfl⟩
    exact hbranchEdge_mem f
  have hU₂_no_obl : ∀ e ∈ U₂, ∀ (he : e ∈ T.edgeSet), ∀ s ∈ S,
      ¬ IsObliqueNeighbor G T hT e he s := by
    intro e he_mem he s hs
    rcases Finset.mem_image.mp he_mem with ⟨f, _, rfl⟩
    exact hbranchEdge_no_leaf f s (mem_leafFinset.mp (hS_sub hs))
  have hU_disj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨f, _, hfeq⟩
    have hxL : T.IsLeaf x.1 := mem_leafFinset.mp (Finset.mem_sdiff.mp x.2).1
    have hno := hbranchEdge_no_leaf f x.1 hxL
    have hobl := hleafEdge_obl x
    have hconv : ∀ (e₁ e₂ : Sym2 V) (h₁ : e₁ ∈ T.edgeSet) (h₂ : e₂ ∈ T.edgeSet),
        e₁ = e₂ → IsObliqueNeighbor G T hT e₁ h₁ x.1 → IsObliqueNeighbor G T hT e₂ h₂ x.1 := by
      rintro e _ _ _ rfl h
      exact h
    exact hno
      (hconv (leafEdge x) (branchEdge f) (hleafEdge_mem x) (hbranchEdge_mem f) hfeq.symm hobl)
  refine ⟨S, hS_indep, Finset.coe_subset.mpr hS_sub, U₁ ∪ U₂, ?_, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hU₁_sub hU₂_sub
  · rw [Finset.card_union_of_disjoint hU_disj]
    omega
  · intro e he_mem he s hs
    rcases Finset.mem_union.mp he_mem with he₁ | he₂
    · exact hU₁_no_obl e he₁ he s hs
    · exact hU₂_no_obl e he₂ he s hs

end Claim7

/-! ### 2. Main Theorem (`thm-main`) -/

section MainTheorem

/-- **Theorem 1.15 (`thm-main`)**: Let `k, m` be non-negative integers with `m ≤ k + 1`, and let
`G` be a connected $K_{1,4}$-free graph of order `n`. If $\sigma_{m+2}(G) \ge n - k$ (equivalently
`n ≤ σ_{m+2}(G) + k` in $\mathbb{N}_\infty$), then `G` has a spanning tree `T` with
`|L(T)| + |B(T)| ≤ m + k + 2`. -/
theorem exists_spanningTree_card_leaf_add_branch_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hG4 : IsStarFree G 4) {k m : ℕ} (hmk : m ≤ k + 1)
    (hσ : (Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G (m + 2) + k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      T.leafFinset.card + T.branchVertexFinset.card ≤ m + k + 2 := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨T, hopt⟩ := exists_optimalSpanningTree hG
  have hopt_copy := hopt
  rw [optimalSpanningTree_def] at hopt_copy
  obtain ⟨hT, hTG, _, _⟩ := hopt_copy
  have hge : m + k + 3 ≤ T.leafFinset.card + T.branchVertexFinset.card := hno T hTG hT
  have hB : T.branchVertexSet.Nonempty := branchVertexSet_nonempty_of_sum_ge hT hge
  have hL_pseudo : IsPseudoindependent G T hT (T.leafFinset : Set V) :=
    claim5_leaves_pseudoindependent hT hG4 hopt hB
  obtain ⟨S, hS_indep, hS_sub, U, hU_sub, hU_card, hU_no_obl⟩ :=
    claim7_exists_indep_and_edges_no_oblique hT hG4 hopt hmk hge
  let oblEdges : V → Finset (Sym2 V) := fun v ↦
    T.edgeFinset.filter fun e ↦ ∃ he : e ∈ T.edgeSet, IsObliqueNeighbor G T hT e he v
  have hdeg_eq : ∀ v ∈ S, (oblEdges v).card = G.degree v := fun v _ ↦
    card_obliqueEdges_eq_degree hT v
  have hpair_disj : Set.PairwiseDisjoint (S : Set V) oblEdges := by
    intro u hu v hv huv
    rw [Function.onFun, Finset.disjoint_left]
    intro e heu hev
    obtain ⟨heT, hobl_u⟩ := (Finset.mem_filter.mp heu).2
    obtain ⟨_, hobl_v⟩ := (Finset.mem_filter.mp hev).2
    exact (isPseudoindependent_iff G T hT _).mp hL_pseudo (hS_sub hu) (hS_sub hv) huv
      ((pseudoadjacent_iff G T hT u v).mpr ⟨e, heT, hobl_u, hobl_v⟩)
  have hbiUnion_disj : Disjoint (S.biUnion oblEdges) U := by
    rw [Finset.disjoint_left]
    intro e heS heU
    rcases Finset.mem_biUnion.mp heS with ⟨s, hs, hes⟩
    obtain ⟨heT, hobl_s⟩ := (Finset.mem_filter.mp hes).2
    exact hU_no_obl e heU heT s hs hobl_s
  have hsub_edges : S.biUnion oblEdges ∪ U ⊆ T.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with heS | heU
    · rcases Finset.mem_biUnion.mp heS with ⟨_, _, hes⟩
      exact (Finset.mem_filter.mp hes).1
    · exact mem_edgeFinset.mpr (hU_sub (Finset.mem_coe.mpr heU))
  have hsum_le : (∑ v ∈ S, G.degree v) + k ≤ T.edgeFinset.card := by
    calc (∑ v ∈ S, G.degree v) + k
        = (∑ v ∈ S, (oblEdges v).card) + k := by
          rw [Finset.sum_congr rfl fun v hv ↦ (hdeg_eq v hv).symm]
      _ = (S.biUnion oblEdges).card + k := by rw [Finset.card_biUnion hpair_disj]
      _ ≤ (S.biUnion oblEdges).card + U.card := Nat.add_le_add_left hU_card _
      _ = (S.biUnion oblEdges ∪ U).card := (Finset.card_union_of_disjoint hbiUnion_disj).symm
      _ ≤ T.edgeFinset.card := Finset.card_le_card hsub_edges
  have htree_card : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hσ_le : minIndepDegreeSum G (m + 2) ≤ ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) :=
    minIndepDegreeSum_le_of_isNIndepSet hS_indep
  have hle_top : (Fintype.card V : ℕ∞) ≤ ((∑ v ∈ S, G.degree v + k : ℕ) : ℕ∞) := by
    calc (Fintype.card V : ℕ∞)
        ≤ minIndepDegreeSum G (m + 2) + k := hσ
      _ ≤ ((∑ v ∈ S, G.degree v : ℕ) : ℕ∞) + k := add_le_add_left hσ_le _
      _ = ((∑ v ∈ S, G.degree v + k : ℕ) : ℕ∞) := by norm_cast
  have hle_nat : Fintype.card V ≤ (∑ v ∈ S, G.degree v) + k := Nat.cast_le.mp hle_top
  omega

end MainTheorem

/-! ### 3. Section 2 Applications -/

section Applications

/-- **Corollary 2.1**: Setting `m = 0` in Theorem 1.15, every connected $K_{1,4}$-free graph `G`
of order `n` with $\sigma_2(G) \ge n - k$ has a spanning tree `T` with
`|L(T)| + |B(T)| ≤ k + 2`. -/
theorem corollary_sigma_two [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hG4 : IsStarFree G 4) {k : ℕ}
    (hσ : (Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G 2 + k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      T.leafFinset.card + T.branchVertexFinset.card ≤ k + 2 := by
  simpa using exists_spanningTree_card_leaf_add_branch_le hG hG4 (k := k) (m := 0) (by omega) hσ

/-- **Theorem 2.2 (`thm-main1`)**: Setting `m = k + 1` in Theorem 1.15, every connected
$K_{1,4}$-free graph `G` of order `n` with $\sigma_{k+3}(G) \ge n - k$ has a spanning tree `T`
with `|L(T)| + |B(T)| ≤ 2k + 3`. -/
theorem theorem_sigma_k_add_three [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hG4 : IsStarFree G 4) {k : ℕ}
    (hσ : (Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G (k + 3) + k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      T.leafFinset.card + T.branchVertexFinset.card ≤ 2 * k + 3 := by
  obtain ⟨T, hTG, hT, hle⟩ :=
    exists_spanningTree_card_leaf_add_branch_le hG hG4 (k := k) (m := k + 1) le_rfl hσ
  exact ⟨T, hTG, hT, by omega⟩

/-- **Theorem 1.8(i) (Kyaw)** derived as a corollary of Theorem 2.2 (`k = 0`): every connected
$K_{1,4}$-free graph `G` of order `n` with $\sigma_3(G) \ge n$ has a Hamiltonian path. -/
theorem theorem_kyaw_hamiltonian_path [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hG4 : IsStarFree G 4)
    (hσ : (Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G 3) :
    G.HasHamiltonianPath := by
  obtain ⟨T, hTG, hT, hle⟩ := theorem_sigma_k_add_three hG hG4 (k := 0) (by simpa using hσ)
  exact hasHamiltonianPath_of_card_leaf_add_branch_le_three hTG hT (by simpa using hle)

/-- **Theorem 2.3 (`thm-main1a`, Momège)** derived as a corollary of Theorem 2.2: every connected
$K_{1,4}$-free graph `G` of order `n` with $\sigma_2(G) \ge \frac{2}{3} n$ (equivalently
`2 * n ≤ 3 * σ_2(G)` in $\mathbb{N}_\infty$) has a Hamiltonian path. -/
theorem theorem_momege_hamiltonian_path [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hG4 : IsStarFree G 4)
    (hσ : 2 * (Fintype.card V : ℕ∞) ≤ 3 * minIndepDegreeSum G 2) :
    G.HasHamiltonianPath := by
  have h2le : 2 * (Fintype.card V : ℕ∞) ≤ 2 * minIndepDegreeSum G 3 :=
    hσ.trans three_mul_minIndepDegreeSum_two_le_two_mul_three
  have hσ3 : (Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G 3 := by
    cases h : minIndepDegreeSum G 3 with
    | top => exact le_top
    | coe d =>
      rw [h] at h2le
      norm_cast at h2le ⊢
      omega
  exact theorem_kyaw_hamiltonian_path hG hG4 hσ3

/-- Any finite tree `T` with `|L(T)| + |B(T)| ≤ 2k + 3` has at most `k` branch vertices. -/
theorem card_branchVertexFinset_le_of_card_leaf_add_branch_le [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {k : ℕ}
    (hle : T.leafFinset.card + T.branchVertexFinset.card ≤ 2 * k + 3) :
    T.branchVertexFinset.card ≤ k := by
  by_cases hnt : Nontrivial V
  · have hLB := hT.card_branchVertexFinset_add_two_le_card_leafFinset
    omega
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hB0 : T.branchVertexFinset = ∅ := by
      ext v
      simp only [mem_branchVertexFinset, Finset.notMem_empty, iff_false]
      rintro ⟨u₁, u₂, _, _, _, _, hne, _, _⟩
      exact hne (Subsingleton.elim u₁ u₂)
    rw [hB0, Finset.card_empty]
    exact Nat.zero_le k

/-- **Theorem 1.10 (Hanh)** derived as a corollary of Theorem 2.2: every connected $K_{1,4}$-free
graph `G` of order `n` with $\sigma_{k+3}(G) \ge n - k$ has a spanning tree `T` with at most `k`
branch vertices. -/
theorem theorem_hanh_branch_vertices [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hG4 : IsStarFree G 4) {k : ℕ}
    (hσ : (Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G (k + 3) + k) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ T.branchVertexFinset.card ≤ k := by
  obtain ⟨T, hTG, hT, hle⟩ := theorem_sigma_k_add_three hG hG4 hσ
  exact ⟨T, hTG, hT, card_branchVertexFinset_le_of_card_leaf_add_branch_le hT hle⟩

end Applications

end Papers.arxiv_2201_01043
