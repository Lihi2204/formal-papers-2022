module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović,
   "Assigned rational functions of a rooted tree", arXiv:2203.00090 (v1),
   https://arxiv.org/abs/2203.00090 (Appl. Math. Comput. Sci. 7 (2023) 1-16).
   Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2203_00090.AssignedRatFunc
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

/-!
# Spectrum-Preserving Tree Merging Procedure

Formalizes Section 4 (, lines 956–1085) of
`main.tex` (`arXiv:2203.00090v1`):

1. **Multiset spectrum inclusion and eigenvalue multiplicity**: establishes the equivalence
   `sum_spectrumMultiset_le_iff` between multiset spectrum inclusion
   $\sigma(T_0) \supseteq \bigcup_{j=1}^k \sigma(T_j)$ (`SimpleGraph.spectrumMultiset`) and the
   pointwise multiplicity inequality $\mu(T_0, \lambda) \ge \sum_{j=1}^k \mu(T_j, \lambda)$
   (`SimpleGraph.eigenvalueMultiplicity`).
2. **Sector subtree invariance and root rational function decomposition**: shows that for any
   finite rooted tree `(G, hG, o)` and vertex `u`, the induced subgraph `G.induce (hG.sector o u)`
   is a tree rooted at `⟨u, hG.self_mem_sector o u⟩` whose adjacency assigned rational function
   agrees with `adjAssignedRatFunc hG o R` on `hG.sector o u` over any integral domain `R`, and
   deduces the root monic-quotient representations of `adjAssignedRatFunc hG o ℤ o` over `ℤ[X]`
   and `adjAssignedRatFunc hG o ℝ o` over `ℝ[X]` whose numerator root multiplicities coincide
   with `G.eigenvalueMultiplicity`.
3. **Explicit tree merging construction (`mergedTree`) and multiplicity bounds**: constructs the
   merged rooted tree `mergedTree T o α` obtained by joining $\alpha_j$ copies of each rooted
   tree $(T_j, o_j)$ to a new common root `none`, proves `mergedTree_isTree` and the canonical
   graph isomorphism `mergedTreeIsoOfRootChildren : mergedTree T o α ≃g T₀`, establishes the
   general and specialized eigenvalue multiplicity lower bounds
   $\mu(T_0, \lambda) \ge \sum_{j=1}^k (\alpha_j - 1)\mu(T_j, \lambda)$ together with the
   spectrum-preserving doubling specialization $\alpha_1 = \cdots = \alpha_k = 2$ (both as a
   multiset spectrum inequality and as a set inclusion), and completes the alternative branch-pair
   difference eigenvector proof via `SimpleGraph.eigenspace`.

## Main declarations

- **Spectrum multiset & multiplicity**: `sum_spectrumMultiset_le_iff`.
- **Sector invariance & root rational function**: `isTree_induce_sector`,
  `assignedRatFunc_induce_sector`, `adjAssignedRatFunc_induce_sector`, `adjAssignedRatFunc_iso`,
  `charpoly_adjMatrix_eq_adjAssignedRatFunc_mul_prod_children`,
  `exists_int_poly_rootMultiplicity_eq_adjAssignedRatFunc`,
  `exists_rootMultiplicity_eq_adjAssignedRatFunc`.
- **Merged tree construction**: `MergedTreeVertex`, `mergedTree`, `mergedTree_isTree`,
  `mergedTreeRootChildrenEquiv`, `mem_sector_mergedTree_rootChild_iff`, `mergedTreeSectorIso`,
  `mergedTreeSectorIso_root`, `mergedTreeIsoOfRootChildren`.
- **Multiplicity lower bounds & spectrum inclusion**:
  `le_eigenvalueMultiplicity_of_rootChildren_iso`, `le_eigenvalueMultiplicity_mergedTree`,
  `sum_eigenvalueMultiplicity_le_of_double_rootChildren`,
  `sum_eigenvalueMultiplicity_le_mergedTree_two`,
  `sum_spectrumMultiset_le_of_double_rootChildren`, `sum_spectrumMultiset_le_mergedTree_two`,
  `iUnion_range_adjEigenvalues_subset_mergedTree_two`.
- **Branch-difference eigenvectors & alternative proof**: `mergedBranchDiffVec`,
  `mergedBranchDiffVec_none`, `mergedBranchDiffVec_some_zero`, `mergedBranchDiffVec_some_target`,
  `mergedBranchDiffVec_some_other_branch`, `mergedBranchDiffVec_some_other_copy`,
  `adjMatrix_mulVec_mergedBranchDiffVec`, `mergedBranchDiffVec_mem_eigenspace`,
  `linearIndependent_mergedBranchDiffVec`, `le_eigenvalueMultiplicity_mergedTree_via_eigenvectors`,
  `le_eigenvalueMultiplicity_of_rootChildren_iso_via_eigenvectors`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.00090v1`):
- Section 4, Eqs. `\eqref{preserving_formula}`–`\eqref{preserving_formula_2}` (lines 958–965, 992):
  `sum_spectrumMultiset_le_iff`, `sum_spectrumMultiset_le_of_double_rootChildren`,
  `sum_spectrumMultiset_le_mergedTree_two`, `iUnion_range_adjEigenvalues_subset_mergedTree_two`.
- Section 4, Theorem  (lines 968–978, proof lines 1025–1070):
  `MergedTreeVertex`, `mergedTree`, `mergedTree_isTree`,
  `le_eigenvalueMultiplicity_of_rootChildren_iso`, `le_eigenvalueMultiplicity_mergedTree`.
- Section 4, Corollary  (lines 981–991):
  `sum_eigenvalueMultiplicity_le_of_double_rootChildren`,
  `sum_eigenvalueMultiplicity_le_mergedTree_two`.
- Section 4, Lemma  (lines 995–1019): `isTree_induce_sector`,
  `adjAssignedRatFunc_induce_sector`,
  `charpoly_adjMatrix_eq_adjAssignedRatFunc_mul_prod_children`,
  `exists_int_poly_rootMultiplicity_eq_adjAssignedRatFunc`,
  `exists_rootMultiplicity_eq_adjAssignedRatFunc`.
- Section 4, Remark (lines 1073–1084): `mergedBranchDiffVec`,
  `adjMatrix_mulVec_mergedBranchDiffVec`, `mergedBranchDiffVec_mem_eigenspace`,
  `linearIndependent_mergedBranchDiffVec`, `mergedTreeIsoOfRootChildren`,
  `le_eigenvalueMultiplicity_mergedTree_via_eigenvectors`,
  `le_eigenvalueMultiplicity_of_rootChildren_iso_via_eigenvectors`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2203_00090

open SimpleGraph

/-! ### 1. Eigenvalue Multiplicity and Multiset Spectrum Inclusion -/

section EigenvalueMultiplicity

private lemma rootMultiplicity_charpoly_adjMatrix_eq_eigenvalueMultiplicity {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    ((G.adjMatrix ℝ).charpoly).rootMultiplicity lam = G.eigenvalueMultiplicity lam := by
  rw [G.eigenvalueMultiplicity_def, G.spectrumMultiset_def, Polynomial.count_roots]

/-- Multiset inclusion of the adjacency spectra $\sum_{j=1}^k \sigma(T_j) \le \sigma(T_0)$ is
equivalent to the pointwise multiplicity inequality
$\sum_{j=1}^k \mu(T_j, \lambda) \le \mu(T_0, \lambda)$ for all $\lambda \in \mathbb{R}$. -/
theorem sum_spectrumMultiset_le_iff {k : ℕ}
    {W : Fin k → Type*} [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (T : ∀ j, SimpleGraph (W j)) [∀ j, DecidableRel (T j).Adj]
    {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj] :
    (∑ j : Fin k, (T j).spectrumMultiset) ≤ T₀.spectrumMultiset ↔
      ∀ lam : ℝ, ∑ j : Fin k, (T j).eigenvalueMultiplicity lam ≤
        T₀.eigenvalueMultiplicity lam := by
  simp only [Multiset.le_iff_count, Multiset.count_sum',
    count_spectrumMultiset_eq_eigenvalueMultiplicity]

end EigenvalueMultiplicity

/-! ### 2. Sector Subtree Invariance and Root Rational Function Decomposition -/

section SectorAndRootRatFunc

private lemma mem_sector_of_mem_uniquePath_support {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) {o u x w : V} (hx : x ∈ hG.sector o u)
    (hw : w ∈ (hG.uniquePath u x).support) : w ∈ hG.sector o u := by
  have h1 : G.dist o u + G.dist u x = G.dist o x :=
    hG.isAncestor_iff_dist_add_dist_eq.mp hx
  have h2 : G.dist u w + G.dist w x = G.dist u x :=
    hG.dist_add_dist_eq_of_mem_uniquePath_support hw
  have h3 : G.dist o w ≤ G.dist o u + G.dist u w := by
    have hlen := G.dist_le ((hG.uniquePath o u).append (hG.uniquePath u w))
    rwa [Walk.length_append, hG.uniquePath_length_eq_dist, hG.uniquePath_length_eq_dist] at hlen
  have h4 : G.dist o x ≤ G.dist o w + G.dist w x := by
    have hlen := G.dist_le ((hG.uniquePath o w).append (hG.uniquePath w x))
    rwa [Walk.length_append, hG.uniquePath_length_eq_dist, hG.uniquePath_length_eq_dist] at hlen
  rw [IsTree.mem_sector_iff, hG.isAncestor_iff_dist_add_dist_eq]
  omega

private def induceWalkOfSupport {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s),
      (∀ z ∈ p.support, z ∈ s) → (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := y) hxy tail, ha, hb, hp =>
    have hy : y ∈ s := hp y (List.mem_cons_of_mem _ tail.start_mem_support)
    have hadj : (G.induce s).Adj ⟨_, ha⟩ ⟨y, hy⟩ := hxy
    .cons hadj (induceWalkOfSupport tail hy hb
      fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

/-- For any rooted tree `(G, hG, o)` and vertex `u`, the induced subgraph on the sector
`hG.sector o u` is a tree. -/
theorem isTree_induce_sector {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o u : V) :
    (G.induce (hG.sector o u)).IsTree := by
  let u₀ : hG.sector o u := ⟨u, hG.self_mem_sector o u⟩
  have hreach : ∀ x : hG.sector o u, (G.induce (hG.sector o u)).Reachable u₀ x := by
    intro x
    let p : G.Walk u x.1 := hG.uniquePath u x.1
    have hp : ∀ z ∈ p.support, z ∈ hG.sector o u :=
      fun z hz ↦ mem_sector_of_mem_uniquePath_support hG x.2 hz
    exact ⟨induceWalkOfSupport p u₀.2 x.2 hp⟩
  have hconn : (G.induce (hG.sector o u)).Connected :=
    { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y)
      nonempty := ⟨u₀⟩ }
  let emb : G.induce (hG.sector o u) ↪g G := SimpleGraph.Embedding.induce (hG.sector o u)
  have hacyc : (G.induce (hG.sector o u)).IsAcyclic :=
    hG.isAcyclic.comap emb.toHom emb.injective
  exact ⟨hconn, hacyc⟩

private lemma uniquePath_induce_sector_map {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o u : V) (x : hG.sector o u) :
    ((isTree_induce_sector hG o u).uniquePath ⟨u, hG.self_mem_sector o u⟩ x).map
      (SimpleGraph.Embedding.induce (hG.sector o u) : G.induce (hG.sector o u) ↪g G).toHom =
      hG.uniquePath u x.1 := by
  let emb : G.induce (hG.sector o u) ↪g G := SimpleGraph.Embedding.induce (hG.sector o u)
  have hpath :
      (((isTree_induce_sector hG o u).uniquePath ⟨u, hG.self_mem_sector o u⟩ x).map
        emb.toHom).IsPath :=
    ((isTree_induce_sector hG o u).uniquePath_isPath _ _).map emb.injective
  exact hG.uniquePath_eq_of_isPath hpath

private lemma dist_induce_sector_eq {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o u : V) (x : hG.sector o u) :
    (G.induce (hG.sector o u)).dist ⟨u, hG.self_mem_sector o u⟩ x = G.dist u x.1 := by
  let emb : G.induce (hG.sector o u) ↪g G := SimpleGraph.Embedding.induce (hG.sector o u)
  rw [← (isTree_induce_sector hG o u).uniquePath_length_eq_dist, ← hG.uniquePath_length_eq_dist,
    ← Walk.length_map emb.toHom
      ((isTree_induce_sector hG o u).uniquePath ⟨u, hG.self_mem_sector o u⟩ x),
    uniquePath_induce_sector_map]; rfl

private lemma isChild_induce_sector_iff {V : Type*} {G : SimpleGraph V}
    (hG : G.IsTree) (o u : V) (x y : hG.sector o u) :
    (isTree_induce_sector hG o u).IsChild ⟨u, hG.self_mem_sector o u⟩ x y ↔
      hG.IsChild o x.1 y.1 := by
  rw [(isTree_induce_sector hG o u).isChild_iff_adj_and_dist_eq, hG.isChild_iff_adj_and_dist_eq,
    dist_induce_sector_eq, dist_induce_sector_eq]
  have hx := hG.isAncestor_iff_dist_add_dist_eq.mp x.2
  have hy := hG.isAncestor_iff_dist_add_dist_eq.mp y.2
  simp only [comap_adj, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨hadj, _⟩ ↦ ⟨hadj, by omega⟩, fun ⟨hadj, _⟩ ↦ ⟨hadj, by omega⟩⟩

private lemma childrenFinset_induce_sector_map {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o u : V)
    [DecidablePred (· ∈ hG.sector o u)] (x : hG.sector o u) :
    Finset.map ⟨Subtype.val, Subtype.val_injective⟩
      ((isTree_induce_sector hG o u).childrenFinset ⟨u, hG.self_mem_sector o u⟩ x) =
      hG.childrenFinset o x.1 := by
  classical
  ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, IsTree.mem_childrenFinset_iff]
  refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (isChild_induce_sector_iff hG o u x y).mp hy, fun hw ↦ ?_⟩
  have hw_mem : w ∈ hG.sector o u := hG.isAncestor_trans x.2 hw.isAncestor
  exact ⟨⟨w, hw_mem⟩, (isChild_induce_sector_iff hG o u x ⟨w, hw_mem⟩).mpr hw, rfl⟩

private lemma assignedRatFunc_induce_sector_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o u : V)
    [DecidablePred (· ∈ hG.sector o u)] {R : Type*} [CommRing R] [IsDomain R] (β : V → R) :
    ∀ (n : ℕ) (x : hG.sector o u),
      maxVertexLength (G.induce (hG.sector o u)) ⟨u, hG.self_mem_sector o u⟩ -
        (G.induce (hG.sector o u)).vertexLength ⟨u, hG.self_mem_sector o u⟩ x ≤ n →
      assignedRatFunc (isTree_induce_sector hG o u) ⟨u, hG.self_mem_sector o u⟩
        (fun z : hG.sector o u ↦ β z.1) x = assignedRatFunc hG o β x.1
  | 0, x, hk => by
    let u₀ : hG.sector o u := ⟨u, hG.self_mem_sector o u⟩
    have h0 : maxVertexLength (G.induce (hG.sector o u)) u₀ -
        (G.induce (hG.sector o u)).vertexLength u₀ x = 0 := Nat.eq_zero_of_le_zero hk
    have hchild_S : (isTree_induce_sector hG o u).childrenFinset u₀ x = ∅ := by
      ext y; simp only [IsTree.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
      intro hy; have hlen := hy.vertexLength_eq
      have hle := vertexLength_le_maxVertexLength (G.induce (hG.sector o u)) u₀ y; omega
    have hchild_G : hG.childrenFinset o x.1 = ∅ := by
      rw [← childrenFinset_induce_sector_map hG o u x, hchild_S, Finset.map_empty]
    rw [assignedRatFunc_of_childrenFinset_eq_empty (isTree_induce_sector hG o u) u₀ _ hchild_S,
      assignedRatFunc_of_childrenFinset_eq_empty hG o _ hchild_G]
  | n + 1, x, hk => by
    let u₀ : hG.sector o u := ⟨u, hG.self_mem_sector o u⟩
    rw [assignedRatFunc_eq (isTree_induce_sector hG o u) u₀, assignedRatFunc_eq hG o]; congr 1
    rw [← childrenFinset_induce_sector_map hG o u x, Finset.sum_map]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [IsTree.mem_childrenFinset_iff] at hy
    have hlen : (G.induce (hG.sector o u)).vertexLength u₀ y =
        (G.induce (hG.sector o u)).vertexLength u₀ x + 1 := hy.vertexLength_eq
    have hle := vertexLength_le_maxVertexLength (G.induce (hG.sector o u)) u₀ y
    have hyn : maxVertexLength (G.induce (hG.sector o u)) u₀ -
        (G.induce (hG.sector o u)).vertexLength u₀ y ≤ n := by
      change maxVertexLength (G.induce (hG.sector o u)) u₀ -
        (G.induce (hG.sector o u)).vertexLength u₀ x ≤ n + 1 at hk; omega
    dsimp only [Function.Embedding.coeFn_mk]
    rw [assignedRatFunc_induce_sector_aux hG o u β n y hyn]

/-- For any weight function `β : V → R` on a finite rooted tree `(G, hG, o)`, the assigned
rational function on the sector subtree `G.induce (hG.sector o u)` rooted at `u` coincides with
`assignedRatFunc hG o β` on `hG.sector o u`. -/
theorem assignedRatFunc_induce_sector {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o u : V)
    [DecidablePred (· ∈ hG.sector o u)]
    {R : Type*} [CommRing R] [IsDomain R] (β : V → R) (x : hG.sector o u) :
    assignedRatFunc (isTree_induce_sector hG o u) ⟨u, hG.self_mem_sector o u⟩
      (fun z : hG.sector o u ↦ β z.1) x = assignedRatFunc hG o β x.1 :=
  assignedRatFunc_induce_sector_aux hG o u β _ x le_rfl

/-- For any finite rooted tree `(G, hG, o)` and vertex `u`, the adjacency assigned rational
function on `G.induce (hG.sector o u)` rooted at `u` coincides with `adjAssignedRatFunc hG o R` on
`hG.sector o u`. -/
theorem adjAssignedRatFunc_induce_sector {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o u : V)
    [DecidablePred (· ∈ hG.sector o u)]
    (R : Type*) [CommRing R] [IsDomain R] (x : hG.sector o u) :
    adjAssignedRatFunc (isTree_induce_sector hG o u) ⟨u, hG.self_mem_sector o u⟩ R x =
      adjAssignedRatFunc hG o R x.1 := by
  rw [adjAssignedRatFunc_def, adjAssignedRatFunc_def]
  exact assignedRatFunc_induce_sector hG o u (fun _ : V ↦ (0 : R)) x

private lemma iso_uniquePath_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (ψ : G ≃g H) (u v : V) :
    (hG.uniquePath u v).map ψ.toHom = hH.uniquePath (ψ u) (ψ v) :=
  hH.uniquePath_eq_of_isPath ((hG.uniquePath_isPath u v).map ψ.injective)

private lemma iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (ψ : G ≃g H) (u v : V) :
    H.dist (ψ u) (ψ v) = G.dist u v := by
  rw [← hH.uniquePath_length_eq_dist, ← hG.uniquePath_length_eq_dist,
    ← iso_uniquePath_map hG hH ψ u v, Walk.length_map]

private lemma iso_isChild_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (ψ : G ≃g H) (o u v : V) :
    hH.IsChild (ψ o) (ψ u) (ψ v) ↔ hG.IsChild o u v := by
  rw [hH.isChild_iff_adj_and_dist_eq, hG.isChild_iff_adj_and_dist_eq, ψ.map_adj_iff,
    iso_dist_eq hG hH ψ o v, iso_dist_eq hG hH ψ o u]

private lemma iso_childrenFinset_map {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree) (ψ : G ≃g H) (o u : V) :
    (hG.childrenFinset o u).map ψ.toEquiv.toEmbedding = hH.childrenFinset (ψ o) (ψ u) := by
  classical
  ext w; simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
    IsTree.mem_childrenFinset_iff]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ (iso_isChild_iff hG hH ψ o u v).mpr hv, fun hw ↦
    ⟨ψ.symm w, ?_, ψ.apply_symm_apply w⟩⟩
  rwa [← iso_isChild_iff hG hH ψ o u (ψ.symm w), ψ.apply_symm_apply]

private lemma adjAssignedRatFunc_iso_aux {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree) (ψ : G ≃g H) (o : V) (R : Type*) [CommRing R] [IsDomain R] :
    ∀ (n : ℕ) (v : V), maxVertexLength G o - G.vertexLength o v ≤ n →
      adjAssignedRatFunc hH (ψ o) R (ψ v) = adjAssignedRatFunc hG o R v
  | 0, v, hk => by
    classical
    have h0 : maxVertexLength G o - G.vertexLength o v = 0 := Nat.eq_zero_of_le_zero hk
    have hchild_G : hG.childrenFinset o v = ∅ := by
      ext w; simp only [IsTree.mem_childrenFinset_iff, Finset.notMem_empty, iff_false]
      intro hw; have hlen := hw.vertexLength_eq; have hle := vertexLength_le_maxVertexLength G o w
      omega
    have hchild_H : hH.childrenFinset (ψ o) (ψ v) = ∅ := by
      rw [← iso_childrenFinset_map hG hH ψ o v, hchild_G, Finset.map_empty]
    rw [adjAssignedRatFunc_of_childrenFinset_eq_empty hH (ψ o) R hchild_H,
      adjAssignedRatFunc_of_childrenFinset_eq_empty hG o R hchild_G]
  | n + 1, v, hk => by
    rw [adjAssignedRatFunc_eq hH (ψ o), adjAssignedRatFunc_eq hG o]; congr 1
    rw [← iso_childrenFinset_map hG hH ψ o v, Finset.sum_map]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [IsTree.mem_childrenFinset_iff] at hw
    have hlen := hw.vertexLength_eq; have hle := vertexLength_le_maxVertexLength G o w
    have hwn : maxVertexLength G o - G.vertexLength o w ≤ n := by omega
    dsimp only [RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
    rw [adjAssignedRatFunc_iso_aux hG hH ψ o R n w hwn]

/-- Rooted graph isomorphisms preserve `adjAssignedRatFunc` at every vertex. -/
theorem adjAssignedRatFunc_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsTree) (hH : H.IsTree) (ψ : G ≃g H) (o : V)
    (R : Type*) [CommRing R] [IsDomain R] (v : V) :
    adjAssignedRatFunc hH (ψ o) R (ψ v) = adjAssignedRatFunc hG o R v :=
  adjAssignedRatFunc_iso_aux hG hH ψ o R _ v le_rfl

/-- Decomposition of `(G.adjMatrix R).charpoly` in `RatFunc R` over any integral domain `R` into
the root assigned rational function `adjAssignedRatFunc hG o R o` times the product of the
characteristic polynomials of the sector subtrees rooted at the children of `o`. -/
theorem charpoly_adjMatrix_eq_adjAssignedRatFunc_mul_prod_children {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V)
    [∀ c, DecidablePred (· ∈ hG.sector o c)] (R : Type*) [CommRing R] [IsDomain R] :
    algebraMap R[X] (RatFunc R) (G.adjMatrix R).charpoly =
      adjAssignedRatFunc hG o R o *
        ∏ c ∈ hG.childrenFinset o o,
          algebraMap R[X] (RatFunc R) ((G.induce (hG.sector o c)).adjMatrix R).charpoly := by
  rw [charpoly_adjMatrix_eq_prod_adjAssignedRatFunc hG o R,
    ← Finset.mul_prod_erase Finset.univ (adjAssignedRatFunc hG o R) (Finset.mem_univ o)]
  congr 1
  let eNonRoot : {v : V // v ∈ hG.sector o o ∧ v ≠ o} ≃ (Finset.univ.erase o : Finset V) :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_erase.mpr ⟨v.2.2, Finset.mem_univ v.1⟩⟩
      invFun := fun v ↦ ⟨v.1, by simp, (Finset.mem_erase.mp v.2).1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eChild : hG.childrenFinset o o ≃ hG.children o o :=
    { toFun := fun c ↦ ⟨c.1, (hG.mem_childrenFinset_iff).mp c.2⟩
      invFun := fun c ↦ ⟨c.1, (hG.mem_childrenFinset_iff).mpr c.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eTot : (Σ c : hG.childrenFinset o o, hG.sector o c.1) ≃ (Finset.univ.erase o : Finset V) :=
    ((Equiv.sigmaCongrLeft eChild).trans (hG.sigmaChildrenSectorEquiv o o)).trans eNonRoot
  have hsig :
      (∏ p : Σ c : hG.childrenFinset o o, hG.sector o c.1, adjAssignedRatFunc hG o R p.2.1) =
        ∏ c : hG.childrenFinset o o, ∏ x : hG.sector o c.1, adjAssignedRatFunc hG o R x.1 :=
    Fintype.prod_sigma _
  rw [← Finset.prod_coe_sort (Finset.univ.erase o),
    ← Fintype.prod_equiv (M := RatFunc R) eTot (fun p ↦ adjAssignedRatFunc hG o R p.2.1)
      (fun v ↦ adjAssignedRatFunc hG o R v.1) (fun _ ↦ rfl), hsig,
    ← Finset.prod_coe_sort (hG.childrenFinset o o)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [charpoly_adjMatrix_eq_prod_adjAssignedRatFunc (isTree_induce_sector hG o c.1)
    ⟨c.1, hG.self_mem_sector o c.1⟩ R]
  exact Finset.prod_congr rfl fun x _ ↦
    (adjAssignedRatFunc_induce_sector hG o c.1 R x).symm

/-- For any finite rooted tree `(G, hG, o)`, the root assigned rational function
`adjAssignedRatFunc hG o ℤ o` is a quotient of monic integer polynomials `g₁ / g₂` over `ℤ[X]`
such that for every `lam : ℝ`, the root multiplicity of `lam` in `g₁.map (Int.castRingHom ℝ)`
equals `G.eigenvalueMultiplicity lam`. -/
theorem exists_int_poly_rootMultiplicity_eq_adjAssignedRatFunc {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V) :
    ∃ g₁ g₂ : ℤ[X],
      g₁.Monic ∧ g₂.Monic ∧
        adjAssignedRatFunc hG o ℤ o =
          algebraMap ℤ[X] (RatFunc ℤ) g₁ / algebraMap ℤ[X] (RatFunc ℤ) g₂ ∧
        ∀ lam : ℝ,
          (g₁.map (Int.castRingHom ℝ)).rootMultiplicity lam = G.eigenvalueMultiplicity lam := by
  classical
  let g₁ : ℤ[X] := (G.adjMatrix ℤ).charpoly
  let g₂ : ℤ[X] :=
    ∏ c ∈ hG.childrenFinset o o, ((G.induce (hG.sector o c)).adjMatrix ℤ).charpoly
  have hg₁ : g₁.Monic := Matrix.charpoly_monic _
  have hg₂ : g₂.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Matrix.charpoly_monic _
  have hg₂_ne : algebraMap ℤ[X] (RatFunc ℤ) g₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ[X] (RatFunc ℤ))).mpr hg₂.ne_zero
  have hmap : g₁.map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
    dsimp only [g₁]
    rw [← Matrix.charpoly_map]
    congr 1
    ext u v
    simp only [Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  refine ⟨g₁, g₂, hg₁, hg₂, ?_, fun lam ↦ by
    rw [hmap, rootMultiplicity_charpoly_adjMatrix_eq_eigenvalueMultiplicity]⟩
  rw [eq_div_iff hg₂_ne, charpoly_adjMatrix_eq_adjAssignedRatFunc_mul_prod_children hG o ℤ]
  simp [g₂, map_prod]

/-- For any finite rooted tree `(G, hG, o)`, the root assigned rational function
`adjAssignedRatFunc hG o ℝ o` is a quotient of monic polynomials `g₁ / g₂` over `ℝ[X]` such that
the root multiplicity of every `lam : ℝ` in `g₁` equals `G.eigenvalueMultiplicity lam`. -/
theorem exists_rootMultiplicity_eq_adjAssignedRatFunc {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (o : V) :
    ∃ g₁ g₂ : ℝ[X],
      g₁.Monic ∧ g₂.Monic ∧
        adjAssignedRatFunc hG o ℝ o =
          algebraMap ℝ[X] (RatFunc ℝ) g₁ / algebraMap ℝ[X] (RatFunc ℝ) g₂ ∧
        ∀ lam : ℝ, g₁.rootMultiplicity lam = G.eigenvalueMultiplicity lam := by
  classical
  let g₁ : ℝ[X] := (G.adjMatrix ℝ).charpoly
  let g₂ : ℝ[X] :=
    ∏ c ∈ hG.childrenFinset o o, ((G.induce (hG.sector o c)).adjMatrix ℝ).charpoly
  have hg₁ : g₁.Monic := Matrix.charpoly_monic _
  have hg₂ : g₂.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Matrix.charpoly_monic _
  have hg₂_ne : algebraMap ℝ[X] (RatFunc ℝ) g₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr hg₂.ne_zero
  refine ⟨g₁, g₂, hg₁, hg₂, ?_, fun lam ↦
    rootMultiplicity_charpoly_adjMatrix_eq_eigenvalueMultiplicity G lam⟩
  rw [eq_div_iff hg₂_ne, charpoly_adjMatrix_eq_adjAssignedRatFunc_mul_prod_children hG o ℝ]
  simp [g₂, map_prod]

end SectorAndRootRatFunc

/-! ### 3. Explicit Tree Merging Construction -/

section MergedTreeConstruction

/-- Vertex set of the merged tree built from `α j` disjoint copies of `V j` (`j : Fin k`)
together with a fresh common root `none`. -/
abbrev MergedTreeVertex {k : ℕ} (V : Fin k → Type*) (α : Fin k → ℕ+) : Type _ :=
  Option (Σ j : Fin k, Σ _ : Fin (α j), V j)

/-- Explicit merged simple graph obtained by attaching a fresh root `none` to the roots `o j` of
`α j` disjoint copies of `T j` for each `j : Fin k`. -/
def mergedTree {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) : SimpleGraph (MergedTreeVertex V α) where
  Adj u v :=
    match u, v with
    | none, some ⟨j, _, w⟩ => w = o j
    | some ⟨j, _, w⟩, none => w = o j
    | some ⟨j₁, i₁, w₁⟩, some ⟨j₂, i₂, w₂⟩ =>
      ∃ (hj : j₁ = j₂), HEq i₁ i₂ ∧ (T j₂).Adj (hj ▸ w₁) w₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨j₁, i₁, w₁⟩) (_ | ⟨j₂, i₂, w₂⟩)
    · exact id
    · exact id
    · exact id
    · rintro ⟨rfl, hi, hadj⟩; obtain rfl := eq_of_heq hi; exact ⟨rfl, HEq.rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨j, i, w⟩)
    · exact not_false
    · rintro ⟨_, _, hadj⟩; exact (T j).loopless.irrefl w hadj⟩

/-- The fresh root `none` is not adjacent to itself in `mergedTree T o α`. -/
theorem mergedTree_adj_none_none {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) : ¬(mergedTree T o α).Adj none none := by
  simp [mergedTree]

@[simp]
theorem mergedTree_adj_none_some {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) (i : Fin (α j)) (w : V j) :
    (mergedTree T o α).Adj none (some ⟨j, i, w⟩) ↔ w = o j := by
  simp [mergedTree]

@[simp]
theorem mergedTree_adj_some_none {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) (i : Fin (α j)) (w : V j) :
    (mergedTree T o α).Adj (some ⟨j, i, w⟩) none ↔ w = o j := by
  simp [mergedTree]

@[simp]
theorem mergedTree_adj_some_some_same {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) (i : Fin (α j)) (w₁ w₂ : V j) :
    (mergedTree T o α).Adj (some ⟨j, i, w₁⟩) (some ⟨j, i, w₂⟩) ↔ (T j).Adj w₁ w₂ := by
  simp only [mergedTree]
  exact ⟨fun ⟨_, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨trivial, HEq.rfl, hadj⟩⟩

theorem mergedTree_adj_some_some_iff {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j₁ : Fin k) (i₁ : Fin (α j₁)) (w₁ : V j₁)
    (j₂ : Fin k) (i₂ : Fin (α j₂)) (w₂ : V j₂) :
    (mergedTree T o α).Adj (some ⟨j₁, i₁, w₁⟩) (some ⟨j₂, i₂, w₂⟩) ↔
      ∃ (hj : j₁ = j₂), HEq i₁ i₂ ∧ (T j₂).Adj (hj ▸ w₁) w₂ := by
  simp [mergedTree]

/-- Decidability of adjacency in `mergedTree T o α` when each factor vertex type has decidable
equality and each factor graph has decidable adjacency. -/
instance instDecidableRelMergedTreeAdj {k : ℕ} {V : Fin k → Type*} [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj] (o : ∀ j, V j)
    (α : Fin k → ℕ+) : DecidableRel (mergedTree T o α).Adj
  | none, none => isFalse (mergedTree_adj_none_none T o α)
  | none, some ⟨j, i, w⟩ =>
    decidable_of_iff (w = o j) (mergedTree_adj_none_some T o α j i w).symm
  | some ⟨j, i, w⟩, none =>
    decidable_of_iff (w = o j) (mergedTree_adj_some_none T o α j i w).symm
  | some ⟨j₁, i₁, w₁⟩, some ⟨j₂, i₂, w₂⟩ =>
    if hj : j₁ = j₂ then
      decidable_of_iff (hj ▸ i₁ = i₂ ∧ (T j₂).Adj (hj ▸ w₁) w₂) (by
        subst hj
        rw [mergedTree_adj_some_some_iff]
        simp)
    else
      isFalse fun hadj ↦
        let ⟨hj', _, _⟩ := (mergedTree_adj_some_some_iff T o α j₁ i₁ w₁ j₂ i₂ w₂).mp hadj
        hj hj'

private def branchHom {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) (i : Fin (α j)) :
    T j →g mergedTree T o α where
  toFun w := some ⟨j, i, w⟩
  map_rel' hadj := (mergedTree_adj_some_some_same T o α j i _ _).mpr hadj

private lemma branchHom_injective {k : ℕ} {V : Fin k → Type*} (T : ∀ j, SimpleGraph (V j))
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) (i : Fin (α j)) :
    Function.Injective (branchHom T o α j i) := by
  intro w₁ w₂ h
  cases h
  rfl

private lemma walk_mem_branch_of_notMem_none {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    {j₀ : Fin k} {i₀ : Fin (α j₀)} {u v : MergedTreeVertex V α}
    (p : (mergedTree T o α).Walk u v) {w₀ : V j₀} (hu : u = some ⟨j₀, i₀, w₀⟩)
    (hp : none ∉ p.support) : ∃ w : V j₀, v = some ⟨j₀, i₀, w⟩ := by
  induction p generalizing w₀ with
  | nil => exact ⟨w₀, hu⟩
  | @cons a y b hadj tail ih =>
    subst hu
    rcases y with _ | ⟨j₁, i₁, w₁⟩
    · exact False.elim (hp (List.mem_cons_of_mem _ tail.start_mem_support))
    · obtain ⟨rfl, hi, _⟩ := (mergedTree_adj_some_some_iff T o α _ _ _ _ _ _).mp hadj
      obtain rfl := eq_of_heq hi
      exact ih rfl fun hmem ↦ hp (List.mem_cons_of_mem _ hmem)

private def pullBackBranchWalkAux {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    {j₀ : Fin k} {i₀ : Fin (α j₀)} :
    ∀ (n : ℕ) {w₁ w₂ : V j₀}
      (p : (mergedTree T o α).Walk (some ⟨j₀, i₀, w₁⟩) (some ⟨j₀, i₀, w₂⟩)),
      p.length ≤ n → none ∉ p.support → (T j₀).Walk w₁ w₂
  | _, _, _, .nil, _, _ => .nil
  | n + 1, w₁, w₂, .cons (v := y) hadj tail, hlen, hp =>
    match y with
    | none => False.elim (hp (List.mem_cons_of_mem _ tail.start_mem_support))
    | some ⟨j₁, i₁, w'⟩ => by
      have hbranch : j₀ = j₁ ∧ HEq i₀ i₁ := by
        obtain ⟨hj, hi, _⟩ := (mergedTree_adj_some_some_iff T o α _ _ _ _ _ _).mp hadj
        exact ⟨hj, hi⟩
      obtain ⟨rfl, hi⟩ := hbranch
      obtain rfl := eq_of_heq hi
      have hadj' : (T j₀).Adj w₁ w' :=
        (mergedTree_adj_some_some_same T o α _ _ _ _).mp hadj
      rw [Walk.length_cons] at hlen
      exact .cons hadj' (pullBackBranchWalkAux n tail (by omega) fun hmem ↦
        hp (List.mem_cons_of_mem _ hmem))

private def pullBackBranchWalk {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    {j₀ : Fin k} {i₀ : Fin (α j₀)} {w₁ w₂ : V j₀}
    (p : (mergedTree T o α).Walk (some ⟨j₀, i₀, w₁⟩) (some ⟨j₀, i₀, w₂⟩))
    (hp : none ∉ p.support) : (T j₀).Walk w₁ w₂ :=
  pullBackBranchWalkAux p.length p le_rfl hp

private lemma pullBackBranchWalkAux_map {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    {j₀ : Fin k} {i₀ : Fin (α j₀)} :
    ∀ (n : ℕ) {w₁ w₂ : V j₀}
      (p : (mergedTree T o α).Walk (some ⟨j₀, i₀, w₁⟩) (some ⟨j₀, i₀, w₂⟩))
      (hlen : p.length ≤ n) (hp : none ∉ p.support),
      (pullBackBranchWalkAux n p hlen hp).map (branchHom T o α j₀ i₀) = p
  | _, _, _, .nil, _, _ => by simp [pullBackBranchWalkAux]; rfl
  | n + 1, w₁, w₂, .cons (v := y) hadj tail, hlen, hp => by
    rcases y with _ | ⟨j₁, i₁, w'⟩
    · exact False.elim (hp (List.mem_cons_of_mem _ tail.start_mem_support))
    · have hbranch : j₀ = j₁ ∧ HEq i₀ i₁ := by
        obtain ⟨hj, hi, _⟩ := (mergedTree_adj_some_some_iff T o α _ _ _ _ _ _).mp hadj
        exact ⟨hj, hi⟩
      obtain ⟨rfl, hi⟩ := hbranch
      obtain rfl := eq_of_heq hi
      have hlen' : tail.length ≤ n := by
        rw [Walk.length_cons] at hlen
        omega
      have htail := pullBackBranchWalkAux_map n tail hlen' fun hmem ↦
        hp (List.mem_cons_of_mem _ hmem)
      unfold pullBackBranchWalkAux
      rw [Walk.map_cons, htail]
      rfl

private lemma pullBackBranchWalk_map {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    {j₀ : Fin k} {i₀ : Fin (α j₀)} {w₁ w₂ : V j₀}
    (p : (mergedTree T o α).Walk (some ⟨j₀, i₀, w₁⟩) (some ⟨j₀, i₀, w₂⟩))
    (hp : none ∉ p.support) :
    (pullBackBranchWalk p hp).map (branchHom T o α j₀ i₀) = p :=
  pullBackBranchWalkAux_map p.length p le_rfl hp

private lemma mem_support_of_walk_to_none {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    {j₀ : Fin k} {i₀ : Fin (α j₀)} {u v : MergedTreeVertex V α}
    (q : (mergedTree T o α).Walk u v) {w : V j₀}
    (hu : u = some ⟨j₀, i₀, w⟩) (hv : v = none) :
    some ⟨j₀, i₀, o j₀⟩ ∈ q.support := by
  induction q generalizing w with
  | nil => cases hu.symm.trans hv
  | @cons a z b hadj tail ih =>
    subst hu
    rcases z with _ | ⟨j₁, i₁, w₁⟩
    · obtain rfl : w = o j₀ := (mergedTree_adj_some_none T o α j₀ i₀ w).mp hadj
      exact List.mem_cons_self
    · obtain ⟨rfl, hi, _⟩ := (mergedTree_adj_some_some_iff T o α _ _ _ _ _ _).mp hadj
      obtain rfl := eq_of_heq hi
      exact List.mem_cons_of_mem _ (ih rfl hv)

private lemma not_isCycle_mergedTree_none {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {o : ∀ j, V j} {α : Fin k → ℕ+}
    (c : (mergedTree T o α).Walk none none) (hc : c.IsCycle) : False := by
  have hlen3 := hc.three_le_length
  match c with
  | .nil => exact hc.ne_nil rfl
  | .cons (v := y) hadj rest =>
    rcases y with _ | ⟨j₀, i₀, w₀⟩
    · exact mergedTree_adj_none_none T o α hadj
    · obtain rfl : w₀ = o j₀ := (mergedTree_adj_none_some T o α j₀ i₀ w₀).mp hadj
      have hnodup : rest.support.Nodup := hc.support_nodup
      match rest with
      | .cons (v := z) hadj₂ tail₂ =>
        rcases z with _ | ⟨j₁, i₁, w₁⟩
        · match tail₂ with
          | .nil => simp at hlen3
          | .cons hadj₃ tail₃ =>
            rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnodup
            exact hnodup.2.1 tail₃.end_mem_support
        · obtain ⟨rfl, hi, _⟩ := (mergedTree_adj_some_some_iff T o α _ _ _ _ _ _).mp hadj₂
          obtain rfl := eq_of_heq hi
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 (mem_support_of_walk_to_none tail₂ rfl rfl)

/-- Merging any family of rooted trees `(T j, hT j, o j)` with positive multiplicities `α j` at
a common root `none` produces a tree. -/
theorem mergedTree_isTree {k : ℕ} {V : Fin k → Type*} {T : ∀ j, SimpleGraph (V j)}
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+) :
    (mergedTree T o α).IsTree := by
  classical
  have hreach : ∀ v : MergedTreeVertex V α, (mergedTree T o α).Reachable none v := by
    rintro (_ | ⟨j, i, w⟩)
    · exact Reachable.refl none
    · have hadj : (mergedTree T o α).Adj none (some ⟨j, i, o j⟩) :=
        (mergedTree_adj_none_some T o α j i (o j)).mpr rfl
      obtain ⟨p⟩ := (hT j).connected (o j) w
      exact hadj.toWalk.reachable.trans (p.map (branchHom T o α j i)).reachable
  have hconn : (mergedTree T o α).Connected :=
    { preconnected := fun u v ↦ (hreach u).symm.trans (hreach v)
      nonempty := ⟨none⟩ }
  have hacyc : (mergedTree T o α).IsAcyclic := by
    intro u c hc
    by_cases hnone : none ∈ c.support
    · exact not_isCycle_mergedTree_none (c.rotate none hnone) (hc.rotate hnone)
    · rcases u with _ | ⟨j₀, i₀, w₀⟩
      · exact hnone c.start_mem_support
      · let c₀ : (T j₀).Walk w₀ w₀ := pullBackBranchWalk c hnone
        have hc₀ : c₀.IsCycle := by
          refine (Walk.IsCycle.of_map (f := branchHom T o α j₀ i₀) ?_)
          rw [pullBackBranchWalk_map c hnone]
          exact hc
        exact (hT j₀).isAcyclic c₀ hc₀
  exact ⟨hconn, hacyc⟩

/-- Canonical bijection between `(Σ j : Fin k, Fin (α j))` and the root children of
`mergedTree T o α` at `none`. -/
noncomputable def mergedTreeRootChildrenEquiv {k : ℕ} {V : Fin k → Type*}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    {T : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+) :
    (Σ j : Fin k, Fin (α j)) ≃ (mergedTree_isTree hT o α).childrenFinset none none where
  toFun p := ⟨some ⟨p.1, p.2, o p.1⟩, by
    rw [IsTree.mem_childrenFinset_iff, IsTree.isChild_def]
    exact ⟨(mergedTree_adj_none_some T o α p.1 p.2 (o p.1)).mpr rfl,
      (mergedTree_isTree hT o α).isAncestor_root none _⟩⟩
  invFun c := by
    have hadj : (mergedTree T o α).Adj none c.1 :=
      ((IsTree.mem_childrenFinset_iff _).mp c.2).adj
    rcases hv : c.1 with _ | ⟨j, i, w⟩
    · rw [hv] at hadj
      exact False.elim (mergedTree_adj_none_none T o α hadj)
    · exact ⟨j, i⟩
  left_inv _ := rfl
  right_inv c := by
    rcases c with ⟨v, hv⟩
    have hadj : (mergedTree T o α).Adj none v :=
      ((IsTree.mem_childrenFinset_iff _).mp hv).adj
    rcases v with _ | ⟨j, i, w⟩
    · exact False.elim (mergedTree_adj_none_none T o α hadj)
    · obtain rfl : w = o j := (mergedTree_adj_none_some T o α j i w).mp hadj
      rfl

/-- A vertex `v` of `mergedTree T o α` lies in the sector of the root child `some ⟨j, i, o j⟩` if
and only if `v = some ⟨j, i, w⟩` for some `w : V j`. -/
theorem mem_sector_mergedTree_rootChild_iff {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+)
    (j : Fin k) (i : Fin (α j)) (v : MergedTreeVertex V α) :
    v ∈ (mergedTree_isTree hT o α).sector none (some ⟨j, i, o j⟩) ↔
      ∃ w : V j, v = some ⟨j, i, w⟩ := by
  let hM := mergedTree_isTree hT o α
  let c : MergedTreeVertex V α := some ⟨j, i, o j⟩
  constructor
  · intro hv
    have hnone_notMem : none ∉ (hM.uniquePath c v).support := by
      intro hmem
      have hsub : (hM.uniquePath none c).append (hM.uniquePath c v) = hM.uniquePath none v :=
        hM.uniquePath_append_of_mem_support hv
      have hpath : (hM.uniquePath none v).IsPath := hM.uniquePath_isPath none v
      rw [← hsub] at hpath
      have hnodup := hpath.support_nodup
      rw [Walk.support_append, List.nodup_append] at hnodup
      obtain ⟨_, _, hdisj⟩ := hnodup
      have hnone_left : none ∈ (hM.uniquePath none c).support :=
        (hM.uniquePath none c).start_mem_support
      have hne : none ≠ c := by simp [c]
      have hnone_tail : none ∈ (hM.uniquePath c v).support.tail := by
        have hhead := Walk.head_support (hM.uniquePath c v)
        cases hsupp : (hM.uniquePath c v).support with
        | nil => exact False.elim (Walk.support_ne_nil _ hsupp)
        | cons a tl =>
          have ha : a = c := by
            simp only [hsupp, List.head_cons] at hhead
            exact hhead
          subst ha
          rw [hsupp, List.mem_cons] at hmem
          exact hmem.resolve_left hne
      exact hdisj none hnone_left none hnone_tail rfl
    exact walk_mem_branch_of_notMem_none (hM.uniquePath c v) rfl hnone_notMem
  · rintro ⟨w, rfl⟩
    have hadj_c : (mergedTree T o α).Adj none c :=
      (mergedTree_adj_none_some T o α j i (o j)).mpr rfl
    let q : (mergedTree T o α).Walk c (some ⟨j, i, w⟩) :=
      ((hT j).uniquePath (o j) w).map (branchHom T o α j i)
    let p : (mergedTree T o α).Walk none (some ⟨j, i, w⟩) := .cons hadj_c q
    have hq_path : q.IsPath :=
      ((hT j).uniquePath_isPath (o j) w).map (branchHom_injective T o α j i)
    have hnone_q : none ∉ q.support := by
      change none ∉ (((hT j).uniquePath (o j) w).map (branchHom T o α j i)).support
      rw [Walk.support_map]
      simp [branchHom]
    have hp_path : p.IsPath := hq_path.cons hnone_q
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← hM.uniquePath_eq_of_isPath hp_path]
    exact List.mem_cons_of_mem _ q.start_mem_support

/-- Canonical graph isomorphism identifying the sector subtree of `mergedTree T o α` below the
root child `some ⟨j, i, o j⟩` with `T j`. -/
noncomputable def mergedTreeSectorIso {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+)
    (j : Fin k) (i : Fin (α j)) :
    ((mergedTree T o α).induce
      ((mergedTree_isTree hT o α).sector none (some ⟨j, i, o j⟩))) ≃g T j where
  toFun x := Classical.choose ((mem_sector_mergedTree_rootChild_iff hT o α j i x.1).mp x.2)
  invFun w := ⟨some ⟨j, i, w⟩,
    (mem_sector_mergedTree_rootChild_iff hT o α j i (some ⟨j, i, w⟩)).mpr ⟨w, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec
      ((mem_sector_mergedTree_rootChild_iff hT o α j i x.1).mp x.2)).symm
  right_inv w := by
    have hspec := Classical.choose_spec
      ((mem_sector_mergedTree_rootChild_iff hT o α j i (some ⟨j, i, w⟩)).mp
        ((mem_sector_mergedTree_rootChild_iff hT o α j i (some ⟨j, i, w⟩)).mpr ⟨w, rfl⟩))
    injection hspec with h1
    injection h1 with _ h2
    exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2).symm
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    rw [comap_adj]
    dsimp only [Function.Embedding.coe_subtype]
    have hx := Classical.choose_spec ((mem_sector_mergedTree_rootChild_iff hT o α j i x.1).mp x.2)
    have hy := Classical.choose_spec ((mem_sector_mergedTree_rootChild_iff hT o α j i y.1).mp y.2)
    conv_rhs => rw [hx, hy]
    exact (mergedTree_adj_some_some_same T o α j i _ _).symm

/-- The isomorphism `mergedTreeSectorIso` sends the root child `some ⟨j, i, o j⟩` to `o j`. -/
@[simp]
theorem mergedTreeSectorIso_root {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+)
    (j : Fin k) (i : Fin (α j)) :
    mergedTreeSectorIso hT o α j i
      (⟨some ⟨j, i, o j⟩,
        (mergedTree_isTree hT o α).self_mem_sector none (some ⟨j, i, o j⟩)⟩ :
        (mergedTree_isTree hT o α).sector none (some ⟨j, i, o j⟩)) = o j := by
  dsimp only [mergedTreeSectorIso, RelIso.coe_fn_mk, Equiv.coe_fn_mk]
  have hspec := Classical.choose_spec
    ((mem_sector_mergedTree_rootChild_iff hT o α j i (some ⟨j, i, o j⟩)).mp
      ((mergedTree_isTree hT o α).self_mem_sector none (some ⟨j, i, o j⟩)))
  injection hspec with h1
  injection h1 with _ h2
  exact (eq_of_heq (Sigma.mk.inj_iff.mp h2).2).symm

private def mergedTreeToRootChildren {k : ℕ} {V : Fin k → Type*}
    {T : ∀ j, SimpleGraph (V j)} {α : Fin k → ℕ+}
    {V₀ : Type*} {T₀ : SimpleGraph V₀} {hT₀ : T₀.IsTree} {o₀ : V₀}
    [Fintype V₀] [DecidableRel T₀.Adj]
    {e : (Σ j : Fin k, Fin (α j)) ≃ hT₀.childrenFinset o₀ o₀}
    (φ : ∀ (j : Fin k) (i : Fin (α j)),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (o₀' : V₀) : MergedTreeVertex V α → V₀
  | none => o₀'
  | some ⟨j, i, w⟩ => ((φ j i).symm w).1

private lemma mergedTreeToRootChildren_bijective {k : ℕ} {V : Fin k → Type*}
    (T : ∀ j, SimpleGraph (V j)) (α : Fin k → ℕ+)
    {V₀ : Type*} [Fintype V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj] (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ j : Fin k, Fin (α j)) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin (α j)),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j) :
    Function.Bijective (mergedTreeToRootChildren φ o₀) := by
  have hc_child : ∀ (j : Fin k) (i : Fin (α j)), hT₀.IsChild o₀ o₀ (e ⟨j, i⟩).1 :=
    fun j i ↦ (hT₀.mem_childrenFinset_iff).mp (e ⟨j, i⟩).2
  have hne_root : ∀ (j : Fin k) (i : Fin (α j)) (w : V j), ((φ j i).symm w).1 ≠ o₀ := by
    intro j i w h
    have hmem : ((φ j i).symm w).1 ∈ hT₀.sector o₀ (e ⟨j, i⟩).1 := ((φ j i).symm w).2
    rw [h] at hmem
    exact hT₀.notMem_sector_of_isChild (hc_child j i) hmem
  constructor
  · rintro (_ | ⟨j₁, i₁, w₁⟩) (_ | ⟨j₂, i₂, w₂⟩) h
    · rfl
    · exact False.elim (hne_root j₂ i₂ w₂ h.symm)
    · exact False.elim (hne_root j₁ i₁ w₁ h)
    · dsimp only [mergedTreeToRootChildren] at h
      have hx₁ : ((φ j₁ i₁).symm w₁).1 ∈ hT₀.sector o₀ (e ⟨j₁, i₁⟩).1 := ((φ j₁ i₁).symm w₁).2
      have hx₂ : ((φ j₁ i₁).symm w₁).1 ∈ hT₀.sector o₀ (e ⟨j₂, i₂⟩).1 := by
        rw [h]; exact ((φ j₂ i₂).symm w₂).2
      have hp : (⟨j₁, i₁⟩ : Σ j, Fin (α j)) = ⟨j₂, i₂⟩ := by
        by_contra hne
        have hne_c : (e ⟨j₁, i₁⟩).1 ≠ (e ⟨j₂, i₂⟩).1 :=
          Subtype.coe_ne_coe.mpr (e.injective.ne hne)
        exact Set.disjoint_left.mp
          (hT₀.disjoint_sector_of_isChild_ne (hc_child j₁ i₁) (hc_child j₂ i₂) hne_c) hx₁ hx₂
      obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp hp
      obtain rfl := eq_of_heq hi
      have hw : w₁ = w₂ := (φ j₁ i₁).symm.injective (Subtype.ext h)
      subst hw; rfl
  · classical
    intro x
    by_cases hx : x = o₀
    · exact ⟨none, hx.symm⟩
    · have hx_sec : x ∈ hT₀.sector o₀ o₀ ∧ x ≠ o₀ := ⟨by rw [hT₀.sector_root]; trivial, hx⟩
      obtain ⟨c, ⟨hc, hxc⟩, _⟩ := (hT₀.mem_sector_ne_iff_existsUnique_child).mp hx_sec
      let c_fin : hT₀.childrenFinset o₀ o₀ := ⟨c, (hT₀.mem_childrenFinset_iff).mpr hc⟩
      let p := e.symm c_fin
      have hep : (e p).1 = c := congrArg Subtype.val (e.apply_symm_apply c_fin)
      have hx_ep : x ∈ hT₀.sector o₀ (e p).1 := by rw [hep]; exact hxc
      refine ⟨some ⟨p.1, p.2, φ p.1 p.2 ⟨x, hx_ep⟩⟩, ?_⟩
      dsimp only [mergedTreeToRootChildren]; simp

private lemma mergedTreeToRootChildren_adj_iff {k : ℕ} {V : Fin k → Type*}
    (T : ∀ j, SimpleGraph (V j)) (o : ∀ j, V j) (α : Fin k → ℕ+)
    {V₀ : Type*} [Fintype V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj] (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ j : Fin k, Fin (α j)) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin (α j)),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (hφ : ∀ (j : Fin k) (i : Fin (α j)),
      φ j i ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ = o j)
    (u v : MergedTreeVertex V α) :
    T₀.Adj (mergedTreeToRootChildren φ o₀ u) (mergedTreeToRootChildren φ o₀ v) ↔
      (mergedTree T o α).Adj u v := by
  have hc_child : ∀ (j : Fin k) (i : Fin (α j)), hT₀.IsChild o₀ o₀ (e ⟨j, i⟩).1 :=
    fun j i ↦ (hT₀.mem_childrenFinset_iff).mp (e ⟨j, i⟩).2
  have hadj_none_some : ∀ (j : Fin k) (i : Fin (α j)) (w : V j),
      T₀.Adj o₀ ((φ j i).symm w).1 ↔ w = o j := by
    intro j i w
    let c := (e ⟨j, i⟩).1
    let c_sub : hT₀.sector o₀ c := ⟨c, hT₀.self_mem_sector o₀ c⟩
    constructor
    · intro hadj
      have hy_child : hT₀.IsChild o₀ o₀ ((φ j i).symm w).1 :=
        (hT₀.isChild_def o₀ o₀ _).mpr ⟨hadj, hT₀.isAncestor_root o₀ _⟩
      have hyeq : ((φ j i).symm w).1 = c := by
        by_contra hne
        exact Set.disjoint_left.mp
          (hT₀.disjoint_sector_of_isChild_ne (hc_child j i) hy_child (Ne.symm hne))
          ((φ j i).symm w).2 (hT₀.self_mem_sector o₀ _)
      calc
        w = φ j i ((φ j i).symm w) := ((φ j i).apply_symm_apply w).symm
        _ = φ j i c_sub := congrArg (φ j i) (Subtype.ext hyeq)
        _ = o j := hφ j i
    · rintro rfl
      have hsymm : (φ j i).symm (o j) = c_sub :=
        (φ j i).injective (by rw [(φ j i).apply_symm_apply, hφ j i])
      rw [congrArg Subtype.val hsymm]; exact (hc_child j i).adj
  rcases u with _ | ⟨j₁, i₁, w₁⟩ <;> rcases v with _ | ⟨j₂, i₂, w₂⟩
  · dsimp only [mergedTreeToRootChildren]
    exact ⟨fun h ↦ False.elim (T₀.loopless.irrefl o₀ h),
      fun h ↦ False.elim (mergedTree_adj_none_none T o α h)⟩
  · dsimp only [mergedTreeToRootChildren]
    rw [mergedTree_adj_none_some, hadj_none_some]
  · dsimp only [mergedTreeToRootChildren]
    rw [T₀.adj_comm, mergedTree_adj_some_none, hadj_none_some]
  · dsimp only [mergedTreeToRootChildren]
    by_cases hp : (⟨j₁, i₁⟩ : Σ j, Fin (α j)) = ⟨j₂, i₂⟩
    · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp hp
      obtain rfl := eq_of_heq hi
      rw [mergedTree_adj_some_some_same, ← (φ j₁ i₁).symm.map_adj_iff]; rfl
    · have hdisj : Disjoint (hT₀.sector o₀ (e ⟨j₁, i₁⟩).1) (hT₀.sector o₀ (e ⟨j₂, i₂⟩).1) :=
        hT₀.disjoint_sector_of_isChild_ne (hc_child j₁ i₁) (hc_child j₂ i₂)
          (Subtype.coe_ne_coe.mpr (e.injective.ne hp))
      constructor
      · intro hadj
        rcases (hT₀.adj_iff_isChild_or_isChild).mp hadj with h12 | h21
        · exact False.elim (Set.disjoint_left.mp hdisj
            (hT₀.isAncestor_trans ((φ j₁ i₁).symm w₁).2 h12.isAncestor) ((φ j₂ i₂).symm w₂).2)
        · exact False.elim (Set.disjoint_left.mp hdisj ((φ j₁ i₁).symm w₁).2
            (hT₀.isAncestor_trans ((φ j₂ i₂).symm w₂).2 h21.isAncestor))
      · rw [mergedTree_adj_some_some_iff]
        rintro ⟨rfl, hi, _⟩; obtain rfl := eq_of_heq hi; exact False.elim (hp rfl)

/-- Canonical graph isomorphism between `mergedTree T o α` and any finite rooted tree
`(T₀, hT₀, o₀)` whose root children are indexed by `(Σ j : Fin k, Fin (α j))` via `e` with
root-preserving sector isomorphisms `φ j i : (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j`. -/
noncomputable def mergedTreeIsoOfRootChildren {k : ℕ} {V : Fin k → Type*}
    (T : ∀ j, SimpleGraph (V j)) (o : ∀ j, V j) (α : Fin k → ℕ+)
    {V₀ : Type*} [Fintype V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj] (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ j : Fin k, Fin (α j)) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin (α j)),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (hφ : ∀ (j : Fin k) (i : Fin (α j)),
      φ j i ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ = o j) :
    mergedTree T o α ≃g T₀ where
  toEquiv := Equiv.ofBijective (mergedTreeToRootChildren φ o₀)
    (mergedTreeToRootChildren_bijective T α T₀ hT₀ o₀ e φ)
  map_rel_iff' {u v} := mergedTreeToRootChildren_adj_iff T o α T₀ hT₀ o₀ e φ hφ u v

end MergedTreeConstruction

/-! ### 4. Spectrum-Preserving Tree Merging Multiplicity Bounds -/

section MultiplicityBounds

private lemma rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) (a : ℝ) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_ne : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have hs_ne : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hx_ne hs_ne),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rootMultiplicity_pow_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (n : ℕ) (a : ℝ) :
    (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih]
    ring

/-- **General tree merging multiplicity inequality**: if `(T₀, hT₀, o₀)` is a finite rooted tree
whose root children `hT₀.childrenFinset o₀ o₀` are partitioned into `k` groups of sizes
`α j` (`j : Fin k`, `α : Fin k → ℕ+`) with rooted graph isomorphisms
`(T₀.induce (hT₀.sector o₀ c)) ≃g T j` mapping `⟨c, _⟩` to `o j`, then
$\sum_{j=1}^k (\alpha_j - 1)\mu(T_j, \lambda) \le \mu(T_0, \lambda)$ for every
$\lambda \in \mathbb{R}$. -/
theorem le_eigenvalueMultiplicity_of_rootChildren_iso {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+)
    {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj]
    (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ j : Fin k, Fin (α j)) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin (α j)),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (hφ : ∀ (j : Fin k) (i : Fin (α j)),
      φ j i ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ = o j)
    (lam : ℝ) :
    ∑ j : Fin k, ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam ≤
      T₀.eigenvalueMultiplicity lam := by
  classical
  have hchar_T₀ :
      algebraMap ℝ[X] (RatFunc ℝ) (T₀.adjMatrix ℝ).charpoly =
        adjAssignedRatFunc hT₀ o₀ ℝ o₀ *
          ∏ j : Fin k,
            (algebraMap ℝ[X] (RatFunc ℝ) ((T j).adjMatrix ℝ).charpoly) ^ (α j : ℕ) := by
    rw [charpoly_adjMatrix_eq_adjAssignedRatFunc_mul_prod_children hT₀ o₀ ℝ]
    congr 1
    rw [← Finset.prod_coe_sort (hT₀.childrenFinset o₀ o₀),
      ← Fintype.prod_equiv e
        (fun p ↦ algebraMap ℝ[X] (RatFunc ℝ)
          ((T₀.induce (hT₀.sector o₀ (e p).1)).adjMatrix ℝ).charpoly)
        (fun c ↦ algebraMap ℝ[X] (RatFunc ℝ)
          ((T₀.induce (hT₀.sector o₀ c.1)).adjMatrix ℝ).charpoly)
        (fun _ ↦ rfl),
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hterm : ∀ i : Fin (α j),
        algebraMap ℝ[X] (RatFunc ℝ)
          ((T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)).adjMatrix ℝ).charpoly =
          algebraMap ℝ[X] (RatFunc ℝ) ((T j).adjMatrix ℝ).charpoly := fun i ↦ by
      rw [(φ j i).charpoly_adjMatrix_eq ℝ]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hroot_T₀ :
      adjAssignedRatFunc hT₀ o₀ ℝ o₀ =
        RatFunc.X -
          ∑ j : Fin k,
            ((α j : ℕ) : RatFunc ℝ) / adjAssignedRatFunc (hT j) (o j) ℝ (o j) := by
    rw [adjAssignedRatFunc_eq hT₀ o₀ ℝ o₀]
    congr 1
    rw [← Finset.sum_coe_sort (hT₀.childrenFinset o₀ o₀),
      ← Fintype.sum_equiv (M := RatFunc ℝ) e
        (fun p ↦ (adjAssignedRatFunc hT₀ o₀ ℝ (e p).1)⁻¹)
        (fun c ↦ (adjAssignedRatFunc hT₀ o₀ ℝ c.1)⁻¹)
        (fun _ ↦ rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hchild_eq : ∀ i : Fin (α j),
        (adjAssignedRatFunc hT₀ o₀ ℝ (e ⟨j, i⟩).1)⁻¹ =
          (adjAssignedRatFunc (hT j) (o j) ℝ (o j))⁻¹ := fun i ↦ by
      congr 1
      rw [← adjAssignedRatFunc_induce_sector hT₀ o₀ (e ⟨j, i⟩).1 ℝ
        ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩,
        ← adjAssignedRatFunc_iso (isTree_induce_sector hT₀ o₀ (e ⟨j, i⟩).1) (hT j)
          (φ j i) ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ ℝ
          ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩, hφ j i]
    simp [hchild_eq, div_eq_mul_inv]
  choose g₁ g₂ hg₁ hg₂ hfrac hmult using
    fun j : Fin k ↦ exists_rootMultiplicity_eq_adjAssignedRatFunc (hT j) (o j)
  let G₁ : ℝ[X] :=
    Polynomial.X * (∏ j : Fin k, g₁ j) -
      ∑ j : Fin k,
        Polynomial.C ((α j : ℕ) : ℝ) * g₂ j * ∏ i ∈ Finset.univ.erase j, g₁ i
  have hg₁_prod_monic : (∏ j : Fin k, g₁ j).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ g₁ fun j _ ↦ hg₁ j
  have hg₁_prod_ne : algebraMap ℝ[X] (RatFunc ℝ) (∏ j : Fin k, g₁ j) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr hg₁_prod_monic.ne_zero
  have hroot_G₁ :
      adjAssignedRatFunc hT₀ o₀ ℝ o₀ =
        algebraMap ℝ[X] (RatFunc ℝ) G₁ / algebraMap ℝ[X] (RatFunc ℝ) (∏ j : Fin k, g₁ j) := by
    rw [hroot_T₀, eq_div_iff hg₁_prod_ne]
    simp only [G₁, map_sub, map_mul, map_sum, RatFunc.algebraMap_X]
    rw [sub_mul]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hg₁_ne : algebraMap ℝ[X] (RatFunc ℝ) (g₁ j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr (hg₁ j).ne_zero
    have hsplit :
        (∏ i : Fin k, g₁ i) = g₁ j * ∏ i ∈ Finset.univ.erase j, g₁ i :=
      (Finset.mul_prod_erase Finset.univ g₁ (Finset.mem_univ j)).symm
    have hcast :
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C ((α j : ℕ) : ℝ)) =
          ((α j : ℕ) : RatFunc ℝ) := by
      simp
    rw [hfrac j, div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hg₁_ne, hsplit, map_mul,
      hcast]
    ring
  have hpoly_rat :
      algebraMap ℝ[X] (RatFunc ℝ) ((T₀.adjMatrix ℝ).charpoly * ∏ j : Fin k, g₁ j) =
        algebraMap ℝ[X] (RatFunc ℝ)
          (G₁ * ∏ j : Fin k, ((T j).adjMatrix ℝ).charpoly ^ (α j : ℕ)) := by
    rw [map_mul, hchar_T₀, hroot_G₁, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff hg₁_prod_ne]
    simp only [map_mul, map_prod, map_pow]
  have hpoly :
      (T₀.adjMatrix ℝ).charpoly * ∏ j : Fin k, g₁ j =
        G₁ * ∏ j : Fin k, ((T j).adjMatrix ℝ).charpoly ^ (α j : ℕ) :=
    IsFractionRing.injective ℝ[X] (RatFunc ℝ) hpoly_rat
  have hT₀_ne : (T₀.adjMatrix ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hlhs_ne : (T₀.adjMatrix ℝ).charpoly * ∏ j : Fin k, g₁ j ≠ 0 :=
    mul_ne_zero hT₀_ne hg₁_prod_monic.ne_zero
  have hrhs_ne : G₁ * ∏ j : Fin k, ((T j).adjMatrix ℝ).charpoly ^ (α j : ℕ) ≠ 0 := by
    rwa [← hpoly]
  have hmult_eq := congrArg (fun p : ℝ[X] ↦ p.rootMultiplicity lam) hpoly
  rw [Polynomial.rootMultiplicity_mul hlhs_ne, Polynomial.rootMultiplicity_mul hrhs_ne,
    rootMultiplicity_finset_prod Finset.univ g₁ (fun j _ ↦ (hg₁ j).ne_zero),
    rootMultiplicity_finset_prod Finset.univ
      (fun j ↦ ((T j).adjMatrix ℝ).charpoly ^ (α j : ℕ))
      (fun j _ ↦ pow_ne_zero _ (Matrix.charpoly_monic _).ne_zero)]
    at hmult_eq
  simp only [rootMultiplicity_pow_of_ne_zero (Matrix.charpoly_monic _).ne_zero, hmult,
    rootMultiplicity_charpoly_adjMatrix_eq_eigenvalueMultiplicity] at hmult_eq
  have hle_sum :
      ∑ j : Fin k, (α j : ℕ) * (T j).eigenvalueMultiplicity lam ≤
        T₀.eigenvalueMultiplicity lam + ∑ j : Fin k, (T j).eigenvalueMultiplicity lam := by omega
  have hsplit_sum :
      (∑ j : Fin k, ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam) +
        ∑ j : Fin k, (T j).eigenvalueMultiplicity lam =
        ∑ j : Fin k, (α j : ℕ) * (T j).eigenvalueMultiplicity lam := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : 1 ≤ (α j : ℕ) := (α j).pos
    calc
      ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam + (T j).eigenvalueMultiplicity lam
          = (((α j : ℕ) - 1) + 1) * (T j).eigenvalueMultiplicity lam := by ring
      _ = (α j : ℕ) * (T j).eigenvalueMultiplicity lam := by
          congr 1
          omega
  omega

/-- **Merged tree multiplicity inequality**: for any finite sequence of finite rooted trees
`(T j, hT j, o j)` and positive integers `α : Fin k → ℕ+`, the explicit merged tree
`mergedTree T o α` satisfies
$\sum_{j=1}^k (\alpha_j - 1)\mu(T_j, \lambda) \le \mu(\mathrm{mergedTree}(T, o, \alpha), \lambda)$
for every $\lambda \in \mathbb{R}$. -/
theorem le_eigenvalueMultiplicity_mergedTree {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (α : Fin k → ℕ+) (lam : ℝ) :
    ∑ j : Fin k, ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam ≤
      (mergedTree T o α).eigenvalueMultiplicity lam :=
  le_eigenvalueMultiplicity_of_rootChildren_iso T hT o α (mergedTree T o α)
    (mergedTree_isTree hT o α) none (mergedTreeRootChildrenEquiv hT o α)
    (fun j i ↦ mergedTreeSectorIso hT o α j i)
    (fun j i ↦ mergedTreeSectorIso_root hT o α j i) lam

/-- **Spectrum-preserving tree merging corollary (general version)**: if `(T₀, hT₀, o₀)` is a
finite rooted tree whose `2k` root children are paired into `k` groups of two with rooted graph
isomorphisms `(T₀.induce (hT₀.sector o₀ c)) ≃g T j` mapping `⟨c, _⟩` to `o j`, then
$\sum_{j=1}^k \mu(T_j, \lambda) \le \mu(T_0, \lambda)$ for every $\lambda \in \mathbb{R}$. -/
theorem sum_eigenvalueMultiplicity_le_of_double_rootChildren {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j)
    {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj]
    (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ _ : Fin k, Fin 2) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin 2),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (hφ : ∀ (j : Fin k) (i : Fin 2),
      φ j i ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ = o j)
    (lam : ℝ) :
    ∑ j : Fin k, (T j).eigenvalueMultiplicity lam ≤ T₀.eigenvalueMultiplicity lam := by
  simpa using le_eigenvalueMultiplicity_of_rootChildren_iso T hT o (fun _ : Fin k ↦ (2 : ℕ+))
    T₀ hT₀ o₀ e φ hφ lam

/-- **Spectrum-preserving tree merging corollary (explicit merged tree)**: joining two copies of
each finite rooted tree `(T j, hT j, o j)` to a common root produces a rooted tree
`mergedTree T o (fun _ ↦ 2)` whose eigenvalue multiplicities dominate the sum
$\sum_{j=1}^k \mu(T_j, \lambda)$ for every $\lambda \in \mathbb{R}$. -/
theorem sum_eigenvalueMultiplicity_le_mergedTree_two {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) (lam : ℝ) :
    ∑ j : Fin k, (T j).eigenvalueMultiplicity lam ≤
      (mergedTree T o (fun _ : Fin k ↦ (2 : ℕ+))).eigenvalueMultiplicity lam := by
  simpa using le_eigenvalueMultiplicity_mergedTree T hT o (fun _ : Fin k ↦ (2 : ℕ+)) lam

/-- **Multiset spectrum preservation (general version)**: if `(T₀, hT₀, o₀)` is a finite rooted
tree whose `2k` root children are paired into `k` groups of two with rooted graph isomorphisms to
`T j`, then `T₀.spectrumMultiset` contains the multiset sum `∑ j, (T j).spectrumMultiset`. -/
theorem sum_spectrumMultiset_le_of_double_rootChildren {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j)
    {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj]
    (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ _ : Fin k, Fin 2) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin 2),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (hφ : ∀ (j : Fin k) (i : Fin 2),
      φ j i ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ = o j) :
    (∑ j : Fin k, (T j).spectrumMultiset) ≤ T₀.spectrumMultiset :=
  (sum_spectrumMultiset_le_iff T T₀).mpr
    (sum_eigenvalueMultiplicity_le_of_double_rootChildren T hT o T₀ hT₀ o₀ e φ hφ)

/-- **Multiset spectrum preservation**: the adjacency eigenvalue multiset of
`mergedTree T o (fun _ ↦ 2)` contains the multiset sum of the adjacency eigenvalue multisets of
all input rooted trees `T j`. -/
theorem sum_spectrumMultiset_le_mergedTree_two {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) :
    (∑ j : Fin k, (T j).spectrumMultiset) ≤
      (mergedTree T o (fun _ : Fin k ↦ (2 : ℕ+))).spectrumMultiset :=
  (sum_spectrumMultiset_le_iff T _).mpr (sum_eigenvalueMultiplicity_le_mergedTree_two T hT o)

/-- **Set-level spectrum preservation**: the union of the real adjacency eigenvalue sets of the
input rooted trees `T j` is contained in the real adjacency eigenvalue set of
`mergedTree T o (fun _ ↦ 2)`. -/
theorem iUnion_range_adjEigenvalues_subset_mergedTree_two {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (hT : ∀ j, (T j).IsTree) (o : ∀ j, V j) :
    (⋃ j : Fin k, Set.range (T j).adjEigenvalues) ⊆
      Set.range (mergedTree T o (fun _ : Fin k ↦ (2 : ℕ+))).adjEigenvalues := by
  rintro lam ⟨s, ⟨j, rfl⟩, ⟨r, rfl⟩⟩
  have hmem_j : (T j).adjEigenvalues r ∈ (T j).spectrumMultiset := by
    rw [(T j).spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩
  have hmem_sum : (T j).adjEigenvalues r ∈ ∑ j' : Fin k, (T j').spectrumMultiset := by
    rw [Multiset.mem_sum]
    exact ⟨j, Finset.mem_univ j, hmem_j⟩
  have hmem_merged :
      (T j).adjEigenvalues r ∈
        (mergedTree T o (fun _ : Fin k ↦ (2 : ℕ+))).spectrumMultiset :=
    Multiset.mem_of_le (sum_spectrumMultiset_le_mergedTree_two T hT o) hmem_sum
  rw [spectrumMultiset_eq_map_adjEigenvalues] at hmem_merged
  obtain ⟨r', _, hr'⟩ := Multiset.mem_map.mp hmem_merged
  exact ⟨r', hr'⟩

end MultiplicityBounds

/-! ### 5. Alternative Branch-Difference Eigenvector Construction -/

section BranchDiffEigenvectors

/-- Branch-difference vector on `MergedTreeVertex V α` associated to branch group `j : Fin k`,
copy index `i : Fin (α j)`, and vector `u : V j → ℝ`: equals `u w` on the reference copy
`⟨0, (α j).pos⟩`, `-u w` on copy `i` (when `i ≠ ⟨0, (α j).pos⟩`), and `0` everywhere else
(including at the merged root `none`). -/
def mergedBranchDiffVec {k : ℕ} {V : Fin k → Type*} (α : Fin k → ℕ+)
    (j : Fin k) (i : Fin (α j)) (u : V j → ℝ) : MergedTreeVertex V α → ℝ
  | none => 0
  | some ⟨j', i', w⟩ =>
    if hj : j' = j then
      if (hj ▸ i' : Fin (α j)) = ⟨0, (α j).pos⟩ then u (hj ▸ w)
      else if (hj ▸ i' : Fin (α j)) = i then -u (hj ▸ w)
      else 0
    else 0

/-- At the merged root `none`, `mergedBranchDiffVec` vanishes. -/
@[simp]
theorem mergedBranchDiffVec_none {k : ℕ} {V : Fin k → Type*} (α : Fin k → ℕ+)
    (j : Fin k) (i : Fin (α j)) (u : V j → ℝ) :
    mergedBranchDiffVec α j i u none = 0 := by rfl

/-- On the reference copy `0 : Fin (α j)` of branch group `j`, `mergedBranchDiffVec` equals
`u w`. -/
@[simp]
theorem mergedBranchDiffVec_some_zero {k : ℕ} {V : Fin k → Type*} (α : Fin k → ℕ+)
    (j : Fin k) (i : Fin (α j)) (u : V j → ℝ) (w : V j) :
    mergedBranchDiffVec α j i u (some ⟨j, 0, w⟩) = u w := by
  simp [mergedBranchDiffVec]

/-- On copy `i ≠ ⟨0, (α j).pos⟩` of branch group `j`, `mergedBranchDiffVec` equals `-u w`. -/
theorem mergedBranchDiffVec_some_target {k : ℕ} {V : Fin k → Type*} (α : Fin k → ℕ+)
    (j : Fin k) {i : Fin (α j)} (hi : i ≠ ⟨0, (α j).pos⟩) (u : V j → ℝ) (w : V j) :
    mergedBranchDiffVec α j i u (some ⟨j, i, w⟩) = -u w := by
  have hi0 : i ≠ 0 := by rintro rfl; exact hi rfl
  simp [mergedBranchDiffVec, hi0]

/-- On any branch group `j' ≠ j`, `mergedBranchDiffVec` vanishes. -/
theorem mergedBranchDiffVec_some_other_branch {k : ℕ} {V : Fin k → Type*} (α : Fin k → ℕ+)
    {j j' : Fin k} (hj : j' ≠ j) (i : Fin (α j)) (i' : Fin (α j'))
    (u : V j → ℝ) (w : V j') :
    mergedBranchDiffVec α j i u (some ⟨j', i', w⟩) = 0 := by
  simp [mergedBranchDiffVec, hj]

/-- On any copy `i'` of branch group `j` distinct from `⟨0, (α j).pos⟩` and `i`,
`mergedBranchDiffVec` vanishes. -/
theorem mergedBranchDiffVec_some_other_copy {k : ℕ} {V : Fin k → Type*} (α : Fin k → ℕ+)
    (j : Fin k) (i i' : Fin (α j)) (hi₀ : i' ≠ ⟨0, (α j).pos⟩) (hi : i' ≠ i)
    (u : V j → ℝ) (w : V j) :
    mergedBranchDiffVec α j i u (some ⟨j, i', w⟩) = 0 := by
  have hi0 : i' ≠ 0 := by rintro rfl; exact hi₀ rfl
  simp [mergedBranchDiffVec, hi0, hi]

private lemma sum_branch_adj_eq {k : ℕ} {V : Fin k → Type*} [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j' : Fin k) (i' : Fin (α j')) (w : V j')
    (f : MergedTreeVertex V α → ℝ) :
    (∑ y : Σ j₁ : Fin k, Σ _ : Fin (α j₁), V j₁,
      (mergedTree T o α).adjMatrix ℝ (some ⟨j', i', w⟩) (some y) * f (some y)) =
      ∑ w₂ : V j', (T j').adjMatrix ℝ w w₂ * f (some ⟨j', i', w₂⟩) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j']
  · rw [Fintype.sum_sigma, Finset.sum_eq_single i']
    · exact Finset.sum_congr rfl fun w₂ _ ↦ by simp [adjMatrix_apply]
    · intro i₂ _ hi₂
      refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
      have hnot : ¬(mergedTree T o α).Adj (some ⟨j', i', w⟩) (some ⟨j', i₂, w₂⟩) := by
        rw [mergedTree_adj_some_some_iff]; rintro ⟨_, hi_eq, _⟩; exact hi₂ (eq_of_heq hi_eq).symm
      simp [adjMatrix_apply, hnot]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ i'))
  · intro j₂ _ hj₂
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i₂ _ ↦ Finset.sum_eq_zero fun w₂ _ ↦ ?_
    have hnot : ¬(mergedTree T o α).Adj (some ⟨j', i', w⟩) (some ⟨j₂, i₂, w₂⟩) := by
      rw [mergedTree_adj_some_some_iff]; rintro ⟨hj_eq, _, _⟩; exact hj₂ hj_eq.symm
    simp [adjMatrix_apply, hnot]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j'))

/-- If `u` is an eigenvector of `(T j).adjMatrix ℝ` with eigenvalue `lam`, then for every non-zero
copy index `i ≠ ⟨0, (α j).pos⟩`, the branch-difference vector `mergedBranchDiffVec α j i u` is an
eigenvector of `(mergedTree T o α).adjMatrix ℝ` with the same eigenvalue `lam`. -/
theorem adjMatrix_mulVec_mergedBranchDiffVec {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) {i : Fin (α j)} (hi : i ≠ ⟨0, (α j).pos⟩)
    {u : V j → ℝ} {lam : ℝ} (hu : (T j).adjMatrix ℝ *ᵥ u = lam • u) :
    (mergedTree T o α).adjMatrix ℝ *ᵥ mergedBranchDiffVec α j i u =
      lam • mergedBranchDiffVec α j i u := by
  ext x
  have hu_at : ∀ w : V j, (∑ w₂ : V j, (T j).adjMatrix ℝ w w₂ * u w₂) = lam * u w := fun w ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hu w
  rcases x with _ | ⟨j', i', w⟩
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, mergedBranchDiffVec_none,
      mul_zero, zero_add, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_sigma, Finset.sum_eq_single j]
    · rw [Fintype.sum_sigma]
      let i₀ : Fin (α j) := ⟨0, (α j).pos⟩
      have hi₀_eq : i₀ = 0 := rfl
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i} : Finset (Fin (α j))))]
      · rw [Finset.sum_pair hi.symm]
        have hsum_copy : ∀ c : Fin (α j),
            (∑ w' : V j, (mergedTree T o α).adjMatrix ℝ none (some ⟨j, c, w'⟩) *
              mergedBranchDiffVec α j i u (some ⟨j, c, w'⟩)) =
              mergedBranchDiffVec α j i u (some ⟨j, c, o j⟩) := fun c ↦ by
          rw [Finset.sum_eq_single (o j)]
          · simp [adjMatrix_apply]
          · intro w' _ hw'; simp [adjMatrix_apply, hw']
          · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
        rw [hsum_copy i₀, hsum_copy i, hi₀_eq, mergedBranchDiffVec_some_zero,
          mergedBranchDiffVec_some_target α j hi]; ring
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact Finset.sum_eq_zero fun w' _ ↦ by
          rw [mergedBranchDiffVec_some_other_copy α j i c hc.1 hc.2, mul_zero]
    · intro j' _ hj'; rw [Fintype.sum_sigma]
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun w' _ ↦ by
        rw [mergedBranchDiffVec_some_other_branch α hj' i c, mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ j))
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, mergedBranchDiffVec_none,
      mul_zero, zero_add, Pi.smul_apply, smul_eq_mul]
    rw [sum_branch_adj_eq T o α j' i' w]
    by_cases hj : j' = j
    · subst hj
      by_cases hi₀ : i' = ⟨0, (α j').pos⟩
      · subst hi₀; simp only [Fin.mk_zero', mergedBranchDiffVec_some_zero]; exact hu_at w
      · by_cases hii : i' = i
        · subst hii
          simp only [mergedBranchDiffVec_some_target α j' hi, mul_neg, Finset.sum_neg_distrib]
          rw [hu_at w]
        · simp [mergedBranchDiffVec_some_other_copy α j' i i' hi₀ hii]
    · simp [mergedBranchDiffVec_some_other_branch α hj i i']

/-- If `u` lies in `(T j).eigenspace lam`, then for every non-zero copy index `i ≠ ⟨0, (α j).pos⟩`,
the branch-difference vector `mergedBranchDiffVec α j i u` lies in
`(mergedTree T o α).eigenspace lam`. -/
theorem mergedBranchDiffVec_mem_eigenspace {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (o : ∀ j, V j) (α : Fin k → ℕ+) (j : Fin k) {i : Fin (α j)} (hi : i ≠ ⟨0, (α j).pos⟩)
    {lam : ℝ} {u : V j → ℝ} (hu : u ∈ (T j).eigenspace lam) :
    mergedBranchDiffVec α j i u ∈ (mergedTree T o α).eigenspace lam := by
  rw [mem_eigenspace_iff] at hu ⊢
  exact adjMatrix_mulVec_mergedBranchDiffVec T o α j hi hu

/-- Applying `mergedBranchDiffVec` to linearly independent families `b j : ι j → (V j → ℝ)` on each
input tree `T j` across all non-zero copy indices `i ≠ ⟨0, (α j).pos⟩` yields a linearly
independent family of vectors on `MergedTreeVertex V α`. -/
theorem linearIndependent_mergedBranchDiffVec {k : ℕ} {V : Fin k → Type*}
    (α : Fin k → ℕ+) {ι : Fin k → Type*} {b : ∀ j, ι j → (V j → ℝ)}
    (hb : ∀ j, LinearIndependent ℝ (b j)) :
    LinearIndependent ℝ
      (fun p : Σ j : Fin k, {i : Fin (α j) // i ≠ ⟨0, (α j).pos⟩} × ι j ↦
        mergedBranchDiffVec α p.1 p.2.1.1 (b p.1 p.2.2)) := by
  classical
  rw [linearIndependent_iff']
  rintro s g hsum ⟨j, ⟨i, hi⟩, r⟩ hp
  let f : ι j → Σ j' : Fin k, {i' : Fin (α j') // i' ≠ ⟨0, (α j').pos⟩} × ι j' :=
    fun r' ↦ ⟨j, (⟨i, hi⟩, r')⟩
  have hf : Function.Injective f := fun r₁ r₂ h ↦ by
    injection h with _ h2; exact (Prod.mk.inj h2).2
  let s_j : Finset (ι j) := s.preimage f hf.injOn
  have hrel : ∑ r' ∈ s_j, g (f r') • b j r' = 0 := by
    ext w
    have heval := congrFun hsum (some ⟨j, i, w⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at heval ⊢
    have himg : s_j.image f ⊆ s := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨r', hr', rfl⟩; exact Finset.mem_preimage.mp hr'
    have hsum_eq :
        (∑ q ∈ s, g q * mergedBranchDiffVec α q.1 q.2.1.1 (b q.1 q.2.2) (some ⟨j, i, w⟩)) =
          ∑ r' ∈ s_j, -(g (f r') * b j r' w) := by
      rw [← Finset.sum_subset himg, Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
      · refine Finset.sum_congr rfl fun r' _ ↦ ?_
        change g (f r') * mergedBranchDiffVec α j i (b j r') (some ⟨j, i, w⟩) = _
        rw [mergedBranchDiffVec_some_target α j hi]; ring
      · rintro ⟨j', ⟨i', hi'⟩, r'⟩ hqs hqnot
        by_cases hj : j = j'
        · subst hj
          by_cases hii : i = i'
          · subst hii
            exact False.elim (hqnot (Finset.mem_image.mpr ⟨r', Finset.mem_preimage.mpr hqs, rfl⟩))
          · rw [mergedBranchDiffVec_some_other_copy α j i' i hi hii, mul_zero]
        · rw [mergedBranchDiffVec_some_other_branch α hj i' i, mul_zero]
    rw [hsum_eq, Finset.sum_neg_distrib, neg_eq_zero] at heval; exact heval
  exact linearIndependent_iff'.mp (hb j) s_j (fun r' ↦ g (f r')) hrel r
    (Finset.mem_preimage.mpr hp)

private lemma exists_linearIndependent_eigenspace_family {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (lam : ℝ) :
    ∃ b : Fin (G.eigenvalueMultiplicity lam) → (W → ℝ),
      LinearIndependent ℝ b ∧ ∀ r, b r ∈ G.eigenspace lam := by
  let B := Module.finBasisOfFinrankEq ℝ (G.eigenspace lam)
    (G.finrank_eigenspace_eq_eigenvalueMultiplicity lam)
  exact ⟨fun r ↦ (B r : W → ℝ),
    B.linearIndependent.map' (G.eigenspace lam).subtype (Submodule.ker_subtype _), fun r ↦ (B r).2⟩

private lemma fintype_card_le_eigenvalueMultiplicity_of_linearIndependent {U ι : Type*}
    [Fintype U] [DecidableEq U] [Fintype ι] (G : SimpleGraph U) [DecidableRel G.Adj] (lam : ℝ)
    {f : ι → (U → ℝ)} (hf_li : LinearIndependent ℝ f) (hf_mem : ∀ x, f x ∈ G.eigenspace lam) :
    Fintype.card ι ≤ G.eigenvalueMultiplicity lam := by
  let F : ι → G.eigenspace lam := fun x ↦ ⟨f x, hf_mem x⟩
  have hF : LinearIndependent ℝ F := LinearIndependent.of_comp (G.eigenspace lam).subtype hf_li
  simpa only [G.finrank_eigenspace_eq_eigenvalueMultiplicity lam] using hF.fintype_card_le_finrank

/-- Alternative eigenspace-dimension proof of the eigenvalue multiplicity lower bound on
`mergedTree T o α`: mapping bases of each `(T j).eigenspace lam` via `mergedBranchDiffVec`
produces `∑ j, ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam` linearly independent vectors in
`(mergedTree T o α).eigenspace lam`. -/
theorem le_eigenvalueMultiplicity_mergedTree_via_eigenvectors {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (o : ∀ j, V j) (α : Fin k → ℕ+) (lam : ℝ) :
    ∑ j : Fin k, ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam ≤
      (mergedTree T o α).eigenvalueMultiplicity lam := by
  classical
  choose b hb hmem using fun j : Fin k ↦ exists_linearIndependent_eigenspace_family (T j) lam
  have hle := fintype_card_le_eigenvalueMultiplicity_of_linearIndependent (mergedTree T o α) lam
    (linearIndependent_mergedBranchDiffVec α hb)
    (fun p ↦ mergedBranchDiffVec_mem_eigenspace T o α p.1 p.2.1.2 (hmem p.1 p.2.2))
  rw [Fintype.card_sigma] at hle
  refine le_trans (le_of_eq ?_) hle
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  have hcard_i : Fintype.card {i : Fin (α j) // i ≠ ⟨0, (α j).pos⟩} = (α j : ℕ) - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun i : Fin (α j) ↦ i ≠ ⟨0, (α j).pos⟩) =
        Finset.univ.erase ⟨0, (α j).pos⟩ := by
      ext i; rw [Finset.mem_filter, Finset.mem_erase]; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_prod, hcard_i, Fintype.card_fin]

/-- Alternative eigenspace-dimension proof of the general tree merging multiplicity inequality on
any finite rooted tree `(T₀, hT₀, o₀)`, combining
`le_eigenvalueMultiplicity_mergedTree_via_eigenvectors` with `mergedTreeIsoOfRootChildren`. -/
theorem le_eigenvalueMultiplicity_of_rootChildren_iso_via_eigenvectors {k : ℕ}
    {V : Fin k → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (T : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (T j).Adj]
    (o : ∀ j, V j) (α : Fin k → ℕ+)
    {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (T₀ : SimpleGraph V₀) [DecidableRel T₀.Adj]
    (hT₀ : T₀.IsTree) (o₀ : V₀)
    (e : (Σ j : Fin k, Fin (α j)) ≃ hT₀.childrenFinset o₀ o₀)
    (φ : ∀ (j : Fin k) (i : Fin (α j)),
      (T₀.induce (hT₀.sector o₀ (e ⟨j, i⟩).1)) ≃g T j)
    (hφ : ∀ (j : Fin k) (i : Fin (α j)),
      φ j i ⟨(e ⟨j, i⟩).1, hT₀.self_mem_sector o₀ (e ⟨j, i⟩).1⟩ = o j)
    (lam : ℝ) :
    ∑ j : Fin k, ((α j : ℕ) - 1) * (T j).eigenvalueMultiplicity lam ≤
      T₀.eigenvalueMultiplicity lam := by
  rw [← SimpleGraph.Iso.eigenvalueMultiplicity_eq
    (mergedTreeIsoOfRootChildren T o α T₀ hT₀ o₀ e φ hφ) lam]
  exact le_eigenvalueMultiplicity_mergedTree_via_eigenvectors T o α lam

end BranchDiffEigenvectors

end Papers.arxiv_2203_00090
