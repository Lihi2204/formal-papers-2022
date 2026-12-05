module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.PurePowerCovers

/-!
# Maximal Strong Vertex Covers and Sub-Cover Ideals on Weighted Rooted Trees

Exact classification of the two maximal strong vertex covers `Set.univ \ {x₀}` and
`Set.univ \ {x₁}` and their sub-cover ideals on degree-one-root weighted rooted trees with
nontrivial weights on vertices of degree at least two, illustrated on `binaryRootedTree16`.

## Main declarations

- `coverPartition_univ_sdiff_rootChild`, `coverSubIdeal_univ_sdiff_rootChild_eq`,
  `existsUnique_adj_of_isRootedTree_of_undirectedDegree_eq_one`,
  `isMaximalStrongVertexCover_iff_of_isRootedTree`, `isMaximalStrongVertexCover_univ_sdiff_root`,
  `isMaximalStrongVertexCover_univ_sdiff_rootChild`, `coverSubIdeal_univ_sdiff_root_eq`.
- `binaryRootedTree16`, `binaryRootedTree16Weights`, `isRootedTree_binaryRootedTree16`,
  `isWeightedOrientedGraph_binaryRootedTree16`, `coverSubIdeal_binaryRootedTree16_sdiff_one`,
  `binaryRootedTree16_example_partition_and_not_strong_univ`.

## Source correspondence

Formalizes Example 3.7 and the maximal strong vertex cover decomposition used in
Theorem 6.6 of Mousumi Mandal and Dipak Kumar Pradhan, *Properties of symbolic
powers of edge ideals of weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 3. Degree-one-root weighted rooted trees and sub-cover decompositions -/

section DegreeOneRootedTrees
variable {V : Type*}

/-- Partition pieces `L₁`, `L₂`, `L₃` of `Set.univ \ {x₁}` in a rooted forest with source arc
`x₀ → x₁`. -/
theorem coverPartition_univ_sdiff_rootChild {D : Digraph V} (hforest : D.IsRootedForest)
    {x₀ x₁ : V} (hx₀ : D.IsSource x₀) (hx₀₁ : D.Adj x₀ x₁) :
    coverL1 D (Set.univ \ {x₁}) = {x₀} ∧ coverL2 D (Set.univ \ {x₁}) = D.outNeighborSet x₁ ∧
    coverL3 D (Set.univ \ {x₁}) = Set.univ \ ({x₀, x₁} ∪ D.outNeighborSet x₁) := by
  have hne : x₀ ≠ x₁ := hforest.isOrientedForest.isLoopless.ne_of_adj hx₀₁
  have hL1 : coverL1 D (Set.univ \ {x₁}) = {x₀} := by
    ext z; rw [mem_coverL1_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, y, hzy, hy⟩ ↦ hforest.eq_of_adj_right ((by simpa using hy : y = x₁) ▸ hzy) hx₀₁,
      fun hz ↦ hz ▸ ⟨⟨Set.mem_univ x₀, hne⟩, x₁, hx₀₁, by simp⟩⟩
  have hL2 : coverL2 D (Set.univ \ {x₁}) = D.outNeighborSet x₁ := by
    ext z; rw [coverL2_def, Set.mem_sep_iff, hL1]
    exact ⟨fun ⟨_, _, y, hyz, hy⟩ ↦ (by simpa using hy : y = x₁) ▸ hyz,
      fun hz ↦ ⟨⟨Set.mem_univ z, fun hz1 ↦ hforest.isOrientedForest.isLoopless x₁ (hz1 ▸ hz)⟩,
        fun hz0 ↦ hx₀ x₁ (hz0 ▸ hz), x₁, hz, by simp⟩⟩
  refine ⟨hL1, hL2, ?_⟩; rw [coverL3_def, hL1, hL2]
  ext z; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, Set.mem_union,
    Set.mem_insert_iff, true_and]; tauto

lemma isSource_iff_eq_root [Finite V] {D : Digraph V} (htree : D.IsRootedTree) {x₀ : V}
    (hx₀ : D.IsSource x₀) (v : V) : D.IsSource v ↔ v = x₀ := by
  have : Nonempty V := ⟨x₀⟩; obtain ⟨r, ⟨hr, hreach⟩, _⟩ := htree.existsUnique_root
  have huniq : ∀ s : V, D.IsSource s → s = r := fun s hs ↦ by
    rcases Relation.ReflTransGen.cases_tail (hreach s) with rfl | ⟨u, _, hus⟩
    · rfl
    · exact (hs u hus).elim
  exact ⟨fun hv ↦ (huniq v hv).trans (huniq x₀ hx₀).symm, fun hv ↦ hv ▸ hx₀⟩

/-- Sub-cover ideal formula for `Set.univ \ {x₁}` on a finite weighted rooted forest with source arc
`x₀ → x₁`. -/
theorem coverSubIdeal_univ_sdiff_rootChild_eq (R : Type*) [CommSemiring R] [Finite V]
    {D : Digraph V} {w : V → ℕ} (hD : IsWeightedOrientedGraph D w) (hforest : D.IsRootedForest)
    {x₀ x₁ : V} (hx₀ : D.IsSource x₀) (hx₀₁ : D.Adj x₀ x₁) :
    coverSubIdeal R D w (Set.univ \ {x₁}) =
      Ideal.span (({MvPolynomial.X x₀} : Set (MvPolynomial V R)) ∪
          {m : MvPolynomial V R | ∃ y ∈ D.outNeighborSet x₁, m = MvPolynomial.X y ^ w y}) ⊔
        MvPolynomial.weightedEdgeIdeal R (D.deleteVertices {x₀, x₁}) w := by
  classical
  let C₂ : Set V := Set.univ \ {x₁}
  have hne : x₀ ≠ x₁ := hD.isLoopless.ne_of_adj hx₀₁
  have hvc : IsVertexCover D C₂ := isVertexCover_iff.mpr fun u v huv ↦
    if hv1 : v = x₁ then Or.inl ⟨Set.mem_univ u, hforest.eq_of_adj_right (hv1 ▸ huv) hx₀₁ ▸ hne⟩
    else Or.inr ⟨Set.mem_univ v, hv1⟩
  obtain ⟨hL1, hL2, hL3⟩ := coverPartition_univ_sdiff_rootChild hforest hx₀ hx₀₁
  have hL23 : coverL2 D C₂ ∪ coverL3 D C₂ = Set.univ \ {x₀, x₁} := by
    rw [coverL2_union_coverL3_eq, hL1]; ext z; simp [C₂]; tauto
  rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hvc, hL23, hL1,
    Set.image_singleton, hL2, hL3, Ideal.span_union]
  congr 1; rw [MvPolynomial.weightedEdgeIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Digraph.deleteVertices_adj, MvPolynomial.weightedEdgeMonomial_def,
    Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    true_and, not_or]
  exact ⟨fun ⟨x, y, hxy, hx, hy, hm⟩ ↦ ⟨x, y, ⟨hxy, hx, hy.1⟩, hm⟩,
    fun ⟨x, y, ⟨hxy, hx, hy⟩, hm⟩ ↦
      ⟨x, y, hxy, hx, ⟨hy, fun h1y ↦ hx.2 (hforest.eq_of_adj_right hxy h1y)⟩, hm⟩⟩

section FintypeRootedTrees
variable [Fintype V]

/-- In a rooted tree `D` whose root source `x₀` has undirected degree `1`, `x₀` has a unique
out-neighbor `x₁`. -/
theorem existsUnique_adj_of_isRootedTree_of_undirectedDegree_eq_one {D : Digraph V}
    (htree : D.IsRootedTree) {x₀ : V} (hx₀ : D.IsSource x₀)
    (hdeg₀ : undirectedDegree D x₀ = 1) : ∃! x₁ : V, D.Adj x₀ x₁ :=
  existsUnique_outNeighbor_of_deg_one_source htree.isRootedForest.isOriented hx₀ hdeg₀

/-- On a weighted rooted tree `(D, w)` with root `x₀` of undirected degree `1`, unique child `x₁`,
and `∀ v, 2 ≤ undirectedDegree D v → 2 ≤ w v`, the maximal strong vertex covers of `(D, w)` are
precisely `Set.univ \ {x₀}` and `Set.univ \ {x₁}`. -/
theorem isMaximalStrongVertexCover_iff_of_isRootedTree {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (htree : D.IsRootedTree) {x₀ x₁ : V} (hx₀ : D.IsSource x₀)
    (hdeg₀ : undirectedDegree D x₀ = 1) (hx₀₁ : D.Adj x₀ x₁)
    (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v) {C : Set V} :
    IsMaximalStrongVertexCover D w C ↔ C = Set.univ \ {x₀} ∨ C = Set.univ \ {x₁} := by
  classical
  have hin : ∀ v : V, D.inDegree v ≤ 1 := htree.isRootedForest.inDegree_le_one
  have hx₀₁_ne : x₀ ≠ x₁ := hD.isLoopless.ne_of_adj hx₀₁
  obtain ⟨z₀, _, hz₀_u⟩ :=
    existsUnique_adj_of_isRootedTree_of_undirectedDegree_eq_one htree hx₀ hdeg₀
  have hx₀_uniq : ∀ y : V, D.Adj x₀ y → y = x₁ := fun y hy ↦ (hz₀_u y hy).trans (hz₀_u x₁ hx₀₁).symm
  let P : Set V → Prop := fun C' ↦
    MvPolynomial.weightedEdgeIdeal ℚ D w ≤ weightPurePowerIdeal ℚ w C'
  have hP_iff : ∀ {C' : Set V}, P C' ↔ ∀ ⦃u v : V⦄, D.Adj u v → v ∈ C' ∨ (u ∈ C' ∧ w u = 1) :=
    fun {C'} ↦ weightedEdgeIdeal_le_weightPurePowerIdeal_iff hD.isLoopless hD.one_le_weight
  have hforce : ∀ {C' : Set V}, P C' →
      (x₀ ∈ C' ∨ x₁ ∈ C') ∧ ∀ z : V, z ≠ x₀ → z ≠ x₁ → z ∈ C' := by
    intro C' hPC'; have hcov := hP_iff.mp hPC'
    refine ⟨(hcov hx₀₁).elim .inr (fun h ↦ .inl h.1), fun z hz0 hz1 ↦ ?_⟩
    have hz_nsrc : ¬ D.IsSource z := fun hs ↦ hz0 ((isSource_iff_eq_root htree hx₀ z).mp hs)
    rw [Digraph.isSource_iff] at hz_nsrc; push Not at hz_nsrc; obtain ⟨u, huz⟩ := hz_nsrc
    by_cases hux0 : u = x₀
    · exact False.elim (hz1 (hx₀_uniq z (hux0 ▸ huz)))
    · have hu_nsrc : ¬ D.IsSource u := fun hs ↦ hux0 ((isSource_iff_eq_root htree hx₀ u).mp hs)
      rw [Digraph.isSource_iff] at hu_nsrc; push Not at hu_nsrc; obtain ⟨p, hpu⟩ := hu_nsrc
      have hpz_ne : p ≠ z := fun heq ↦ hD.isOriented huz (heq ▸ hpu)
      have hwu2 : 2 ≤ w u := hdeg u (undirectedDegree_def D u ▸
        two_le_ncard_of_pair hpz_ne (mem_undirectedNeighborSet_iff.mpr (.inr hpu))
          (mem_undirectedNeighborSet_iff.mpr (.inl huz)))
      exact (hcov huz).resolve_right fun ⟨_, hwu1⟩ ↦ by omega
  have hP_C1 : P (Set.univ \ {x₀}) := hP_iff.mpr fun u v huv ↦
    .inl ⟨Set.mem_univ v, fun hv0 ↦ hx₀ u (hv0 ▸ huv)⟩
  have hP_C2 : P (Set.univ \ {x₁}) := hP_iff.mpr fun u v huv ↦
    if hv1 : v = x₁ then
      have hux0 : u = x₀ := htree.isRootedForest.eq_of_adj_right (hv1 ▸ huv) hx₀₁
      .inr ⟨⟨Set.mem_univ u, hux0 ▸ hx₀₁_ne⟩, hux0 ▸ hD.weight_eq_one_of_isSource hx₀⟩
    else .inl ⟨Set.mem_univ v, hv1⟩
  have hmin_C1 : Minimal P (Set.univ \ {x₀}) := ⟨hP_C1, fun C' hPC' hsub z hz ↦
    let ⟨h01, hrest⟩ := hforce hPC'
    if hz1 : z = x₁ then hz1 ▸ h01.resolve_left fun hx0C' ↦ (hsub hx0C').2 rfl
    else hrest z hz.2 hz1⟩
  have hmin_C2 : Minimal P (Set.univ \ {x₁}) := ⟨hP_C2, fun C' hPC' hsub z hz ↦
    let ⟨h01, hrest⟩ := hforce hPC'
    if hz0 : z = x₀ then hz0 ▸ h01.resolve_right fun hx1C' ↦ (hsub hx1C').2 rfl
    else hrest z hz0 hz.2⟩
  rw [isMaximalStrongVertexCover_iff_minimal_weightPurePowerIdeal ℚ hD hin hdeg]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hmin_C1) (fun h2 ↦ h2 ▸ hmin_C2)⟩
  obtain ⟨h01, hrest⟩ := hforce hmin.prop
  by_cases hx0C : x₀ ∈ C
  · by_cases hx1C : x₁ ∈ C
    · have hsub1 : Set.univ \ {x₀} ⊆ C := fun z hz ↦
        if hz1 : z = x₁ then hz1 ▸ hx1C else hrest z hz.2 hz1
      exact False.elim ((hmin.le_of_le hP_C1 hsub1 hx0C).2 rfl)
    · exact .inr (Set.Subset.antisymm (fun z hz ↦ ⟨Set.mem_univ z, fun hz1 ↦ hx1C (hz1 ▸ hz)⟩)
        fun z hz ↦ if hz0 : z = x₀ then hz0 ▸ hx0C else hrest z hz0 hz.2)
  · have hx1C : x₁ ∈ C := h01.resolve_left hx0C
    exact .inl (Set.Subset.antisymm (fun z hz ↦ ⟨Set.mem_univ z, fun hz0 ↦ hx0C (hz0 ▸ hz)⟩)
      fun z hz ↦ if hz1 : z = x₁ then hz1 ▸ hx1C else hrest z hz.2 hz1)

/-- On a degree-one-root weighted rooted tree `(D, w)` with `deg ≥ 2 → w ≥ 2`, `Set.univ \ {x₀}`
is a maximal strong vertex cover. -/
theorem isMaximalStrongVertexCover_univ_sdiff_root {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (htree : D.IsRootedTree) {x₀ : V} (hx₀ : D.IsSource x₀)
    (hdeg₀ : undirectedDegree D x₀ = 1) (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v) :
    IsMaximalStrongVertexCover D w (Set.univ \ {x₀}) := by
  obtain ⟨x₁, hx₀₁, _⟩ :=
    existsUnique_adj_of_isRootedTree_of_undirectedDegree_eq_one htree hx₀ hdeg₀
  exact (isMaximalStrongVertexCover_iff_of_isRootedTree hD htree hx₀ hdeg₀ hx₀₁ hdeg).mpr (.inl rfl)

/-- On a degree-one-root weighted rooted tree `(D, w)` with unique root child `x₁` and
`deg ≥ 2 → w ≥ 2`, `Set.univ \ {x₁}` is a maximal strong vertex cover. -/
theorem isMaximalStrongVertexCover_univ_sdiff_rootChild {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (htree : D.IsRootedTree) {x₀ x₁ : V} (hx₀ : D.IsSource x₀)
    (hdeg₀ : undirectedDegree D x₀ = 1) (hx₀₁ : D.Adj x₀ x₁)
    (hdeg : ∀ v : V, 2 ≤ undirectedDegree D v → 2 ≤ w v) :
    IsMaximalStrongVertexCover D w (Set.univ \ {x₁}) :=
  (isMaximalStrongVertexCover_iff_of_isRootedTree hD htree hx₀ hdeg₀ hx₀₁ hdeg).mpr (.inr rfl)

/-- Sub-cover ideal formula for `Set.univ \ {x₀}` on a degree-one-root weighted rooted tree. -/
theorem coverSubIdeal_univ_sdiff_root_eq (R : Type*) [CommSemiring R] {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (htree : D.IsRootedTree) {x₀ x₁ : V} (hx₀ : D.IsSource x₀)
    (hdeg₀ : undirectedDegree D x₀ = 1) (hx₀₁ : D.Adj x₀ x₁) :
    coverSubIdeal R D w (Set.univ \ {x₀}) =
      Ideal.span ({MvPolynomial.X x₁ ^ w x₁} : Set (MvPolynomial V R)) ⊔
        MvPolynomial.weightedEdgeIdeal R (D.deleteVertex x₀) w := by
  let C₁ : Set V := Set.univ \ {x₀}
  have hne : x₀ ≠ x₁ := hD.isLoopless.ne_of_adj hx₀₁
  obtain ⟨z₀, _, hz₀_u⟩ :=
    existsUnique_adj_of_isRootedTree_of_undirectedDegree_eq_one htree hx₀ hdeg₀
  have hx₀_uniq : ∀ y : V, D.Adj x₀ y → y = x₁ := fun y hy ↦ (hz₀_u y hy).trans (hz₀_u x₁ hx₀₁).symm
  have hvc : IsVertexCover D C₁ := isVertexCover_iff.mpr fun u v huv ↦
    Or.inr ⟨Set.mem_univ v, fun hv0 ↦ hx₀ u (hv0 ▸ huv)⟩
  have hL1 : coverL1 D C₁ = ∅ := by
    ext z; simp only [mem_coverL1_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ y hzy hy; exact hx₀ z ((by simpa [C₁] using hy : y = x₀) ▸ hzy)
  have hL2 : coverL2 D C₁ = {x₁} := by
    ext z; rw [coverL2_def, Set.mem_sep_iff, hL1]
    simp only [Set.mem_empty_iff_false, not_false_eq_true, true_and, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, y, hyz, hy⟩ ↦ hx₀_uniq z ((by simpa [C₁] using hy : y = x₀) ▸ hyz),
      fun hz ↦ hz ▸ ⟨⟨Set.mem_univ x₁, hne.symm⟩, x₀, hx₀₁, by simp [C₁]⟩⟩
  have hL23 : coverL2 D C₁ ∪ coverL3 D C₁ = C₁ := by
    rw [coverL2_union_coverL3_eq, hL1, Set.sdiff_empty]
  have hL3 : coverL3 D C₁ = Set.univ \ {x₀, x₁} := by
    rw [coverL3_def, hL1, hL2, Set.empty_union]; ext z; simp [C₁]
  rw [coverSubIdeal_eq_of_isVertexCover R hD.isLoopless hD.one_le_weight hvc, hL23, hL1,
    Set.image_empty, Ideal.span_empty, bot_sup_eq, hL2, hL3]
  congr 1
  · congr 1; ext m; simp
  · rw [MvPolynomial.weightedEdgeIdeal_def]; congr 1; ext m
    simp only [Set.mem_ofPred_eq, Digraph.deleteVertex_adj, MvPolynomial.weightedEdgeMonomial_def,
      C₁, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, Set.mem_insert_iff, true_and, not_or]
    exact ⟨fun ⟨x, y, hxy, hx0, ⟨hy0, _⟩, hm⟩ ↦ ⟨x, y, ⟨hxy, hx0, hy0⟩, hm⟩,
      fun ⟨x, y, ⟨hxy, hx0, hy0⟩, hm⟩ ↦ ⟨x, y, hxy, hx0,
        ⟨hy0, fun hy1 ↦ hx0 (htree.isRootedForest.eq_of_adj_right (hy1 ▸ hxy) hx₀₁)⟩, hm⟩⟩

end FintypeRootedTrees
end DegreeOneRootedTrees

section ConcreteRootedTreeExample

/-- Complete 16-vertex binary rooted tree with degree-one root `0 → 1` and binary branching
`k → 2 * k`, `k → 2 * k + 1` for `1 ≤ k ≤ 7`. -/
def binaryRootedTree16 : Digraph (Fin 16) where
  Adj u v := (u.val = 0 ∧ v.val = 1) ∨ (1 ≤ u.val ∧ (v.val = 2 * u.val ∨ v.val = 2 * u.val + 1))

lemma binaryRootedTree16_def : binaryRootedTree16 = ⟨fun u v ↦ (u.val = 0 ∧ v.val = 1) ∨
    (1 ≤ u.val ∧ (v.val = 2 * u.val ∨ v.val = 2 * u.val + 1))⟩ := Eq.refl _

@[simp, grind =] theorem binaryRootedTree16_adj (u v : Fin 16) :
    binaryRootedTree16.Adj u v ↔
      (u.val = 0 ∧ v.val = 1) ∨ (1 ≤ u.val ∧ (v.val = 2 * u.val ∨ v.val = 2 * u.val + 1)) := .rfl

private instance instDecidableRelBinaryRootedTree16Adj : DecidableRel binaryRootedTree16.Adj :=
  fun u v ↦ by rw [binaryRootedTree16_adj]; infer_instance

/-- Canonical weight function on `binaryRootedTree16` assigning `2` to internal vertices `1..7` and
`1` to the root `0` and leaves `8..15`. -/
def binaryRootedTree16Weights (v : Fin 16) : ℕ := if 1 ≤ v.val ∧ v.val ≤ 7 then 2 else 1

lemma binaryRootedTree16Weights_def (v : Fin 16) :
    binaryRootedTree16Weights v = if 1 ≤ v.val ∧ v.val ≤ 7 then 2 else 1 := Eq.refl _

/-- `binaryRootedTree16` is a rooted tree on `Fin 16`. -/
theorem isRootedTree_binaryRootedTree16 : binaryRootedTree16.IsRootedTree := by
  have hor : binaryRootedTree16.IsOriented := by
    intro u v huv hvu; simp only [binaryRootedTree16_adj] at huv hvu; omega
  have hin : ∀ v : Fin 16, (binaryRootedTree16.inNeighborSet v).Subsingleton := by
    intro v u₁ hu₁ u₂ hu₂
    simp only [Digraph.mem_inNeighborSet_iff, binaryRootedTree16_adj] at hu₁ hu₂
    exact Fin.ext (by omega)
  let G := binaryRootedTree16.toSimpleGraphInclusive
  have hreach0 : ∀ k : ℕ, ∀ v : Fin 16, v.val ≤ k → G.Reachable 0 v := by
    intro k; induction k with
    | zero => intro v hv; rw [show v = 0 from Fin.ext (by omega)]
    | succ n ih =>
      intro v hv; by_cases hvn : v.val ≤ n
      · exact ih v hvn
      · let p : Fin 16 := ⟨v.val / 2, by omega⟩
        have hpv_adj : binaryRootedTree16.Adj p v := by
          rw [binaryRootedTree16_adj]; dsimp [p]; omega
        have hG_adj : G.Adj p v := by
          change binaryRootedTree16.toSimpleGraphInclusive.Adj p v
          rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
          exact ⟨hor.isLoopless.ne_of_adj hpv_adj, .inl hpv_adj⟩
        exact (ih p (by dsimp [p]; omega)).trans hG_adj.reachable
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦
    (hreach0 15 u (by omega)).symm.trans (hreach0 15 v (by omega))
  have harc : binaryRootedTree16.arcCount = 15 := by
    rw [Digraph.arcCount_eq_card_filter]; decide
  classical
  have hedge_card : G.edgeFinset.card = 15 := by
    have horient : binaryRootedTree16.IsOrientationOf G := ⟨hor, rfl⟩
    rw [← horient.arcCount_eq_card_edgeFinset, harc]
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card = 15 := by
    have h := hT.card_edgeFinset; rw [Fintype.card_fin] at h; omega
  have hGT : G = T := SimpleGraph.edgeFinset_inj.mp
    ((Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hTG)
      (by rw [hedge_card, hTcard])).symm)
  refine ⟨⟨hor, ?_⟩, hin⟩; change G.IsTree; rw [hGT]; exact hT

/-- `(binaryRootedTree16, binaryRootedTree16Weights)` is a weighted oriented graph with degree-one
source `0` and weight at least `2` on every vertex of degree at least `2`. -/
theorem isWeightedOrientedGraph_binaryRootedTree16 :
    IsWeightedOrientedGraph binaryRootedTree16 binaryRootedTree16Weights ∧
    binaryRootedTree16.IsSource 0 ∧ undirectedDegree binaryRootedTree16 0 = 1 ∧
    ∀ v : Fin 16, 2 ≤ undirectedDegree binaryRootedTree16 v → 2 ≤ binaryRootedTree16Weights v := by
  have hor := isRootedTree_binaryRootedTree16.isOrientedTree.1
  refine ⟨isWeightedOrientedGraph_iff.mpr ⟨hor,
      fun v ↦ by dsimp [binaryRootedTree16Weights]; split_ifs <;> omega, fun v hv ↦ ?_⟩,
    fun u hu ↦ by simp [binaryRootedTree16_adj] at hu; omega,
    by rw [undirectedDegree_eq_outDegree_add_inDegree hor, Digraph.outDegree_eq_card_filter,
         Digraph.inDegree_eq_card_filter]; decide, ?_⟩
  · by_cases hv0 : v = 0
    · subst hv0; rfl
    · have hpos : 1 ≤ v.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv0)
      let p : Fin 16 := ⟨v.val / 2, by omega⟩
      exact (hv p (by rw [binaryRootedTree16_adj]; dsimp [p]; omega)).elim
  · intro v; rw [undirectedDegree_eq_outDegree_add_inDegree hor, Digraph.outDegree_eq_card_filter,
      Digraph.inDegree_eq_card_filter]; revert v; decide

/-- Concrete sub-cover ideal decomposition on `binaryRootedTree16` at `Set.univ \ {1}` over `ℚ`. -/
theorem coverSubIdeal_binaryRootedTree16_sdiff_one :
    IsMaximalStrongVertexCover binaryRootedTree16 binaryRootedTree16Weights
      (Set.univ \ {(1 : Fin 16)}) ∧
    coverSubIdeal ℚ binaryRootedTree16 binaryRootedTree16Weights (Set.univ \ {(1 : Fin 16)}) =
      Ideal.span ({MvPolynomial.X (0 : Fin 16), MvPolynomial.X (2 : Fin 16) ^ 2,
          MvPolynomial.X (3 : Fin 16) ^ 2} : Set (MvPolynomial (Fin 16) ℚ)) ⊔
        MvPolynomial.weightedEdgeIdeal ℚ
          (binaryRootedTree16.deleteVertices {(0 : Fin 16), (1 : Fin 16)})
          binaryRootedTree16Weights := by
  obtain ⟨hD, hx₀, hdeg₀, hdeg⟩ := isWeightedOrientedGraph_binaryRootedTree16
  have hx₀₁ : binaryRootedTree16.Adj 0 1 := by simp [binaryRootedTree16_adj]
  refine ⟨isMaximalStrongVertexCover_univ_sdiff_rootChild hD isRootedTree_binaryRootedTree16
    hx₀ hdeg₀ hx₀₁ hdeg, ?_⟩
  rw [coverSubIdeal_univ_sdiff_rootChild_eq ℚ hD isRootedTree_binaryRootedTree16.isRootedForest
    hx₀ hx₀₁]
  congr 1; congr 1; ext m; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Digraph.mem_outNeighborSet_iff, Set.mem_insert_iff]; constructor
  · rintro (rfl | ⟨y, h1y, rfl⟩)
    · exact .inl rfl
    · have hy23 : y = 2 ∨ y = 3 := by fin_cases y <;> simp_all [binaryRootedTree16_adj]
      rcases hy23 with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨2, by simp [binaryRootedTree16_adj], rfl⟩
    · exact .inr ⟨3, by simp [binaryRootedTree16_adj], rfl⟩

/-- Explicit partition pieces `L₁ = {0}`, `L₂ = {2, 3}`, `L₃ = Set.univ \ {0, 1, 2, 3}` of
`Set.univ \ {1}`, together with `L₃(Set.univ) = Set.univ` and `¬ IsStrongVertexCover ... Set.univ`
from Example 3.7. -/
theorem binaryRootedTree16_example_partition_and_not_strong_univ :
    coverL1 binaryRootedTree16 (Set.univ \ {(1 : Fin 16)}) = {0} ∧
    coverL2 binaryRootedTree16 (Set.univ \ {(1 : Fin 16)}) = {2, 3} ∧
    coverL3 binaryRootedTree16 (Set.univ \ {(1 : Fin 16)}) = Set.univ \ {0, 1, 2, 3} ∧
    IsVertexCover binaryRootedTree16 Set.univ ∧
    coverL3 binaryRootedTree16 Set.univ = Set.univ ∧
    binaryRootedTree16.inNeighborSet 0 = ∅ ∧
    ¬ IsSVCSupported binaryRootedTree16 binaryRootedTree16Weights Set.univ 0 ∧
    ¬ IsStrongVertexCover binaryRootedTree16 binaryRootedTree16Weights Set.univ := by
  obtain ⟨_, hx₀, _, _⟩ := isWeightedOrientedGraph_binaryRootedTree16
  have hx₀₁ : binaryRootedTree16.Adj 0 1 := by simp [binaryRootedTree16_adj]
  obtain ⟨hL1, hL2, hL3⟩ := coverPartition_univ_sdiff_rootChild
    isRootedTree_binaryRootedTree16.isRootedForest hx₀ hx₀₁
  have hout1 : binaryRootedTree16.outNeighborSet 1 = {2, 3} := by
    ext y; simp only [Digraph.mem_outNeighborSet_iff, binaryRootedTree16_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases y <;> simp
  have hL3' : coverL3 binaryRootedTree16 (Set.univ \ {(1 : Fin 16)}) =
      Set.univ \ {0, 1, 2, 3} := by
    rw [hL3, hout1]; ext z
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_and]
    tauto
  have hL3_univ : coverL3 binaryRootedTree16 Set.univ = Set.univ := by ext z; simp [coverL3_eq]
  have hnot_supp : ¬ IsSVCSupported binaryRootedTree16 binaryRootedTree16Weights Set.univ 0 := by
    intro hsupp; obtain ⟨u, hu, _⟩ := isSVCSupported_iff.mp hsupp; exact hx₀ u hu
  refine ⟨hL1, hL2.trans hout1, hL3', isVertexCover_iff.mpr fun _ _ _ ↦ .inl (Set.mem_univ _),
    hL3_univ, ?_, hnot_supp,
    fun hstr ↦ hnot_supp (hstr.isSVCSupported (by rw [hL3_univ]; exact Set.mem_univ 0))⟩
  ext u; simp only [Digraph.mem_inNeighborSet_iff, binaryRootedTree16_adj,
    Set.mem_empty_iff_false, iff_false]
  intro h; omega

end ConcreteRootedTreeExample

end Papers.arxiv_2205_03765
