module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15339.AlphaNormal
public import Papers.arxiv_2203_15339.MatchingPoly
public import Papers.arxiv_2203_15339.SubtreeReduction

import Mathlib.Tactic.FinCases

/-!
# Zero-Weight Deletion Subforests, Unconditional Normality, and Perron–Frobenius Bridges

Zero-weight hyperedge deletion subforests (`supportSubhypergraph`), connected-component eigenvalue
restriction, the unconditional consistent `λ`-normal subhypertree characterization of eigenvalues
of weighted uniform hypertrees, the Perron–Frobenius bridge and strict vertex-weight dominance for
the spectral radius of nonnegative weighted uniform hypergraphs, and the sharpness counterexample
at uniformity `k = 2` (`arXiv:2203.15339`, Sections 1, 2.1, 3, and 4, proved under standard Lean
axioms).

## Main declarations
- **Zero-weight deletion subforest & component eigenvalue reduction**:
  `supportSubhypergraph`, `isSubhypergraph_supportSubhypergraph`, `isUniform_supportSubhypergraph`,
  `isAcyclic_supportSubhypergraph`, `weightedAdjTensor_supportSubhypergraph`,
  `weightedMatchingPoly_supportSubhypergraph`, `exists_mem_components_isEigenvalue_induce`,
  `isSubhypertree_induce_supportSubhypergraph`, `exists_isSubhypertree_edge_ne_zero_isEigenvalue`.
- **Unconditional consistent `λ`-normal subhypertree characterization**:
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isConsistentlyLambdaNormal`,
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isLambdaNormal`.
- **Weighted hypergraph Perron–Frobenius bridge & spectral radius**:
  `perron_frobenius_weightedAdjTensor`, `isEigenvalue_spectralRadius_weightedAdjTensor`,
  `isGreatest_norm_eigenvalues_spectralRadius_weightedAdjTensor`,
  `vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty`,
  `isConsistentlyLambdaNormal_spectralRadius_of_edgeSet_nonempty`,
  `isLambdaNormal_spectralRadius_of_edgeSet_nonempty`,
  `spectralRadius_weightedAdjTensor_of_edgeSet_eq_empty`.
- **Sharpness of `3 ≤ k` at `k = 2`**:
  `singleEdgeTwoFinTwo`, `isEigenvalue_weightedAdjTensor_singleEdgeTwoFinTwo_iff`,
  `weightedMatchingPoly_singleEdgeTwoFinTwo`, `isRoot_weightedMatchingPoly_singleEdgeTwoFinTwo_iff`,
  `singleEdgeTwoFinTwo_k_eq_two_sharpness`.

## Source correspondence
- `main.tex`, Section 1 (lines 234–237):
  `singleEdgeTwoFinTwo`, `singleEdgeTwoFinTwo_k_eq_two_sharpness`.
-  and Section 4 spectral-radius step (lines 304–306, 683–688):
  `perron_frobenius_weightedAdjTensor`,
  `isGreatest_norm_eigenvalues_spectralRadius_weightedAdjTensor`,
  `vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty`,
  `isConsistentlyLambdaNormal_spectralRadius_of_edgeSet_nonempty`,
  `isLambdaNormal_spectralRadius_of_edgeSet_nonempty`,
  `spectralRadius_weightedAdjTensor_of_edgeSet_eq_empty`.
-  (lines 544–549):
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isConsistentlyLambdaNormal`,
  `isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isLambdaNormal`.
- Section 4 zero-weight hyperedge deletion reduction (line 679):
  `supportSubhypergraph`, `weightedAdjTensor_supportSubhypergraph`,
  `weightedMatchingPoly_supportSubhypergraph`, `exists_mem_components_isEigenvalue_induce`,
  `isSubhypertree_induce_supportSubhypergraph`.

## Formalization Notes
None.
-/

public section

open scoped Finset Polynomial

namespace Papers.arxiv_2203_15339

open Hypergraph

section SupportSubhypergraph

variable {V R : Type*}

/-- Spanning subhypergraph of `H` obtained by deleting all hyperedges `e ∈ E(H)` with `w.edge e = 0`
and retaining `V(H)` and `{e ∈ E(H) | w.edge e ≠ 0}`. -/
@[expose] def supportSubhypergraph [Zero R] (H : Hypergraph V) (w : Weighting V R) :
    Hypergraph V where
  vertexSet := V(H)
  edgeSet := {e ∈ E(H) | w.edge e ≠ 0}
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.1

lemma supportSubhypergraph_def [Zero R] (H : Hypergraph V) (w : Weighting V R) :
    supportSubhypergraph H w =
      { vertexSet := V(H)
        edgeSet := {e ∈ E(H) | w.edge e ≠ 0}
        subset_vertexSet_of_mem_edgeSet' :=
          fun _ he ↦ H.subset_vertexSet_of_mem_edgeSet he.1 } := rfl

@[simp, grind =] theorem supportSubhypergraph_vertexSet [Zero R] (H : Hypergraph V)
    (w : Weighting V R) : V(supportSubhypergraph H w) = V(H) := rfl

theorem supportSubhypergraph_edgeSet [Zero R] (H : Hypergraph V) (w : Weighting V R) :
    E(supportSubhypergraph H w) = {e ∈ E(H) | w.edge e ≠ 0} := rfl

@[simp, grind =] theorem mem_supportSubhypergraph_edgeSet_iff [Zero R] {H : Hypergraph V}
    {w : Weighting V R} {e : Set V} :
    e ∈ E(supportSubhypergraph H w) ↔ e ∈ E(H) ∧ w.edge e ≠ 0 := Iff.rfl

/-- `supportSubhypergraph H w` is a spanning subhypergraph of `H`. -/
theorem isSubhypergraph_supportSubhypergraph [Zero R] (H : Hypergraph V) (w : Weighting V R) :
    (supportSubhypergraph H w).IsSubhypergraph H :=
  isSubhypergraph_iff.mpr ⟨Set.Subset.rfl, fun _ he ↦ he.1⟩

/-- Deleting zero-weight hyperedges preserves `k`-uniformity. -/
theorem isUniform_supportSubhypergraph [Zero R] {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (w : Weighting V R) : (supportSubhypergraph H w).IsUniform k := by
  rw [isUniform_def] at hu ⊢
  exact fun e he ↦ hu e he.1

/-- Deleting zero-weight hyperedges preserves Berge acyclicity. -/
theorem isAcyclic_supportSubhypergraph [Zero R] {H : Hypergraph V} (hA : H.IsAcyclic)
    (w : Weighting V R) : (supportSubhypergraph H w).IsAcyclic :=
  isAcyclic_of_isSubhypergraph hA (isSubhypergraph_supportSubhypergraph H w)

/-- Every hyperedge of `supportSubhypergraph H w` has nonzero weight under `w`. -/
theorem edge_ne_zero_of_mem_supportSubhypergraph [Zero R] {H : Hypergraph V} {w : Weighting V R}
    {e : Set V} (he : e ∈ E(supportSubhypergraph H w)) : w.edge e ≠ 0 :=
  he.2

/-- When all hyperedges of `H` already have nonzero weight under `w`, `supportSubhypergraph H w`
equals `H`. -/
theorem supportSubhypergraph_eq_self_of_edge_ne_zero [Zero R] {H : Hypergraph V}
    {w : Weighting V R} (hw : ∀ e ∈ E(H), w.edge e ≠ 0) : supportSubhypergraph H w = H := by
  refine Hypergraph.ext rfl ?_
  ext e
  simp only [mem_supportSubhypergraph_edgeSet_iff, and_iff_left_iff_imp]
  exact hw e

/-- Canonical `Fintype` instance on `V(supportSubhypergraph H w)` inherited from `Fintype V(H)`. -/
local instance instFintypeSupportSubhypergraph [Zero R] (H : Hypergraph V) [Fintype V(H)]
    (w : Weighting V R) : Fintype V(supportSubhypergraph H w) :=
  ‹Fintype V(H)›

/-- Deleting zero-weight hyperedges leaves the order-`k` weighted adjacency tensor unchanged. -/
@[simp] theorem weightedAdjTensor_supportSubhypergraph [DivisionRing R] (H : Hypergraph V) (k : ℕ)
    (w : Weighting V R) :
    weightedAdjTensor (supportSubhypergraph H w) k w = weightedAdjTensor H k w := by
  classical
  refine funext fun m : Fin k → V(H) ↦ ?_
  have h1 := weightedAdjTensor_apply (supportSubhypergraph H w) k w m
  have h2 := weightedDiagTensor_apply (supportSubhypergraph H w) k w m
  have h3 := weightedEdgeTensor_apply (supportSubhypergraph H w) k w m
  rw [h1, h2, h3, weightedAdjTensor_apply, weightedDiagTensor_apply, weightedEdgeTensor_apply]
  congr 1
  set e : Set V := Set.range (Subtype.val ∘ m)
  by_cases hE : e ∈ E(H) <;> by_cases hw : w.edge e = 0 <;>
    simp [mem_supportSubhypergraph_edgeSet_iff, e, hE, hw]

/-- Deleting zero-weight hyperedges leaves the univariate weighted matching polynomial unchanged
when `1 ≤ k` and `V(H)` is finite. -/
theorem weightedMatchingPoly_supportSubhypergraph [CommRing R] {H : Hypergraph V}
    (hV : V(H).Finite) {k : ℕ} (hk : 1 ≤ k) (w : Weighting V R) :
    weightedMatchingPoly (supportSubhypergraph H w) k w = weightedMatchingPoly H k w := by
  classical
  have hsub : {M : Set (Set V) | (supportSubhypergraph H w).IsMatching M} ⊆
      {M : Set (Set V) | H.IsMatching M} := fun M hM ↦ by
    rw [Set.mem_ofPred_eq, isMatching_iff] at hM ⊢
    exact ⟨fun e he ↦ (hM.1 he).1, hM.2⟩
  rw [weightedMatchingPoly_def, weightedMatchingPoly_def,
    finsum_mem_eq_finite_toFinset_sum _
      (finite_setOf_isMatching (H := supportSubhypergraph H w) hV),
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV)]
  simp only [supportSubhypergraph_vertexSet]
  refine Finset.sum_subset (fun M hM ↦ (finite_setOf_isMatching hV).mem_toFinset.mpr
    (hsub ((finite_setOf_isMatching (H := supportSubhypergraph H w) hV).mem_toFinset.mp hM)))
    fun M hMH hMnot ↦ ?_
  have hM : H.IsMatching M := (finite_setOf_isMatching hV).mem_toFinset.mp hMH
  have hnot : ¬ (supportSubhypergraph H w).IsMatching M := fun hMs ↦ hMnot
    ((finite_setOf_isMatching (H := supportSubhypergraph H w) hV).mem_toFinset.mpr hMs)
  have hex : ∃ e ∈ M, w.edge e = 0 := by
    by_contra hall
    push Not at hall
    exact hnot (isMatching_iff.mpr
      ⟨fun e he ↦ ⟨(isMatching_iff.mp hM).1 he, hall e he⟩, (isMatching_iff.mp hM).2⟩)
  obtain ⟨e₀, he₀, hw₀⟩ := hex
  have hMfin : M.Finite := finite_of_isMatching hV hM
  have hprod0 : (∏ᶠ e ∈ M, Polynomial.C (w.edge e ^ k)) = 0 := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hMfin]
    exact Finset.prod_eq_zero (hMfin.mem_toFinset.mpr he₀)
      (by rw [hw₀, zero_pow (by omega), map_zero])
  rw [hprod0, mul_zero, zero_mul]

/-- **Connected-component eigenvalue restriction**: if `lam` is an eigenvalue of
`weightedAdjTensor G k w` for a finite `k`-uniform hypergraph `G` (`1 ≤ k`), then `lam` is an
eigenvalue of `weightedAdjTensor (G.induce C) k w` for some connected component
`C ∈ G.components`. -/
theorem exists_mem_components_isEigenvalue_induce [Field R] [CharZero R] {G : Hypergraph V}
    {k : ℕ} (hk : 1 ≤ k) [Fintype V(G)] (hu : G.IsUniform k) (w : Weighting V R) {lam : R}
    (hlam : (weightedAdjTensor G k w).IsEigenvalue lam) :
    ∃ C ∈ G.components, ∃ hfin : Fintype V(G.induce C),
      @Hypermatrix.IsEigenvalue k V(G.induce C) R hfin _ (weightedAdjTensor (G.induce C) k w)
        lam := by
  classical
  rw [Hypermatrix.isEigenvalue_iff] at hlam
  obtain ⟨x, hx⟩ := hlam
  obtain ⟨hx_ne, hx_eq⟩ := (isEigenvector_weightedAdjTensor_iff hk hu w lam x).mp hx
  obtain ⟨v₀, hv₀_ne⟩ : ∃ v : V(G), x v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx_ne (funext hall)
  let C : Set V := G.componentOf v₀.1
  have hC : C ∈ G.components := G.componentOf_mem_components v₀.2
  let G' : Hypergraph V := G.induce C
  have hsub : G'.IsSubhypergraph G := G.isSubhypergraph_induce C
  have hVsub : V(G') ⊆ V(G) := (isSubhypergraph_iff.mp hsub).1
  let hfin : Fintype V(G') := ((Set.toFinite V(G)).subset hVsub).fintype
  have hu' : G'.IsUniform k := by
    rw [isUniform_def] at hu ⊢
    exact fun e he ↦ hu e (mem_induce_edgeSet_iff.mp he).1
  let y : V(G') → R := fun u ↦ x ⟨u.1, hVsub u.2⟩
  have hy_ne : y ≠ 0 := by
    let v₀' : V(G') := ⟨v₀.1, ⟨v₀.2, G.mem_componentOf_self v₀.2⟩⟩
    exact fun h0 ↦ hv₀_ne (congrFun h0 v₀')
  refine ⟨C, hC, hfin, (Hypermatrix.isEigenvalue_iff (weightedAdjTensor G' k w) lam).mpr
    ⟨y, (isEigenvector_weightedAdjTensor_iff (H := G') hk hu' w lam y).mpr ⟨hy_ne, fun u' ↦ ?_⟩⟩⟩
  let u : V(G) := ⟨u'.1, hVsub u'.2⟩
  have huC : u'.1 ∈ C := u'.2.2
  have hinc_eq : incEdgesFinset G' u'.1 = incEdgesFinset G u'.1 := by
    ext e
    rw [mem_incEdgesFinset, mem_incEdgesFinset, mem_induce_edgeSet_iff]
    refine ⟨fun ⟨⟨heG, _⟩, hue⟩ ↦ ⟨heG, hue⟩, fun ⟨heG, hue⟩ ↦ ⟨⟨heG, ?_⟩, hue⟩⟩
    exact G.componentOf_eq_of_mem_components hC huC ▸ G.subset_componentOf_of_mem_edgeSet heG hue
  change (lam - w.vertex u.1) * x u ^ (k - 1) = _
  rw [hx_eq u, ← hinc_eq]
  refine Finset.sum_congr rfl fun e he ↦ congrArg (w.edge e * ·) ?_
  have heG' : e ∈ E(G') := (mem_incEdgesFinset.mp he).1
  have heV' : e \ {u'.1} ⊆ V(G') :=
    Set.sdiff_subset.trans (G'.subset_vertexSet_of_mem_edgeSet heG')
  exact (prod_vertFinsetOf_eq_of_isSubhypergraph hsub heV' fun _ ↦ rfl).symm

/-- Every connected component `C ∈ (supportSubhypergraph T w).components` of the zero-weight
deletion subforest of a `k`-uniform hypertree `T` (`1 ≤ k`) induces a subhypertree of `T` whose
hyperedges all have nonzero weight under `w`. -/
theorem isSubhypertree_induce_supportSubhypergraph [Zero R] {T : Hypergraph V}
    {k : ℕ} (hk : 1 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree) (w : Weighting V R)
    {C : Set V} (hC : C ∈ (supportSubhypergraph T w).components) :
    IsSubhypertree ((supportSubhypergraph T w).induce C) T ∧
      ∀ e ∈ E((supportSubhypergraph T w).induce C), w.edge e ≠ 0 := by
  let F := supportSubhypergraph T w
  have hsub_CF : (F.induce C).IsSubhypergraph F := F.isSubhypergraph_induce C
  have hsub_CT : (F.induce C).IsSubhypergraph T :=
    hsub_CF.trans (isSubhypergraph_supportSubhypergraph T w)
  have hne_F : F.HasNonemptyEdges := (isUniform_supportSubhypergraph hu w).hasNonemptyEdges hk
  refine ⟨isSubhypertree_iff.mpr ⟨hsub_CT, isHypertree_def _ |>.mpr
    ⟨isConnected_induce_of_mem_components hC, ?_,
      isAcyclic_of_isSubhypergraph hT.isAcyclic hsub_CT⟩⟩,
    fun e he ↦ edge_ne_zero_of_mem_supportSubhypergraph (mem_induce_edgeSet_iff.mp he).1⟩
  rw [hasNonemptyEdges_def] at hne_F ⊢
  exact fun e he ↦ hne_F e (mem_induce_edgeSet_iff.mp he).1

/-- Every eigenvalue of `weightedAdjTensor T k w` on a finite `k`-uniform hypertree `T` (`1 ≤ k`)
restricts to an eigenvalue of `weightedAdjTensor T₁ k w` on some subhypertree `T₁` of `T` whose
hyperedges all have nonzero weight under `w`. -/
theorem exists_isSubhypertree_edge_ne_zero_isEigenvalue [Field R] [CharZero R]
    {T : Hypergraph V} {k : ℕ} (hk : 1 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) (w : Weighting V R) {lam : R}
    (hlam : (weightedAdjTensor T k w).IsEigenvalue lam) :
    ∃ (T₁ : Hypergraph V) (hfin : Fintype V(T₁)),
      IsSubhypertree T₁ T ∧ (∀ e ∈ E(T₁), w.edge e ≠ 0) ∧
        @Hypermatrix.IsEigenvalue k V(T₁) R hfin _ (weightedAdjTensor T₁ k w) lam := by
  rw [← weightedAdjTensor_supportSubhypergraph T k w] at hlam
  obtain ⟨C, hC, hfin, heig⟩ :=
    exists_mem_components_isEigenvalue_induce hk (isUniform_supportSubhypergraph hu w) w hlam
  obtain ⟨hsub, hw_edge⟩ := isSubhypertree_induce_supportSubhypergraph hk hu hT w hC
  exact ⟨(supportSubhypergraph T w).induce C, hfin, hsub, hw_edge, heig⟩

end SupportSubhypergraph

section UnconditionalSubtreeNormality

variable {V R : Type*} [Field R] [CharZero R] [IsAlgClosed R]

/-- **Unconditional consistent `λ`-normal subhypertree characterization**: for a finite `k`-uniform
hypertree `T` (`3 ≤ k`) over an algebraically closed field of characteristic zero, an arbitrary
weighting `w : Weighting V R` (allowing zero-weight hyperedges), and a scalar `lam` avoiding all
vertex weights on `V(T)`, `lam` is an eigenvalue of `weightedAdjTensor T k w` if and only if `T`
contains a subhypertree `T'` such that `(T', w)` is consistently `λ`-normal. -/
theorem isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isConsistentlyLambdaNormal
    {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) (w : Weighting V R) {lam : R} (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) :
    (weightedAdjTensor T k w).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ IsConsistentlyLambdaNormal T' w lam := by
  constructor
  · intro heig
    obtain ⟨T₁, hfin₁, hsub₁, hw₁, heig₁⟩ :=
      exists_isSubhypertree_edge_ne_zero_isEigenvalue (by omega) hu hT w heig
    obtain ⟨T', hfin', hsub', x, hx_nz, hx_eig⟩ :=
      (isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree (T := T₁) hk
        (hsub₁.isUniform hu) hsub₁.isHypertree w lam).mp heig₁
    have hsub_T : IsSubhypertree T' T := hsub'.trans hsub₁
    have hw' : ∀ e ∈ E(T'), w.edge e ≠ 0 :=
      fun e he ↦ hw₁ e ((isSubhypergraph_iff.mp hsub'.isSubhypergraph).2 he)
    have hlam' : ∀ v ∈ V(T'), lam ≠ w.vertex v :=
      fun v hv ↦ hlam v ((isSubhypergraph_iff.mp hsub_T.isSubhypergraph).1 hv)
    exact ⟨T', hsub_T, isConsistentlyLambdaNormal_of_isEigenvector (H := T') (by omega)
      (hsub_T.isUniform hu) hw' hlam' hx_nz hx_eig⟩
  · rintro ⟨T', hsub, hnorm⟩
    have hVsub : V(T') ⊆ V(T) := (isSubhypergraph_iff.mp hsub.isSubhypergraph).1
    let hfin' : Fintype V(T') := ((Set.toFinite V(T)).subset hVsub).fintype
    have hu' : T'.IsUniform k := hsub.isUniform hu
    have hw' : ∀ e ∈ E(T'), w.edge e ≠ 0 :=
      fun _ he ↦ hnorm.isLambdaNormal.isSeqNormal.edge_ne_zero (by omega) hu' he
    have hlam' : ∀ v ∈ V(T'), lam ≠ w.vertex v := fun v hv ↦ hlam v (hVsub hv)
    obtain ⟨x, hx_nz, hx_eig⟩ :=
      (exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal (T := T') (by omega)
        hu' hsub.isHypertree hw' hlam').mpr hnorm
    exact (isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree hk hu hT w lam).mpr
      ⟨T', hfin', hsub, x, hx_nz, hx_eig⟩

/-- **Unconditional `λ`-normal subhypertree characterization**: for a finite `k`-uniform hypertree
`T` (`3 ≤ k`) over an algebraically closed field of characteristic zero, an arbitrary weighting `w`,
and a scalar `lam` avoiding all vertex weights on `V(T)`, `lam` is an eigenvalue of
`weightedAdjTensor T k w` if and only if `T` contains a subhypertree `T'` such that `(T', w)` is
`λ`-normal. -/
theorem isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isLambdaNormal
    {T : Hypergraph V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) (w : Weighting V R) {lam : R} (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) :
    (weightedAdjTensor T k w).IsEigenvalue lam ↔
      ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ IsLambdaNormal T' w lam := by
  rw [isEigenvalue_weightedAdjTensor_iff_exists_isSubhypertree_isConsistentlyLambdaNormal
    hk hu hT w hlam]
  exact exists_congr fun T' ↦ and_congr_right fun hsub ↦
    isConsistentlyLambdaNormal_iff_isLambdaNormal_of_isAcyclic hsub.isHypertree.isAcyclic w lam

end UnconditionalSubtreeNormality

section PerronFrobeniusBridge

variable {V : Type*}

/-- **Perron–Frobenius theorem for nonnegative weighted uniform hypergraphs**: for a finite
connected `k`-uniform hypergraph `H` (`2 ≤ k`) equipped with a nonnegative weighting
`w : Weighting V ℝ`, the spectral radius `(weightedAdjTensor H k w).spectralRadius` is an eigenvalue
of `weightedAdjTensor H k w` admitting a strictly positive eigenvector `x`, and every strictly
positive eigenvector `y` of `weightedAdjTensor H k w` has eigenvalue
`(weightedAdjTensor H k w).spectralRadius` and is a positive scalar multiple of `x`. -/
theorem perron_frobenius_weightedAdjTensor {H : Hypergraph V} {k : ℕ}
    (hk : 2 ≤ k) [Fintype V(H)] (hu : H.IsUniform k) (hc : H.IsConnected) {w : Weighting V ℝ}
    (hw : IsNonnegWeighting H w) :
    ∃ x ∈ Hypermatrix.posOrthant V(H),
      (weightedAdjTensor H k w).IsEigenvector (weightedAdjTensor H k w).spectralRadius x ∧
        ∀ (μ : ℝ) (y : V(H) → ℝ), y ∈ Hypermatrix.posOrthant V(H) →
          (weightedAdjTensor H k w).IsEigenvector μ y →
            μ = (weightedAdjTensor H k w).spectralRadius ∧ ∃ c : ℝ, 0 < c ∧ y = c • x := by
  have : Nonempty V(H) := ((isConnected_def H).mp hc).1.to_subtype
  have hSym := isSymmetric_weightedAdjTensor H k w
  have hNonneg := isNonneg_weightedAdjTensor k hw
  have hIrr := isWeaklyIrreducible_weightedAdjTensor hk hu hc hw
  have hx_pos := Hypermatrix.principalEigenvector_mem_posOrthant hk hNonneg hIrr
  have hx_eig := Hypermatrix.isEigenvector_principalEigenvector hk hSym hNonneg
  exact ⟨Hypermatrix.principalEigenvector hk (weightedAdjTensor H k w), hx_pos, hx_eig,
    fun μ y hy_pos hy_eig ↦
      ⟨Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk hSym hNonneg
          hy_pos hy_eig,
       Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hk hNonneg hIrr
          hy_pos hx_pos hy_eig hx_eig⟩⟩

/-- For any finite nonempty hypergraph `H` (`2 ≤ k`) with a nonnegative weighting `w`,
`(weightedAdjTensor H k w).spectralRadius` is a real eigenvalue of `weightedAdjTensor H k w`. -/
theorem isEigenvalue_spectralRadius_weightedAdjTensor {H : Hypergraph V} {k : ℕ}
    (hk : 2 ≤ k) [Fintype V(H)] (hne : V(H).Nonempty) {w : Weighting V ℝ}
    (hw : IsNonnegWeighting H w) :
    (weightedAdjTensor H k w).IsEigenvalue (weightedAdjTensor H k w).spectralRadius :=
  @Hypermatrix.isEigenvalue_spectralRadius k V(H) _ hne.to_subtype hk (weightedAdjTensor H k w)
    (isSymmetric_weightedAdjTensor H k w) (isNonneg_weightedAdjTensor k hw)

/-- For any finite nonempty hypergraph `H` (`2 ≤ k`) with a nonnegative weighting `w`,
`(weightedAdjTensor H k w).spectralRadius` is the greatest modulus among all complex eigenvalues of
`weightedAdjTensor H k w.toComplex`. -/
theorem isGreatest_norm_eigenvalues_spectralRadius_weightedAdjTensor {H : Hypergraph V}
    {k : ℕ} (hk : 2 ≤ k) [Fintype V(H)] (hne : V(H).Nonempty) {w : Weighting V ℝ}
    (hw : IsNonnegWeighting H w) :
    IsGreatest
      { t : ℝ | ∃ μ : ℂ, (weightedAdjTensor H k w.toComplex).IsEigenvalue μ ∧ t = ‖μ‖ }
      (weightedAdjTensor H k w).spectralRadius := by
  have h := @Hypermatrix.isGreatest_norm_eigenvalues_spectralRadius k V(H) _ hne.to_subtype hk
    (weightedAdjTensor H k w) (isSymmetric_weightedAdjTensor H k w)
    (isNonneg_weightedAdjTensor k hw)
  rwa [toComplex_weightedAdjTensor H k w] at h

/-- On a finite connected `k`-uniform hypergraph `H` (`2 ≤ k`) with nonempty hyperedge set `E(H)`
and a nonnegative weighting `w`, the spectral radius `(weightedAdjTensor H k w).spectralRadius`
strictly exceeds every vertex weight `w.vertex v` for `v ∈ V(H)`. -/
theorem vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty {H : Hypergraph V}
    {k : ℕ} (hk : 2 ≤ k) [Fintype V(H)] (hu : H.IsUniform k) (hc : H.IsConnected)
    {w : Weighting V ℝ} (hw : IsNonnegWeighting H w) (hE : E(H).Nonempty) :
    ∀ v ∈ V(H), w.vertex v < (weightedAdjTensor H k w).spectralRadius := by
  obtain ⟨x, hx_pos, hx_eig, -⟩ := perron_frobenius_weightedAdjTensor hk hu hc hw
  have hx_pos' : ∀ u : V(H), 0 < x u := Hypermatrix.mem_posOrthant.mp hx_pos
  have hx_eq :=
    ((isEigenvector_weightedAdjTensor_iff (by omega) hu w
      (weightedAdjTensor H k w).spectralRadius x).mp hx_eig).2
  obtain ⟨e₀, he₀⟩ := hE
  have hcard₀ : 1 < e₀.ncard := by rw [hu.ncard_eq he₀]; omega
  obtain ⟨u₁, u₂, hu₁, hu₂, hu₁₂⟩ := (Set.one_lt_ncard_iff (hu.finite_of_mem he₀)).mp hcard₀
  intro v hv
  obtain ⟨z, hze₀, hvz⟩ : ∃ z ∈ e₀, v ≠ z := by
    by_cases hvu₁ : v = u₁
    · exact ⟨u₂, hu₂, hvu₁ ▸ hu₁₂⟩
    · exact ⟨u₁, hu₁, hvu₁⟩
  have hzV : z ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he₀ hze₀
  obtain ⟨p⟩ := (H.isConnected_iff_exists_walk.mp hc).2 hv hzV
  obtain ⟨e, he, hve⟩ : ∃ e ∈ E(H), v ∈ e := by
    cases p with
    | nil _ => exact (hvz rfl).elim
    | cons e he hve _ _ _ => exact ⟨e, he, hve⟩
  let v₀ : V(H) := ⟨v, hv⟩
  have hterm_pos : 0 < w.edge e * ∏ u ∈ vertFinsetOf H (e \ {v}), x u :=
    mul_pos (hw.edge_pos he) (Finset.prod_pos fun u _ ↦ hx_pos' u)
  have hrhs_pos : 0 < ∑ f ∈ incEdgesFinset H v, w.edge f * ∏ u ∈ vertFinsetOf H (f \ {v}), x u :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun f ↦ w.edge f * ∏ u ∈ vertFinsetOf H (f \ {v}), x u)
      (fun f hf ↦ mul_nonneg (hw.edge_nonneg (mem_incEdgesFinset.mp hf).1)
        (Finset.prod_nonneg fun u _ ↦ (hx_pos' u).le))
      (mem_incEdgesFinset.mpr ⟨he, hve⟩))
  have hlhs_pos :
      0 < ((weightedAdjTensor H k w).spectralRadius - w.vertex v) * x v₀ ^ (k - 1) := by
    simpa [v₀] using (hx_eq v₀).symm ▸ hrhs_pos
  exact sub_pos.mp (pos_of_mul_pos_left hlhs_pos (pow_pos (hx_pos' v₀) (k - 1)).le)

/-- On a finite connected `k`-uniform hypergraph `H` (`2 ≤ k`) with nonempty hyperedge set `E(H)`
and a nonnegative weighting `w`, `(H, w)` is consistently `λ`-normal for
`λ = (weightedAdjTensor H k w).spectralRadius`. -/
theorem isConsistentlyLambdaNormal_spectralRadius_of_edgeSet_nonempty {H : Hypergraph V}
    {k : ℕ} (hk : 2 ≤ k) [Fintype V(H)] (hu : H.IsUniform k) (hc : H.IsConnected)
    {w : Weighting V ℝ} (hw : IsNonnegWeighting H w) (hE : E(H).Nonempty) :
    IsConsistentlyLambdaNormal H w (weightedAdjTensor H k w).spectralRadius := by
  obtain ⟨x, hx_pos, hx_eig, -⟩ := perron_frobenius_weightedAdjTensor hk hu hc hw
  exact isConsistentlyLambdaNormal_of_isEigenvector (by omega) hu
    (fun _ he ↦ (hw.edge_pos he).ne')
    (fun v hv ↦
      (vertex_lt_spectralRadius_weightedAdjTensor_of_edgeSet_nonempty hk hu hc hw hE v hv).ne')
    (fun u ↦ (Hypermatrix.mem_posOrthant.mp hx_pos u).ne') hx_eig

/-- On a finite connected `k`-uniform hypergraph `H` (`2 ≤ k`) with nonempty hyperedge set `E(H)`
and a nonnegative weighting `w`, `(H, w)` is `λ`-normal for
`λ = (weightedAdjTensor H k w).spectralRadius`. -/
theorem isLambdaNormal_spectralRadius_of_edgeSet_nonempty {H : Hypergraph V}
    {k : ℕ} (hk : 2 ≤ k) [Fintype V(H)] (hu : H.IsUniform k) (hc : H.IsConnected)
    {w : Weighting V ℝ} (hw : IsNonnegWeighting H w) (hE : E(H).Nonempty) :
    IsLambdaNormal H w (weightedAdjTensor H k w).spectralRadius :=
  (isConsistentlyLambdaNormal_spectralRadius_of_edgeSet_nonempty hk hu hc hw hE).isLambdaNormal

/-- On an edgeless finite connected hypergraph `H` (`1 ≤ k`, `E(H) = ∅`) with a nonnegative
weighting `w`, the spectral radius `(weightedAdjTensor H k w).spectralRadius` equals `w.vertex v`
for the unique vertex `v ∈ V(H)`. -/
theorem spectralRadius_weightedAdjTensor_of_edgeSet_eq_empty {H : Hypergraph V}
    {k : ℕ} (hk : 1 ≤ k) [Fintype V(H)] (hc : H.IsConnected) (hemp : E(H) = ∅)
    {w : Weighting V ℝ} (hw : IsNonnegWeighting H w) {v : V} (hv : v ∈ V(H)) :
    (weightedAdjTensor H k w).spectralRadius = w.vertex v := by
  classical
  let v₀ : V(H) := ⟨v, hv⟩
  have huniq : ∀ u : V(H), u.1 = v := fun u ↦ by
    have hreach := ((isConnected_def H).mp hc).2 hv u.2
    have hrel := ((vertReachable_def H v u.1).mp hreach).2.2
    have hstep : ∀ {y : V}, Relation.ReflTransGen H.Adj v y → y = v := by
      intro y hr
      induction hr with
      | refl => rfl
      | tail _ hadj =>
        obtain ⟨e, he, -⟩ := hadj
        rw [hemp] at he
        exact he.elim
    exact hstep hrel
  have hedge_zero : weightedEdgeTensor H k w = 0 := by
    ext m
    rw [weightedEdgeTensor_apply]
    simp [hemp]
  have hdiag : (weightedAdjTensor H k w).toComplex =
      Hypermatrix.diagonalTensor k (fun u : V(H) ↦ (w.vertex u.1 : ℂ)) := by
    ext m
    rw [Hypermatrix.toComplex_apply, weightedAdjTensor_def, hedge_zero, add_zero,
      weightedDiagTensor_def, Hypermatrix.diagonalTensor_apply, Hypermatrix.diagonalTensor_apply]
    split_ifs <;> simp
  have heig_iff : ∀ μ : ℂ,
      (weightedAdjTensor H k w).toComplex.IsEigenvalue μ ↔ μ = (w.vertex v : ℂ) := by
    intro μ
    constructor
    · rintro ⟨z, hz_ne, hz_eq⟩
      have hzv₀ : z v₀ ≠ 0 := fun h0 ↦ hz_ne (funext fun u ↦ by
        have hu : u = v₀ := Subtype.ext (huniq u)
        rw [hu, h0]; rfl)
      have hval := congrFun hz_eq v₀
      rw [hdiag, Hypermatrix.contract_diagonalTensor_apply hk] at hval
      simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, v₀] at hval
      exact (mul_right_cancel₀ (pow_ne_zero (k - 1) hzv₀) hval.symm)
    · rintro rfl
      refine ⟨fun _ ↦ (1 : ℂ), fun h0 ↦ one_ne_zero (congrFun h0 v₀), funext fun u ↦ ?_⟩
      rw [hdiag, Hypermatrix.contract_diagonalTensor_apply hk]
      simp [huniq u]
  have hset : { t : ℝ | ∃ μ : ℂ, (weightedAdjTensor H k w).toComplex.IsEigenvalue μ ∧ t = ‖μ‖ } =
      {w.vertex v} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, heig_iff]
    constructor
    · rintro ⟨μ, rfl, rfl⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.vertex_nonneg hv)]
    · rintro rfl
      exact ⟨(w.vertex v : ℂ), rfl, by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.vertex_nonneg hv)]⟩
  rw [Hypermatrix.spectralRadius_def, hset, csSup_singleton]

end PerronFrobeniusBridge

section RankTwoSharpness

/-- The single-edge `2`-uniform hypertree on `Fin 2` (`V = Set.univ`, `E = {Set.univ}`). -/
def singleEdgeTwoFinTwo : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma singleEdgeTwoFinTwo_def :
    singleEdgeTwoFinTwo =
      { vertexSet := Set.univ
        edgeSet := {Set.univ}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by rfl

@[simp, grind =] theorem singleEdgeTwoFinTwo_vertexSet :
    V(singleEdgeTwoFinTwo) = Set.univ := by rfl

@[simp, grind =] theorem singleEdgeTwoFinTwo_edgeSet :
    E(singleEdgeTwoFinTwo) = {Set.univ} := by rfl

/-- Canonical `Fintype` instance on `V(singleEdgeTwoFinTwo)`. -/
local instance instFintypeSingleEdgeTwoFinTwo : Fintype V(singleEdgeTwoFinTwo) :=
  Fintype.ofEquiv (Fin 2)
    ((Equiv.Set.univ (Fin 2)).symm.trans (Set.equivOfEq singleEdgeTwoFinTwo_vertexSet).symm)

private lemma isUniform_singleEdgeTwoFinTwo : singleEdgeTwoFinTwo.IsUniform 2 := by
  rw [isUniform_def]
  intro e he
  simp only [singleEdgeTwoFinTwo_edgeSet, Set.mem_singleton_iff] at he
  subst he
  exact ⟨Set.toFinite _, by rw [Set.ncard_univ, Nat.card_fin]⟩

private lemma isHypertree_singleEdgeTwoFinTwo : singleEdgeTwoFinTwo.IsHypertree := by
  rw [isHypertree_def]
  refine ⟨?_, isUniform_singleEdgeTwoFinTwo.hasNonemptyEdges (by omega), ?_⟩
  · rw [isConnected_def]
    exact ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦
      VertReachable.of_mem_edgeSet (by simp) (Set.mem_univ u) (Set.mem_univ v)⟩
  · rw [isAcyclic_def]
    intro u w hw
    rcases Walk.isCycle_iff.mp hw with ⟨hlen, -, hnd⟩
    rw [← w.length_edges] at hlen
    rcases heq : w.edges with _ | ⟨e₁, _ | ⟨e₂, rest⟩⟩
    · simp [heq] at hlen
    · simp [heq] at hlen
    · have he₁ : e₁ = Set.univ :=
        Set.mem_singleton_iff.mp (w.mem_edgeSet_of_mem_edges (heq ▸ List.mem_cons_self))
      have he₂ : e₂ = Set.univ := Set.mem_singleton_iff.mp
        (w.mem_edgeSet_of_mem_edges (heq ▸ List.mem_cons_of_mem e₁ List.mem_cons_self))
      rw [heq, he₁, he₂] at hnd
      exact (List.nodup_cons.mp hnd).1 List.mem_cons_self

private lemma incEdgesFinset_singleEdgeTwoFinTwo (v : Fin 2) :
    incEdgesFinset singleEdgeTwoFinTwo v = {Set.univ} := by
  ext e
  rw [mem_incEdgesFinset, singleEdgeTwoFinTwo_edgeSet, Set.mem_singleton_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ v⟩⟩

private lemma vertFinsetOf_sdiff_singleEdgeTwoFinTwo (v : V(singleEdgeTwoFinTwo)) :
    vertFinsetOf singleEdgeTwoFinTwo (Set.univ \ {v.1}) =
      {⟨1 - v.1, Set.mem_univ _⟩} := by
  rcases v with ⟨v, _⟩
  ext ⟨u, _⟩
  simp only [mem_vertFinsetOf, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff,
    Finset.mem_singleton, Subtype.ext_iff]
  fin_cases v <;> fin_cases u <;> decide

/-- Complex eigenvalues of the unweighted order-`2` adjacency tensor of `singleEdgeTwoFinTwo` are
precisely `1` and `-1`. -/
theorem isEigenvalue_weightedAdjTensor_singleEdgeTwoFinTwo_iff (lam : ℂ) :
    (weightedAdjTensor singleEdgeTwoFinTwo 2
        (unweightedWeighting (Fin 2) ℂ)).IsEigenvalue lam ↔
      lam = 1 ∨ lam = -1 := by
  let u₀ : V(singleEdgeTwoFinTwo) := ⟨0, Set.mem_univ 0⟩
  let u₁ : V(singleEdgeTwoFinTwo) := ⟨1, Set.mem_univ 1⟩
  have h10 : (⟨1 - (0 : Fin 2), Set.mem_univ _⟩ : V(singleEdgeTwoFinTwo)) = u₁ := rfl
  have h11 : (⟨1 - (1 : Fin 2), Set.mem_univ _⟩ : V(singleEdgeTwoFinTwo)) = u₀ := rfl
  rw [Hypermatrix.isEigenvalue_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hx_ne, hx_eq⟩ :=
      (isEigenvector_weightedAdjTensor_iff (H := singleEdgeTwoFinTwo) (by omega)
        isUniform_singleEdgeTwoFinTwo (unweightedWeighting (Fin 2) ℂ) lam x).mp hx
    have h0 := hx_eq u₀
    have h1 := hx_eq u₁
    simp only [unweightedWeighting_vertex, sub_zero, Nat.reduceSub, pow_one,
      incEdgesFinset_singleEdgeTwoFinTwo, Finset.sum_singleton, unweightedWeighting_edge,
      one_mul] at h0 h1
    rw [vertFinsetOf_sdiff_singleEdgeTwoFinTwo u₀, h10, Finset.prod_singleton] at h0
    rw [vertFinsetOf_sdiff_singleEdgeTwoFinTwo u₁, h11, Finset.prod_singleton] at h1
    have hx01 : x u₀ ≠ 0 ∨ x u₁ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      refine hx_ne (funext fun ⟨v, _⟩ ↦ ?_)
      fin_cases v
      · exact hboth.1
      · exact hboth.2
    have hsq : lam ^ 2 - 1 = 0 := by
      rcases hx01 with hx0 | hx1
      · exact (mul_eq_zero.mp (show (lam ^ 2 - 1) * x u₀ = 0 by
          linear_combination lam * h0 + h1)).resolve_right hx0
      · exact (mul_eq_zero.mp (show (lam ^ 2 - 1) * x u₁ = 0 by
          linear_combination lam * h1 + h0)).resolve_right hx1
    rcases mul_eq_zero.mp (show (lam - 1) * (lam + 1) = 0 by linear_combination hsq) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (rfl | rfl)
    · let x : V(singleEdgeTwoFinTwo) → ℂ := fun _ ↦ 1
      refine ⟨x, (isEigenvector_weightedAdjTensor_iff (H := singleEdgeTwoFinTwo) (by omega)
        isUniform_singleEdgeTwoFinTwo (unweightedWeighting (Fin 2) ℂ) 1 x).mpr
        ⟨fun h0 ↦ one_ne_zero (congrFun h0 u₀), fun v ↦ ?_⟩⟩
      simp only [unweightedWeighting_vertex, sub_zero, Nat.reduceSub, pow_one,
        incEdgesFinset_singleEdgeTwoFinTwo, Finset.sum_singleton, unweightedWeighting_edge, one_mul,
        vertFinsetOf_sdiff_singleEdgeTwoFinTwo, Finset.prod_singleton, x]
    · let x : V(singleEdgeTwoFinTwo) → ℂ := fun v ↦ if v.1 = 0 then 1 else -1
      have hx0 : x u₀ = 1 := rfl
      refine ⟨x, (isEigenvector_weightedAdjTensor_iff (H := singleEdgeTwoFinTwo) (by omega)
        isUniform_singleEdgeTwoFinTwo (unweightedWeighting (Fin 2) ℂ) (-1) x).mpr
        ⟨fun h0 ↦ one_ne_zero (hx0 ▸ congrFun h0 u₀), fun v ↦ ?_⟩⟩
      simp only [unweightedWeighting_vertex, sub_zero, Nat.reduceSub, pow_one,
        incEdgesFinset_singleEdgeTwoFinTwo, Finset.sum_singleton, unweightedWeighting_edge, one_mul,
        vertFinsetOf_sdiff_singleEdgeTwoFinTwo, Finset.prod_singleton, x]
      rcases v with ⟨v, _⟩
      fin_cases v <;> simp

/-- Explicit unweighted matching polynomial `X ^ 2 - 1` of `singleEdgeTwoFinTwo` at `k = 2`. -/
theorem weightedMatchingPoly_singleEdgeTwoFinTwo :
    weightedMatchingPoly singleEdgeTwoFinTwo 2 (unweightedWeighting (Fin 2) ℂ) =
      Polynomial.X ^ 2 - 1 := by
  have hmatch :
      {M : Set (Set (Fin 2)) | singleEdgeTwoFinTwo.IsMatching M} = {∅, {Set.univ}} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hM ↦ ?_, ?_⟩
    · have hsub : M ⊆ {Set.univ} := by
        simpa using (isMatching_iff.mp hM).1
      exact Set.subset_singleton_iff_eq.mp hsub
    · rintro (rfl | rfl)
      · exact singleEdgeTwoFinTwo.isMatching_empty
      · exact isMatching_iff.mpr ⟨by simp, Set.pairwise_singleton _ _⟩
  have hne : (∅ : Set (Set (Fin 2))) ∉ ({({Set.univ} : Set (Set (Fin 2)))} : Set _) :=
    Set.mem_singleton_iff.not.mpr (Set.singleton_ne_empty _).symm
  have huniv_fin2 : (Set.univ : Set (Fin 2)) = {0, 1} := by
    ext x
    fin_cases x <;> simp
  rw [weightedMatchingPoly_def, hmatch, finsum_mem_insert _ hne (Set.finite_singleton _),
    finsum_mem_singleton]
  simp only [Set.ncard_empty, pow_zero, finprod_mem_empty, mul_one, Set.sUnion_empty,
    Set.sdiff_empty, singleEdgeTwoFinTwo_vertexSet, unweightedWeighting_vertex, map_zero, sub_zero,
    Set.ncard_singleton, pow_one, finprod_mem_singleton, unweightedWeighting_edge, one_pow, map_one,
    Set.sUnion_singleton, Set.sdiff_self]
  rw [huniv_fin2,
    finprod_mem_insert _ (by simp : (0 : Fin 2) ∉ ({(1 : Fin 2)} : Set (Fin 2)))
      (Set.finite_singleton _),
    finprod_mem_singleton]
  ring

/-- Complex roots of the unweighted order-`2` matching polynomial of `singleEdgeTwoFinTwo` are
precisely `1` and `-1`. -/
theorem isRoot_weightedMatchingPoly_singleEdgeTwoFinTwo_iff (lam : ℂ) :
    (weightedMatchingPoly singleEdgeTwoFinTwo 2 (unweightedWeighting (Fin 2) ℂ)).IsRoot lam ↔
      lam = 1 ∨ lam = -1 := by
  rw [weightedMatchingPoly_singleEdgeTwoFinTwo, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (show (lam - 1) * (lam + 1) = 0 by linear_combination h) with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> norm_num

/-- **Sharpness of `3 ≤ k` at `k = 2`**: `singleEdgeTwoFinTwo` is a `2`-uniform hypertree, yet the
vertex weight `(unweightedWeighting (Fin 2) ℂ).vertex 0 = 0` is not an eigenvalue of its order-`2`
weighted adjacency tensor, while its eigenvalues coincide with the roots of its weighted matching
polynomial (`±1`). -/
theorem singleEdgeTwoFinTwo_k_eq_two_sharpness :
    singleEdgeTwoFinTwo.IsUniform 2 ∧
      singleEdgeTwoFinTwo.IsHypertree ∧
      ¬ (weightedAdjTensor singleEdgeTwoFinTwo 2
          (unweightedWeighting (Fin 2) ℂ)).IsEigenvalue
        ((unweightedWeighting (Fin 2) ℂ).vertex 0) ∧
      ∀ lam : ℂ,
        (weightedAdjTensor singleEdgeTwoFinTwo 2
            (unweightedWeighting (Fin 2) ℂ)).IsEigenvalue lam ↔
          (weightedMatchingPoly singleEdgeTwoFinTwo 2
              (unweightedWeighting (Fin 2) ℂ)).IsRoot lam := by
  refine ⟨isUniform_singleEdgeTwoFinTwo, isHypertree_singleEdgeTwoFinTwo, ?_, fun lam ↦ ?_⟩
  · rw [unweightedWeighting_vertex, isEigenvalue_weightedAdjTensor_singleEdgeTwoFinTwo_iff]
    norm_num
  · rw [isEigenvalue_weightedAdjTensor_singleEdgeTwoFinTwo_iff,
      isRoot_weightedMatchingPoly_singleEdgeTwoFinTwo_iff]

end RankTwoSharpness

end Papers.arxiv_2203_15339
