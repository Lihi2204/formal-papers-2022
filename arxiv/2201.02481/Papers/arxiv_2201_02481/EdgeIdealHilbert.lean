module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2201_02481.EdgeIdealSeries
public import Papers.arxiv_2201_02481.SubgraphSeries

/-!
# Multigraded Hilbert Series of Graph Edge Ideals and Subgraph Enumeration

This module establishes the finite-subgraph bijection, the alternating subgraph enumerating series
$S_G(\mathbf{v}, -1)$, its equality with `subgraphEvalSeries R G (-1)` from Section 2.1, and the
product and rational quotient formulas relating the edge-ring multigraded Hilbert series
$\mathcal{H}_G(\mathbf{v})$ to $S_G(\mathbf{v}, -1)$ from Section 2.2 of `arXiv:2201.02481v1` for
arbitrary vertex types `V` without finiteness or countability restrictions, together with concrete
non-vacuity witnesses on `Fin 3`.

## Main declarations

* `finsetEdgeSetEquivSubgraphNoIsolated`: canonical bijection between finite edge subsets
  `Finset G.edgeSet` and finite subgraphs of `G` without isolated vertices.
* `alternatingSubgraphSeries`, `alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one`,
  `hasSum_edgeSet_alternatingSubgraphSeries`,
  `hasSum_subgraphNoIsolated_alternatingSubgraphSeries`,
  `hasSum_subgraphNoIsolated_prod_X_alternatingSubgraphSeries`: alternating subgraph series
  $S_G(\mathbf{v}, -1)$, its identification with `subgraphEvalSeries R G (-1)`, and `HasSum`s.
* `multigradedHilbertSeries_mul_eulerFactorProd`,
  `multigradedHilbertSeries_mul_eulerFactorProd_eq_subgraphEvalSeries_neg_one`,
  `multigradedHilbertSeries_mul_tprod_one_sub_X`,
  `multigradedHilbertSeries_mul_tprod_eq_subgraphEvalSeries_neg_one`,
  `multigradedHilbertSeries_eq_alternatingSubgraphSeries_mul_inv`,
  `multigradedHilbertSeries_eq_subgraphEvalSeries_neg_one_mul_inv`,
  `multigradedHilbertSeries_self_eq_mul_inv`, `multigradedHilbertSeries_self_eq_mul_tprod_inv`,
  `multigradedHilbertSeries_self_eq_subgraphEvalSeries_neg_one_mul_tprod_inv`:
  multigraded Hilbert series product and quotient formulas in both forms.
* `pathThree`, `edgeIdeal_pathThree_ne_bot`,
  `coeff_multigradedHilbertSeries_pathThree_zero_two`,
  `coeff_alternatingSubgraphSeries_pathThree_all`: non-vacuity checks on $P_3$ (Figure 1 graph
  $G_{2+1+1}$).

## Source correspondence

* Section 2.1, Definition 7 (`arXiv:2201.02481v1`, `main.tex` lines 259–266) and Section 2.2,
  Equation (3) (, `main.tex` lines 322–329):
  `finsetEdgeSetEquivSubgraphNoIsolated`, `alternatingSubgraphSeries`,
  `alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one`,
  `coeff_alternatingSubgraphSeries_eq_sum_edgeSet_of_le_one`,
  `hasSum_edgeSet_alternatingSubgraphSeries`,
  `hasSum_subgraphNoIsolated_alternatingSubgraphSeries`,
  `hasSum_subgraphNoIsolated_prod_X_alternatingSubgraphSeries`.
* Section 2.2, Lemma 10 (, `arXiv:2201.02481v1`, `main.tex` lines 306–331):
  `alternatingSubgraphSeries_mul_allMonomialsSeries`,
  `subgraphEvalSeries_neg_one_mul_allMonomialsSeries`,
  `multigradedHilbertSeries_mul_eulerFactorProd`,
  `multigradedHilbertSeries_mul_eulerFactorProd_eq_subgraphEvalSeries_neg_one`,
  `multigradedHilbertSeries_mul_tprod_one_sub_X`,
  `multigradedHilbertSeries_mul_tprod_eq_subgraphEvalSeries_neg_one`,
  `multigradedHilbertSeries_eq_alternatingSubgraphSeries_mul_inv`,
  `multigradedHilbertSeries_eq_subgraphEvalSeries_neg_one_mul_inv`,
  `multigradedHilbertSeries_self_eq_mul_inv`,
  `multigradedHilbertSeries_self_eq_subgraphEvalSeries_neg_one_mul_inv`,
  `multigradedHilbertSeries_self_eq_mul_tprod_inv`,
  `multigradedHilbertSeries_self_eq_subgraphEvalSeries_neg_one_mul_tprod_inv`,
  `coeff_alternatingSubgraphSeries_eq_sum_powerset_indep_of_le_one`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_02481

open SimpleGraph
open scoped MvPowerSeries.WithPiTopology

section SubgraphBijectionAndAlternatingSeries
variable {V : Type*}
private lemma subgraph_noIsolated_of_finsetEdgeSet {G : SimpleGraph V} (F : Finset G.edgeSet) :
    ∀ v ∈ ((edgeLcmExp F).support : Set V),
      ∃ w, s(v, w) ∈ Subtype.val '' (F : Set G.edgeSet) := by
  intro v hv; obtain ⟨⟨e_val, heG⟩, heF, hve⟩ := mem_support_edgeLcmExp.mp hv
  induction e_val using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, ⟨s(v, b), heG⟩, heF, rfl⟩
    · exact ⟨a, ⟨s(a, v), heG⟩, heF, Sym2.eq_swap⟩

/-- Canonical bijection between finite subsets `F : Finset G.edgeSet` and finite subgraphs of `G`
without isolated vertices `{H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w}`. -/
noncomputable def finsetEdgeSetEquivSubgraphNoIsolated (G : SimpleGraph V) :
    Finset G.edgeSet ≃
      {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} where
  toFun F :=
    ⟨{ verts := ((edgeLcmExp F).support : Set V)
       Adj := fun u w ↦ s(u, w) ∈ Subtype.val '' (F : Set G.edgeSet)
       adj_sub := fun ⟨e, _, he⟩ ↦ by rw [← G.mem_edgeSet, ← he]; exact e.2
       edge_vert := fun {u w} ⟨e, heF, he⟩ ↦
         Finset.mem_coe.mpr (mem_support_edgeLcmExp.mpr ⟨e, heF, he ▸ Sym2.mem_mk_left u w⟩)
       symm.symm := fun _ _ ⟨e, heF, he⟩ ↦ ⟨e, heF, he.trans Sym2.eq_swap⟩ },
      (edgeLcmExp F).support.finite_toSet, subgraph_noIsolated_of_finsetEdgeSet F⟩
  invFun H := by
    classical exact {e ∈ (H.2.1.toFinset.sym2.preimage Subtype.val Subtype.coe_injective.injOn) |
      e.1 ∈ H.1.edgeSet}
  left_inv F := by
    classical
    ext ⟨e_val, heG⟩; induction e_val using Sym2.ind with | _ u w =>
      simp only [Finset.mem_filter, Finset.mem_preimage, Finset.mem_sym2_iff,
        Set.Finite.mem_toFinset, Finset.mem_coe, mem_support_edgeLcmExp, Subgraph.mem_edgeSet]
      refine ⟨fun ⟨_, e', he'F, heq⟩ ↦ ?_, fun hmem ↦ ⟨fun v hv ↦ ⟨_, hmem, hv⟩, _, hmem, rfl⟩⟩
      exact (Subtype.ext heq : e' = ⟨s(u, w), heG⟩) ▸ he'F
  right_inv H := by
    classical
    apply Subtype.ext; ext v w
    · simp only [Finset.mem_coe, mem_support_edgeLcmExp, Finset.mem_filter, Finset.mem_preimage,
        Finset.mem_sym2_iff, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨_, ⟨_, heH⟩, hve⟩ ↦ H.1.mem_verts_of_mem_edge heH hve, fun hv ↦ ?_⟩
      obtain ⟨w', hadj⟩ := H.2.2 v hv
      refine ⟨⟨s(v, w'), H.1.adj_sub hadj⟩, ⟨fun x hx ↦ ?_, hadj⟩, Sym2.mem_mk_left v w'⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hv
      · exact H.1.edge_vert hadj.symm
    · simp only [Set.mem_image, SetLike.mem_coe, Finset.mem_filter, Finset.mem_preimage,
        Finset.mem_sym2_iff, Set.Finite.mem_toFinset]
      refine ⟨?_, fun hadj ↦ ⟨⟨s(v, w), H.1.adj_sub hadj⟩, ⟨fun x hx ↦ ?_, hadj⟩, rfl⟩⟩
      · rintro ⟨e, ⟨-, heH⟩, heq⟩; rwa [heq, Subgraph.mem_edgeSet] at heH
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact H.1.edge_vert hadj
        · exact H.1.edge_vert hadj.symm
/-- Definitional characterization of `finsetEdgeSetEquivSubgraphNoIsolated` on vertices and
adjacency. -/
theorem finsetEdgeSetEquivSubgraphNoIsolated_def {G : SimpleGraph V} (F : Finset G.edgeSet) :
    (finsetEdgeSetEquivSubgraphNoIsolated G F).1.verts = ((edgeLcmExp F).support : Set V) ∧
      ∀ u w, (finsetEdgeSetEquivSubgraphNoIsolated G F).1.Adj u w ↔
        s(u, w) ∈ Subtype.val '' (F : Set G.edgeSet) := by exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩
/-- The vertex set of `finsetEdgeSetEquivSubgraphNoIsolated G F` is `((edgeLcmExp F).support :
Set V)`. -/
@[simp, grind =]
theorem finsetEdgeSetEquivSubgraphNoIsolated_apply_verts {G : SimpleGraph V}
    (F : Finset G.edgeSet) :
    (finsetEdgeSetEquivSubgraphNoIsolated G F).1.verts = ((edgeLcmExp F).support : Set V) := by rfl
/-- The `toFinset` of vertices of `finsetEdgeSetEquivSubgraphNoIsolated G F` is
`(edgeLcmExp F).support`. -/
theorem finsetEdgeSetEquivSubgraphNoIsolated_toFinset {G : SimpleGraph V} (F : Finset G.edgeSet) :
    (finsetEdgeSetEquivSubgraphNoIsolated G F).2.1.toFinset = (edgeLcmExp F).support := by
  ext v; rw [Set.Finite.mem_toFinset]; exact Finset.mem_coe
/-- The edge set of `finsetEdgeSetEquivSubgraphNoIsolated G F` is `Subtype.val '' (F : Set _)`. -/
@[simp]
theorem finsetEdgeSetEquivSubgraphNoIsolated_edgeSet {G : SimpleGraph V} (F : Finset G.edgeSet) :
    (finsetEdgeSetEquivSubgraphNoIsolated G F).1.edgeSet = Subtype.val '' (F : Set G.edgeSet) := by
  ext e; induction e using Sym2.ind with | _ u w => rfl
/-- The `Set.ncard` of `(finsetEdgeSetEquivSubgraphNoIsolated G F).1.edgeSet` equals `F.card`. -/
theorem finsetEdgeSetEquivSubgraphNoIsolated_ncard_edgeSet {G : SimpleGraph V}
    (F : Finset G.edgeSet) :
    (finsetEdgeSetEquivSubgraphNoIsolated G F).1.edgeSet.ncard = F.card := by
  rw [finsetEdgeSetEquivSubgraphNoIsolated_edgeSet,
    Set.ncard_image_of_injective _ Subtype.coe_injective, Set.ncard_coe_finset]
/-- Membership criterion for `(finsetEdgeSetEquivSubgraphNoIsolated G).symm H`. -/
@[simp, grind =]
theorem mem_finsetEdgeSetEquivSubgraphNoIsolated_symm {G : SimpleGraph V}
    (H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w}) {e : G.edgeSet} :
    e ∈ (finsetEdgeSetEquivSubgraphNoIsolated G).symm H ↔ e.1 ∈ H.1.edgeSet := by
  classical
  change e ∈ {e' ∈ (H.2.1.toFinset.sym2.preimage Subtype.val Subtype.coe_injective.injOn) |
    e'.1 ∈ H.1.edgeSet} ↔ e.1 ∈ H.1.edgeSet
  simp only [Finset.mem_filter, Finset.mem_preimage, Finset.mem_sym2_iff, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun he ↦ ⟨fun v hv ↦ H.1.mem_verts_of_mem_edge he hv, he⟩⟩

/-- Alternating subgraph enumerating series $S_G(\mathbf{v}, -1)$ in `MvPowerSeries V R`, whose
coefficient at a squarefree multidegree `d` (`∀ v, d v ≤ 1`) sums `(-1) ^ H.edgeFinset.card` over
vertex-spanning subgraphs `H ≤ G.induce (d.support : Set V)` without isolated vertices, and
vanishes at non-squarefree multidegrees. -/
noncomputable def alternatingSubgraphSeries (R : Type*) [CommRing R] (G : SimpleGraph V) :
    MvPowerSeries V R := fun d ↦ by
  classical exact if ∀ v, d v ≤ 1 then
    ∑ H ∈ Finset.univ with H ≤ G.induce (d.support : Set V) ∧ ∀ v, ¬ H.IsIsolated v,
      (-1 : R) ^ H.edgeFinset.card
  else 0
/-- Definitional expansion of `alternatingSubgraphSeries`. -/
theorem alternatingSubgraphSeries_def (R : Type*) [CommRing R] (G : SimpleGraph V) :
    alternatingSubgraphSeries R G = fun d ↦ by
      classical exact if ∀ v, d v ≤ 1 then
        ∑ H ∈ Finset.univ with H ≤ G.induce (d.support : Set V) ∧ ∀ v, ¬ H.IsIsolated v,
          (-1 : R) ^ H.edgeFinset.card
      else 0 := by rfl
/-- Explicit coefficient formula for `alternatingSubgraphSeries R G` at multidegree `d`. -/
@[simp, grind =]
theorem coeff_alternatingSubgraphSeries (R : Type*) [CommRing R] (G : SimpleGraph V)
    (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) = by
      classical exact if ∀ v, d v ≤ 1 then
        ∑ H ∈ Finset.univ with H ≤ G.induce (d.support : Set V) ∧ ∀ v, ¬ H.IsIsolated v,
          (-1 : R) ^ H.edgeFinset.card
      else 0 := by rfl
/-- At a squarefree multidegree `d`, `coeff d (alternatingSubgraphSeries R G)` is the alternating
edge-count sum over spanning subgraphs `H ≤ G.induce (d.support : Set V)` without isolated
vertices. -/
theorem coeff_alternatingSubgraphSeries_of_le_one (R : Type*) [CommRing R] (G : SimpleGraph V)
    {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) = by
      classical exact ∑ H ∈ Finset.univ with H ≤ G.induce (d.support : Set V) ∧
          ∀ v, ¬ H.IsIsolated v, (-1 : R) ^ H.edgeFinset.card := by
  classical rw [coeff_alternatingSubgraphSeries, ite_eq_left hd]
/-- At a non-squarefree multidegree `d`, `coeff d (alternatingSubgraphSeries R G)` vanishes. -/
theorem coeff_alternatingSubgraphSeries_of_not_le_one (R : Type*) [CommRing R] (G : SimpleGraph V)
    {d : V →₀ ℕ} (hd : ¬ ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) = 0 := by
  classical rw [coeff_alternatingSubgraphSeries, ite_eq_right hd]
/-- Spanning-subgraph formula for `coeff d (alternatingSubgraphSeries R G)` phrased with
`∀ v, ∃ w, H.Adj v w`. -/
theorem coeff_alternatingSubgraphSeries_of_le_one_exists_adj (R : Type*) [CommRing R]
    (G : SimpleGraph V) {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) = by
      classical exact ∑ H ∈ Finset.univ with
          H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w, (-1 : R) ^ H.edgeFinset.card := by
  classical
  rw [coeff_alternatingSubgraphSeries_of_le_one R G hd]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext H; simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_adj_iff_not_isIsolated]
/-- `alternatingSubgraphSeries R G` equals the specialization `subgraphEvalSeries R G (-1)` of the
multivariable subgraph enumerating series $S_G(\mathbf{v}, z)$ at $z = -1$. -/
theorem alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one (R : Type*) [CommRing R]
    (G : SimpleGraph V) :
    alternatingSubgraphSeries R G = subgraphEvalSeries R G (-1) := by
  classical
  ext d; by_cases hd : ∀ v, d v ≤ 1
  · rw [coeff_alternatingSubgraphSeries_of_le_one_exists_adj R G hd,
      coeff_subgraphEvalSeries_neg_one_of_le_one R G hd, finsum_eq_sum_of_fintype,
      Finset.sum_subtype _ (p := fun H : SimpleGraph (d.support : Set V) ↦
        H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w)
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
    exact Finset.sum_congr rfl fun H _ ↦ by
      rw [← SimpleGraph.coe_edgeFinset H.1, Set.ncard_coe_finset]
  · rw [coeff_alternatingSubgraphSeries_of_not_le_one R G hd,
      coeff_subgraphEvalSeries_neg_one_of_not_le_one R G hd]

private noncomputable def edgesOfSpanning (G : SimpleGraph V) (s : Finset V)
    (H : SimpleGraph (s : Set V)) : Finset G.edgeSet := by
  classical exact {e ∈ inducedEdgeFinset G s | ∃ u w : (s : Set V), H.Adj u w ∧ e.1 = s(u.1, w.1)}
private def spanningOfEdges {G : SimpleGraph V} (s : Finset V) (F : Finset G.edgeSet) :
    SimpleGraph (s : Set V) where
  Adj u w := ∃ h : G.Adj u.1 w.1, (⟨s(u.1, w.1), h⟩ : G.edgeSet) ∈ F
  symm.symm := fun _ _ ⟨h, hmem⟩ ↦ ⟨h.symm, by convert hmem using 1; exact Subtype.ext Sym2.eq_swap⟩
  loopless.irrefl := fun _ ⟨h, _⟩ ↦ G.irrefl h
private lemma spanningOfEdges_le_induce {G : SimpleGraph V} (s : Finset V) (F : Finset G.edgeSet) :
    spanningOfEdges s F ≤ G.induce (s : Set V) := fun _ _ ⟨h, _⟩ ↦ h
private lemma edgesOfSpanning_spanningOfEdges {G : SimpleGraph V} {s : Finset V}
    {F : Finset G.edgeSet} (hF : F ∈ (inducedEdgeFinset G s).powerset) :
    edgesOfSpanning G s (spanningOfEdges s F) = F := by
  classical
  ext e; simp only [edgesOfSpanning, Finset.mem_filter]
  refine ⟨fun ⟨_, _, _, ⟨_, hmem⟩, heq⟩ ↦ by convert hmem; exact Subtype.ext heq, fun heF ↦ ?_⟩
  have hes : e ∈ inducedEdgeFinset G s := Finset.mem_powerset.mp hF heF
  have hvs := mem_inducedEdgeFinset_iff.mp hes; obtain ⟨e_val, heG⟩ := e
  induction e_val using Sym2.ind with | _ u w =>
    exact ⟨hes, ⟨u, hvs u (Sym2.mem_mk_left u w)⟩, ⟨w, hvs w (Sym2.mem_mk_right u w)⟩,
      ⟨heG, heF⟩, rfl⟩
private lemma spanningOfEdges_edgesOfSpanning {G : SimpleGraph V} {s : Finset V}
    {H : SimpleGraph (s : Set V)} (hH : H ≤ G.induce (s : Set V)) :
    spanningOfEdges s (edgesOfSpanning G s H) = H := by
  ext u w
  change (∃ h : G.Adj u.1 w.1, (⟨s(u.1, w.1), h⟩ : G.edgeSet) ∈ edgesOfSpanning G s H) ↔ H.Adj u w
  classical
  simp only [edgesOfSpanning, Finset.mem_filter, mem_inducedEdgeFinset_iff]
  refine ⟨?_, fun hadj ↦ ⟨hH hadj, ⟨fun v hv ↦ ?_, u, w, hadj, rfl⟩⟩⟩
  · rintro ⟨_, -, u', w', hadj', heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · obtain rfl : u = u' := Subtype.ext hu; obtain rfl : w = w' := Subtype.ext hw; exact hadj'
    · obtain rfl : u = w' := Subtype.ext hu; obtain rfl : w = u' := Subtype.ext hw; exact hadj'.symm
  · rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact u.2
    · exact w.2
private lemma support_edgeLcmExp_edgesOfSpanning_eq {G : SimpleGraph V} {s : Finset V}
    {H : SimpleGraph (s : Set V)} (hH : H ≤ G.induce (s : Set V)) :
    (edgeLcmExp (edgesOfSpanning G s H)).support = s ↔ ∀ v : (s : Set V), ¬ H.IsIsolated v := by
  classical
  have hsub : (edgeLcmExp (edgesOfSpanning G s H)).support ⊆ s := by
    rw [support_edgeLcmExp_subset_iff, Finset.mem_powerset]; exact Finset.filter_subset _ _
  refine ⟨fun heq v ↦ ?_, fun hiso ↦ Finset.Subset.antisymm hsub fun v hv ↦ ?_⟩
  · rw [← exists_adj_iff_not_isIsolated]
    have hv_mem : v.1 ∈ (edgeLcmExp (edgesOfSpanning G s H)).support := by
      rw [heq]; exact Finset.mem_coe.mp v.2
    obtain ⟨e, he, hve⟩ := mem_support_edgeLcmExp.mp hv_mem
    simp only [edgesOfSpanning, Finset.mem_filter] at he
    obtain ⟨-, u, w, hadj, heq'⟩ := he; rw [heq', Sym2.mem_iff] at hve
    rcases hve with hv_eq | hv_eq
    · obtain rfl : v = u := Subtype.ext hv_eq; exact ⟨w, hadj⟩
    · obtain rfl : v = w := Subtype.ext hv_eq; exact ⟨u, hadj.symm⟩
  · obtain ⟨w, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hiso ⟨v, hv⟩)
    rw [mem_support_edgeLcmExp]; refine ⟨⟨s(v, w.1), hH hadj⟩, ?_, Sym2.mem_mk_left v w.1⟩
    simp only [edgesOfSpanning, Finset.mem_filter, mem_inducedEdgeFinset_iff]
    refine ⟨fun x hx ↦ ?_, ⟨v, hv⟩, w, hadj, rfl⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hv
    · exact w.2
private lemma card_edgesOfSpanning {G : SimpleGraph V} {s : Finset V}
    {H : SimpleGraph (s : Set V)} [Fintype H.edgeSet] (hH : H ≤ G.induce (s : Set V)) :
    (edgesOfSpanning G s H).card = H.edgeFinset.card := by
  classical
  symm; refine Finset.card_bij
    (fun (e' : Sym2 (s : Set V)) (he' : e' ∈ H.edgeFinset) ↦
      (⟨e'.map Subtype.val, by
        have hm : e' ∈ H.edgeSet := mem_edgeFinset.mp he'
        induction e' using Sym2.ind with | _ u w => exact hH hm⟩ : G.edgeSet)) ?_ ?_ ?_
  · intro e' he'; have hm : e' ∈ H.edgeSet := mem_edgeFinset.mp he'
    induction e' using Sym2.ind with | _ u w =>
      have hadj : H.Adj u w := hm
      simp only [edgesOfSpanning, Finset.mem_filter, mem_inducedEdgeFinset_iff]
      refine ⟨fun x hx ↦ ?_, u, w, hadj, rfl⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact u.2
      · exact w.2
  · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
  · intro e he; simp only [edgesOfSpanning, Finset.mem_filter] at he
    obtain ⟨-, u, w, hadj, heq⟩ := he
    exact ⟨s(u, w), mem_edgeFinset.mpr hadj, Subtype.ext heq.symm⟩
private lemma coeff_alternatingSubgraphSeries_eq_filter_inducedEdgeFinset (R : Type*) [CommRing R]
    (G : SimpleGraph V) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) = by
      classical exact if ∀ v, d v ≤ 1 then
        ∑ F ∈ (inducedEdgeFinset G d.support).powerset with (edgeLcmExp F).support = d.support,
          (-1 : R) ^ F.card
      else 0 := by
  classical
  rw [coeff_alternatingSubgraphSeries]; split_ifs with hd
  · refine Finset.sum_nbij' (edgesOfSpanning G d.support) (spanningOfEdges d.support)
      ?_ ?_ ?_ ?_ ?_
    · intro H hH; rw [Finset.mem_filter] at hH ⊢
      exact ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        (support_edgeLcmExp_edgesOfSpanning_eq hH.2.1).mpr hH.2.2⟩
    · intro F hF; rw [Finset.mem_filter] at hF ⊢
      refine ⟨Finset.mem_univ _, spanningOfEdges_le_induce d.support F, ?_⟩
      rw [← support_edgeLcmExp_edgesOfSpanning_eq (spanningOfEdges_le_induce d.support F),
        edgesOfSpanning_spanningOfEdges hF.1]; exact hF.2
    · exact fun _ hH ↦ spanningOfEdges_edgesOfSpanning (Finset.mem_filter.mp hH).2.1
    · exact fun _ hF ↦ edgesOfSpanning_spanningOfEdges (Finset.mem_filter.mp hF).1
    · intro _ hH; rw [card_edgesOfSpanning (Finset.mem_filter.mp hH).2.1]
  · rfl

/-- For any finite vertex set `s : Finset V`, `{F : Finset G.edgeSet | (edgeLcmExp F).support = s}`
is finite. -/
theorem finite_finsetEdgeSet_support_edgeLcmExp_eq (G : SimpleGraph V) (s : Finset V) :
    {F : Finset G.edgeSet | (edgeLcmExp F).support = s}.Finite :=
  (inducedEdgeFinset G s).powerset.finite_toSet.subset fun _ hF ↦
    support_edgeLcmExp_subset_iff.mp hF.subset
/-- At a squarefree multidegree `d`, `coeff d (alternatingSubgraphSeries R G)` equals the sum of
`(-1) ^ F.card` over `{F : Finset G.edgeSet | (edgeLcmExp F).support = d.support}`. -/
theorem coeff_alternatingSubgraphSeries_eq_sum_edgeSet_of_le_one (R : Type*) [CommRing R]
    (G : SimpleGraph V) {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) =
      ∑ F ∈ (finite_finsetEdgeSet_support_edgeLcmExp_eq G d.support).toFinset,
        (-1 : R) ^ F.card := by
  classical
  rw [coeff_alternatingSubgraphSeries_eq_filter_inducedEdgeFinset, ite_eq_left hd]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext F
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun hsupp ↦ support_edgeLcmExp_subset_iff.mp hsupp.subset
/-- In `MvPowerSeries.WithPiTopology`, the alternating edge-subset series
`(-1) ^ F.card • monomial (edgeLcmExp F) 1` over `F : Finset G.edgeSet` converges unconditionally
to `alternatingSubgraphSeries R G`. -/
theorem hasSum_edgeSet_alternatingSubgraphSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (G : SimpleGraph V) :
    HasSum
      (fun F : Finset G.edgeSet ↦
        (-1 : R) ^ F.card • MvPowerSeries.monomial (edgeLcmExp F) (1 : R))
      (alternatingSubgraphSeries R G) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [coeff_alternatingSubgraphSeries_eq_filter_inducedEdgeFinset]
  let S_d : Finset (Finset G.edgeSet) :=
    {F ∈ (inducedEdgeFinset G d.support).powerset | (edgeLcmExp F).support = d.support}
  have hvanish : ∀ F ∉ S_d,
      MvPowerSeries.coeff d
        ((-1 : R) ^ F.card • MvPowerSeries.monomial (edgeLcmExp F) (1 : R)) = 0 := fun F hF ↦ by
    rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, ite_eq_right, mul_zero]
    intro heq; obtain ⟨_, hsupp⟩ := edgeLcmExp_eq_iff.mp heq.symm
    exact hF (Finset.mem_filter.mpr ⟨support_edgeLcmExp_subset_iff.mp hsupp.subset, hsupp⟩)
  have hsum :
      ∑ F ∈ S_d,
        MvPowerSeries.coeff d
          ((-1 : R) ^ F.card • MvPowerSeries.monomial (edgeLcmExp F) (1 : R)) =
      if ∀ v, d v ≤ 1 then ∑ F ∈ S_d, (-1 : R) ^ F.card else 0 := by
    by_cases hd : ∀ v, d v ≤ 1
    · rw [ite_eq_left hd]; refine Finset.sum_congr rfl fun F hF ↦ ?_
      rw [MvPowerSeries.coeff_smul, edgeLcmExp_eq_iff.mpr ⟨hd, (Finset.mem_filter.mp hF).2⟩,
        MvPowerSeries.coeff_monomial_same, mul_one]
    · rw [ite_eq_right hd]; refine Finset.sum_eq_zero fun F _ ↦ ?_
      rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, ite_eq_right, mul_zero]
      exact fun heq ↦ hd (edgeLcmExp_eq_iff.mp heq.symm).1
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hvanish
/-- In `MvPowerSeries.WithPiTopology`, the alternating monomial sum over finite subgraphs of `G`
without isolated vertices converges unconditionally to `alternatingSubgraphSeries R G`. -/
theorem hasSum_subgraphNoIsolated_alternatingSubgraphSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] (G : SimpleGraph V) :
    HasSum
      (fun H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} ↦
        (-1 : R) ^ H.1.edgeSet.ncard •
          MvPowerSeries.monomial (∑ v ∈ H.2.1.toFinset, Finsupp.single v 1) (1 : R))
      (alternatingSubgraphSeries R G) := by
  rw [← (finsetEdgeSetEquivSubgraphNoIsolated G).hasSum_iff]
  refine (hasSum_edgeSet_alternatingSubgraphSeries R G).congr_fun fun F ↦ ?_
  change (-1 : R) ^ (finsetEdgeSetEquivSubgraphNoIsolated G F).1.edgeSet.ncard •
      MvPowerSeries.monomial
        (∑ v ∈ (finsetEdgeSetEquivSubgraphNoIsolated G F).2.1.toFinset, Finsupp.single v 1)
        (1 : R) =
    (-1 : R) ^ F.card • MvPowerSeries.monomial (edgeLcmExp F) (1 : R)
  rw [finsetEdgeSetEquivSubgraphNoIsolated_ncard_edgeSet,
    finsetEdgeSetEquivSubgraphNoIsolated_toFinset, sum_support_edgeLcmExp]
/-- Product-of-variables `HasSum` expansion of `alternatingSubgraphSeries R G` over finite
subgraphs of `G` without isolated vertices, matching
$S_G(\mathbf{v}, -1) = \sum_H (\prod_{v \in V(H)} v) (-1)^{|E(H)|}$. -/
theorem hasSum_subgraphNoIsolated_prod_X_alternatingSubgraphSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] (G : SimpleGraph V) :
    HasSum
      (fun H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} ↦
        (-1 : R) ^ H.1.edgeSet.ncard •
          ∏ v ∈ H.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V R))
      (alternatingSubgraphSeries R G) := by
  refine (hasSum_subgraphNoIsolated_alternatingSubgraphSeries R G).congr_fun fun H ↦ ?_
  congr 1; simp only [MvPowerSeries.X_def, MvPowerSeries.prod_monomial, Finset.prod_const_one]
/-- The constant coefficient of `alternatingSubgraphSeries R G` is `1`. -/
@[simp, grind =]
theorem constantCoeff_alternatingSubgraphSeries (R : Type*) [CommRing R] (G : SimpleGraph V) :
    MvPowerSeries.constantCoeff (alternatingSubgraphSeries R G) = 1 := by
  rw [alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one, constantCoeff_subgraphEvalSeries]
end SubgraphBijectionAndAlternatingSeries

section HilbertSeriesRationalIdentity
variable {V : Type*}

/-- Multiplying `alternatingSubgraphSeries R G` by `allMonomialsSeries V R` recovers
`multigradedHilbertSeries K R G` over any nontrivial base ring `K`. -/
theorem alternatingSubgraphSeries_mul_allMonomialsSeries (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] (G : SimpleGraph V) :
    alternatingSubgraphSeries R G * allMonomialsSeries V R = multigradedHilbertSeries K R G := by
  classical
  ext d
  rw [MvPowerSeries.coeff_mul, coeff_multigradedHilbertSeries, ← sum_powerset_inducedEdgeFinset]
  simp only [coeff_allMonomialsSeries, mul_one,
    coeff_alternatingSubgraphSeries_eq_filter_inducedEdgeFinset]
  rw [← Finset.sum_filter, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ x.2) (fun F ↦ ⟨(edgeLcmExp F, d - edgeLcmExp F), F⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_filter] at hx
    obtain ⟨⟨hd_eq, _⟩, hF_pow, _⟩ := hx
    refine Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hF_pow).trans fun e he ↦ ?_)
    rw [mem_inducedEdgeFinset_iff] at he ⊢
    exact fun v hv ↦ Finsupp.support_mono (le_iff_exists_add.mpr ⟨x.1.2, hd_eq.symm⟩) (he v hv)
  · intro F hF
    have hle : edgeLcmExp F ≤ d := edgeLcmExp_le_iff_mem_powerset.mpr hF
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_filter]
    exact ⟨⟨add_tsub_cancel_of_le hle, edgeLcmExp_le_one F⟩,
      support_edgeLcmExp_subset_iff.mp Finset.Subset.rfl, rfl⟩
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_filter] at hx
    obtain ⟨⟨hd_eq, hp₁⟩, -, hsupp⟩ := hx
    have hF_eq : edgeLcmExp x.2 = x.1.1 := edgeLcmExp_eq_iff.mpr ⟨hp₁, hsupp⟩
    ext1
    · ext1
      · exact hF_eq
      · dsimp only; rw [hF_eq, ← hd_eq, add_tsub_cancel_left]
    · rfl
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

/-- Multiplying `subgraphEvalSeries R G (-1)` by `allMonomialsSeries V R` recovers
`multigradedHilbertSeries K R G` over any nontrivial base ring `K`. -/
theorem subgraphEvalSeries_neg_one_mul_allMonomialsSeries (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] (G : SimpleGraph V) :
    subgraphEvalSeries R G (-1) * allMonomialsSeries V R = multigradedHilbertSeries K R G := by
  rw [← alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one,
    alternatingSubgraphSeries_mul_allMonomialsSeries K R G]
/-- Multigraded Hilbert series product formula in `alternatingSubgraphSeries` form: over
`[Nontrivial K]`, `multigradedHilbertSeries K R G * eulerFactorProd V R =
alternatingSubgraphSeries R G`. -/
theorem multigradedHilbertSeries_mul_eulerFactorProd (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G * eulerFactorProd V R = alternatingSubgraphSeries R G := by
  rw [← alternatingSubgraphSeries_mul_allMonomialsSeries K R G, mul_assoc,
    allMonomialsSeries_mul_eulerFactorProd, mul_one]
/-- Multigraded Hilbert series product formula in `subgraphEvalSeries R G (-1)` form: over
`[Nontrivial K]`, `multigradedHilbertSeries K R G * eulerFactorProd V R =
subgraphEvalSeries R G (-1)`. -/
theorem multigradedHilbertSeries_mul_eulerFactorProd_eq_subgraphEvalSeries_neg_one (K : Type*)
    [CommRing K] [Nontrivial K] (R : Type*) [CommRing R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G * eulerFactorProd V R = subgraphEvalSeries R G (-1) := by
  rw [multigradedHilbertSeries_mul_eulerFactorProd K R G,
    alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one]
/-- Topological infinite-product form of the multigraded Hilbert series product identity in
`MvPowerSeries.WithPiTopology` over `[T2Space R]` (`alternatingSubgraphSeries` form). -/
theorem multigradedHilbertSeries_mul_tprod_one_sub_X (K : Type*) [CommRing K] [Nontrivial K]
    (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G *
      (∏' v : V, (1 - (MvPowerSeries.X v : MvPowerSeries V R))) =
      alternatingSubgraphSeries R G := by
  rw [tprod_one_sub_X, multigradedHilbertSeries_mul_eulerFactorProd K R G]
/-- Topological infinite-product form of the multigraded Hilbert series product identity in
`MvPowerSeries.WithPiTopology` over `[T2Space R]` (`subgraphEvalSeries R G (-1)` form). -/
theorem multigradedHilbertSeries_mul_tprod_eq_subgraphEvalSeries_neg_one (K : Type*) [CommRing K]
    [Nontrivial K] (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G *
      (∏' v : V, (1 - (MvPowerSeries.X v : MvPowerSeries V R))) =
      subgraphEvalSeries R G (-1) := by
  rw [tprod_one_sub_X, multigradedHilbertSeries_mul_eulerFactorProd_eq_subgraphEvalSeries_neg_one]
/-- Multigraded Hilbert series unit-inverse quotient formula in `alternatingSubgraphSeries` form:
over `[Nontrivial K]`, `multigradedHilbertSeries K R G` equals `alternatingSubgraphSeries R G`
multiplied by `(eulerFactorUnits V R)⁻¹`. -/
theorem multigradedHilbertSeries_eq_alternatingSubgraphSeries_mul_inv (K : Type*) [CommRing K]
    [Nontrivial K] (R : Type*) [CommRing R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G =
      alternatingSubgraphSeries R G * (↑(eulerFactorUnits V R)⁻¹ : MvPowerSeries V R) := by
  rw [val_inv_eulerFactorUnits, alternatingSubgraphSeries_mul_allMonomialsSeries K R G]
/-- Multigraded Hilbert series unit-inverse quotient formula in `subgraphEvalSeries R G (-1)` form:
over `[Nontrivial K]`, `multigradedHilbertSeries K R G` equals `subgraphEvalSeries R G (-1)`
multiplied by `(eulerFactorUnits V R)⁻¹`, matching
$\mathcal{H}_G(\mathbf{v}) = \frac{S_G(\mathbf{v}, -1)}{\prod_{j \in I} (1 - v_j)}$. -/
theorem multigradedHilbertSeries_eq_subgraphEvalSeries_neg_one_mul_inv (K : Type*) [CommRing K]
    [Nontrivial K] (R : Type*) [CommRing R] (G : SimpleGraph V) :
    multigradedHilbertSeries K R G =
      subgraphEvalSeries R G (-1) * (↑(eulerFactorUnits V R)⁻¹ : MvPowerSeries V R) := by
  rw [← alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one,
    multigradedHilbertSeries_eq_alternatingSubgraphSeries_mul_inv K R G]
/-- Over a field `K`, `multigradedHilbertSeries K K G` equals `alternatingSubgraphSeries K G`
multiplied by `(eulerFactorProd V K)⁻¹`. -/
theorem multigradedHilbertSeries_self_eq_mul_inv (K : Type*) [Field K] (G : SimpleGraph V) :
    multigradedHilbertSeries K K G =
      alternatingSubgraphSeries K G * (eulerFactorProd V K)⁻¹ := by
  rw [inv_eulerFactorProd, alternatingSubgraphSeries_mul_allMonomialsSeries K K G]
/-- Over a field `K`, `multigradedHilbertSeries K K G` equals `subgraphEvalSeries K G (-1)`
multiplied by `(eulerFactorProd V K)⁻¹`. -/
theorem multigradedHilbertSeries_self_eq_subgraphEvalSeries_neg_one_mul_inv (K : Type*) [Field K]
    (G : SimpleGraph V) :
    multigradedHilbertSeries K K G =
      subgraphEvalSeries K G (-1) * (eulerFactorProd V K)⁻¹ := by
  rw [← alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one,
    multigradedHilbertSeries_self_eq_mul_inv K G]
/-- Over a Hausdorff field `K`, `multigradedHilbertSeries K K G` equals
`alternatingSubgraphSeries K G * (∏' v : V, (1 - X v))⁻¹` in `MvPowerSeries.WithPiTopology`. -/
theorem multigradedHilbertSeries_self_eq_mul_tprod_inv (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] (G : SimpleGraph V) :
    multigradedHilbertSeries K K G =
      alternatingSubgraphSeries K G *
        (∏' v : V, (1 - (MvPowerSeries.X v : MvPowerSeries V K)))⁻¹ := by
  rw [tprod_one_sub_X, multigradedHilbertSeries_self_eq_mul_inv K G]
/-- Over a Hausdorff field `K`, `multigradedHilbertSeries K K G` equals
`subgraphEvalSeries K G (-1) * (∏' v : V, (1 - X v))⁻¹` in `MvPowerSeries.WithPiTopology`. -/
theorem multigradedHilbertSeries_self_eq_subgraphEvalSeries_neg_one_mul_tprod_inv (K : Type*)
    [Field K] [TopologicalSpace K] [T2Space K] (G : SimpleGraph V) :
    multigradedHilbertSeries K K G =
      subgraphEvalSeries K G (-1) *
        (∏' v : V, (1 - (MvPowerSeries.X v : MvPowerSeries V K)))⁻¹ := by
  rw [← alternatingSubgraphSeries_eq_subgraphEvalSeries_neg_one,
    multigradedHilbertSeries_self_eq_mul_tprod_inv K G]

/-- At a squarefree multidegree `d` (`∀ v, d v ≤ 1`), `coeff d (alternatingSubgraphSeries R G)`
equals the alternating sum over independent subsets `t ∈ d.support.powerset` of
`(-1) ^ (d.support.card - t.card)`. -/
theorem coeff_alternatingSubgraphSeries_eq_sum_powerset_indep_of_le_one (R : Type*) [CommRing R]
    (G : SimpleGraph V) {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (alternatingSubgraphSeries R G) = by
      classical
      exact ∑ t ∈ d.support.powerset,
        (if G.IsIndepSet (t : Set V) then (1 : R) else 0) *
          (-1 : R) ^ (d.support.card - t.card) := by
  classical
  rw [← multigradedHilbertSeries_mul_eulerFactorProd ℤ R G, MvPowerSeries.coeff_mul]
  simp only [coeff_multigradedHilbertSeries, coeff_eulerFactorProd]
  have hsum :
      ∑ p ∈ Finset.antidiagonal d,
        (if G.IsIndepSet (p.1.support : Set V) then (1 : R) else 0) *
          (if ∀ v, p.2 v ≤ 1 then (-1 : R) ^ p.2.support.card else 0) =
      ∑ p ∈ Finset.antidiagonal d with ∀ v, p.2 v ≤ 1,
        (if G.IsIndepSet (p.1.support : Set V) then (1 : R) else 0) *
          (-1 : R) ^ p.2.support.card := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hsum]
  refine Finset.sum_nbij' (fun p ↦ p.1.support) (fun t ↦ (sqfExp t, sqfExp (d.support \ t)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    exact Finset.mem_powerset.mpr (Finsupp.support_mono (le_iff_exists_add.mpr ⟨p.2, hp.1.symm⟩))
  · intro t ht; rw [Finset.mem_powerset] at ht
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    refine ⟨?_, sqfExp_le_one _⟩
    ext v; rw [Finsupp.add_apply, sqfExp_apply, sqfExp_apply]
    simp only [Finset.mem_sdiff]; have hdv := hd v
    by_cases hv : v ∈ d.support
    · have hne := Finsupp.mem_support_iff.mp hv
      by_cases hvt : v ∈ t <;> simp [hv, hvt] <;> omega
    · have hnot : v ∉ t := fun hvt ↦ hv (ht hvt)
      simp [hv, hnot, Finsupp.notMem_support_iff.mp hv]
  · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    obtain ⟨hp_eq, hp₂⟩ := hp
    have hp₁ : ∀ v, p.1 v ≤ 1 := fun v ↦ by
      have hv := congrArg (fun f : V →₀ ℕ ↦ f v) hp_eq; dsimp at hv; have hdv := hd v; omega
    have hsdiff : p.2.support = d.support \ p.1.support := by
      ext v; rw [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
        Finsupp.mem_support_iff]
      have hv := congrArg (fun f : V →₀ ℕ ↦ f v) hp_eq; dsimp at hv
      have hdv := hd v; have h2 := hp₂ v; omega
    ext1
    · exact sqfExp_support_eq_of_le_one hp₁
    · dsimp only; rw [← hsdiff]; exact sqfExp_support_eq_of_le_one hp₂
  · exact fun t _ ↦ support_sqfExp t
  · intro p hp; rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    obtain ⟨hp_eq, hp₂⟩ := hp
    have hsupp_sdiff : p.2.support = d.support \ p.1.support := by
      ext v; rw [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
        Finsupp.mem_support_iff]
      have hv_eq := congrArg (fun f : V →₀ ℕ ↦ f v) hp_eq; dsimp at hv_eq
      have hdv := hd v; have h2 := hp₂ v; omega
    have hsub : p.1.support ⊆ d.support :=
      Finsupp.support_mono (le_iff_exists_add.mpr ⟨p.2, hp_eq.symm⟩)
    rw [hsupp_sdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
end HilbertSeriesRationalIdentity

section PathThreeWitnesses
/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def pathThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm.symm := by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  loopless.irrefl := by intro i; fin_cases i <;> simp
/-- Definitional expansion of `pathThree.Adj`. -/
theorem pathThree_adj_def (i j : Fin 3) :
    pathThree.Adj i j =
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) := by rfl
/-- Decidable adjacency instance for `pathThree`. -/
instance instDecidableRelPathThreeAdj : DecidableRel pathThree.Adj :=
  fun i j ↦ inferInstanceAs <|
    Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
/-- Adjacency characterization for `pathThree`. -/
@[simp]
theorem pathThree_adj (i j : Fin 3) :
    pathThree.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl
/-- `pathThree` is nonempty (`pathThree ≠ ⊥`). -/
theorem pathThree_ne_bot : pathThree ≠ ⊥ := by
  intro h; have hadj : pathThree.Adj 0 1 := (by decide); rw [h] at hadj; exact hadj
/-- `pathThree` is not complete (`pathThree ≠ ⊤`), as `0` and `2` are non-adjacent. -/
theorem pathThree_ne_top : pathThree ≠ ⊤ := by
  intro h; have hnot : ¬ pathThree.Adj 0 2 := (by decide); rw [h] at hnot; exact hnot (by decide)
/-- Non-vacuity witness: the edge ideal `pathThree.edgeIdeal ℚ` is nonzero. -/
theorem edgeIdeal_pathThree_ne_bot : pathThree.edgeIdeal ℚ ≠ ⊥ :=
  (edgeIdeal_eq_bot_iff ℚ).not.mpr pathThree_ne_bot
private lemma isIndepSet_pathThree_iff (t : Finset (Fin 3)) :
    pathThree.IsIndepSet (t : Set (Fin 3)) ↔ ¬ ({0, 1} ⊆ t ∨ {1, 2} ⊆ t) := by
  rw [isIndepSet_iff]; refine ⟨fun h hor ↦ ?_, fun h u hu v hv hne hadj ↦ h ?_⟩
  · rcases hor with h01 | h12
    · exact @h 0 (h01 (by decide)) 1 (h01 (by decide)) (by decide) (by decide)
    · exact @h 1 (h12 (by decide)) 2 (h12 (by decide)) (by decide) (by decide)
  · fin_cases u <;> fin_cases v <;> simp_all [Finset.insert_subset_iff]
/-- At the independent pair `{0, 2}`, `multigradedHilbertSeries ℚ ℤ pathThree` has coefficient `1`.
-/
theorem coeff_multigradedHilbertSeries_pathThree_zero_two :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1)
      (multigradedHilbertSeries ℚ ℤ pathThree) = 1 := by
  rw [coeff_multigradedHilbertSeries, ite_eq_left]
  have hsupp : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1).support = {0, 2} := by
    ext i; fin_cases i <;> simp
  rw [hsupp, isIndepSet_pathThree_iff]; decide
/-- At the edge `{0, 1}`, `multigradedHilbertSeries ℚ ℤ pathThree` has coefficient `0`. -/
theorem coeff_multigradedHilbertSeries_pathThree_zero_one :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1)
      (multigradedHilbertSeries ℚ ℤ pathThree) = 0 := by
  rw [coeff_multigradedHilbertSeries, ite_eq_right]
  have hsupp : (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1).support = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [hsupp, isIndepSet_pathThree_iff]; decide
/-- At `X 0 * X 1 * X 2`, `alternatingSubgraphSeries ℤ pathThree` has coefficient `1`. -/
theorem coeff_alternatingSubgraphSeries_pathThree_all :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1)
      (alternatingSubgraphSeries ℤ pathThree) = 1 := by
  set d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hd : ∀ v : Fin 3, d v ≤ 1 := by intro v; fin_cases v <;> simp [d]
  have hsupp : d.support = ({0, 1, 2} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [d]
  rw [coeff_alternatingSubgraphSeries_eq_sum_powerset_indep_of_le_one ℤ pathThree hd]
  simp only [hsupp, isIndepSet_pathThree_iff]; decide
/-- At `X 0 * X 1`, `alternatingSubgraphSeries ℤ pathThree` has coefficient `-1`. -/
theorem coeff_alternatingSubgraphSeries_pathThree_zero_one :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1)
      (alternatingSubgraphSeries ℤ pathThree) = -1 := by
  set d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hd : ∀ v : Fin 3, d v ≤ 1 := by intro v; fin_cases v <;> simp [d]
  have hsupp : d.support = ({0, 1} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [d]
  rw [coeff_alternatingSubgraphSeries_eq_sum_powerset_indep_of_le_one ℤ pathThree hd]
  simp only [hsupp, isIndepSet_pathThree_iff]; decide
/-- At `X 0 * X 2`, `alternatingSubgraphSeries ℤ pathThree` has coefficient `0`. -/
theorem coeff_alternatingSubgraphSeries_pathThree_zero_two :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1)
      (alternatingSubgraphSeries ℤ pathThree) = 0 := by
  set d : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hd : ∀ v : Fin 3, d v ≤ 1 := by intro v; fin_cases v <;> simp [d]
  have hsupp : d.support = ({0, 2} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [d]
  rw [coeff_alternatingSubgraphSeries_eq_sum_powerset_indep_of_le_one ℤ pathThree hd]
  simp only [hsupp, isIndepSet_pathThree_iff]; decide
end PathThreeWitnesses

end Papers.arxiv_2201_02481

end
