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

public import Papers.arxiv_2203_15339.AlphaNormalDefs
public import Papers.arxiv_2203_15339.HypertreeBranches
public import Papers.arxiv_2203_15339.SupportForest

import Mathlib.Tactic.Ring

/-!
# Multivariate Matching Roots and Normality on Hypertrees

Nested rooted branch identities, branch ratio recurrences under `{λ_e}`-normality, unconditional
necessity of multivariate and univariate matching-polynomial root conditions, the sharp
characterization of `{λ_e}`-normality and `λ`-normality via nonvanishing rooted branch evaluations,
and unconditional extraction of normal subhypertrees from roots of `tildeMuEval` and
`weightedMatchingPoly` (`arXiv:2203.15339`, Section 4, proved under standard Lean axioms).

## Main declarations
- **Nested branch and root-incidence identities**: `branchSubhypergraph_branchSubhypergraph`,
  `incEdgesFinset_branchSubhypergraph_root`.
- **Branch ratio identities and necessity**:
  `IsSeqNormalWith.tildeMuEval_branchSubhypergraph_eq_mul`,
  `IsSeqNormal.tildeMuEval_branchSubhypergraph_ne_zero`,
  `IsSeqNormal.tildeMuEval_eq_zero`, `IsSeqNormal.eval_tildeMuClearedMvPoly_eq_zero`,
  `IsLambdaNormal.tildeMuEval_eq_zero`, `IsLambdaNormal.isRoot_weightedMatchingPoly`.
- **Sharp normality characterizations**:
  `isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`,
  `isLambdaNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`.
- **Component factorization and subhypertree normality extraction**:
  `exists_mem_components_tildeMuEval_eq_zero`,
  `exists_isSubhypertree_isSeqNormal_of_tildeMuEval_eq_zero`,
  `exists_isSubhypertree_isLambdaNormal_of_tildeMuEval_eq_zero`,
  `exists_isSubhypertree_isLambdaNormal_of_isRoot_weightedMatchingPoly`.

## Source correspondence
- `main.tex`, Section 4,  (lines 565–647):
  `IsSeqNormal.tildeMuEval_eq_zero`, `IsSeqNormal.eval_tildeMuClearedMvPoly_eq_zero`,
  `isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`,
  `isLambdaNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`.
- Section 4 matching-root to normal-subhypertree step (lines 666–679):
  `IsLambdaNormal.isRoot_weightedMatchingPoly`, `exists_mem_components_tildeMuEval_eq_zero`,
  `exists_isSubhypertree_isSeqNormal_of_tildeMuEval_eq_zero`,
  `exists_isSubhypertree_isLambdaNormal_of_tildeMuEval_eq_zero`,
  `exists_isSubhypertree_isLambdaNormal_of_isRoot_weightedMatchingPoly`.

## Formalization Notes
- **Sufficiency condition in  (lines 565–568, 646)**: On a weighted hypertree
  `(T, w)` with `lam e ≠ w.vertex v` for `v ∈ e`, necessity (`IsSeqNormal T w lam →
  tildeMuEval T w lam = 0`) holds unconditionally, whereas sufficiency additionally requires that
  every rooted branch evaluation `tildeMuEval (branchSubhypergraph T e.1 v.1) w ...` be nonzero
  for `v.1 ∈ e.1` (repaired sharply by
  `isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero`, with the unweighted
  `4`-edge `3`-uniform loose path counterexample on `Fin 9` certified in
  `LoosePathSharpness.lean`). When a rooted branch evaluation vanishes, descending to a minimal
  vanishing branch still extracts a `{λ_e}`-normal subhypertree unconditionally
  (`exists_isSubhypertree_isSeqNormal_of_tildeMuEval_eq_zero`), so the downstream subhypertree
  spectral characterization in Section 4 holds without modification.
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section NestedBranches
variable {V : Type*}

/-- Taking a second rooted branch subhypergraph of `branchSubhypergraph T e v` across another
hyperedge `g ≠ e` incident to `v` at a non-root vertex `u ∈ g \ {v}` coincides with the direct
branch subhypergraph `branchSubhypergraph T g u` in `T`. -/
theorem branchSubhypergraph_branchSubhypergraph {T : Hypergraph V} (hT : T.IsHypertree)
    {e : Set V} (he : e ∈ E(T)) {v : V} (hve : v ∈ e) {g : Set V} (hg : g ∈ E(T))
    (hge : g ≠ e) (hvg : v ∈ g) {u : V} (hug : u ∈ g) (huv : u ≠ v) :
    branchSubhypergraph (branchSubhypergraph T e v) g u = branchSubhypergraph T g u := by
  let T' := branchSubhypergraph T e v
  have hsub_del : (T'.deleteEdge g).IsSubhypergraph (T.deleteEdge g) := by
    rcases isSubhypergraph_iff.mp (isSubhypergraph_branchSubhypergraph T e v) with ⟨hV, hE⟩
    exact isSubhypergraph_iff.mpr ⟨hV, fun f hf ↦ ⟨hE hf.1, hf.2⟩⟩
  have hg_sub_ev : g ⊆ (T.deleteEdge e).componentOf v :=
    (T.deleteEdge e).subset_componentOf_of_mem_edgeSet ⟨hg, hge⟩ hvg
  have hu_T' : u ∈ V(T') := by
    rw [branchSubhypergraph_vertexSet]
    exact hg_sub_ev hug
  have hwalk_lift : ∀ {a b : V} (r : (T.deleteEdge g).Walk a b),
      (T.deleteEdge g).VertReachable u a → a ∈ V(T') →
        (T'.deleteEdge g).VertReachable a b := by
    intro a b r hua haT'
    induction r with
    | nil _ => exact VertReachable.refl haT'
    | @cons a₀ b₀ _ f hfg ha hb _ _ ih =>
      have hva : (T.deleteEdge e).VertReachable v a₀ := by
        rw [← mem_componentOf_iff, ← branchSubhypergraph_vertexSet]
        exact haT'
      have hfe : f ≠ e := fun h ↦
        hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he hve (h ▸ ha)
          (fun hva_eq ↦ hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hg hug hvg huv
            (hva_eq ▸ hua)) hva
      have hf_sub : f ⊆ (T.deleteEdge e).componentOf v := fun t ht ↦
        mem_componentOf_iff.mpr
          (hva.trans (VertReachable.of_mem_edgeSet (H := T.deleteEdge e) ⟨hfg.1, hfe⟩ ha ht))
      have hfT' : f ∈ E(T') := by
        rw [branchSubhypergraph_edgeSet]
        exact ⟨⟨hfg.1, hfe⟩, hf_sub⟩
      have hbT' : b₀ ∈ V(T') := by
        rw [branchSubhypergraph_vertexSet]
        exact hf_sub hb
      exact (VertReachable.of_mem_edgeSet (H := T'.deleteEdge g)
        (mem_deleteEdge_edgeSet_iff.mpr ⟨hfT', hfg.2⟩) ha hb).trans
        (ih (hua.trans (VertReachable.of_mem_edgeSet hfg ha hb)) hbT')
  have hcomp_eq : (T'.deleteEdge g).componentOf u = (T.deleteEdge g).componentOf u := by
    ext z
    simp only [mem_componentOf_iff]
    refine ⟨fun hz ↦ hz.of_isSubhypergraph hsub_del, fun hz ↦ ?_⟩
    obtain ⟨r⟩ := vertReachable_iff_exists_walk.mp hz
    exact hwalk_lift r (VertReachable.refl (T.mem_vertexSet_of_mem_edgeSet hg hug)) hu_T'
  have hv_not_comp : v ∉ (T.deleteEdge g).componentOf u := fun hv_in ↦
    hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hg hug hvg huv (mem_componentOf_iff.mp hv_in)
  refine Hypergraph.ext ?_ ?_
  · rw [branchSubhypergraph_vertexSet, branchSubhypergraph_vertexSet, hcomp_eq]
  · ext f
    rw [branchSubhypergraph_edgeSet T' g u, branchSubhypergraph_edgeSet T g u,
      branchSubhypergraph_edgeSet T e v, hcomp_eq]
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨⟨⟨hfT, _⟩, _⟩, hfg⟩, hfc⟩ ↦ ⟨⟨hfT, hfg⟩, hfc⟩,
      fun ⟨⟨hfT, hfg⟩, hfc⟩ ↦ ⟨⟨⟨⟨hfT, fun hfe ↦ hv_not_comp (hfc (hfe ▸ hve))⟩, ?_⟩, hfg⟩, hfc⟩⟩
    exact hfc.trans (hcomp_eq ▸
      ((T'.deleteEdge g).componentOf_subset_vertexSet u).trans
        (by rw [deleteEdge_vertexSet, branchSubhypergraph_vertexSet]))

/-- At the vertex `v` of `branchSubhypergraph T e v`, the incident hyperedges are precisely those
of `T` incident to `v` other than `e`. -/
theorem incEdgesFinset_branchSubhypergraph_root (T : Hypergraph V) [Finite V(T)]
    (e : Set V) (v : V) [Finite V(branchSubhypergraph T e v)] :
    incEdgesFinset (branchSubhypergraph T e v) v = (incEdgesFinset T v).erase e := by
  ext g
  rw [mem_incEdgesFinset, Finset.mem_erase, mem_incEdgesFinset, branchSubhypergraph_edgeSet]
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨⟨hgT, hge⟩, _⟩, hvg⟩ ↦ ⟨hge, hgT, hvg⟩, fun ⟨hge, hgT, hvg⟩ ↦ ?_⟩
  exact ⟨⟨⟨hgT, hge⟩, (T.deleteEdge e).subset_componentOf_of_mem_edgeSet ⟨hgT, hge⟩ hvg⟩, hvg⟩

end NestedBranches

section BranchRatiosAndNormality
variable {V R : Type*} [Field R]

private noncomputable def branchEval (T : Hypergraph V) (w : Weighting V R) (lam : E(T) → R)
    (e : Set V) (v : V) : R :=
  tildeMuEval (branchSubhypergraph T e v) w
    (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩)

private noncomputable def punctBranchEval (T : Hypergraph V) (w : Weighting V R) (lam : E(T) → R)
    (e : Set V) (v : V) : R :=
  tildeMuEval ((branchSubhypergraph T e v).induce (V(branchSubhypergraph T e v) \ {v})) w
    (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp f.2).1⟩)

private lemma prod_vertFinsetOf_congr_of_isSubhypergraph {H' H : Hypergraph V}
    [Finite V(H')] [Finite V(H)] (hsub : H'.IsSubhypergraph H) {U : Set V} (hU : U ⊆ V(H'))
    {x : V(H) → R} {y : V(H') → R}
    (hxy : ∀ u ∈ vertFinsetOf H' U, y u = x ⟨u.1, (isSubhypergraph_iff.mp hsub).1 u.2⟩) :
    ∏ u ∈ vertFinsetOf H' U, y u = ∏ u ∈ vertFinsetOf H U, x u :=
  Finset.prod_bij (fun u _ ↦ ⟨u.1, (isSubhypergraph_iff.mp hsub).1 u.2⟩)
    (fun _ hu ↦ (mem_vertFinsetOf (H := H)).mpr ((mem_vertFinsetOf (H := H')).mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun v hv ↦ ⟨⟨v.1, hU ((mem_vertFinsetOf (H := H)).mp hv)⟩,
      (mem_vertFinsetOf (H := H')).mpr ((mem_vertFinsetOf (H := H)).mp hv), Subtype.ext rfl⟩)
    hxy

private lemma prod_col_eq_edgeRatioFactor {H : Hypergraph V} [Finite V(H)] {w : Weighting V R}
    {lam : E(H) → R} {B : Matrix V(H) E(H) R} (hB : IsSeqNormalWith H w lam B) (e : E(H)) :
    (∏ v ∈ vertFinsetOf H e.1, B v e) = edgeRatioFactor w (lam e) e.1 := by
  rw [← finprod_mem_eq_prod_vertFinsetOf H e.1, hB.finprod_col_eq e,
    finprod_div_sub_vertex_eq_edgeRatioFactor H w (lam e) e]

private lemma punctBranchEval_eq_prod {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree)
    (w : Weighting V R) (lam : E(T) → R) {e : Set V} (he : e ∈ E(T)) {v : V} (hve : v ∈ e) :
    punctBranchEval T w lam e v =
      ∏ g ∈ (incEdgesFinset T v).erase e,
        ∏ u ∈ vertFinsetOf T (g \ {v}), branchEval T w lam g u.1 := by
  rw [punctBranchEval, tildeMuEval_branchSubhypergraph_induce_sdiff_singleton_eq_prod hT w lam he
    hve]
  exact Finset.prod_attach ((incEdgesFinset T v).erase e)
    (fun g ↦ ∏ u ∈ vertFinsetOf T (g \ {v}), branchEval T w lam g u.1)

private lemma branchEval_and_punctBranchEval_of_isSeqNormalWith {T : Hypergraph V} [Finite V(T)]
    (hT : T.IsHypertree) {w : Weighting V R} {lam : E(T) → R} {B : Matrix V(T) E(T) R}
    (hB : IsSeqNormalWith T w lam B) :
    ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
      punctBranchEval T w lam e.1 v.1 ≠ 0 ∧
        branchEval T w lam e.1 v.1 = B v e * punctBranchEval T w lam e.1 v.1 ∧
        branchEval T w lam e.1 v.1 ≠ 0 := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  suffices hmain : ∀ (n : ℕ) (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
      (branchSubhypergraph T e.1 v.1).size = n →
        punctBranchEval T w lam e.1 v.1 ≠ 0 ∧
          branchEval T w lam e.1 v.1 = B v e * punctBranchEval T w lam e.1 v.1 ∧
          branchEval T w lam e.1 v.1 ≠ 0 from
    fun e v hve ↦ hmain _ e v hve rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e v hve hsize
    let T' := branchSubhypergraph T e.1 v.1
    have hsubT' : T'.IsSubhypergraph T := isSubhypergraph_branchSubhypergraph T e.1 v.1
    let _ : Fintype V(T') :=
      ((Set.toFinite V(T)).subset (isSubhypergraph_iff.mp hsubT').1).fintype
    have hT' : T'.IsHypertree := isHypertree_branchSubhypergraph hT e.2 hve
    let lam' : E(T') → R := fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩
    let S : Finset (Set V) := (incEdgesFinset T v.1).erase e.1
    have hincT' : incEdgesFinset T' v.1 = S := incEdgesFinset_branchSubhypergraph_root T e.1 v.1
    let F : Set V → R := fun g ↦ ∏ u ∈ vertFinsetOf T (g \ {v.1}), branchEval T w lam g u.1
    have hΨ_prod : punctBranchEval T w lam e.1 v.1 = ∏ g ∈ S, F g :=
      punctBranchEval_eq_prod hT w lam e.2 hve
    have hstep_ih : ∀ {g : Set V} (hgS : g ∈ S), ∀ u ∈ vertFinsetOf T (g \ {v.1}),
        punctBranchEval T w lam g u.1 ≠ 0 ∧
          branchEval T w lam g u.1 =
            B u ⟨g, (mem_incEdgesFinset.mp (Finset.mem_erase.mp hgS).2).1⟩ *
              punctBranchEval T w lam g u.1 ∧
          branchEval T w lam g u.1 ≠ 0 := by
      intro g hgS u hu_mem
      rcases Finset.mem_erase.mp hgS with ⟨hge, hg_inc⟩
      rcases mem_incEdgesFinset.mp hg_inc with ⟨hgE, hvg⟩
      rcases mem_vertFinsetOf.mp hu_mem with ⟨hug, huv⟩
      have hgT' : g ∈ E(T') := (mem_incEdgesFinset.mp (hincT'.symm ▸ hgS)).1
      have hnest : branchSubhypergraph T' g u.1 = branchSubhypergraph T g u.1 :=
        branchSubhypergraph_branchSubhypergraph hT e.2 hve hgE hge hvg hug huv
      have hlt : (branchSubhypergraph T g u.1).size < n := by
        rw [← hnest, ← hsize]
        exact size_branchSubhypergraph_lt (Set.toFinite V(T')) hgT' u.1
      exact ih _ hlt ⟨g, hgE⟩ u hug rfl
    have hΨ_nz : punctBranchEval T w lam e.1 v.1 ≠ 0 := by
      rw [hΨ_prod]
      exact Finset.prod_ne_zero_iff.mpr fun g hgS ↦
        Finset.prod_ne_zero_iff.mpr fun u hu ↦ (hstep_ih hgS u hu).2.2
    have hrec := tildeMuEval_eq_induce_sdiff_singleton_sub_sum (H := T') w lam' v.1
    change branchEval T w lam e.1 v.1 = punctBranchEval T w lam e.1 v.1 - _ at hrec
    let rowEntry : Set V → R := fun g ↦ if hg : g ∈ E(T) then B v ⟨g, hg⟩ else 0
    have hterm_eq : ∀ g ∈ (incEdgesFinset T' v.1).attach,
        edgeRatioFactor w (lam' ⟨g.1, (mem_incEdgesFinset.mp g.2).1⟩) g.1 *
          tildeMuEval (T'.induce (V(T') \ g.1)) w
            (fun f ↦ lam' ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) =
        rowEntry g.1 * punctBranchEval T w lam e.1 v.1 := by
      intro g _
      let g₀ : Set V := g.1
      have hgS : g₀ ∈ S := hincT' ▸ g.2
      rcases Finset.mem_erase.mp hgS with ⟨hge, hg_inc⟩
      rcases mem_incEdgesFinset.mp hg_inc with ⟨hgE, hvg⟩
      let gE : E(T) := ⟨g₀, hgE⟩
      have hgT' : g₀ ∈ E(T') := (mem_incEdgesFinset.mp g.2).1
      have hlam_g : lam' ⟨g₀, hgT'⟩ = lam gE := rfl
      have hrow_g : rowEntry g₀ = B v gE := by simp [rowEntry, hgE, gE]
      change edgeRatioFactor w (lam' ⟨g₀, hgT'⟩) g₀ *
          tildeMuEval (T'.induce (V(T') \ g₀)) w
            (fun f ↦ lam' ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) =
        rowEntry g₀ * punctBranchEval T w lam e.1 v.1
      rw [hlam_g, hrow_g, tildeMuEval_induce_sdiff_edge_eq_prod_branchSubhypergraph hT' w lam' hgT']
      let v' : V(T') := ⟨v.1, mem_vertexSet_branchSubhypergraph_self e.2 hve⟩
      rw [← mul_prod_vertFinsetOf_sdiff_singleton (H := T') (v := v') hvg]
      have hv'_fac : punctBranchEval T' w lam' g₀ v'.1 = ∏ h ∈ S.erase g₀, F h := by
        change punctBranchEval T' w lam' g₀ v.1 = ∏ h ∈ S.erase g₀, F h
        rw [punctBranchEval_eq_prod hT' w lam' hgT' hvg, hincT']
        refine Finset.prod_congr rfl fun h hh ↦ ?_
        have hhS : h ∈ S := Finset.mem_of_mem_erase hh
        rcases Finset.mem_erase.mp hhS with ⟨hhe, hh_inc⟩
        rcases mem_incEdgesFinset.mp hh_inc with ⟨hhE, hvh⟩
        have hhT' : h ∈ E(T') := (mem_incEdgesFinset.mp (hincT'.symm ▸ hhS)).1
        have hhV' : h \ {v.1} ⊆ V(T') :=
          Set.sdiff_subset.trans (T'.subset_vertexSet_of_mem_edgeSet hhT')
        refine prod_vertFinsetOf_congr_of_isSubhypergraph hsubT' hhV' fun u' hu' ↦ ?_
        rcases mem_vertFinsetOf.mp hu' with ⟨huh, huv⟩
        have hnest : branchSubhypergraph T' h u'.1 = branchSubhypergraph T h u'.1 :=
          branchSubhypergraph_branchSubhypergraph hT e.2 hve hhE hhe hvh huh huv
        exact tildeMuEval_congr (congrArg Hypergraph.edgeSet hnest)
          (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl
      have hrem_fac :
          (∏ u' ∈ vertFinsetOf T' (g₀ \ {v'.1}), punctBranchEval T' w lam' g₀ u'.1) =
            ∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), punctBranchEval T w lam g₀ u.1 := by
        have hgV' : g₀ \ {v.1} ⊆ V(T') :=
          Set.sdiff_subset.trans (T'.subset_vertexSet_of_mem_edgeSet hgT')
        refine prod_vertFinsetOf_congr_of_isSubhypergraph hsubT' hgV' fun u' hu' ↦ ?_
        rcases mem_vertFinsetOf.mp hu' with ⟨hug, huv⟩
        have hnest : branchSubhypergraph T' g₀ u'.1 = branchSubhypergraph T g₀ u'.1 :=
          branchSubhypergraph_branchSubhypergraph hT e.2 hve hgE hge hvg hug huv
        have hind :
            (branchSubhypergraph T' g₀ u'.1).induce
                (V(branchSubhypergraph T' g₀ u'.1) \ {u'.1}) =
              (branchSubhypergraph T g₀ u'.1).induce
                (V(branchSubhypergraph T g₀ u'.1) \ {u'.1}) :=
          congrArg (fun G ↦ G.induce (V(G) \ {u'.1})) hnest
        exact tildeMuEval_congr (congrArg Hypergraph.edgeSet hind)
          (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl
      change edgeRatioFactor w (lam gE) g₀ *
          (punctBranchEval T' w lam' g₀ v'.1 *
            ∏ u' ∈ vertFinsetOf T' (g₀ \ {v'.1}), punctBranchEval T' w lam' g₀ u'.1) = _
      rw [hv'_fac, hrem_fac, ← prod_col_eq_edgeRatioFactor hB gE,
        ← mul_prod_vertFinsetOf_sdiff_singleton (H := T) (v := v) hvg]
      have hprod_g :
          (∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), B u gE) *
              (∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), punctBranchEval T w lam g₀ u.1) = F g₀ := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun u hu ↦ ((hstep_ih hgS u hu).2.1).symm
      calc
        (B v gE * ∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), B u gE) *
            ((∏ h ∈ S.erase g₀, F h) *
              ∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), punctBranchEval T w lam g₀ u.1)
          = B v gE * (((∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), B u gE) *
              ∏ u ∈ vertFinsetOf T (g₀ \ {v.1}), punctBranchEval T w lam g₀ u.1) *
              ∏ h ∈ S.erase g₀, F h) := by ring
        _ = B v gE * (F g₀ * ∏ h ∈ S.erase g₀, F h) := by rw [hprod_g]
        _ = B v gE * punctBranchEval T w lam e.1 v.1 := by
          rw [Finset.mul_prod_erase S F hgS, hΨ_prod]
    have hsum_T' :
        (∑ g ∈ (incEdgesFinset T' v.1).attach,
          edgeRatioFactor w (lam' ⟨g.1, (mem_incEdgesFinset.mp g.2).1⟩) g.1 *
            tildeMuEval (T'.induce (V(T') \ g.1)) w
              (fun f ↦ lam' ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩)) =
          (∑ g ∈ S, rowEntry g) * punctBranchEval T w lam e.1 v.1 := by
      rw [Finset.sum_congr rfl hterm_eq,
        Finset.sum_attach (incEdgesFinset T' v.1)
          (fun g ↦ rowEntry g * punctBranchEval T w lam e.1 v.1),
        hincT', ← Finset.sum_mul]
    have hrow_tot : B v e + ∑ g ∈ S, rowEntry g = 1 := by
      have h1 := (isSeqNormalWith_iff_finset.mp hB).2.2.1 v
      have hconv : (∑ g ∈ (incEdgesFinset T v.1).attach,
          B v ⟨g.1, (mem_incEdgesFinset.mp g.2).1⟩) =
          ∑ g ∈ incEdgesFinset T v.1, rowEntry g := by
        rw [← Finset.sum_attach (incEdgesFinset T v.1) rowEntry]
        exact Finset.sum_congr rfl fun g _ ↦ by
          have hgE : g.1 ∈ E(T) := (mem_incEdgesFinset.mp g.2).1
          simp [rowEntry, hgE]
      rw [hconv, ← Finset.add_sum_erase (incEdgesFinset T v.1) rowEntry
        (mem_incEdgesFinset.mpr ⟨e.2, hve⟩)] at h1
      have he_entry : rowEntry e.1 = B v e := by simp [rowEntry, e.2]
      rwa [he_entry] at h1
    have hΦ_eq : branchEval T w lam e.1 v.1 = B v e * punctBranchEval T w lam e.1 v.1 := by
      rw [hrec, hsum_T']
      linear_combination -(punctBranchEval T w lam e.1 v.1) * hrow_tot
    exact ⟨hΨ_nz, hΦ_eq, hΦ_eq ▸ mul_ne_zero (hB.isWeightedIncidenceMatrix.ne_zero_of_mem hve)
      hΨ_nz⟩

/-- Under `IsSeqNormalWith T w lam B` on a finite hypertree `T`, every rooted branch evaluation
`tildeMuEval (branchSubhypergraph T e.1 v.1) w ...` equals `B v e` times the corresponding
root-deleted branch evaluation. -/
theorem IsSeqNormalWith.tildeMuEval_branchSubhypergraph_eq_mul {T : Hypergraph V} [Finite V(T)]
    (hT : T.IsHypertree) {w : Weighting V R} {lam : E(T) → R} {B : Matrix V(T) E(T) R}
    (hB : IsSeqNormalWith T w lam B) {e : E(T)} {v : V(T)} (hve : v.1 ∈ e.1) :
    tildeMuEval (branchSubhypergraph T e.1 v.1) w
        (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) =
      B v e * tildeMuEval ((branchSubhypergraph T e.1 v.1).induce
          (V(branchSubhypergraph T e.1 v.1) \ {v.1})) w
        (fun f ↦ lam ⟨f.1,
          branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp f.2).1⟩) :=
  (branchEval_and_punctBranchEval_of_isSeqNormalWith hT hB e v hve).2.1

/-- Under `IsSeqNormal T w lam` on a finite hypertree `T`, every rooted branch evaluation
`tildeMuEval (branchSubhypergraph T e.1 v.1) w ...` for `v.1 ∈ e.1` is nonzero. -/
theorem IsSeqNormal.tildeMuEval_branchSubhypergraph_ne_zero {T : Hypergraph V} [Finite V(T)]
    (hT : T.IsHypertree) {w : Weighting V R} {lam : E(T) → R} (h : IsSeqNormal T w lam)
    {e : E(T)} {v : V(T)} (hve : v.1 ∈ e.1) :
    tildeMuEval (branchSubhypergraph T e.1 v.1) w
      (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) ≠ 0 := by
  obtain ⟨B, hB⟩ := isSeqNormal_iff.mp h
  exact (branchEval_and_punctBranchEval_of_isSeqNormalWith hT hB e v hve).2.2

/-- **Necessity of `{λ_e}`-normality for `tildeMuEval`**: if a finite weighted hypertree `(T, w)`
is `{λ_e}`-normal, then `tildeMuEval T w lam = 0`. -/
theorem IsSeqNormal.tildeMuEval_eq_zero {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree)
    {w : Weighting V R} {lam : E(T) → R} (h : IsSeqNormal T w lam) : tildeMuEval T w lam = 0 := by
  classical
  let _ : Fintype V(T) := Fintype.ofFinite V(T)
  obtain ⟨B, hB⟩ := isSeqNormal_iff.mp h
  rcases E(T).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
  · exact (not_isSeqNormal_of_edgeSet_eq_empty
      ((isConnected_def T).mp hT.isConnected).1 hemp w lam h).elim
  · let e : E(T) := ⟨e₀, he₀⟩
    rw [tildeMuEval_eq_deleteEdge_sub (Set.toFinite V(T)) w lam he₀ (hT.hasNonemptyEdges e₀ he₀),
      tildeMuEval_deleteEdge_eq_prod_branchSubhypergraph hT w lam he₀,
      tildeMuEval_induce_sdiff_edge_eq_prod_branchSubhypergraph hT w lam he₀]
    have hprod_mul :
        (∏ v ∈ vertFinsetOf T e₀, branchEval T w lam e₀ v.1) =
          (∏ v ∈ vertFinsetOf T e₀, B v e) *
            ∏ v ∈ vertFinsetOf T e₀, punctBranchEval T w lam e₀ v.1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v hv ↦
        hB.tildeMuEval_branchSubhypergraph_eq_mul hT (e := e) (mem_vertFinsetOf.mp hv)
    change (∏ v ∈ vertFinsetOf T e₀, branchEval T w lam e₀ v.1) -
        edgeRatioFactor w (lam e) e.1 *
          ∏ v ∈ vertFinsetOf T e₀, punctBranchEval T w lam e₀ v.1 = 0
    rw [hprod_mul, prod_col_eq_edgeRatioFactor hB e, sub_self]

/-- If a finite weighted hypertree `(T, w)` is `{λ_e}`-normal, then `lam` is a root of the
cleared-denominator multivariate matching polynomial `tildeMuClearedMvPoly T w`. -/
theorem IsSeqNormal.eval_tildeMuClearedMvPoly_eq_zero {T : Hypergraph V} [Finite V(T)]
    (hT : T.IsHypertree) {w : Weighting V R} {lam : E(T) → R} (h : IsSeqNormal T w lam) :
    MvPolynomial.eval lam (tildeMuClearedMvPoly T w) = 0 := by
  obtain ⟨B, hB⟩ := isSeqNormal_iff.mp h
  exact (eval_tildeMuClearedMvPoly_eq_zero_iff (Set.toFinite V(T)) w lam
    (fun e v hve ↦ hB.lam_ne_vertex (v := ⟨v, T.mem_vertexSet_of_mem_edgeSet e.2 hve⟩) hve)).mpr
    (h.tildeMuEval_eq_zero hT)

/-- If a finite weighted hypertree `(T, w)` is `λ`-normal, then
`tildeMuEval T w (fun _ ↦ lam) = 0`. -/
theorem IsLambdaNormal.tildeMuEval_eq_zero {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree)
    {w : Weighting V R} {lam : R} (h : IsLambdaNormal T w lam) :
    tildeMuEval T w (fun _ ↦ lam) = 0 :=
  h.isSeqNormal.tildeMuEval_eq_zero hT

/-- If a finite `k`-uniform weighted hypertree `(T, w)` is `λ`-normal and `lam` avoids all vertex
weights on `V(T)`, then `lam` is a root of `weightedMatchingPoly T k w`. -/
theorem IsLambdaNormal.isRoot_weightedMatchingPoly {T : Hypergraph V} [Finite V(T)] {k : ℕ}
    (hu : T.IsUniform k) (hT : T.IsHypertree) {w : Weighting V R} {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) (h : IsLambdaNormal T w lam) :
    (weightedMatchingPoly T k w).IsRoot lam :=
  (isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero (Set.toFinite V(T)) hu w lam hlam).mpr
    (h.tildeMuEval_eq_zero hT)

/-- **Sharp characterization of `{λ_e}`-normality on hypertrees**: for a finite weighted hypertree
`(T, w)` and a family `lam : E(T) → R` satisfying `lam e ≠ w.vertex v.1` whenever `v.1 ∈ e.1`,
`(T, w)` is `{λ_e}`-normal if and only if `tildeMuEval T w lam = 0` and all rooted branch
evaluations `tildeMuEval (branchSubhypergraph T e.1 v.1) w ...` for `v.1 ∈ e.1` are nonzero. -/
theorem isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero
    {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) {lam : E(T) → R}
    (hlam : ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 → lam e ≠ w.vertex v.1) :
    IsSeqNormal T w lam ↔
      tildeMuEval T w lam = 0 ∧
        ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
          tildeMuEval (branchSubhypergraph T e.1 v.1) w
            (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) ≠ 0 := by
  constructor
  · exact fun h ↦ ⟨h.tildeMuEval_eq_zero hT,
      fun _ _ hve ↦ h.tildeMuEval_branchSubhypergraph_ne_zero hT hve⟩
  · rintro ⟨hzero, hbr⟩
    classical
    let _ : Fintype V(T) := Fintype.ofFinite V(T)
    let F : V → Set V → R := fun v g ↦ ∏ u ∈ vertFinsetOf T (g \ {v}), branchEval T w lam g u.1
    have hF_nz : ∀ {g : Set V}, g ∈ E(T) → ∀ v : V, F v g ≠ 0 := fun {g} hgE v ↦
      Finset.prod_ne_zero_iff.mpr fun u hu ↦ hbr ⟨g, hgE⟩ u (mem_vertFinsetOf.mp hu).1
    have hpunct_nz : ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
        punctBranchEval T w lam e.1 v.1 ≠ 0 := fun e v hve ↦ by
      rw [punctBranchEval_eq_prod hT w lam e.2 hve]
      exact Finset.prod_ne_zero_iff.mpr fun g hg ↦
        hF_nz (mem_incEdgesFinset.mp (Finset.mem_erase.mp hg).2).1 v.1
    let D : V(T) → R := fun v ↦
      tildeMuEval (T.induce (V(T) \ {v.1})) w
        (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩)
    have hD_prod : ∀ v : V(T), D v = ∏ g ∈ incEdgesFinset T v.1, F v.1 g := fun v ↦ by
      dsimp only [D]
      rw [tildeMuEval_induce_sdiff_singleton_eq_prod_branchSubhypergraph hT w lam v.2]
      exact Finset.prod_attach (incEdgesFinset T v.1) (F v.1)
    have hD_nz : ∀ v : V(T), D v ≠ 0 := fun v ↦ by
      rw [hD_prod v]
      exact Finset.prod_ne_zero_iff.mpr fun g hg ↦ hF_nz (mem_incEdgesFinset.mp hg).1 v.1
    have hD_split : ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
        F v.1 e.1 * punctBranchEval T w lam e.1 v.1 = D v := fun e v hve ↦ by
      rw [punctBranchEval_eq_prod hT w lam e.2 hve, hD_prod v,
        Finset.mul_prod_erase (incEdgesFinset T v.1) (F v.1) (mem_incEdgesFinset.mpr ⟨e.2, hve⟩)]
    have hdel_eq : ∀ e : E(T),
        (∏ x ∈ vertFinsetOf T e.1, branchEval T w lam e.1 x.1) =
          edgeRatioFactor w (lam e) e.1 *
            tildeMuEval (T.induce (V(T) \ e.1)) w
              (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) := fun e ↦ by
      have hrec := tildeMuEval_eq_deleteEdge_sub (Set.toFinite V(T)) w lam e.2
        (hT.hasNonemptyEdges e.1 e.2)
      rw [hzero, tildeMuEval_deleteEdge_eq_prod_branchSubhypergraph hT w lam e.2] at hrec
      exact sub_eq_zero.mp hrec.symm
    let B : Matrix V(T) E(T) R := fun v e ↦
      if v.1 ∈ e.1 then branchEval T w lam e.1 v.1 / punctBranchEval T w lam e.1 v.1 else 0
    refine isSeqNormal_iff.mpr
      ⟨B, isSeqNormalWith_iff_finset.mpr ⟨hlam, isWeightedIncidenceMatrix_iff.mpr fun v e ↦ ?_,
        fun v ↦ ?_, fun e ↦ ?_⟩⟩
    · by_cases hve : v.1 ∈ e.1
      · simp only [B, ite_eq_left_iff.mpr fun h ↦ (h hve).elim]
        exact ⟨fun _ ↦ hve, fun _ ↦ div_ne_zero (hbr e v hve) (hpunct_nz e v hve)⟩
      · simp only [B, ite_eq_right_iff.mpr fun h ↦ (hve h).elim, ne_eq, not_true_eq_false, hve]
    · have hterm : ∀ g ∈ (incEdgesFinset T v.1).attach,
          B v ⟨g.1, (mem_incEdgesFinset.mp g.2).1⟩ =
            (edgeRatioFactor w (lam ⟨g.1, (mem_incEdgesFinset.mp g.2).1⟩) g.1 *
              tildeMuEval (T.induce (V(T) \ g.1)) w
                (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩)) / D v := by
        intro g _
        rcases mem_incEdgesFinset.mp g.2 with ⟨hgE, hvg⟩
        let gE : E(T) := ⟨g.1, hgE⟩
        change (if v.1 ∈ g.1 then branchEval T w lam g.1 v.1 / punctBranchEval T w lam g.1 v.1
          else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ (h hvg).elim, div_eq_div_iff (hpunct_nz gE v hvg) (hD_nz v),
          ← hD_split gE v hvg, ← mul_assoc,
          mul_prod_vertFinsetOf_sdiff_singleton (H := T) (v := v) hvg
            (fun x ↦ branchEval T w lam g.1 x.1),
          hdel_eq gE]
      have hv_rec := tildeMuEval_eq_induce_sdiff_singleton_sub_sum (H := T) w lam v.1
      rw [hzero] at hv_rec
      have hsum_eq :
          (∑ g ∈ (incEdgesFinset T v.1).attach,
            edgeRatioFactor w (lam ⟨g.1, (mem_incEdgesFinset.mp g.2).1⟩) g.1 *
              tildeMuEval (T.induce (V(T) \ g.1)) w
                (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩)) = D v :=
        (sub_eq_zero.mp hv_rec.symm).symm
      rw [Finset.sum_congr rfl hterm]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [hsum_eq, div_self (hD_nz v)]
    · rw [← edgeRatioFactor_eq_prod_vertFinsetOf w (lam e)
        (T.subset_vertexSet_of_mem_edgeSet e.2)]
      have hlhs : (∏ v ∈ vertFinsetOf T e.1, B v e) =
          (∏ v ∈ vertFinsetOf T e.1, branchEval T w lam e.1 v.1) /
            ∏ v ∈ vertFinsetOf T e.1, punctBranchEval T w lam e.1 v.1 := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun v hv ↦ by
          simp only [B, ite_eq_left_iff.mpr fun h ↦ (h (mem_vertFinsetOf.mp hv)).elim]
      have hden_eq :
          tildeMuEval (T.induce (V(T) \ e.1)) w
              (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) =
            ∏ v ∈ vertFinsetOf T e.1, punctBranchEval T w lam e.1 v.1 :=
        tildeMuEval_induce_sdiff_edge_eq_prod_branchSubhypergraph hT w lam e.2
      have hden_nz : (∏ v ∈ vertFinsetOf T e.1, punctBranchEval T w lam e.1 v.1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v hv ↦ hpunct_nz e v (mem_vertFinsetOf.mp hv)
      rw [hlhs, hdel_eq e, hden_eq, mul_div_cancel_right₀ _ hden_nz]

/-- **Sharp characterization of `λ`-normality on hypertrees**: for a finite weighted hypertree
`(T, w)` and a scalar `lam : R` avoiding all vertex weights on `V(T)`, `(T, w)` is `λ`-normal if
and only if `tildeMuEval T w (fun _ ↦ lam) = 0` and all rooted branch evaluations
`tildeMuEval (branchSubhypergraph T e.1 v.1) w (fun _ ↦ lam)` for `v.1 ∈ e.1` are nonzero. -/
theorem isLambdaNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero
    {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) :
    IsLambdaNormal T w lam ↔
      tildeMuEval T w (fun _ ↦ lam) = 0 ∧
        ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
          tildeMuEval (branchSubhypergraph T e.1 v.1) w (fun _ ↦ lam) ≠ 0 := by
  have heq : IsLambdaNormal T w lam ↔ IsSeqNormal T w (fun _ ↦ lam) := by
    rw [isLambdaNormal_iff, isSeqNormal_iff]
    exact exists_congr fun _ ↦ isLambdaNormalWith_iff
  rw [heq]
  exact isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero hT w
    (fun _ v _ ↦ hlam v.1 v.2)

end BranchRatiosAndNormality

section SubhypertreeNormalityExtraction
variable {V R : Type*} [Field R]

/-- On a vertex-finite hypergraph `G` with nonempty hyperedges, if `tildeMuEval G w lam = 0`, then
some connected component `C ∈ G.components` satisfies `tildeMuEval (G.induce C) w ... = 0`. -/
theorem exists_mem_components_tildeMuEval_eq_zero {G : Hypergraph V} (hV : V(G).Finite)
    (hne : G.HasNonemptyEdges) {w : Weighting V R} {lam : E(G) → R}
    (hzero : tildeMuEval G w lam = 0) :
    ∃ C ∈ G.components,
      tildeMuEval (G.induce C) w (fun e ↦ lam ⟨e.1, (mem_induce_edgeSet_iff.mp e.2).1⟩) = 0 := by
  classical
  let s : Finset (Set V) := (G.finite_components hV).toFinset
  have hdisj : ∀ C₁ ∈ s, ∀ C₂ ∈ s, C₁ ≠ C₂ → Disjoint V(G.induce C₁) V(G.induce C₂) := by
    intro C₁ hC₁ C₂ hC₂ h12
    refine (G.pairwiseDisjoint_components ((G.finite_components hV).mem_toFinset.mp hC₁)
      ((G.finite_components hV).mem_toFinset.mp hC₂) h12).mono ?_ ?_ <;>
      (rw [induce_vertexSet]; exact Set.inter_subset_right)
  have hcov : E(G) = ⋃ C ∈ s, E(G.induce C) := by
    ext e
    simp only [Set.mem_iUnion, mem_induce_edgeSet_iff]
    refine ⟨fun he ↦ ?_, fun ⟨_, _, he, _⟩ ↦ he⟩
    obtain ⟨x, hxe⟩ := hne e he
    have hxC : G.componentOf x ∈ s :=
      (G.finite_components hV).mem_toFinset.mpr
        (G.componentOf_mem_components (G.mem_vertexSet_of_mem_edgeSet he hxe))
    exact ⟨G.componentOf x, hxC, he, G.subset_componentOf_of_mem_edgeSet he hxe⟩
  have hprod := tildeMuEval_eq_prod_of_disjoint hV w lam s (fun C ↦ G.induce C)
    (fun C ↦ G.isSubhypergraph_induce C) hdisj hcov
  rw [hzero] at hprod
  obtain ⟨C, hCs, hC0⟩ := Finset.prod_eq_zero_iff.mp hprod.symm
  exact ⟨C, (G.finite_components hV).mem_toFinset.mp hCs, hC0⟩

/-- **Unconditional subhypertree `{λ_e}`-normality extraction**: if `(T, w)` is a finite weighted
hypertree, `lam e ≠ w.vertex v.1` for `v.1 ∈ e.1`, and `tildeMuEval T w lam = 0`, then `T`
contains a subhypertree `T'` such that `(T', w)` is `{λ_e}`-normal for the restricted sequence. -/
theorem exists_isSubhypertree_isSeqNormal_of_tildeMuEval_eq_zero
    {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) {lam : E(T) → R}
    (hlam : ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 → lam e ≠ w.vertex v.1)
    (hzero : tildeMuEval T w lam = 0) :
    ∃ (T' : Hypergraph V) (hsub : IsSubhypertree T' T),
      IsSeqNormal T' w
        (fun e ↦ lam ⟨e.1, (isSubhypergraph_iff.mp hsub.isSubhypergraph).2 e.2⟩) := by
  classical
  suffices hmain : ∀ (n : ℕ) (G : Hypergraph V) [Finite V(G)] (hG : G.IsHypertree)
      (lamG : E(G) → R),
      (∀ (e : E(G)) (v : V(G)), v.1 ∈ e.1 → lamG e ≠ w.vertex v.1) →
      tildeMuEval G w lamG = 0 → G.size = n →
      ∃ (T' : Hypergraph V) (hsub : IsSubhypertree T' G),
        IsSeqNormal T' w
          (fun e ↦ lamG ⟨e.1, (isSubhypergraph_iff.mp hsub.isSubhypergraph).2 e.2⟩) from
    hmain T.size T hT lam hlam hzero rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hG lamG hlamG hzeroG hsize
    by_cases hall : ∀ (e : E(G)) (v : V(G)), v.1 ∈ e.1 →
        tildeMuEval (branchSubhypergraph G e.1 v.1) w
          (fun f ↦ lamG ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) ≠ 0
    · exact ⟨G, IsSubhypertree.refl hG,
        (isSeqNormal_iff_tildeMuEval_eq_zero_and_branchSubhypergraph_ne_zero hG w hlamG).mpr
          ⟨hzeroG, hall⟩⟩
    · push Not at hall
      obtain ⟨e, v, hve, hbr_zero⟩ := hall
      let G₁ := branchSubhypergraph G e.1 v.1
      have hsub₁ : IsSubhypertree G₁ G := isSubhypertree_iff.mpr
        ⟨isSubhypergraph_branchSubhypergraph G e.1 v.1, isHypertree_branchSubhypergraph hG e.2 hve⟩
      have _ : Finite V(G₁) := (hsub₁.finite_vertexSet (Set.toFinite V(G))).to_subtype
      have hsize₁ : G₁.size < n := hsize ▸ size_branchSubhypergraph_lt (Set.toFinite V(G)) e.2 v.1
      let lam₁ : E(G₁) → R := fun f ↦ lamG ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩
      have hlam₁ : ∀ (f : E(G₁)) (u : V(G₁)), u.1 ∈ f.1 → lam₁ f ≠ w.vertex u.1 := fun f u huf ↦
        hlamG ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩
          ⟨u.1, (isSubhypergraph_iff.mp hsub₁.isSubhypergraph).1 u.2⟩ huf
      obtain ⟨T', hsub', hnorm'⟩ :=
        ih G₁.size hsize₁ G₁ hsub₁.isHypertree lam₁ hlam₁ hbr_zero rfl
      exact ⟨T', hsub'.trans hsub₁, hnorm'⟩

/-- **Unconditional subhypertree `λ`-normality extraction from `tildeMuEval`**: if `(T, w)` is a
finite weighted hypertree, `lam` avoids all vertex weights on `V(T)`, and
`tildeMuEval T w (fun _ ↦ lam) = 0`, then `T` contains a subhypertree `T'` such that `(T', w)` is
`λ`-normal. -/
theorem exists_isSubhypertree_isLambdaNormal_of_tildeMuEval_eq_zero
    {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) (hzero : tildeMuEval T w (fun _ ↦ lam) = 0) :
    ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ IsLambdaNormal T' w lam := by
  obtain ⟨T', hsub, hn⟩ := exists_isSubhypertree_isSeqNormal_of_tildeMuEval_eq_zero hT w
    (fun _ v _ ↦ hlam v.1 v.2) hzero
  obtain ⟨B, hB⟩ := isSeqNormal_iff.mp hn
  exact ⟨T', hsub, isLambdaNormal_iff.mpr ⟨B, isLambdaNormalWith_iff.mpr hB⟩⟩

/-- **Unconditional subhypertree `λ`-normality extraction from `weightedMatchingPoly`**: if
`(T, w)` is a finite `k`-uniform weighted hypertree (allowing zero-weight hyperedges), `lam` avoids
all vertex weights on `V(T)`, and `lam` is a root of `weightedMatchingPoly T k w`, then `T`
contains a subhypertree `T'` such that `(T', w)` is `λ`-normal. -/
theorem exists_isSubhypertree_isLambdaNormal_of_isRoot_weightedMatchingPoly
    {T : Hypergraph V} [Finite V(T)] {k : ℕ} (hu : T.IsUniform k) (hT : T.IsHypertree)
    (w : Weighting V R) {lam : R} (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v)
    (hroot : (weightedMatchingPoly T k w).IsRoot lam) :
    ∃ T' : Hypergraph V, IsSubhypertree T' T ∧ IsLambdaNormal T' w lam := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : E(T) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      (hT.hasNonemptyEdges e he).ne_empty
        ((Set.ncard_eq_zero (hu.finite_of_mem he)).mp (hu.ncard_eq he))
    have h0 := (isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero (Set.toFinite V(T)) hu w lam
      hlam).mp hroot
    rw [tildeMuEval_of_edgeSet_eq_empty hemp] at h0
    exact (one_ne_zero h0).elim
  · let F := supportSubhypergraph T w
    have hVF : V(F).Finite := Set.toFinite V(T)
    have huF : F.IsUniform k := isUniform_supportSubhypergraph hu w
    have hrootF : (weightedMatchingPoly F k w).IsRoot lam := by
      rwa [weightedMatchingPoly_supportSubhypergraph (Set.toFinite V(T)) hk w]
    have hzeroF : tildeMuEval F w (fun _ ↦ lam) = 0 :=
      (isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero hVF huF w lam hlam).mp hrootF
    obtain ⟨C, hC, hzeroC⟩ :=
      exists_mem_components_tildeMuEval_eq_zero hVF (huF.hasNonemptyEdges hk) hzeroF
    obtain ⟨hsubC, -⟩ := isSubhypertree_induce_supportSubhypergraph hk hu hT w hC
    have _ : Finite V(F.induce C) := (hsubC.finite_vertexSet (Set.toFinite V(T))).to_subtype
    have hlamC : ∀ v ∈ V(F.induce C), lam ≠ w.vertex v :=
      fun v hv ↦ hlam v ((isSubhypergraph_iff.mp hsubC.isSubhypergraph).1 hv)
    obtain ⟨T', hsub', hnorm'⟩ :=
      exists_isSubhypertree_isLambdaNormal_of_tildeMuEval_eq_zero hsubC.isHypertree w hlamC hzeroC
    exact ⟨T', hsub'.trans hsubC, hnorm'⟩

end SubhypertreeNormalityExtraction

end Papers.arxiv_2203_15339
