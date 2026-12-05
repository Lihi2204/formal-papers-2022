module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.MCPAdjacency

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Suck–Fiorini Facets, Facet Adjacency, and Facet Graph of `P_MC^C`

Formalization of the facet characterization, facet count, facet adjacency (`PROP_MCP_facet_adj`),
complement matching structure, and facet-graph diameter (`SE_MCP_flows`) on the Multiple Choice
Polytope $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ from Jean-Paul Doignon and Kota Saito,
*Adjacencies on random ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».bmFacetFace`, `Papers.«arxiv-2207.06925».redInDeg_dloDigraph`,
  `Papers.«arxiv-2207.06925».redOutDeg_dloDigraph`: Block–Marschak zero faces and reduced degrees
  in $D_{\mathrm{LO}}^{\mathcal{C}}$.
- `Papers.«arxiv-2207.06925».isGoodArc_dloDigraph_iff`,
  `Papers.«arxiv-2207.06925».isPaperFacet_bmFacet_iff`,
  `Papers.«arxiv-2207.06925».isPaperFacet_bmFacet_of_card_eq_two`,
  `Papers.«arxiv-2207.06925».bmFacetFace_injective_of_isGood`,
  `Papers.«arxiv-2207.06925».existsUnique_choicePair_of_isPaperFacet_mcp`,
  `Papers.«arxiv-2207.06925».card_facets_mcp`: Suck–Fiorini facet characterization and count.
- `Papers.«arxiv-2207.06925».prop_MCP_facet_adj`,
  `Papers.«arxiv-2207.06925».facetGraph_mcp_compl_matching_and_diam`,
  `Papers.«arxiv-2207.06925».facetGraph_mcp_eq_top_of_le_three`: facet adjacency on
  $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$, matching complement of `|C| * (|C| - 1)` edges,
  and facet-graph diameter `2` for `4 ≤ |C|` (completeness for `|C| ≤ 3`).

## Source correspondence

- `SE_MCP_flows` (facets and facet graph): `bmFacetFace`, `isGoodArc_dloDigraph_iff`,
  `isPaperFacet_bmFacet_iff`, `card_facets_mcp`, `prop_MCP_facet_adj`,
  `facetGraph_mcp_compl_matching_and_diam`, `facetGraph_mcp_eq_top_of_le_three`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Local facet-transfer and diameter helpers -/

section FacetTransfer

private lemma linearEquiv_isPaperFacet_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (P F : Set E₁) :
    IsPaperFacet (e '' P) (e '' F) ↔ IsPaperFacet P F := by
  have _ : FiniteDimensional ℝ E₂ := Module.Finite.equiv e
  have hf : Convex.IsFace (e '' P) (e '' F) ↔ Convex.IsFace P F :=
    Convex.isFace_image_affineEquiv_iff e.toAffineEquiv P F
  simp only [isPaperFacet_def, e.injective.image_injective.ne_iff]
  constructor
  · intro ⟨h1, h2, hmax⟩; refine ⟨hf.mp h1, h2, fun G hG hGP hFG ↦ ?_⟩
    have hG' : Convex.IsFace (e '' P) (e '' G) :=
      (Convex.isFace_image_affineEquiv_iff e.toAffineEquiv P G).mpr hG
    have hGP' : e '' G ≠ e '' P := fun h ↦ hGP (e.injective.image_injective h)
    exact e.injective.image_injective (hmax (e '' G) hG' hGP' (Set.image_mono hFG))
  · intro ⟨h1, h2, hmax⟩; refine ⟨hf.mpr h1, h2, fun G hG hGP hFG ↦ ?_⟩
    have hGe : G = e '' (e.symm '' G) := by
      ext z; exact ⟨fun hz ↦ ⟨e.symm z, ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by simpa [← h] using hw⟩
    rw [hGe] at hG hGP hFG ⊢
    have hG' := (Convex.isFace_image_affineEquiv_iff e.toAffineEquiv P (e.symm '' G)).mp hG
    have hGP' : e.symm '' G ≠ P := fun h ↦ hGP (by rw [h])
    have hFG' : F ⊆ e.symm '' G := fun x hx ↦ e.injective.mem_set_image.mp (hFG ⟨x, hx, rfl⟩)
    rw [hmax (e.symm '' G) hG' hGP' hFG']

private lemma signedAffineDim_image_linearEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (S : Set E₁) :
    signedAffineDim (e '' S) = signedAffineDim S := by
  by_cases hS : S.Nonempty
  · rw [signedAffineDim_nonempty (hS.image _), signedAffineDim_nonempty hS,
      show (e '' S) = e.toAffineEquiv '' S from rfl, Convex.affineDim_image_affineEquiv]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, signedAffineDim_empty,
      signedAffineDim_empty]

private lemma linearEquiv_isAdjacentFacets_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (e : E₁ ≃ₗ[ℝ] E₂) (P F G : Set E₁) :
    IsAdjacentFacets (e '' P) (e '' F) (e '' G) ↔ IsAdjacentFacets P F G := by
  rw [isAdjacentFacets_def, isAdjacentFacets_def, linearEquiv_isPaperFacet_iff,
    linearEquiv_isPaperFacet_iff, e.injective.image_injective.ne_iff,
    ← Set.image_inter e.injective, signedAffineDim_image_linearEquiv,
    signedAffineDim_image_linearEquiv]

private lemma simpleGraph_diam_eq_two {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v)
    (hpair : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) : G.diam = 2 := by
  have hed : ∀ u v : V, G.edist u v ≤ 2 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · obtain ⟨w, huw, hwv⟩ := hle u v huv hadj
        calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
          _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr huw, SimpleGraph.edist_eq_one_iff_adj.mpr hwv]
          _ = 2 := rfl
  have hediam_le : G.ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hed
  have hne_top : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hediam_le
  obtain ⟨u, v, huv, hnadj⟩ := hpair
  have h2_le : (2 : ℕ∞) ≤ G.edist u v := by
    by_contra hlt; push Not at hlt
    have hle1 : G.edist u v ≤ 1 := Order.le_of_lt_add_one hlt
    rcases (SimpleGraph.edist_le_one_iff_adj_or_eq).mp hle1 with hadj | heq
    · exact hnadj hadj
    · exact huv heq
  have hge2 : 2 ≤ G.diam := by
    have := ENat.toNat_le_toNat (h2_le.trans SimpleGraph.edist_le_ediam) hne_top
    simpa [SimpleGraph.diam] using this
  have hle2 : G.diam ≤ 2 := by
    have := ENat.toNat_le_toNat hediam_le (by decide)
    simpa [SimpleGraph.diam] using this
  exact Nat.le_antisymm hle2 hge2

end FacetTransfer

/-! ### Suck–Fiorini facets, facet adjacency, and facet graph of `P_MC^C` (`SE_MCP_flows`) -/

section FacetsAndFacetAdjacency

/-- The face `{p ∈ mcp C | qCoord C p e = 0}` defined by a Block–Marschak inequality. -/
def bmFacetFace (C : Type*) [Fintype C] [DecidableEq C] (e : ChoicePair C) :
    Set (ChoicePair C → ℝ) := {p ∈ mcp C | qCoord C p e = 0}

/-- Unfolding lemma for `bmFacetFace`. -/
lemma bmFacetFace_def (C : Type*) [Fintype C] [DecidableEq C] (e : ChoicePair C) :
    bmFacetFace C e = {p ∈ mcp C | qCoord C p e = 0} := rfl

/-- Membership characterization for `bmFacetFace`. -/
@[simp, grind =] theorem mem_bmFacetFace_iff {C : Type*} [Fintype C] [DecidableEq C]
    {e : ChoicePair C} {p : ChoicePair C → ℝ} :
    p ∈ bmFacetFace C e ↔ p ∈ mcp C ∧ qCoord C p e = 0 := Iff.rfl

private lemma rhoLinearEquiv_image_bmFacetFace {C : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C] (e : ChoicePair C) :
    rhoLinearEquiv C '' bmFacetFace C e =
      arcZeroFace (dloDigraph C) ∅ Finset.univ (dloArc C e.1.2 e.2) := by
  ext r
  simp only [Set.mem_image, rhoLinearEquiv_apply, mem_bmFacetFace_iff, mem_arcZeroFace_iff]
  constructor
  · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
    refine ⟨rhoMap_image_mcp C ▸ ⟨p, hp, rfl⟩, ?_⟩
    rw [rhoMap_apply, show (⟨(dloArcElem (dloArc C e.1.2 e.2),
        (dloArc C e.1.2 e.2).1.2), dloArcElem_mem _⟩ : ChoicePair C) = e from
      Subtype.ext (Prod.ext (dloArcElem_dloArc _ _) rfl)]
    exact hq
  · rintro ⟨hr, hr0⟩
    have hr' : r ∈ rhoMap C '' mcp C := by rwa [rhoMap_image_mcp C]
    obtain ⟨p, hp, rfl⟩ := hr'
    refine ⟨p, ⟨hp, ?_⟩, rfl⟩
    rw [rhoMap_apply, show (⟨(dloArcElem (dloArc C e.1.2 e.2),
        (dloArc C e.1.2 e.2).1.2), dloArcElem_mem _⟩ : ChoicePair C) = e from
      Subtype.ext (Prod.ext (dloArcElem_dloArc _ _) rfl)] at hr0
    exact hr0

/-- In `dloDigraph C`, the reduced in-degree of a subset `T` equals `T.card`. -/
theorem redInDeg_dloDigraph {C : Type*} [Fintype C] [Nonempty C] (T : Finset C) :
    redInDeg (dloDigraph C) ∅ Finset.univ T = T.card := by
  classical
  let S := Finset.univ.filter (fun a : Arc (dloDigraph C) ↦ a.1.2 = T)
  have heq : {a : Arc (dloDigraph C) | a ∈ redArcs (dloDigraph C) ∅ Finset.univ ∧ a.1.2 = T} =
      (S : Set (Arc (dloDigraph C))) := by
    ext a; simp [S, redArcs_dloDigraph_eq_univ C]
  rw [redInDeg_def, heq, Set.ncard_coe_finset]
  refine Finset.card_bij (fun a _ ↦ dloArcElem a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact ha.2 ▸ dloArcElem_mem a
  · intro a₁ ha₁ a₂ ha₂ he
    rw [Finset.mem_filter] at ha₁ ha₂
    have heq2 : a₁.1.2 = a₂.1.2 := ha₁.2.trans ha₂.2.symm
    have h1 := dloArc_fst_eq a₁
    have h2 := dloArc_fst_eq a₂
    exact Subtype.ext (Prod.ext (by rw [h1, h2, he, heq2]) heq2)
  · intro i hi
    exact ⟨dloArc C T hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      dloArcElem_dloArc T hi⟩

/-- In `dloDigraph C`, the reduced out-degree of a subset `T` equals `|C| - T.card`. -/
theorem redOutDeg_dloDigraph {C : Type*} [Fintype C] [Nonempty C] (T : Finset C) :
    redOutDeg (dloDigraph C) ∅ Finset.univ T = Fintype.card C - T.card := by
  classical
  let S := Finset.univ.filter (fun a : Arc (dloDigraph C) ↦ a.1.1 = T)
  have heq : {a : Arc (dloDigraph C) | a ∈ redArcs (dloDigraph C) ∅ Finset.univ ∧ a.1.1 = T} =
      (S : Set (Arc (dloDigraph C))) := by
    ext a; simp [S, redArcs_dloDigraph_eq_univ C]
  rw [redOutDeg_def, heq, Set.ncard_coe_finset, ← Finset.card_univ,
    ← Finset.card_sdiff_of_subset (Finset.subset_univ T)]
  refine Finset.card_bij (fun a _ ↦ dloArcElem a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (dloArcElem_mem_sdiff a)).2 (ha.2 ▸ hi)
  · intro a₁ ha₁ a₂ ha₂ he
    rw [Finset.mem_filter] at ha₁ ha₂
    have hs₁ : a₁.1.2 = insert (dloArcElem a₁) T := by
      have h := dloArc_fst_eq a₁; rw [ha₁.2] at h
      ext x; simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hx' : x = dloArcElem a₁
        · exact Or.inl hx'
        · exact Or.inr (by
            rw [h]; exact Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hx'⟩)
      · rintro (rfl | hxT)
        · exact dloArcElem_mem a₁
        · exact ((dloDigraph_adj C _ _).mp a₁.2).1.1 (ha₁.2 ▸ hxT)
    have hs₂ : a₂.1.2 = insert (dloArcElem a₂) T := by
      have h := dloArc_fst_eq a₂; rw [ha₂.2] at h
      ext x; simp only [Finset.mem_insert]
      constructor
      · intro hx
        by_cases hx' : x = dloArcElem a₂
        · exact Or.inl hx'
        · exact Or.inr (by
            rw [h]; exact Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hx'⟩)
      · rintro (rfl | hxT)
        · exact dloArcElem_mem a₂
        · exact ((dloDigraph_adj C _ _).mp a₂.2).1.1 (ha₂.2 ▸ hxT)
    exact Subtype.ext (Prod.ext (ha₁.2.trans ha₂.2.symm) (by rw [hs₁, hs₂, he]))
  · intro i hi
    obtain ⟨_, hiT⟩ := Finset.mem_sdiff.mp hi
    let a := dloArc C (insert i T) (Finset.mem_insert_self i T)
    have ha1 : a.1.1 = T := by
      change (insert i T) \ {i} = T
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxi⟩ ↦ hx.resolve_left hxi, fun hx ↦ ⟨Or.inr hx, fun h ↦ hiT (h ▸ hx)⟩⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩,
      dloArcElem_dloArc (insert i T) (Finset.mem_insert_self i T)⟩

private lemma corridorOf_dloArc_eq_singleton {C : Type*} [Fintype C]
    (hn : 3 ≤ Fintype.card C) (a : Arc (dloDigraph C)) :
    corridorOf (dloDigraph C) ∅ Finset.univ a = {a} ∧
      corridorInit (dloDigraph C) ∅ Finset.univ a = a.1.1 ∧
      corridorTerm (dloDigraph C) ∅ Finset.univ a = a.1.2 := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hc := corridorOf_spec (dloDigraph_isAcyclic C)
    (redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ a)
  obtain ⟨p, hp_pos, _, hp_eq, _, hint, _, _⟩ := hc.1
  generalize hu₁ : corridorInit (dloDigraph C) ∅ Finset.univ a = u₁ at p hint
  generalize huₘ : corridorTerm (dloDigraph C) ∅ Finset.univ a = uₘ at p hint
  cases p with
  | nil => simp at hp_pos
  | @cons w _ q e =>
    cases q with
    | nil =>
      have hset : corridorOf (dloDigraph C) ∅ Finset.univ a = {⟨(u₁, uₘ), e.down⟩} := by
        rw [hp_eq, arcSetOfWalk_cons, arcSetOfWalk_nil]
        ext b; simp
      have ha_eq : a = ⟨(u₁, uₘ), e.down⟩ := by simpa [hset] using hc.2
      rw [← ha_eq] at hset
      exact ⟨hset, (congrArg (fun x : Arc (dloDigraph C) ↦ x.1.1) ha_eq).symm,
        (congrArg (fun x : Arc (dloDigraph C) ↦ x.1.2) ha_eq).symm⟩
    | @cons w0 _ q0 e0 =>
      exfalso
      have hw_ne1 : w ≠ u₁ := fun h ↦ by
        subst h
        have hlen := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
          (dloDigraph_isAcyclic C) w (ArrowWalk.cons q0 e0)
        change ArrowWalk.length q0 + 1 = 0 at hlen; omega
      have hw_ne2 : w ≠ uₘ :=
        (dloDigraph_isAcyclic C).isLoopless.ne_of_adj e.down
      have hdeg := hint w (by
        rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.concat_eq_append]
        simp) hw_ne1 hw_ne2
      rw [redInDeg_dloDigraph, redOutDeg_dloDigraph] at hdeg
      have hle : w.card ≤ Fintype.card C := Finset.card_le_univ w
      omega

private lemma exists_two_stPaths_dloDigraph {C : Type*} [Fintype C]
    (hn : 2 ≤ Fintype.card C) :
    ∃ P Q : Set (Arc (dloDigraph C)),
      IsSTPath (dloDigraph C) ∅ Finset.univ P ∧
      IsSTPath (dloDigraph C) ∅ Finset.univ Q ∧ P ≠ Q := by
  classical
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  let La : LinearOrdering C :=
    (exists_linearOrdering_endingSet ({a} : Finset C) (Finset.mem_singleton_self a)).choose
  let Lb : LinearOrdering C :=
    (exists_linearOrdering_endingSet ({b} : Finset C) (Finset.mem_singleton_self b)).choose
  have hLa : La.endingSet a = {a} :=
    (exists_linearOrdering_endingSet ({a} : Finset C) (Finset.mem_singleton_self a)).choose_spec
  have hLb : Lb.endingSet b = {b} :=
    (exists_linearOrdering_endingSet ({b} : Finset C) (Finset.mem_singleton_self b)).choose_spec
  have hne : La ≠ Lb := fun h ↦ by
    rcases Lb.ge_total a b with h2 | h2
    · have hm : b ∈ Lb.endingSet a := (LinearOrdering.mem_endingSet_iff Lb a b).mpr h2
      rw [← h, hLa, Finset.mem_singleton] at hm; exact hab hm.symm
    · have hm : a ∈ Lb.endingSet b := (LinearOrdering.mem_endingSet_iff Lb b a).mpr h2
      rw [hLb, Finset.mem_singleton] at hm; exact hab hm
  exact ⟨endingSetPath C La, endingSetPath C Lb, isSTPath_endingSetPath La,
    isSTPath_endingSetPath Lb, fun h ↦ hne (endingSetPath_injective C h)⟩

/-- For `3 ≤ |C|`, an arc `(T \\ {i}, T)` of `dloDigraph C` is good iff `2 ≤ T.card ≤ |C| - 1`. -/
theorem isGoodArc_dloDigraph_iff {C : Type*} [Fintype C] [DecidableEq C]
    (hn : 3 ≤ Fintype.card C) (T : Finset C) {i : C} (hi : i ∈ T) :
    IsGoodArc (dloDigraph C) ∅ Finset.univ (dloArc C T hi) ↔
      2 ≤ T.card ∧ T.card ≤ Fintype.card C - 1 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hred : dloArc C T hi ∈ redArcs (dloDigraph C) ∅ Finset.univ :=
    redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ _
  rw [isGoodArc_iff (dloDigraph_isAcyclic C) hred]
  obtain ⟨_, hinit, hterm⟩ := corridorOf_dloArc_eq_singleton hn (dloArc C T hi)
  rw [hinit, hterm, redOutDeg_dloDigraph, redInDeg_dloDigraph]
  have h1 : (dloArc C T hi).1.1 = T \ {i} := rfl
  have h2 : (dloArc C T hi).1.2 = T := rfl
  rw [h1, h2, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi),
    Finset.card_singleton]
  have hle : T.card ≤ Fintype.card C := Finset.card_le_univ T
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

/-- **Suck–Fiorini facet characterization** (`isPaperFacet_bmFacet_iff`): for `3 ≤ |C|`, the
Block–Marschak inequality `q(i, T) ≥ 0` defines a facet of `mcp C` iff `2 ≤ T.card ≤ |C| - 1`. -/
theorem isPaperFacet_bmFacet_iff {C : Type*} [Fintype C] [DecidableEq C]
    (hn : 3 ≤ Fintype.card C) (e : ChoicePair C) :
    IsPaperFacet (mcp C) (bmFacetFace C e) ↔
      2 ≤ e.1.2.card ∧ e.1.2.card ≤ Fintype.card C - 1 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  rw [← linearEquiv_isPaperFacet_iff (rhoLinearEquiv C) (mcp C) (bmFacetFace C e),
    show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
    rhoMap_image_mcp C, rhoLinearEquiv_image_bmFacetFace, prop_FDI (dloDigraph_isAcyclic C)]
  have hnot1 : ¬ ∃! P : Set (Arc (dloDigraph C)), IsSTPath (dloDigraph C) ∅ Finset.univ P := by
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_stPaths_dloDigraph (C := C) (by omega)
    rintro ⟨R, _, hR⟩; exact hPQ ((hR P hP).trans (hR Q hQ).symm)
  have hred : dloArc C e.1.2 e.2 ∈ redArcs (dloDigraph C) ∅ Finset.univ :=
    redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ _
  simp only [hred, hnot1, false_or, true_and]
  exact isGoodArc_dloDigraph_iff hn e.1.2 e.2

/-- When `|C| = 2`, every Block–Marschak inequality `q(i, T) ≥ 0` defines a facet of `mcp C`. -/
theorem isPaperFacet_bmFacet_of_card_eq_two {C : Type*} [Fintype C] [DecidableEq C]
    (hn : Fintype.card C = 2) (e : ChoicePair C) :
    IsPaperFacet (mcp C) (bmFacetFace C e) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  rw [← linearEquiv_isPaperFacet_iff (rhoLinearEquiv C) (mcp C) (bmFacetFace C e),
    show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
    rhoMap_image_mcp C, rhoLinearEquiv_image_bmFacetFace, prop_FDI (dloDigraph_isAcyclic C)]
  have hred : dloArc C e.1.2 e.2 ∈ redArcs (dloDigraph C) ∅ Finset.univ :=
    redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ _
  refine ⟨hred, Or.inr ?_⟩
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := exists_ne e.1.1
  have hc_univ : ({e.1.1, j} : Finset C) = Finset.univ := by
    apply Finset.eq_univ_of_card; rw [Finset.card_pair hj.symm, hn]
  have hsingle_or_univ : e.1.2 = {e.1.1} ∨ e.1.2 = Finset.univ := by
    have hcard_le : e.1.2.card ≤ 2 := hn ▸ Finset.card_le_univ e.1.2
    have hcard_pos : 1 ≤ e.1.2.card := Finset.card_pos.mpr ⟨e.1.1, e.2⟩
    by_cases h1 : e.1.2.card = 1
    · left; obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      have hke : k = e.1.1 := (Finset.mem_singleton.mp (hk ▸ e.2)).symm
      exact hk.trans (congrArg _ hke)
    · right; exact Finset.eq_univ_of_card _ (by omega)
  let x : C := if e.1.2 = {e.1.1} then e.1.1 else j
  have he1 : (dloDigraph C).Adj ∅ ({x} : Finset C) := by
    rw [dloDigraph_adj]; exact ⟨Finset.empty_ssubset.mpr ⟨x, Finset.mem_singleton_self x⟩, by simp⟩
  have he2 : (dloDigraph C).Adj ({x} : Finset C) Finset.univ := by
    rw [dloDigraph_adj]
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩, by simp [hn]⟩
    have := congrArg Finset.card h; simp [hn] at this
  let p : ArrowWalk (dloDigraph C).AdjHom ∅ (Finset.univ : Finset C) :=
    ((ArrowWalk.nil ∅).cons ⟨he1⟩).cons ⟨he2⟩
  have hC : IsCorridorBetween (dloDigraph C) ∅ Finset.univ ∅ Finset.univ (arcSetOfWalk p) := by
    refine ⟨p, by simp [p], (dloDigraph_isAcyclic C).isPath_arrowWalk p, rfl,
      fun b _ ↦ redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ b, fun v hv h0 hu ↦ ?_,
      Or.inr (by rw [redOutDeg_dloDigraph]; simp [hn]),
      Or.inl (by rw [redInDeg_dloDigraph]; simp [hn])⟩
    have hv' : v = ∅ ∨ v = {x} ∨ v = Finset.univ := by
      dsimp only [p] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
        List.concat_eq_append, List.concat_eq_append] at hv
      simpa [or_assoc] using hv
    rcases hv' with rfl | rfl | rfl
    · exact absurd rfl h0
    · rw [redInDeg_dloDigraph, redOutDeg_dloDigraph]; simp [hn]
    · exact absurd rfl hu
  have ha_mem : dloArc C e.1.2 e.2 ∈ arcSetOfWalk p := by
    dsimp only [p]; rw [arcSetOfWalk_cons, arcSetOfWalk_cons, arcSetOfWalk_nil, Set.mem_insert_iff,
      Set.mem_insert_iff]
    rcases hsingle_or_univ with h1 | h2
    · right; left; apply Subtype.ext; apply Prod.ext
      · change e.1.2 \ {e.1.1} = ∅; rw [h1, Finset.sdiff_self]
      · change e.1.2 = {x}; simp [x, h1]
    · left; apply Subtype.ext; apply Prod.ext
      · change e.1.2 \ {e.1.1} = {x}
        have hne : e.1.2 ≠ {e.1.1} := fun heq ↦ by
          rw [h2] at heq; have := congrArg Finset.card heq; simp [hn] at this
        rw [h2, ← hc_univ]; simp only [x, hne, ↓reduceIte]
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hy, hne'⟩ ↦ hy.resolve_left hne', fun hy ↦ ⟨Or.inr hy, hy ▸ hj⟩⟩
      · change e.1.2 = Finset.univ; exact h2
  exact ⟨arcSetOfWalk p, ⟨∅, Finset.univ, hC⟩, ha_mem, ∅, Finset.univ, hC,
    by rw [redOutDeg_dloDigraph]; simp [hn], by rw [redInDeg_dloDigraph]; simp [hn]⟩

/-- For `3 ≤ |C|`, distinct pairs `e₁ ≠ e₂` with `2 ≤ |T| ≤ |C| - 1` define distinct facets. -/
theorem bmFacetFace_injective_of_isGood {C : Type*} [Fintype C] [DecidableEq C]
    (hn : 3 ≤ Fintype.card C) {e₁ e₂ : ChoicePair C}
    (he₁ : 2 ≤ e₁.1.2.card ∧ e₁.1.2.card ≤ Fintype.card C - 1)
    (he₂ : 2 ≤ e₂.1.2.card ∧ e₂.1.2.card ≤ Fintype.card C - 1)
    (heq : bmFacetFace C e₁ = bmFacetFace C e₂) : e₁ = e₂ := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hF₁ := (isPaperFacet_bmFacet_iff hn e₁).mpr he₁
  have hF₂ := (isPaperFacet_bmFacet_iff hn e₂).mpr he₂
  rw [← linearEquiv_isPaperFacet_iff (rhoLinearEquiv C) (mcp C) (bmFacetFace C e₁),
    show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
    rhoMap_image_mcp C, rhoLinearEquiv_image_bmFacetFace] at hF₁
  rw [← linearEquiv_isPaperFacet_iff (rhoLinearEquiv C) (mcp C) (bmFacetFace C e₂),
    show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
    rhoMap_image_mcp C, rhoLinearEquiv_image_bmFacetFace] at hF₂
  have himg_eq : arcZeroFace (dloDigraph C) ∅ Finset.univ (dloArc C e₁.1.2 e₁.2) =
      arcZeroFace (dloDigraph C) ∅ Finset.univ (dloArc C e₂.1.2 e₂.2) := by
    rw [← rhoLinearEquiv_image_bmFacetFace, ← rhoLinearEquiv_image_bmFacetFace, heq]
  have hcorr := (lem_AequalB (dloDigraph_isAcyclic C)
    (redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ _)
    (redArcs_dloDigraph_eq_univ C ▸ Set.mem_univ _) hF₁ hF₂).mp himg_eq
  rw [(corridorOf_dloArc_eq_singleton hn _).1, (corridorOf_dloArc_eq_singleton hn _).1,
    Set.singleton_eq_singleton_iff] at hcorr
  have ha := congrArg (arcEquivChoicePair C) hcorr
  exact Subtype.ext (Prod.ext
    ((dloArcElem_dloArc e₁.1.2 e₁.2).symm.trans
      ((congrArg (fun x : ChoicePair C ↦ x.1.1) ha).trans (dloArcElem_dloArc e₂.1.2 e₂.2)))
    (congrArg (fun x : Arc (dloDigraph C) ↦ x.1.2) hcorr))

/-- Every facet of `mcp C` for `3 ≤ |C|` arises from a unique `ChoicePair C` with
`2 ≤ e.1.2.card ≤ |C| - 1`. -/
theorem existsUnique_choicePair_of_isPaperFacet_mcp {C : Type*} [Fintype C] [DecidableEq C]
    (hn : 3 ≤ Fintype.card C) {F : Set (ChoicePair C → ℝ)} (hF : IsPaperFacet (mcp C) F) :
    ∃! e : ChoicePair C, (2 ≤ e.1.2.card ∧ e.1.2.card ≤ Fintype.card C - 1) ∧
      F = bmFacetFace C e := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hF' : IsPaperFacet (flowPolytope (dloDigraph C) ∅ Finset.univ) (rhoLinearEquiv C '' F) := by
    rw [← rhoMap_image_mcp C, show rhoMap C '' mcp C = rhoLinearEquiv C '' mcp C from rfl,
      linearEquiv_isPaperFacet_iff]
    exact hF
  obtain ⟨a, _, ha_eq⟩ := exists_arc_eq_of_isPaperFacet_flowPolytope (dloDigraph_isAcyclic C) hF'
  let e : ChoicePair C := arcEquivChoicePair C a
  have ha_dlo : dloArc C e.1.2 e.2 = a := by
    apply (arcEquivChoicePair C).injective
    exact Subtype.ext (Prod.ext (dloArcElem_dloArc _ _) rfl)
  have hFe : F = bmFacetFace C e := (rhoLinearEquiv C).injective.image_injective (by
    rw [rhoLinearEquiv_image_bmFacetFace, ha_dlo, ha_eq])
  have he_bounds : 2 ≤ e.1.2.card ∧ e.1.2.card ≤ Fintype.card C - 1 :=
    (isPaperFacet_bmFacet_iff hn e).mp (hFe ▸ hF)
  exact ⟨e, ⟨he_bounds, hFe⟩, fun e' ⟨he', hFe'⟩ ↦
    bmFacetFace_injective_of_isGood hn he' he_bounds (hFe'.symm.trans hFe)⟩

/-- Number of facets of `mcp C` for `3 ≤ |C|`: `2 * |C| * (2 ^ (|C| - 2) - 1)`. -/
theorem card_facets_mcp {C : Type*} [Fintype C] [DecidableEq C] (hn : 3 ≤ Fintype.card C) :
    Nat.card {F : Set (ChoicePair C → ℝ) // IsPaperFacet (mcp C) F} =
      2 * Fintype.card C * (2 ^ (Fintype.card C - 2) - 1) := by
  classical
  have hcard_c (i : C) : Fintype.card {j : C // j ≠ i} = Fintype.card C - 1 := by
    have h1 : Fintype.card {x : C // x = i} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
    rw [Fintype.card_subtype_compl, h1]
  let GoodPair := {e : ChoicePair C // 2 ≤ e.1.2.card ∧ e.1.2.card ≤ Fintype.card C - 1}
  let e1 : {F : Set (ChoicePair C → ℝ) // IsPaperFacet (mcp C) F} ≃ GoodPair :=
    { toFun := fun F ↦ ⟨Classical.choose (existsUnique_choicePair_of_isPaperFacet_mcp hn F.2),
        (Classical.choose_spec (existsUnique_choicePair_of_isPaperFacet_mcp hn F.2)).1.1⟩
      invFun := fun e ↦ ⟨bmFacetFace C e.1, (isPaperFacet_bmFacet_iff hn e.1).mpr e.2⟩
      left_inv := fun F ↦ Subtype.ext
        (Classical.choose_spec (existsUnique_choicePair_of_isPaperFacet_mcp hn F.2)).1.2.symm
      right_inv := fun e ↦ Subtype.ext ((Classical.choose_spec
        (existsUnique_choicePair_of_isPaperFacet_mcp hn
          ((isPaperFacet_bmFacet_iff hn e.1).mpr e.2))).2 e.1 ⟨e.2, rfl⟩).symm }
  let Rest (i : C) := {T : Finset {j : C // j ≠ i} // T.Nonempty ∧ T ≠ Finset.univ}
  let e2 : GoodPair ≃ Σ i : C, Rest i :=
    { toFun := fun ⟨⟨⟨i, S⟩, hiS⟩, hc⟩ ↦ ⟨i, ⟨(S.erase i).subtype (· ≠ i), by
        have hc1 : 2 ≤ S.card := hc.1
        have hc2 : S.card ≤ Fintype.card C - 1 := hc.2
        have hs_pos : 0 < (S.erase i).card := by
          rw [Finset.card_erase_of_mem hiS]; exact Nat.sub_pos_of_lt hc1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hs_pos
        have hxi : x ≠ i := (Finset.mem_erase.mp hx).1
        refine ⟨⟨⟨x, hxi⟩, Finset.mem_subtype.mpr hx⟩, fun huniv ↦ ?_⟩
        have hsc : ((S.erase i).subtype (· ≠ i)).card =
            (Finset.univ : Finset {j : C // j ≠ i}).card := congrArg Finset.card huniv
        rw [Finset.card_univ, hcard_c i] at hsc
        have heq : ((S.erase i).subtype (· ≠ i)).card = (S.erase i).card := by
          refine Finset.card_bij (fun x _ ↦ x.1) (fun x hx ↦ Finset.mem_subtype.mp hx)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩,
              Finset.mem_subtype.mpr hy, rfl⟩)
        have hlt : S.card - 1 < S.card :=
          Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hc1) Nat.zero_lt_one
        rw [← Finset.card_erase_of_mem hiS, ← heq, hsc] at hlt
        exact Nat.not_lt_of_le hc2 hlt⟩⟩
      invFun := fun ⟨i, ⟨T, hTne, hTu⟩⟩ ↦ ⟨⟨(i, insert i (T.image Subtype.val)),
        Finset.mem_insert_self i _⟩, by
        have hi_not : i ∉ T.image Subtype.val := fun h ↦ by
          obtain ⟨⟨x, hx⟩, _, hxi⟩ := Finset.mem_image.mp h; exact hx hxi
        have hcard : (insert i (T.image Subtype.val)).card = T.card + 1 := by
          rw [Finset.card_insert_of_notMem hi_not,
            Finset.card_image_of_injective _ Subtype.val_injective]
        have hTpos : 1 ≤ T.card := Finset.card_pos.mpr hTne
        have hTlt : T.card < (Finset.univ : Finset {j : C // j ≠ i}).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTu⟩)
        rw [Finset.card_univ, hcard_c i] at hTlt
        change 2 ≤ (insert i (T.image Subtype.val)).card ∧
          (insert i (T.image Subtype.val)).card ≤ Fintype.card C - 1
        rw [hcard]; omega⟩
      left_inv := fun ⟨⟨⟨i, S⟩, hiS⟩, _⟩ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (by
        ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_subtype,
          Finset.mem_erase, Subtype.exists, exists_and_right, exists_eq_right]
        by_cases hxi : x = i
        · subst hxi; simp [hiS]
        · simp [hxi])))
      right_inv := fun ⟨i, ⟨T, _, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (by
        ext ⟨x, hxi⟩; simp [Finset.mem_subtype, Finset.mem_image, hxi]))) }
  have hrest_card (i : C) : Fintype.card (Rest i) = 2 * (2 ^ (Fintype.card C - 2) - 1) := by
    let all : Finset (Finset {j : C // j ≠ i}) := Finset.univ
    have hbij : Fintype.card (Rest i) = (all.erase ∅ |>.erase Finset.univ).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨T, hTne, hTu⟩ ↦ ⟨T, Finset.mem_erase.mpr ⟨hTu,
            Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hTne, Finset.mem_univ _⟩⟩⟩
          invFun := fun ⟨T, hT⟩ ↦ ⟨T, Finset.nonempty_iff_ne_empty.mpr
            (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1, (Finset.mem_erase.mp hT).1⟩
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hne : (∅ : Finset {j : C // j ≠ i}) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_empty, Finset.card_univ, hcard_c i] at hc
      omega
    have hmem1 : (Finset.univ : Finset {j : C // j ≠ i}) ∈ all.erase ∅ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    have hmem2 : (∅ : Finset {j : C // j ≠ i}) ∈ all := Finset.mem_univ _
    rw [hbij, Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem hmem2]
    have hall : all.card = 2 ^ (Fintype.card C - 1) := by
      rw [Finset.card_univ, Fintype.card_finset, hcard_c i]
    have hpow : 2 ^ (Fintype.card C - 1) = 2 * 2 ^ (Fintype.card C - 2) := by
      conv_lhs => rw [show Fintype.card C - 1 = Fintype.card C - 2 + 1 from by omega]
      rw [pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (Fintype.card C - 2) := Nat.one_le_two_pow
    omega
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [hrest_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- **Facet adjacency on the Multiple Choice Polytope** (`prop_MCP_facet_adj`): for `4 ≤ |C|` and
two distinct facets `F₁ = bmFacetFace C e₁`, `F₂ = bmFacetFace C e₂` (`e₁ ≠ e₂`), `F₁` and `F₂` are
adjacent iff they are neither a top pair `(C \\ {i'}, C \\ {i})` nor a bottom-`2` pair `({i, i'},
{i, i'})`. -/
theorem prop_MCP_facet_adj {C : Type*} [Fintype C] [DecidableEq C]
    (hn : 4 ≤ Fintype.card C) {e₁ e₂ : ChoicePair C} (hne : e₁ ≠ e₂)
    (he₁ : 2 ≤ e₁.1.2.card ∧ e₁.1.2.card ≤ Fintype.card C - 1)
    (he₂ : 2 ≤ e₂.1.2.card ∧ e₂.1.2.card ≤ Fintype.card C - 1) :
    IsAdjacentFacets (mcp C) (bmFacetFace C e₁) (bmFacetFace C e₂) ↔
      ¬ ((e₁.1.2 = Finset.univ \ {e₂.1.1} ∧ e₂.1.2 = Finset.univ \ {e₁.1.1}) ∨
        (e₁.1.2 = e₂.1.2 ∧ e₁.1.2 = {e₁.1.1, e₂.1.1})) := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let a₁ := dloArc C e₁.1.2 e₁.2; let a₂ := dloArc C e₂.1.2 e₂.2
  have ha₁ : IsGoodArc (dloDigraph C) ∅ Finset.univ a₁ :=
    (isGoodArc_dloDigraph_iff (by omega) e₁.1.2 e₁.2).mpr he₁
  have ha₂ : IsGoodArc (dloDigraph C) ∅ Finset.univ a₂ :=
    (isGoodArc_dloDigraph_iff (by omega) e₂.1.2 e₂.2).mpr he₂
  have hFne : bmFacetFace C e₁ ≠ bmFacetFace C e₂ := fun h ↦
    hne (bmFacetFace_injective_of_isGood (by omega) he₁ he₂ h)
  have hAne : arcZeroFace (dloDigraph C) ∅ Finset.univ a₁ ≠
      arcZeroFace (dloDigraph C) ∅ Finset.univ a₂ := fun h ↦ hFne <|
    (rhoLinearEquiv C).injective.image_injective (by
      rw [rhoLinearEquiv_image_bmFacetFace, rhoLinearEquiv_image_bmFacetFace]; exact h)
  rw [← linearEquiv_isAdjacentFacets_iff (rhoLinearEquiv C) (mcp C)
      (bmFacetFace C e₁) (bmFacetFace C e₂),
    show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
    rhoMap_image_mcp C, rhoLinearEquiv_image_bmFacetFace, rhoLinearEquiv_image_bmFacetFace]
  rw [← not_iff_not, not_not,
    pro_non_adjacency_of_facets (dloDigraph_isAcyclic C) ha₁ ha₂ hAne, isNonAdjFacetPair_def]
  obtain ⟨_, hi₁, ht₁⟩ := corridorOf_dloArc_eq_singleton (by omega) a₁
  obtain ⟨_, hi₂, ht₂⟩ := corridorOf_dloArc_eq_singleton (by omega) a₂
  rw [hi₁, hi₂, ht₁, ht₂, redOutDeg_dloDigraph, redInDeg_dloDigraph,
    redOutDeg_dloDigraph, redInDeg_dloDigraph]
  have ha₁_fst : a₁.1.1 = e₁.1.2 \ {e₁.1.1} := rfl
  have ha₂_fst : a₂.1.1 = e₂.1.2 \ {e₂.1.1} := rfl
  have ha₁_snd : a₁.1.2 = e₁.1.2 := rfl
  have ha₂_snd : a₂.1.2 = e₂.1.2 := rfl
  rw [ha₁_fst, ha₂_fst, ha₁_snd, ha₂_snd]
  constructor
  · rintro (⟨hsdiff, hdeg, _⟩ | ⟨hteq, hcard2, _⟩)
    · left
      have hcard_u : (e₁.1.2 \ {e₁.1.1}).card = Fintype.card C - 2 := by
        have hle : (e₁.1.2 \ {e₁.1.1}).card ≤ Fintype.card C := Finset.card_le_univ _
        omega
      have hc1 : e₁.1.2.card = Fintype.card C - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr e₁.2),
          Finset.card_singleton] at hcard_u
        have := he₁.1; have := he₁.2; omega
      have hc2 : e₂.1.2.card = Fintype.card C - 1 := by
        rw [hsdiff, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr e₂.2),
          Finset.card_singleton] at hcard_u
        have := he₂.1; have := he₂.2; omega
      have hii : e₁.1.1 ≠ e₂.1.1 := fun hii ↦ hne (Subtype.ext (Prod.ext hii (by
        have h1 := Finset.insert_sdiff_self_of_mem e₁.2
        have h2 := Finset.insert_sdiff_self_of_mem e₂.2
        rw [← h1, ← h2, hsdiff, hii])))
      have hsub1 : e₁.1.2 ⊆ Finset.univ \ {e₂.1.1} := fun x hx ↦ by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hx2 ↦ ?_⟩
        rw [Finset.mem_singleton] at hx2; subst hx2
        have hx1 : e₂.1.1 ∈ e₁.1.2 \ {e₁.1.1} := Finset.mem_sdiff.mpr
          ⟨hx, Finset.notMem_singleton.mpr hii.symm⟩
        rw [hsdiff] at hx1
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_singleton_self _)
      have hsub2 : e₂.1.2 ⊆ Finset.univ \ {e₁.1.1} := fun x hx ↦ by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hx1 ↦ ?_⟩
        rw [Finset.mem_singleton] at hx1; subst hx1
        have hx2 : e₁.1.1 ∈ e₂.1.2 \ {e₂.1.1} := Finset.mem_sdiff.mpr
          ⟨hx, Finset.notMem_singleton.mpr hii⟩
        rw [← hsdiff] at hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_singleton_self _)
      have hc_c1 : (Finset.univ \ ({e₂.1.1} : Finset C)).card = Fintype.card C - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_singleton]
      have hc_c2 : (Finset.univ \ ({e₁.1.1} : Finset C)).card = Fintype.card C - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_singleton]
      exact ⟨Finset.eq_of_subset_of_card_le hsub1 (by omega),
        Finset.eq_of_subset_of_card_le hsub2 (by omega)⟩
    · right
      have hii : e₁.1.1 ≠ e₂.1.1 := fun hii ↦ hne (Subtype.ext (Prod.ext hii hteq))
      refine ⟨hteq, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · exact Finset.insert_subset e₁.2 (Finset.singleton_subset_iff.mpr (hteq ▸ e₂.2))
      · rw [Finset.card_pair hii, hcard2]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      have hsdiff : e₁.1.2 \ {e₁.1.1} = e₂.1.2 \ {e₂.1.1} := by
        rw [h1, h2]; ext x; simp [Finset.mem_sdiff, Finset.mem_singleton]; tauto
      have hc1 : e₁.1.2.card = Fintype.card C - 1 := by
        rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_singleton]
      have hcard : (e₁.1.2 \ {e₁.1.1}).card = Fintype.card C - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr e₁.2),
          Finset.card_singleton, hc1]; omega
      exact ⟨hsdiff, by omega, Or.inl (by omega)⟩
    · right
      have hii : e₁.1.1 ≠ e₂.1.1 := fun hii ↦ hne (Subtype.ext (Prod.ext hii h1))
      have hc : e₁.1.2.card = 2 := by rw [h2, Finset.card_pair hii]
      exact ⟨h1, hc, Or.inl (by omega)⟩

/-- Structure and diameter of the facet graph of `mcp C` for `4 ≤ |C|`: the complement of
`facetGraph (mcp C)` is a matching of `|C| * (|C| - 1)` disjoint edges, and
`(facetGraph (mcp C)).diam = 2`. -/
theorem facetGraph_mcp_compl_matching_and_diam {C : Type*} [Fintype C] [DecidableEq C]
    (hn : 4 ≤ Fintype.card C) :
    (∀ F G H : {F : Set (ChoicePair C → ℝ) // IsPaperFacet (mcp C) F},
        (facetGraph (mcp C))ᶜ.Adj F G → (facetGraph (mcp C))ᶜ.Adj F H → G = H) ∧
      Nat.card ((facetGraph (mcp C))ᶜ.edgeSet) = Fintype.card C * (Fintype.card C - 1) ∧
      (facetGraph (mcp C)).diam = 2 := by
  classical
  let V := {F : Set (ChoicePair C → ℝ) // IsPaperFacet (mcp C) F}
  have hdeg1 : ∀ F G H : V, (facetGraph (mcp C))ᶜ.Adj F G →
      (facetGraph (mcp C))ᶜ.Adj F H → G = H := by
    intro F G H hFG hFH
    obtain ⟨hFG_ne, hFG_nadj⟩ := (SimpleGraph.compl_adj _ _ _).mp hFG
    obtain ⟨hFH_ne, hFH_nadj⟩ := (SimpleGraph.compl_adj _ _ _).mp hFH
    obtain ⟨eF, ⟨heF_b, heF_eq⟩, _⟩ := existsUnique_choicePair_of_isPaperFacet_mcp (by omega) F.2
    obtain ⟨eG, ⟨heG_b, heG_eq⟩, _⟩ := existsUnique_choicePair_of_isPaperFacet_mcp (by omega) G.2
    obtain ⟨eH, ⟨heH_b, heH_eq⟩, _⟩ := existsUnique_choicePair_of_isPaperFacet_mcp (by omega) H.2
    have hneFG : eF ≠ eG := fun h ↦ hFG_ne (Subtype.ext (heF_eq.trans (h ▸ heG_eq.symm)))
    have hneFH : eF ≠ eH := fun h ↦ hFH_ne (Subtype.ext (heF_eq.trans (h ▸ heH_eq.symm)))
    change ¬ IsAdjacentFacets (mcp C) F.1 G.1 at hFG_nadj
    change ¬ IsAdjacentFacets (mcp C) F.1 H.1 at hFH_nadj
    rw [heF_eq, heG_eq, prop_MCP_facet_adj hn hneFG heF_b heG_b, not_not] at hFG_nadj
    rw [heF_eq, heH_eq, prop_MCP_facet_adj hn hneFH heF_b heH_b, not_not] at hFH_nadj
    have heGH : eG = eH := by
      rcases hFG_nadj with ⟨hG1, hG2⟩ | ⟨hG1, hG2⟩ <;>
        rcases hFH_nadj with ⟨hH1, hH2⟩ | ⟨hH1, hH2⟩
      · have heq_s : (Finset.univ \ ({eG.1.1} : Finset C)) = Finset.univ \ {eH.1.1} :=
          hG1.symm.trans hH1
        have hi_eq : eG.1.1 = eH.1.1 := by_contra fun hne ↦ by
          have hm : eH.1.1 ∈ Finset.univ \ ({eG.1.1} : Finset C) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr (Ne.symm hne)⟩
          rw [heq_s] at hm
          exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self _)
        exact Subtype.ext (Prod.ext hi_eq (hG2.trans hH2.symm))
      · exfalso
        have hc1 : eF.1.2.card = Fintype.card C - 1 := by
          rw [hG1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_singleton]
        have hc2 : eF.1.2.card ≤ 2 := by rw [hH2]; exact Finset.card_le_two
        omega
      · exfalso
        have hc1 : eF.1.2.card = Fintype.card C - 1 := by
          rw [hH1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_singleton]
        have hc2 : eF.1.2.card ≤ 2 := by rw [hG2]; exact Finset.card_le_two
        omega
      · have heq_p : ({eF.1.1, eG.1.1} : Finset C) = {eF.1.1, eH.1.1} := hG2.symm.trans hH2
        have hiiG : eF.1.1 ≠ eG.1.1 := fun h ↦ hneFG (Subtype.ext (Prod.ext h hG1))
        have hi_eq : eG.1.1 = eH.1.1 := by
          have hm : eG.1.1 ∈ ({eF.1.1, eH.1.1} : Finset C) :=
            heq_p ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hm with h | h
          · exact absurd h.symm hiiG
          · exact Finset.mem_singleton.mp h
        exact Subtype.ext (Prod.ext hi_eq (hG1.symm.trans hH1))
    exact Subtype.ext (heG_eq.trans (heGH ▸ heH_eq.symm))
  have hm_top : ∀ {i j : C} (hij : i ≠ j),
      2 ≤ (Finset.univ \ ({j} : Finset C)).card ∧
        (Finset.univ \ ({j} : Finset C)).card ≤ Fintype.card C - 1 ∧
        i ∈ Finset.univ \ ({j} : Finset C) := fun {i j} hij ↦ by
    have hc : (Finset.univ \ ({j} : Finset C)).card = Fintype.card C - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton]
    exact ⟨by omega, by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.notMem_singleton.mpr hij⟩⟩
  have hm_bot : ∀ {i j : C} (hij : i ≠ j),
      2 ≤ ({i, j} : Finset C).card ∧ ({i, j} : Finset C).card ≤ Fintype.card C - 1 ∧
        i ∈ ({i, j} : Finset C) := fun {i j} hij ↦ by
    have hc : ({i, j} : Finset C).card = 2 := Finset.card_pair hij
    exact ⟨by omega, by omega, Finset.mem_insert_self i _⟩
  let topPair (i j : C) (hij : i ≠ j) : ChoicePair C :=
    ⟨(i, Finset.univ \ {j}), (hm_top hij).2.2⟩
  let botPair (i j : C) (hij : i ≠ j) : ChoicePair C :=
    ⟨(i, {i, j}), (hm_bot hij).2.2⟩
  let topFacet (i j : C) (hij : i ≠ j) : V :=
    ⟨bmFacetFace C (topPair i j hij), (isPaperFacet_bmFacet_iff (by omega) _).mpr
      ⟨(hm_top hij).1, (hm_top hij).2.1⟩⟩
  let botFacet (i j : C) (hij : i ≠ j) : V :=
    ⟨bmFacetFace C (botPair i j hij), (isPaperFacet_bmFacet_iff (by omega) _).mpr
      ⟨(hm_bot hij).1, (hm_bot hij).2.1⟩⟩
  have htop_nadj : ∀ {i j : C} (hij : i ≠ j),
      (facetGraph (mcp C))ᶜ.Adj (topFacet i j hij) (topFacet j i hij.symm) := fun {i j} hij ↦ by
    have hne : topPair i j hij ≠ topPair j i hij.symm := fun h ↦
      hij (congrArg (fun x : ChoicePair C ↦ x.1.1) h)
    have hneF : topFacet i j hij ≠ topFacet j i hij.symm := fun h ↦
      hne (bmFacetFace_injective_of_isGood (by omega)
        ⟨(hm_top hij).1, (hm_top hij).2.1⟩ ⟨(hm_top hij.symm).1, (hm_top hij.symm).2.1⟩
        (congrArg Subtype.val h))
    refine (SimpleGraph.compl_adj _ _ _).mpr ⟨hneF, ?_⟩
    change ¬ IsAdjacentFacets (mcp C) (bmFacetFace C (topPair i j hij))
      (bmFacetFace C (topPair j i hij.symm))
    rw [prop_MCP_facet_adj hn hne ⟨(hm_top hij).1, (hm_top hij).2.1⟩
      ⟨(hm_top hij.symm).1, (hm_top hij.symm).2.1⟩, not_not]
    exact Or.inl ⟨rfl, rfl⟩
  have hbot_nadj : ∀ {i j : C} (hij : i ≠ j),
      (facetGraph (mcp C))ᶜ.Adj (botFacet i j hij) (botFacet j i hij.symm) := fun {i j} hij ↦ by
    have hne : botPair i j hij ≠ botPair j i hij.symm := fun h ↦
      hij (congrArg (fun x : ChoicePair C ↦ x.1.1) h)
    have hneF : botFacet i j hij ≠ botFacet j i hij.symm := fun h ↦
      hne (bmFacetFace_injective_of_isGood (by omega)
        ⟨(hm_bot hij).1, (hm_bot hij).2.1⟩ ⟨(hm_bot hij.symm).1, (hm_bot hij.symm).2.1⟩
        (congrArg Subtype.val h))
    refine (SimpleGraph.compl_adj _ _ _).mpr ⟨hneF, ?_⟩
    change ¬ IsAdjacentFacets (mcp C) (bmFacetFace C (botPair i j hij))
      (bmFacetFace C (botPair j i hij.symm))
    rw [prop_MCP_facet_adj hn hne ⟨(hm_bot hij).1, (hm_bot hij).2.1⟩
      ⟨(hm_bot hij.symm).1, (hm_bot hij.symm).2.1⟩, not_not]
    exact Or.inr ⟨Finset.pair_comm i j, rfl⟩
  have hnt : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₀, c₁, hc01⟩ := exists_pair_ne C
  let defaultV : V := botFacet c₀ c₁ hc01
  let gTop : Sym2 C → Sym2 V := Sym2.lift
    ⟨fun i j ↦ if hij : i ≠ j then s(topFacet i j hij, topFacet j i hij.symm)
      else s(defaultV, defaultV),
     fun i j ↦ by
       dsimp only
       by_cases hij : i ≠ j
       · have hji : j ≠ i := hij.symm
         rw [dite_eq_left_of_eq_true (eq_true hij), dite_eq_left_of_eq_true (eq_true hji)]
         exact Sym2.eq_swap
       · have hji : ¬ j ≠ i := fun h ↦ hij h.symm
         rw [dite_eq_right_of_eq_false (eq_false hij), dite_eq_right_of_eq_false (eq_false hji)]⟩
  let gBot : Sym2 C → Sym2 V := Sym2.lift
    ⟨fun i j ↦ if hij : i ≠ j then s(botFacet i j hij, botFacet j i hij.symm)
      else s(defaultV, defaultV),
     fun i j ↦ by
       dsimp only
       by_cases hij : i ≠ j
       · have hji : j ≠ i := hij.symm
         rw [dite_eq_left_of_eq_true (eq_true hij), dite_eq_left_of_eq_true (eq_true hji)]
         exact Sym2.eq_swap
       · have hji : ¬ j ≠ i := fun h ↦ hij h.symm
         rw [dite_eq_right_of_eq_false (eq_false hij), dite_eq_right_of_eq_false (eq_false hji)]⟩
  have hgTop : ∀ {i j : C} (hij : i ≠ j),
      gTop s(i, j) = s(topFacet i j hij, topFacet j i hij.symm) := fun hij ↦ by
    dsimp only [gTop]; rw [Sym2.lift_mk]; dsimp only; exact dite_eq_left_of_eq_true (eq_true hij)
  have hgBot : ∀ {i j : C} (hij : i ≠ j),
      gBot s(i, j) = s(botFacet i j hij, botFacet j i hij.symm) := fun hij ↦ by
    dsimp only [gBot]; rw [Sym2.lift_mk]; dsimp only; exact dite_eq_left_of_eq_true (eq_true hij)
  have htb_ne : ∀ {i₁ j₁ i₂ j₂ : C} (h12 : i₁ ≠ j₁) (h34 : i₂ ≠ j₂),
      topFacet i₁ j₁ h12 ≠ botFacet i₂ j₂ h34 := fun {i₁ j₁ i₂ j₂} h12 h34 h ↦ by
    have hp := bmFacetFace_injective_of_isGood (by omega)
      ⟨(hm_top h12).1, (hm_top h12).2.1⟩ ⟨(hm_bot h34).1, (hm_bot h34).2.1⟩
      (congrArg Subtype.val h)
    have hk := congrArg (fun x : ChoicePair C ↦ x.1.2.card) hp
    dsimp [topPair, botPair] at hk
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton, Finset.card_pair h34] at hk
    omega
  have htop_eq : ∀ {i₁ j₁ i₂ j₂ : C} (h12 : i₁ ≠ j₁) (h34 : i₂ ≠ j₂),
      topFacet i₁ j₁ h12 = topFacet i₂ j₂ h34 → i₁ = i₂ ∧ j₁ = j₂ :=
    fun {i₁ j₁ i₂ j₂} h12 h34 h ↦ by
      have hp := bmFacetFace_injective_of_isGood (by omega)
        ⟨(hm_top h12).1, (hm_top h12).2.1⟩ ⟨(hm_top h34).1, (hm_top h34).2.1⟩
        (congrArg Subtype.val h)
      have hi := congrArg (fun x : ChoicePair C ↦ x.1.1) hp
      have hk : Finset.univ \ ({j₁} : Finset C) = Finset.univ \ {j₂} :=
        congrArg (fun x : ChoicePair C ↦ x.1.2) hp
      refine ⟨hi, by_contra fun hne ↦ ?_⟩
      have hm : j₂ ∈ Finset.univ \ ({j₁} : Finset C) := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr (Ne.symm hne)⟩
      rw [hk] at hm; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_singleton_self _)
  have hbot_eq : ∀ {i₁ j₁ i₂ j₂ : C} (h12 : i₁ ≠ j₁) (h34 : i₂ ≠ j₂),
      botFacet i₁ j₁ h12 = botFacet i₂ j₂ h34 → i₁ = i₂ ∧ j₁ = j₂ :=
    fun {i₁ j₁ i₂ j₂} h12 h34 h ↦ by
      have hp := bmFacetFace_injective_of_isGood (by omega)
        ⟨(hm_bot h12).1, (hm_bot h12).2.1⟩ ⟨(hm_bot h34).1, (hm_bot h34).2.1⟩
        (congrArg Subtype.val h)
      have hi := congrArg (fun x : ChoicePair C ↦ x.1.1) hp
      have hk : ({i₁, j₁} : Finset C) = {i₂, j₂} :=
        congrArg (fun x : ChoicePair C ↦ x.1.2) hp
      subst hi
      refine ⟨rfl, ?_⟩
      have hm : j₁ ∈ ({i₁, j₂} : Finset C) := hk ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hm with h' | h'
      · exact absurd h'.symm h12
      · exact Finset.mem_singleton.mp h'
  have hedge_card : Nat.card ((facetGraph (mcp C))ᶜ.edgeSet) =
      Fintype.card C * (Fintype.card C - 1) := by
    let mapPair : Bool × (⊤ : SimpleGraph C).edgeSet → (facetGraph (mcp C))ᶜ.edgeSet :=
      fun ⟨b, ⟨e, he⟩⟩ ↦ ⟨if b then gBot e else gTop e, by
        induction e using Sym2.ind with | _ i j =>
        change i ≠ j at he
        rcases b with _ | _
        · change (gTop s(i, j)) ∈ (facetGraph (mcp C))ᶜ.edgeSet
          rw [hgTop he]; exact htop_nadj he
        · change (gBot s(i, j)) ∈ (facetGraph (mcp C))ᶜ.edgeSet
          rw [hgBot he]; exact hbot_nadj he⟩
    have hmap_top : ∀ {i j : C} (hij : i ≠ j),
        (mapPair (false, ⟨s(i, j), hij⟩)).1 = s(topFacet i j hij, topFacet j i hij.symm) :=
      fun hij ↦ hgTop hij
    have hmap_bot : ∀ {i j : C} (hij : i ≠ j),
        (mapPair (true, ⟨s(i, j), hij⟩)).1 = s(botFacet i j hij, botFacet j i hij.symm) :=
      fun hij ↦ hgBot hij
    have hbij : Bijective mapPair := by
      constructor
      · rintro ⟨b₁, ⟨e₁, he₁⟩⟩ ⟨b₂, ⟨e₂, he₂⟩⟩ hmp
        induction e₁ using Sym2.ind with | _ i₁ j₁ =>
        induction e₂ using Sym2.ind with | _ i₂ j₂ =>
        have h12 : i₁ ≠ j₁ := he₁; have h34 : i₂ ≠ j₂ := he₂
        have heq_s := congrArg Subtype.val hmp
        rcases b₁ with _ | _ <;> rcases b₂ with _ | _
        · rw [hmap_top h12, hmap_top h34, Sym2.eq_iff] at heq_s
          rcases heq_s with ⟨ha, _⟩ | ⟨ha, _⟩
          · obtain ⟨rfl, rfl⟩ := htop_eq h12 h34 ha; rfl
          · obtain ⟨rfl, rfl⟩ := htop_eq h12 h34.symm ha
            exact congrArg (Prod.mk false) (Subtype.ext Sym2.eq_swap)
        · rw [hmap_top h12, hmap_bot h34, Sym2.eq_iff] at heq_s
          rcases heq_s with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact absurd ha (htb_ne h12 h34)
          · exact absurd ha (htb_ne h12 h34.symm)
        · rw [hmap_bot h12, hmap_top h34, Sym2.eq_iff] at heq_s
          rcases heq_s with ⟨ha, _⟩ | ⟨ha, _⟩
          · exact absurd ha.symm (htb_ne h34 h12)
          · exact absurd ha.symm (htb_ne h34.symm h12)
        · rw [hmap_bot h12, hmap_bot h34, Sym2.eq_iff] at heq_s
          rcases heq_s with ⟨ha, _⟩ | ⟨ha, _⟩
          · obtain ⟨rfl, rfl⟩ := hbot_eq h12 h34 ha; rfl
          · obtain ⟨rfl, rfl⟩ := hbot_eq h12 h34.symm ha
            exact congrArg (Prod.mk true) (Subtype.ext Sym2.eq_swap)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ F G =>
        change (facetGraph (mcp C))ᶜ.Adj F G at he
        obtain ⟨hFG_ne, hFG_nadj⟩ := (SimpleGraph.compl_adj _ _ _).mp he
        obtain ⟨eF, ⟨heF_b, heF_eq⟩, _⟩ :=
          existsUnique_choicePair_of_isPaperFacet_mcp (by omega) F.2
        obtain ⟨eG, ⟨heG_b, heG_eq⟩, _⟩ :=
          existsUnique_choicePair_of_isPaperFacet_mcp (by omega) G.2
        have hneFG : eF ≠ eG := fun h ↦ hFG_ne (Subtype.ext (heF_eq.trans (h ▸ heG_eq.symm)))
        change ¬ IsAdjacentFacets (mcp C) F.1 G.1 at hFG_nadj
        rw [heF_eq, heG_eq, prop_MCP_facet_adj hn hneFG heF_b heG_b, not_not] at hFG_nadj
        rcases hFG_nadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hij : eF.1.1 ≠ eG.1.1 := fun h ↦
            (Finset.mem_sdiff.mp (h1 ▸ eF.2)).2 (Finset.mem_singleton.mpr h)
          refine ⟨(false, ⟨s(eF.1.1, eG.1.1), hij⟩), Subtype.ext ?_⟩
          have hpF : topPair eF.1.1 eG.1.1 hij = eF := Subtype.ext (Prod.ext rfl h1.symm)
          have hpG : topPair eG.1.1 eF.1.1 hij.symm = eG := Subtype.ext (Prod.ext rfl h2.symm)
          have hF_eq : topFacet eF.1.1 eG.1.1 hij = F :=
            Subtype.ext ((congrArg (bmFacetFace C) hpF).trans heF_eq.symm)
          have hG_eq : topFacet eG.1.1 eF.1.1 hij.symm = G :=
            Subtype.ext ((congrArg (bmFacetFace C) hpG).trans heG_eq.symm)
          rw [hmap_top hij, hF_eq, hG_eq]
        · have hij : eF.1.1 ≠ eG.1.1 := fun h ↦ hneFG (Subtype.ext (Prod.ext h h1))
          refine ⟨(true, ⟨s(eF.1.1, eG.1.1), hij⟩), Subtype.ext ?_⟩
          have hpF : botPair eF.1.1 eG.1.1 hij = eF := Subtype.ext (Prod.ext rfl h2.symm)
          have hpG : botPair eG.1.1 eF.1.1 hij.symm = eG := Subtype.ext (Prod.ext rfl
            ((Finset.pair_comm eG.1.1 eF.1.1).trans (h2.symm.trans h1)))
          have hF_eq : botFacet eF.1.1 eG.1.1 hij = F :=
            Subtype.ext ((congrArg (bmFacetFace C) hpF).trans heF_eq.symm)
          have hG_eq : botFacet eG.1.1 eF.1.1 hij.symm = G :=
            Subtype.ext ((congrArg (bmFacetFace C) hpG).trans heG_eq.symm)
          rw [hmap_bot hij, hF_eq, hG_eq]
    rw [← Nat.card_congr (Equiv.ofBijective mapPair hbij), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right,
      Nat.mul_div_cancel' (Fintype.card C).even_mul_pred_self.two_dvd]
  have hdiam : (facetGraph (mcp C)).diam = 2 := by
    have hp2 : 4 ≤ 2 ^ (Fintype.card C - 2) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (Fintype.card C - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hV_ne0 : Nat.card V ≠ 0 := by
      rw [card_facets_mcp (C := C) (by omega)]
      have hsub : 3 ≤ 2 ^ (Fintype.card C - 2) - 1 := by omega
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (by omega)
    have hV_fin : Finite V := Nat.finite_of_card_ne_zero hV_ne0
    let _ : Fintype V := Fintype.ofFinite V
    have hV_card : 5 ≤ Fintype.card V := by
      have hcf : Fintype.card V = 2 * Fintype.card C * (2 ^ (Fintype.card C - 2) - 1) := by
        rw [← Nat.card_eq_fintype_card]; exact card_facets_mcp (C := C) (by omega)
      have hge : 2 * 4 * (4 - 1) ≤ 2 * Fintype.card C * (2 ^ (Fintype.card C - 2) - 1) := by
        gcongr
      omega
    refine simpleGraph_diam_eq_two ?_ ?_
    · intro F G hFG hnadj
      let bad : Finset V := {F, G} ∪
        Finset.univ.filter (fun H : V ↦ ¬ (facetGraph (mcp C)).Adj F H ∧ F ≠ H) ∪
        Finset.univ.filter (fun H : V ↦ ¬ (facetGraph (mcp C)).Adj G H ∧ G ≠ H)
      have hbad1 : (Finset.univ.filter (fun H : V ↦
          ¬ (facetGraph (mcp C)).Adj F H ∧ F ≠ H)).card ≤ 1 := Finset.card_le_one.mpr
        fun H₁ h1 H₂ h2 ↦ by
          obtain ⟨hn1, hne1⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨hn2, hne2⟩ := (Finset.mem_filter.mp h2).2
          exact hdeg1 F H₁ H₂ ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne1, hn1⟩)
            ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne2, hn2⟩)
      have hbad2 : (Finset.univ.filter (fun H : V ↦
          ¬ (facetGraph (mcp C)).Adj G H ∧ G ≠ H)).card ≤ 1 := Finset.card_le_one.mpr
        fun H₁ h1 H₂ h2 ↦ by
          obtain ⟨hn1, hne1⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨hn2, hne2⟩ := (Finset.mem_filter.mp h2).2
          exact hdeg1 G H₁ H₂ ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne1, hn1⟩)
            ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne2, hn2⟩)
      have hbad_le : bad.card ≤ 4 :=
        (Finset.card_union_le _ _).trans
          (add_le_add ((Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two hbad1))
            hbad2)
      obtain ⟨H, _, hH⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt hbad_le (by rw [Finset.card_univ]; omega))
      simp only [bad, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_and, not_not] at hH
      have hHF : F ≠ H := fun h ↦ hH.1.1.1 h.symm
      have hHG : G ≠ H := fun h ↦ hH.1.1.2 h.symm
      refine ⟨H, ?_, ?_⟩
      · by_contra hadj; exact hHF (hH.1.2 hadj)
      · by_contra hadj; exact hHG (hH.2 (fun h ↦ hadj h.symm))
    · have hadj := hbot_nadj hc01
      obtain ⟨hne, hnadj⟩ := (SimpleGraph.compl_adj _ _ _).mp hadj
      exact ⟨botFacet c₀ c₁ hc01, botFacet c₁ c₀ hc01.symm, hne, hnadj⟩
  exact ⟨hdeg1, hedge_card, hdiam⟩

/-- For `|C| ≤ 3`, the facet graph of `mcp C` is complete (`⊤`). -/
theorem facetGraph_mcp_eq_top_of_le_three {C : Type*} [Fintype C] [DecidableEq C]
    (hn : Fintype.card C ≤ 3) : facetGraph (mcp C) = ⊤ := by
  ext ⟨F, hF⟩ ⟨G, hG⟩
  simp only [SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
  change IsAdjacentFacets (mcp C) F G ↔ F ≠ G
  refine ⟨fun h ↦ h.2.2.1, fun hFG ↦ ?_⟩
  by_cases hc1 : Fintype.card C ≤ 1
  · exfalso
    have hsub : Subsingleton (LinearOrdering C) := ⟨fun L₁ L₂ ↦ by
      ext x y
      have hxy : x = y := Fintype.card_le_one_iff.mp hc1 x y; subst hxy
      exact ⟨fun h ↦ absurd h (irrefl_of L₁.gt x), fun h ↦ absurd h (irrefl_of L₂.gt x)⟩⟩
    rcases isEmpty_or_nonempty C with hEmp | hNe
    · let L₀ : LinearOrdering C :=
        ⟨fun a _ ↦ hEmp.elim a,
          { irrefl := fun a ↦ hEmp.elim a, trans := fun a ↦ hEmp.elim a,
            trichotomous := fun a ↦ hEmp.elim a }⟩
      have hmcp : mcp C = {pointOfLinearOrdering C L₀} := by
        rw [mcp_eq_convexHull,
          show Set.range (pointOfLinearOrdering C) = {pointOfLinearOrdering C L₀} from
            Set.ext fun p ↦ ⟨fun ⟨L, hL⟩ ↦ hL ▸ congrArg _ (Subsingleton.elim L L₀),
              fun h ↦ ⟨L₀, h.symm⟩⟩,
          convexHull_singleton]
      rw [hmcp, isPaperFacet_singleton_iff] at hF hG
      exact hFG (hF.trans hG.symm)
    · obtain ⟨c⟩ := hNe
      let L₀ : LinearOrdering C :=
        (exists_linearOrdering_endingSet ({c} : Finset C) (Finset.mem_singleton.mpr rfl)).choose
      have hmcp : mcp C = {pointOfLinearOrdering C L₀} := by
        rw [mcp_eq_convexHull,
          show Set.range (pointOfLinearOrdering C) = {pointOfLinearOrdering C L₀} from
            Set.ext fun p ↦ ⟨fun ⟨L, hL⟩ ↦ hL ▸ congrArg _ (Subsingleton.elim L L₀),
              fun h ↦ ⟨L₀, h.symm⟩⟩,
          convexHull_singleton]
      rw [hmcp, isPaperFacet_singleton_iff] at hF hG
      exact hFG (hF.trans hG.symm)
  · by_cases hc2 : Fintype.card C = 2
    · have hdim : Convex.affineDim (mcp C) = 1 := by
        rw [affineDim_mcp C (by omega), hc2]; norm_num
      have hF' := (isPaperFacet_iff_isFacet (isPolytope_mcp C) (by omega)).mp hF
      have hG' := (isPaperFacet_iff_isFacet (isPolytope_mcp C) (by omega)).mp hG
      have hemp : F ∩ G = ∅ := by
        by_contra hne
        obtain ⟨x, hxF, hxG⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hF0 : Convex.affineDim F = 0 := by have := hF'.2.2.2; omega
        have hG0 : Convex.affineDim G = 0 := by have := hG'.2.2.2; omega
        have hsub0 : ∀ S : Set (ChoicePair C → ℝ), Convex.affineDim S = 0 → x ∈ S → S = {x} :=
          fun S hS hxS ↦ Set.eq_singleton_iff_unique_mem.mpr
            ⟨hxS, fun y hyS ↦ by_contra fun hyx ↦ by
              have h1 := Convex.affineDim_mono (show ({x, y} : Set _) ⊆ S by
                rintro z (rfl | rfl) <;> assumption)
              rw [Convex.affineDim_def, vectorSpan_pair,
                finrank_span_singleton (vsub_ne_zero.mpr (Ne.symm hyx)), hS] at h1
              omega⟩
        exact hFG ((hsub0 F hF0 hxF).trans (hsub0 G hG0 hxG).symm)
      refine ⟨hF, hG, hFG, ?_⟩
      obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C)
      obtain ⟨L, _⟩ :=
        exists_linearOrdering_endingSet ({c} : Finset C) (Finset.mem_singleton_self c)
      rw [hemp, signedAffineDim_empty,
        signedAffineDim_nonempty ⟨pointOfLinearOrdering C L, pointOfLinearOrdering_mem_mcp L⟩,
        hdim]
      norm_num
    · have hc3 : Fintype.card C = 3 := by omega
      have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
      have hF' : IsPaperFacet (flowPolytope (dloDigraph C) ∅ Finset.univ)
          (rhoLinearEquiv C '' F) := by
        rw [← rhoMap_image_mcp C, show rhoMap C '' mcp C = rhoLinearEquiv C '' mcp C from rfl,
          linearEquiv_isPaperFacet_iff]
        exact hF
      have hG' : IsPaperFacet (flowPolytope (dloDigraph C) ∅ Finset.univ)
          (rhoLinearEquiv C '' G) := by
        rw [← rhoMap_image_mcp C, show rhoMap C '' mcp C = rhoLinearEquiv C '' mcp C from rfl,
          linearEquiv_isPaperFacet_iff]
        exact hG
      obtain ⟨a, ha_red, ha_eq⟩ :=
        exists_arc_eq_of_isPaperFacet_flowPolytope (dloDigraph_isAcyclic C) hF'
      obtain ⟨b, hb_red, hb_eq⟩ :=
        exists_arc_eq_of_isPaperFacet_flowPolytope (dloDigraph_isAcyclic C) hG'
      have hnot1 : ¬ ∃! P : Set (Arc (dloDigraph C)), IsSTPath (dloDigraph C) ∅ Finset.univ P := by
        obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_stPaths_dloDigraph (C := C) (by omega)
        rintro ⟨R, _, hR⟩; exact hPQ ((hR P hP).trans (hR Q hQ).symm)
      have ha_good : IsGoodArc (dloDigraph C) ∅ Finset.univ a :=
        ((prop_FDI (dloDigraph_isAcyclic C) a).mp (ha_eq ▸ hF')).2.resolve_left hnot1
      have hb_good : IsGoodArc (dloDigraph C) ∅ Finset.univ b :=
        ((prop_FDI (dloDigraph_isAcyclic C) b).mp (hb_eq ▸ hG')).2.resolve_left hnot1
      have hne_ab : arcZeroFace (dloDigraph C) ∅ Finset.univ a ≠
          arcZeroFace (dloDigraph C) ∅ Finset.univ b := fun h ↦
        hFG ((rhoLinearEquiv C).injective.image_injective (ha_eq.trans (h.trans hb_eq.symm)))
      rw [← linearEquiv_isAdjacentFacets_iff (rhoLinearEquiv C) (mcp C) F G,
        show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
        rhoMap_image_mcp C, ha_eq, hb_eq]
      by_contra hnadj
      rw [pro_non_adjacency_of_facets (dloDigraph_isAcyclic C) ha_good hb_good hne_ab,
        isNonAdjFacetPair_def] at hnadj
      obtain ⟨_, ha_i, ha_t⟩ := corridorOf_dloArc_eq_singleton (by omega) a
      obtain ⟨_, hb_i, hb_t⟩ := corridorOf_dloArc_eq_singleton (by omega) b
      rw [ha_i, ha_t] at hnadj
      rcases hnadj with ⟨_, hdeg, hcase⟩ | ⟨_, hdeg, hcase⟩
      · rw [redOutDeg_dloDigraph, hc3] at hdeg
        have hle : a.1.1.card ≤ 3 := hc3 ▸ Finset.card_le_univ _
        have hc_a : a.1.1.card = 1 := (Nat.sub_eq_iff_eq_add hle).mp hdeg |> fun h ↦ by linarith
        rw [redInDeg_dloDigraph, hc_a] at hcase
        rcases hcase with h2 | ⟨e, _, he_h, _, h2, _⟩
        · omega
        · obtain ⟨_, he_i, _⟩ := corridorOf_dloArc_eq_singleton (by omega) e
          rw [he_i, redInDeg_dloDigraph] at h2
          have he_lt : e.1.1.card < e.1.2.card :=
            Finset.card_lt_card ((dloDigraph_adj C _ _).mp e.2).1
          rw [he_h, hc_a] at he_lt; omega
      · rw [redInDeg_dloDigraph] at hdeg
        rw [redOutDeg_dloDigraph, hc3, hdeg] at hcase
        rcases hcase with h2 | ⟨e, _, he_t, _, h2, _⟩
        · omega
        · obtain ⟨_, _, he_t'⟩ := corridorOf_dloArc_eq_singleton (by omega) e
          rw [he_t', redOutDeg_dloDigraph, hc3] at h2
          have he_lt : e.1.1.card < e.1.2.card :=
            Finset.card_lt_card ((dloDigraph_adj C _ _).mp e.2).1
          rw [he_t, hdeg] at he_lt
          have hle : e.1.2.card ≤ 3 := hc3 ▸ Finset.card_le_univ _
          omega

end FacetsAndFacetAdjacency

end Papers.arxiv_2207_06925
