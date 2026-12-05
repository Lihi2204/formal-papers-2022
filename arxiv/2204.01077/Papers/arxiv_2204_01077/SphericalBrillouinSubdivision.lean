module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2204_01077.SphericalBrillouinDefs

import PaperLib.Topology.Path.Arc

/-!
# Bipartite Subdivision of the Spherical Brillouin Complex (`arXiv:2204.01077`, §2.4)

Constructs the bipartite edge-midpoint subdivision graph `brillouinSubdivGraph` on
`sphericalBrillouinVertices k A ⊕ sphericalBrillouinEdgePairs k A`, extracts canonical oriented
edge arcs and midpoints (`brillouinEdgeEndpoint₁`, `brillouinEdgeEndpoint₂`, `brillouinEdgePath`,
`brillouinEdgeMidpoint`, `brillouinSubdivPt`), proves injectivity of the sphere placement, and
establishes connectedness (`brillouinSubdivGraph_connected`) and edge count
`2 * e_{Bri,k}` (`ncard_edgeSet_brillouinSubdivGraph`).

## Main declarations

- `brillouinHalfParam`, `brillouinEdgeEndpoint₁`, `brillouinEdgeEndpoint₂`, `brillouinEdgePath`,
  `brillouinEdgeMidpoint`, `brillouinSubdivPt`
- `brillouinSubdivGraph`, `brillouinSubdivGraph_connected`,
  `ncard_edgeSet_brillouinSubdivGraph`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 427–441).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace unitInterval

namespace Papers.arxiv_2204_01077

/-! ### Canonical Oriented Edge Arcs and Midpoint Placement -/

section SubdivisionSetup

/-- Midpoint parameter `1 / 2` in `unitInterval`. -/
noncomputable def brillouinHalfParam : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem brillouinHalfParam_def :
    brillouinHalfParam = (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) := by
  rfl

theorem brillouinHalfParam_mem_Ioo : brillouinHalfParam ∈ Set.Ioo (0 : unitInterval) 1 :=
  ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩

/-- Chosen endpoint pair and injective closed-edge arc parametrization for a Brillouin edge. -/
noncomputable def brillouinEdgeArc {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Σ u₁ u₂ : ↥(sphericalBrillouinVertices k A),
      {γ : Path u₁.1 u₂.1 //
        u₁ ≠ u₂ ∧ Function.Injective γ ∧ Set.range γ = closedEdgeSet A e.1.1 e.1.2 ∧
        γ '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A e.1.1 e.1.2} := by
  have h := exists_brillouinEdgeArc_param hA hgp e.2
  exact ⟨⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec h))).2.1⟩,
    ⟨Classical.choose (Classical.choose_spec h), (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec h))).2.2.1⟩,
    ⟨Classical.choose (Classical.choose_spec (Classical.choose_spec h)),
      fun heq ↦ (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
        (congrArg Subtype.val heq),
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.1,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2.2⟩⟩

/-- Canonical first endpoint vertex of a Brillouin edge pair `e`. -/
noncomputable def brillouinEdgeEndpoint₁ {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) : ↥(sphericalBrillouinVertices k A) :=
  (brillouinEdgeArc hA hgp e).1

theorem brillouinEdgeEndpoint₁_def {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgeEndpoint₁ hA hgp e = (brillouinEdgeArc hA hgp e).1 := by
  rfl

/-- Canonical second endpoint vertex of a Brillouin edge pair `e`. -/
noncomputable def brillouinEdgeEndpoint₂ {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) : ↥(sphericalBrillouinVertices k A) :=
  (brillouinEdgeArc hA hgp e).2.1

theorem brillouinEdgeEndpoint₂_def {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgeEndpoint₂ hA hgp e = (brillouinEdgeArc hA hgp e).2.1 := by
  rfl

/-- Canonical injective spherical path parametrizing the closed edge trace of `e`. -/
noncomputable def brillouinEdgePath {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Path (brillouinEdgeEndpoint₁ hA hgp e).1 (brillouinEdgeEndpoint₂ hA hgp e).1 :=
  (brillouinEdgeArc hA hgp e).2.2.1

theorem brillouinEdgePath_def {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    ⇑(brillouinEdgePath hA hgp e) = ⇑(brillouinEdgeArc hA hgp e).2.2.1 := by
  rfl

theorem brillouinEdgeEndpoint_ne {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgeEndpoint₁ hA hgp e ≠ brillouinEdgeEndpoint₂ hA hgp e :=
  (brillouinEdgeArc hA hgp e).2.2.2.1

theorem injective_brillouinEdgePath {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Function.Injective (brillouinEdgePath hA hgp e) :=
  (brillouinEdgeArc hA hgp e).2.2.2.2.1

theorem range_brillouinEdgePath {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Set.range (brillouinEdgePath hA hgp e) = closedEdgeSet A e.1.1 e.1.2 :=
  (brillouinEdgeArc hA hgp e).2.2.2.2.2.1

theorem image_Ioo_brillouinEdgePath {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgePath hA hgp e '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A e.1.1 e.1.2 :=
  (brillouinEdgeArc hA hgp e).2.2.2.2.2.2

theorem brillouinEdgePath_mem_openEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    brillouinEdgePath hA hgp e t ∈ openEdgeSet A e.1.1 e.1.2 :=
  (image_Ioo_brillouinEdgePath hA hgp e) ▸ ⟨t, ht, rfl⟩

theorem brillouinEdgeEndpoint₁_mem_closedEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    (brillouinEdgeEndpoint₁ hA hgp e).1 ∈ closedEdgeSet A e.1.1 e.1.2 :=
  (range_brillouinEdgePath hA hgp e) ▸ (brillouinEdgePath hA hgp e).source_mem_range

theorem brillouinEdgeEndpoint₂_mem_closedEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    (brillouinEdgeEndpoint₂ hA hgp e).1 ∈ closedEdgeSet A e.1.1 e.1.2 :=
  (range_brillouinEdgePath hA hgp e) ▸ (brillouinEdgePath hA hgp e).target_mem_range

/-- Midpoint of the canonical edge path `brillouinEdgePath hA hgp e` in `S²`. -/
noncomputable def brillouinEdgeMidpoint {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) : EuclideanSpace ℝ (Fin 3) :=
  brillouinEdgePath hA hgp e brillouinHalfParam

theorem brillouinEdgeMidpoint_def {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgeMidpoint hA hgp e = brillouinEdgePath hA hgp e brillouinHalfParam := by
  rfl

theorem brillouinEdgeMidpoint_mem_openEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgeMidpoint hA hgp e ∈ openEdgeSet A e.1.1 e.1.2 :=
  brillouinEdgePath_mem_openEdgeSet hA hgp e brillouinHalfParam_mem_Ioo

theorem brillouinEdgeMidpoint_mem_closedEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinEdgeMidpoint hA hgp e ∈ closedEdgeSet A e.1.1 e.1.2 :=
  openEdgeSet_subset_closedEdgeSet A e.1.1 e.1.2 (brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e)

private lemma mem_closedEdgeSet_of_briVertex {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (v : ↥(sphericalBrillouinVertices k A)) :
    ∃ e : ↥(sphericalBrillouinEdgePairs k A), v.1 ∈ closedEdgeSet A e.1.1 e.1.2 := by
  classical
  rcases mem_sphericalBrillouinVertices_iff.1 v.2 with hv | hv
  · have hdeg := sphericalVoronoiGraph_degree_eq_three (k := k - 1) hA hgp ⟨v.1, hv⟩
    rw [← (sphericalVoronoiGraph (k - 1) A).card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega :
      0 < ((sphericalVoronoiGraph (k - 1) A).neighborFinset ⟨v.1, hv⟩).card)
    rw [SimpleGraph.mem_neighborFinset, sphericalVoronoiGraph_adj_iff] at hw
    obtain ⟨-, S, P, he, hv_cl, -⟩ := hw
    exact ⟨⟨(S, P), mem_sphericalBrillouinEdgePairs_iff.2 (Or.inl he)⟩, hv_cl⟩
  · have hdeg := sphericalVoronoiGraph_degree_eq_three (k := k) hA hgp ⟨v.1, hv⟩
    rw [← (sphericalVoronoiGraph k A).card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega :
      0 < ((sphericalVoronoiGraph k A).neighborFinset ⟨v.1, hv⟩).card)
    rw [SimpleGraph.mem_neighborFinset, sphericalVoronoiGraph_adj_iff] at hw
    obtain ⟨-, S, P, he, hv_cl, -⟩ := hw
    exact ⟨⟨(S, P), mem_sphericalBrillouinEdgePairs_iff.2 (Or.inr he)⟩, hv_cl⟩

/-- Ambient sphere point assigned to each vertex or subdivided edge midpoint in
`sphericalBrillouinVertices k A ⊕ sphericalBrillouinEdgePairs k A`. -/
noncomputable def brillouinSubdivPt {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A) →
      EuclideanSpace ℝ (Fin 3) :=
  Sum.elim Subtype.val (brillouinEdgeMidpoint hA hgp)

theorem brillouinSubdivPt_def {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    brillouinSubdivPt (k := k) hA hgp = Sum.elim Subtype.val (brillouinEdgeMidpoint hA hgp) := by
  rfl

@[simp, grind =]
theorem brillouinSubdivPt_inl {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (v : ↥(sphericalBrillouinVertices k A)) :
    brillouinSubdivPt hA hgp (Sum.inl v) = v.1 := by
  rfl

@[simp, grind =]
theorem brillouinSubdivPt_inr {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinSubdivPt hA hgp (Sum.inr e) = brillouinEdgeMidpoint hA hgp e := by
  rfl

theorem brillouinSubdivPt_mem_closedEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (x : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) :
    ∃ e : ↥(sphericalBrillouinEdgePairs k A),
      brillouinSubdivPt hA hgp x ∈ closedEdgeSet A e.1.1 e.1.2 :=
  match x with
  | Sum.inl v => mem_closedEdgeSet_of_briVertex hA hgp v
  | Sum.inr e => ⟨e, brillouinEdgeMidpoint_mem_closedEdgeSet hA hgp e⟩

theorem brillouinSubdivPt_mem_sphere {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (x : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinSubdivPt hA hgp x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let ⟨_, hx⟩ := brillouinSubdivPt_mem_closedEdgeSet hA hgp x
  (mem_closedEdgeSet_iff.1 hx).1

theorem injective_brillouinSubdivPt {k : ℕ} (hk2 : 2 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    Function.Injective (brillouinSubdivPt (k := k) hA hgp) := by
  intro x y hxy
  rcases x with v₁ | e₁ <;> rcases y with v₂ | e₂
  · exact congrArg Sum.inl (Subtype.ext (by simpa using hxy))
  · exfalso
    rw [brillouinSubdivPt_inl, brillouinSubdivPt_inr] at hxy
    exact Set.disjoint_left.1 (disjoint_sphericalBrillouinVertices_openEdgeSet hk2 e₂.2)
      v₁.2 (hxy ▸ brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e₂)
  · exfalso
    rw [brillouinSubdivPt_inr, brillouinSubdivPt_inl] at hxy
    exact Set.disjoint_left.1 (disjoint_sphericalBrillouinVertices_openEdgeSet hk2 e₁.2)
      v₂.2 (hxy.symm ▸ brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e₁)
  · refine congrArg Sum.inr (Subtype.ext ?_)
    rw [brillouinSubdivPt_inr, brillouinSubdivPt_inr] at hxy
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_openEdgeSet_brillouin hk2 e₁.2 e₂.2 hne)
      (brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e₁)
      (hxy ▸ brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e₂)

end SubdivisionSetup

/-! ### Bipartite Subdivision Graph, Connectedness, and Edge Count -/

section SubdivisionGraph

/-- Bipartite simple graph on `sphericalBrillouinVertices k A ⊕ sphericalBrillouinEdgePairs k A`
joining each edge midpoint to both endpoints of that edge. -/
noncomputable def brillouinSubdivGraph {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    SimpleGraph (↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e =>
        v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e
    | Sum.inr e, Sum.inl v =>
        v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

theorem brillouinSubdivGraph_def {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (brillouinSubdivGraph (k := k) hA hgp).Adj = fun x y ↦ match x, y with
      | Sum.inl v, Sum.inr e =>
          v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e
      | Sum.inr e, Sum.inl v =>
          v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e
      | _, _ => False := by
  rfl

@[simp, grind =]
theorem brillouinSubdivGraph_adj_inl_inr {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {v : ↥(sphericalBrillouinVertices k A)} {e : ↥(sphericalBrillouinEdgePairs k A)} :
    (brillouinSubdivGraph hA hgp).Adj (Sum.inl v) (Sum.inr e) ↔
      v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e :=
  Iff.rfl

@[simp, grind =]
theorem brillouinSubdivGraph_adj_inr_inl {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {e : ↥(sphericalBrillouinEdgePairs k A)} {v : ↥(sphericalBrillouinVertices k A)} :
    (brillouinSubdivGraph hA hgp).Adj (Sum.inr e) (Sum.inl v) ↔
      v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e :=
  Iff.rfl

@[simp, grind =]
theorem brillouinSubdivGraph_adj_inl_inl {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {v₁ v₂ : ↥(sphericalBrillouinVertices k A)} :
    (brillouinSubdivGraph hA hgp).Adj (Sum.inl v₁) (Sum.inl v₂) ↔ False :=
  Iff.rfl

@[simp, grind =]
theorem brillouinSubdivGraph_adj_inr_inr {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {e₁ e₂ : ↥(sphericalBrillouinEdgePairs k A)} :
    (brillouinSubdivGraph hA hgp).Adj (Sum.inr e₁) (Sum.inr e₂) ↔ False :=
  Iff.rfl

/-- For `4 ≤ A.card` in crescent general position and `2 ≤ k ≤ A.card - 1`, the bipartite
subdivision graph `brillouinSubdivGraph` is connected. -/
theorem brillouinSubdivGraph_connected {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hk2 : 2 ≤ k) (hkn : k ≤ A.card - 1) (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (brillouinSubdivGraph (k := k) hA hgp).Connected := by
  have hcount_pos : 0 < (sphericalVoronoiVertexSet (k - 2) A).card := by
    rw [← sphericalVoronoiVertexCount_def, sphericalVoronoiVertexCount_eq (by omega) hgp]
    have h1 : 0 < k - 2 + 1 := by omega
    have h2 : 0 < A.card - (k - 2) - 2 := by omega
    exact mul_pos (mul_pos (by norm_num) h1) h2
  obtain ⟨v₀_3, hv₀_mem⟩ := Finset.card_pos.1 hcount_pos
  have hv₀_pred : v₀_3 ∈ sphericalVoronoiVertices (k - 1) A :=
    mem_sphericalVoronoiVertices_iff.2
      (Or.inr (by simpa [show k - 1 - 1 = k - 2 by omega] using hv₀_mem))
  have hv₀_cur : v₀_3 ∈ sphericalVoronoiVertices k A :=
    mem_sphericalVoronoiVertices_iff.2 (Or.inl ⟨hk2, hv₀_mem⟩)
  let v₀ : ↥(sphericalBrillouinVertices k A) :=
    ⟨v₀_3, mem_sphericalBrillouinVertices_iff.2 (Or.inr hv₀_cur)⟩
  have hreach_step : ∀ {j : ℕ} (hj : j = k - 1 ∨ j = k)
      {a b : ↥(sphericalVoronoiVertices j A)},
      (sphericalVoronoiGraph j A).Adj a b →
      ∀ (ha : a.1 ∈ sphericalBrillouinVertices k A)
        (hb : b.1 ∈ sphericalBrillouinVertices k A),
      (brillouinSubdivGraph hA hgp).Reachable (Sum.inl ⟨a.1, ha⟩) (Sum.inl ⟨b.1, hb⟩) := by
    intro j hj a b hadj ha hb
    rw [sphericalVoronoiGraph_adj_iff] at hadj
    obtain ⟨_, S, P, he_j, ha_cl, hb_cl⟩ := hadj
    have he_bri : (S, P) ∈ sphericalBrillouinEdgePairs k A :=
      mem_sphericalBrillouinEdgePairs_iff.2 (hj.elim (fun h ↦ Or.inl (h ▸ he_j))
        (fun h ↦ Or.inr (h ▸ he_j)))
    let e : ↥(sphericalBrillouinEdgePairs k A) := ⟨(S, P), he_bri⟩
    have hend : ∀ {w : ↥(sphericalBrillouinVertices k A)},
        w.1 ∈ closedEdgeSet A S P →
        w = brillouinEdgeEndpoint₁ hA hgp e ∨ w = brillouinEdgeEndpoint₂ hA hgp e := by
      intro w hw
      have hw_not : w.1 ∉ brillouinEdgePath hA hgp e '' Set.Ioo (0 : unitInterval) 1 := by
        rw [image_Ioo_brillouinEdgePath hA hgp e]
        exact Set.disjoint_left.1 (disjoint_sphericalBrillouinVertices_openEdgeSet hk2 e.2) w.2
      rw [← Path.range_sdiff_endpoints_eq_image_Ioo (injective_brillouinEdgePath hA hgp e),
        range_brillouinEdgePath hA hgp e, Set.mem_sdiff, not_and_or, not_not] at hw_not
      rcases hw_not with h | (h | h)
      · exact False.elim (h hw)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have hadj1 : (brillouinSubdivGraph hA hgp).Adj (Sum.inl ⟨a.1, ha⟩) (Sum.inr e) :=
      (brillouinSubdivGraph_adj_inl_inr hA hgp).2 (hend ha_cl)
    have hadj2 : (brillouinSubdivGraph hA hgp).Adj (Sum.inr e) (Sum.inl ⟨b.1, hb⟩) :=
      (brillouinSubdivGraph_adj_inr_inl hA hgp).2 (hend hb_cl)
    exact hadj1.reachable.trans hadj2.reachable
  have hreach_vor : ∀ {j : ℕ} (hj : j = k - 1 ∨ j = k)
      {a b : ↥(sphericalVoronoiVertices j A)},
      (sphericalVoronoiGraph j A).Reachable a b →
      ∀ (ha : a.1 ∈ sphericalBrillouinVertices k A)
        (hb : b.1 ∈ sphericalBrillouinVertices k A),
      (brillouinSubdivGraph hA hgp).Reachable (Sum.inl ⟨a.1, ha⟩) (Sum.inl ⟨b.1, hb⟩) := by
    intro j hj a b ⟨w⟩ ha hb
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hy : y.1 ∈ sphericalBrillouinVertices k A :=
        mem_sphericalBrillouinVertices_iff.2 (hj.elim (fun h ↦ Or.inl (h ▸ y.2))
          (fun h ↦ Or.inr (h ▸ y.2)))
      exact (hreach_step hj hxy ha hy).trans (ih hy hb)
  have hconn_pred := sphericalVoronoiGraph_connected hA hgp (k := k - 1) (by omega) (by omega)
  have hconn_cur := sphericalVoronoiGraph_connected hA hgp (k := k) (by omega) hkn
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨Sum.inl v₀, fun x ↦ ?_⟩
  have hreach_inl : ∀ v : ↥(sphericalBrillouinVertices k A),
      (brillouinSubdivGraph hA hgp).Reachable (Sum.inl v₀) (Sum.inl v) := fun v ↦ by
    rcases mem_sphericalBrillouinVertices_iff.1 v.2 with hv | hv
    · exact hreach_vor (Or.inl rfl) (hconn_pred ⟨v₀_3, hv₀_pred⟩ ⟨v.1, hv⟩) v₀.2 v.2
    · exact hreach_vor (Or.inr rfl) (hconn_cur ⟨v₀_3, hv₀_cur⟩ ⟨v.1, hv⟩) v₀.2 v.2
  rcases x with v | e
  · exact hreach_inl v
  · exact (hreach_inl (brillouinEdgeEndpoint₁ hA hgp e)).trans
      (((brillouinSubdivGraph_adj_inl_inr hA hgp).2 (Or.inl rfl)).reachable)

/-- The bipartite subdivision graph has exactly `2 * (sphericalBrillouinEdgePairs k A).card`
edges. -/
theorem ncard_edgeSet_brillouinSubdivGraph {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (brillouinSubdivGraph (k := k) hA hgp).edgeSet.ncard =
      2 * (sphericalBrillouinEdgePairs k A).card := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  let f : ↥(sphericalBrillouinEdgePairs k A) × Bool →
      Sym2 (↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) :=
    fun eb ↦ if eb.2 then s(Sum.inl (brillouinEdgeEndpoint₁ hA hgp eb.1), Sum.inr eb.1)
      else s(Sum.inl (brillouinEdgeEndpoint₂ hA hgp eb.1), Sum.inr eb.1)
  have hf_bij : (Finset.univ : Finset (↥(sphericalBrillouinEdgePairs k A) × Bool)).card =
      (brillouinSubdivGraph (k := k) hA hgp).edgeFinset.card := by
    refine Finset.card_bij (fun eb _ ↦ f eb) (fun eb _ ↦ ?_) (fun eb₁ _ eb₂ _ hfeq ↦ ?_)
      (fun s hs ↦ ?_)
    · rw [SimpleGraph.mem_edgeFinset]
      rcases eb with ⟨e, b⟩
      cases b <;> dsimp [f] <;> simp
    · rcases eb₁ with ⟨e₁, b₁⟩
      rcases eb₂ with ⟨e₂, b₂⟩
      cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hfeq <;>
        rw [Sym2.eq_iff] at hfeq
      · rcases hfeq with ⟨_, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inr.inj h2; rfl
        · exact False.elim (Sum.inl_ne_inr h1)
      · rcases hfeq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inr.inj h2
          exact False.elim ((brillouinEdgeEndpoint_ne hA hgp e₁).symm (Sum.inl.inj h1))
        · exact False.elim (Sum.inl_ne_inr h1)
      · rcases hfeq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inr.inj h2
          exact False.elim (brillouinEdgeEndpoint_ne hA hgp e₁ (Sum.inl.inj h1))
        · exact False.elim (Sum.inl_ne_inr h1)
      · rcases hfeq with ⟨_, h2⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inr.inj h2; rfl
        · exact False.elim (Sum.inl_ne_inr h1)
    · rw [SimpleGraph.mem_edgeFinset] at hs
      induction s using Sym2.ind with | _ x y =>
      rw [SimpleGraph.mem_edgeSet] at hs
      cases x <;> cases y
      · exact False.elim hs
      · rename_i v e
        rw [brillouinSubdivGraph_adj_inl_inr] at hs
        rcases hs with rfl | rfl
        · exact ⟨(e, true), Finset.mem_univ _, by simp [f]⟩
        · exact ⟨(e, false), Finset.mem_univ _, by simp [f]⟩
      · rename_i e v
        rw [brillouinSubdivGraph_adj_inr_inl] at hs
        rcases hs with rfl | rfl
        · exact ⟨(e, true), Finset.mem_univ _, by simp [f]⟩
        · exact ⟨(e, false), Finset.mem_univ _, by simp [f]⟩
      · exact False.elim hs
  rw [← hf_bij, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe,
    mul_comm]

end SubdivisionGraph

end Papers.arxiv_2204_01077

end
