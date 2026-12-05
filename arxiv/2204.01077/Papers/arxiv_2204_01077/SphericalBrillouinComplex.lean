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

public import Papers.arxiv_2204_01077.SphericalBrillouinSubdivision

import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.Path.Arc

/-!
# Euler Region Formula for the Spherical Order-$k$ Brillouin Complex (`arXiv:2204.01077`, §2.4)

Proves Euler's region formula `r_{Bri,k} = e_{Bri,k} - v_{Bri,k} + 2` for `2 ≤ k ≤ A.card - 1`
(`card_sphericalBrillouinRegions_eq`) by embedding the bipartite subdivision graph
`brillouinSubdivGraph` via stereographic projection `stereoComplex` from an open Brillouin region
witness into `ℂ` and matching the complement faces with `sphericalBrillouinRegions k A`.

## Main declarations

- `card_sphericalBrillouinRegions_eq`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 427–441).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace unitInterval

namespace Papers.arxiv_2204_01077

/-! ### Stereographic Planar Drawing of the Subdivision Graph -/

section BrillouinPlanarDrawing

private lemma briSubdivPt_ne {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (x : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) :
    brillouinSubdivPt hA hgp x ≠ pInf.1 := fun heq ↦
  let ⟨e, hx⟩ := brillouinSubdivPt_mem_closedEdgeSet hA hgp x
  hpInf_notE e.1 e.2 (heq ▸ hx)

private noncomputable def briVertexPlace {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (x : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) : ℂ :=
  stereoComplex pInf ⟨⟨brillouinSubdivPt hA hgp x, brillouinSubdivPt_mem_sphere hA hgp x⟩,
    fun h ↦ briSubdivPt_ne hA hgp hpInf_notE x (congrArg Subtype.val h)⟩

private lemma briVertexPlace_inj {k : ℕ} (hk2 : 2 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2) :
    Function.Injective (briVertexPlace (k := k) hA hgp pInf hpInf_notE) := fun _ _ h ↦
  injective_brillouinSubdivPt hk2 hA hgp
    (congrArg (fun z ↦ z.1.1) ((stereoComplex pInf).injective h))

private lemma briVertexPlace_inl_eq {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (v : ↥(sphericalBrillouinVertices k A))
    (w : ↥({pInf}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hw : v.1 = w.1.1) :
    briVertexPlace hA hgp pInf hpInf_notE (Sum.inl v) = stereoComplex pInf w :=
  congrArg (stereoComplex pInf)
    (Subtype.ext (Subtype.ext ((brillouinSubdivPt_inl hA hgp v).trans hw)))

private lemma briVertexPlace_inr_eq {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (e : ↥(sphericalBrillouinEdgePairs k A))
    (w : ↥({pInf}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hw : brillouinEdgeMidpoint hA hgp e = w.1.1) :
    briVertexPlace hA hgp pInf hpInf_notE (Sum.inr e) = stereoComplex pInf w :=
  congrArg (stereoComplex pInf)
    (Subtype.ext (Subtype.ext ((brillouinSubdivPt_inr hA hgp e).trans hw)))

private noncomputable def briLiftArc {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (e : ↥(sphericalBrillouinEdgePairs k A)) {a b : EuclideanSpace ℝ (Fin 3)}
    (γ : Path a b) (hγ_sub : Set.range γ ⊆ closedEdgeSet A e.1.1 e.1.2)
    (ha : a ∈ closedEdgeSet A e.1.1 e.1.2) (hb : b ∈ closedEdgeSet A e.1.1 e.1.2) :
    Path (stereoComplex pInf ⟨⟨a, (mem_closedEdgeSet_iff.1 ha).1⟩,
        fun h ↦ hpInf_notE e.1 e.2 (congrArg Subtype.val h ▸ ha)⟩)
      (stereoComplex pInf ⟨⟨b, (mem_closedEdgeSet_iff.1 hb).1⟩,
        fun h ↦ hpInf_notE e.1 e.2 (congrArg Subtype.val h ▸ hb)⟩) where
  toFun t :=
    have ht_cl := hγ_sub (Set.mem_range_self t)
    stereoComplex pInf ⟨⟨γ t, (mem_closedEdgeSet_iff.1 ht_cl).1⟩,
      fun h ↦ hpInf_notE e.1 e.2 (congrArg Subtype.val h ▸ ht_cl)⟩
  continuous_toFun := (stereoComplex pInf).continuous.comp
    ((γ.continuous.subtype_mk _).subtype_mk _)
  source' := congrArg (stereoComplex pInf) (Subtype.ext (Subtype.ext γ.source))
  target' := congrArg (stereoComplex pInf) (Subtype.ext (Subtype.ext γ.target))

private lemma briLiftArc_inj {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (e : ↥(sphericalBrillouinEdgePairs k A)) {a b : EuclideanSpace ℝ (Fin 3)}
    (γ : Path a b) (hγ_sub : Set.range γ ⊆ closedEdgeSet A e.1.1 e.1.2)
    (ha : a ∈ closedEdgeSet A e.1.1 e.1.2) (hb : b ∈ closedEdgeSet A e.1.1 e.1.2)
    (hγ : Function.Injective γ) :
    Function.Injective (briLiftArc pInf hpInf_notE e γ hγ_sub ha hb) := fun _ _ hst ↦
  hγ (congrArg (fun x ↦ x.1.1) ((stereoComplex pInf).injective hst))

private lemma briLiftArc_range {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (e : ↥(sphericalBrillouinEdgePairs k A)) {a b : EuclideanSpace ℝ (Fin 3)}
    (γ : Path a b) (hγ_sub : Set.range γ ⊆ closedEdgeSet A e.1.1 e.1.2)
    (ha : a ∈ closedEdgeSet A e.1.1 e.1.2) (hb : b ∈ closedEdgeSet A e.1.1 e.1.2) :
    Set.range (briLiftArc pInf hpInf_notE e γ hγ_sub ha hb) =
      stereoComplex pInf '' {x : ↥({pInf}ᶜ : Set _) | x.1.1 ∈ Set.range γ} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, Set.mem_range_self t, rfl⟩
  · rintro ⟨x, ⟨t, ht⟩, rfl⟩
    exact ⟨t, congrArg (stereoComplex pInf) (Subtype.ext (Subtype.ext ht))⟩

private lemma briLiftArc_ioo {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (e : ↥(sphericalBrillouinEdgePairs k A)) {a b : EuclideanSpace ℝ (Fin 3)}
    (γ : Path a b) (hγ_sub : Set.range γ ⊆ closedEdgeSet A e.1.1 e.1.2)
    (ha : a ∈ closedEdgeSet A e.1.1 e.1.2) (hb : b ∈ closedEdgeSet A e.1.1 e.1.2) :
    briLiftArc pInf hpInf_notE e γ hγ_sub ha hb '' Set.Ioo (0 : unitInterval) 1 =
      stereoComplex pInf '' {x : ↥({pInf}ᶜ : Set _) |
        x.1.1 ∈ γ '' Set.Ioo (0 : unitInterval) 1} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨t, ht, htx⟩, rfl⟩
    exact ⟨t, ht, congrArg (stereoComplex pInf) (Subtype.ext (Subtype.ext htx))⟩

private noncomputable def briHalfPath₀ {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Path (brillouinEdgeEndpoint₁ hA hgp e).1 (brillouinEdgeMidpoint hA hgp e) :=
  ((brillouinEdgePath hA hgp e).subpath 0 brillouinHalfParam).cast
    (brillouinEdgePath hA hgp e).source.symm (brillouinEdgeMidpoint_def hA hgp e)

private noncomputable def briHalfPath₁ {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Path (brillouinEdgeEndpoint₂ hA hgp e).1 (brillouinEdgeMidpoint hA hgp e) :=
  ((brillouinEdgePath hA hgp e).subpath 1 brillouinHalfParam).cast
    (brillouinEdgePath hA hgp e).target.symm (brillouinEdgeMidpoint_def hA hgp e)

private lemma briHalfPath₀_inj {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Function.Injective (briHalfPath₀ hA hgp e) := by
  dsimp only [briHalfPath₀]
  rw [Path.injective_cast_iff, Path.injective_subpath_iff (injective_brillouinEdgePath hA hgp e)]
  intro h
  have h1 := congrArg Subtype.val h
  rw [brillouinHalfParam_def] at h1
  norm_num at h1

private lemma briHalfPath₀_range {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Set.range (briHalfPath₀ hA hgp e) =
      brillouinEdgePath hA hgp e '' Set.Icc 0 brillouinHalfParam := by
  dsimp only [briHalfPath₀]
  rw [Path.cast_coe, Path.range_subpath,
    Set.uIcc_of_le (show (0 : unitInterval) ≤ brillouinHalfParam from brillouinHalfParam.2.1)]

private lemma briHalfPath₀_ioo {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    briHalfPath₀ hA hgp e '' Set.Ioo (0 : unitInterval) 1 =
      brillouinEdgePath hA hgp e '' Set.Ioo 0 brillouinHalfParam := by
  have h := (subpath_half_props (injective_brillouinEdgePath hA hgp e)).2.2.1
  rw [Path.cast_coe, ← brillouinHalfParam_def] at h
  dsimp only [briHalfPath₀]
  rw [Path.cast_coe]
  exact h

private lemma briHalfPath₁_inj {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Function.Injective (briHalfPath₁ hA hgp e) := by
  dsimp only [briHalfPath₁]
  rw [Path.injective_cast_iff, Path.injective_subpath_iff (injective_brillouinEdgePath hA hgp e)]
  intro h
  have h1 := congrArg Subtype.val h
  rw [brillouinHalfParam_def] at h1
  norm_num at h1

private lemma briHalfPath₁_range {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Set.range (briHalfPath₁ hA hgp e) =
      brillouinEdgePath hA hgp e '' Set.Icc brillouinHalfParam 1 := by
  dsimp only [briHalfPath₁]
  rw [Path.cast_coe, Path.range_subpath,
    Set.uIcc_of_ge (show brillouinHalfParam ≤ (1 : unitInterval) from brillouinHalfParam.2.2)]

private lemma briHalfPath₁_ioo {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    briHalfPath₁ hA hgp e '' Set.Ioo (0 : unitInterval) 1 =
      brillouinEdgePath hA hgp e '' Set.Ioo brillouinHalfParam 1 := by
  have h := (subpath_half_props (injective_brillouinEdgePath hA hgp e)).2.2.2.2.2
  rw [Path.cast_coe, ← brillouinHalfParam_def] at h
  dsimp only [briHalfPath₁]
  rw [Path.cast_coe]
  exact h

private lemma briHalfPath₀_sub {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Set.range (briHalfPath₀ hA hgp e) ⊆ closedEdgeSet A e.1.1 e.1.2 := fun _ hz ↦ by
  rw [briHalfPath₀_range] at hz
  rcases hz with ⟨t, _, rfl⟩
  exact (range_brillouinEdgePath hA hgp e) ▸ Set.mem_range_self t

private lemma briHalfPath₁_sub {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (e : ↥(sphericalBrillouinEdgePairs k A)) :
    Set.range (briHalfPath₁ hA hgp e) ⊆ closedEdgeSet A e.1.1 e.1.2 := fun _ hz ↦ by
  rw [briHalfPath₁_range] at hz
  rcases hz with ⟨t, _, rfl⟩
  exact (range_brillouinEdgePath hA hgp e) ▸ Set.mem_range_self t

private noncomputable def briHalfArc {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (v : ↥(sphericalBrillouinVertices k A)) (e : ↥(sphericalBrillouinEdgePairs k A))
    (hv : v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e) :
    Path (briVertexPlace hA hgp pInf hpInf_notE (Sum.inl v))
      (briVertexPlace hA hgp pInf hpInf_notE (Sum.inr e)) :=
  if h1 : v = brillouinEdgeEndpoint₁ hA hgp e then
    (briLiftArc pInf hpInf_notE e (briHalfPath₀ hA hgp e) (briHalfPath₀_sub hA hgp e)
      (brillouinEdgeEndpoint₁_mem_closedEdgeSet hA hgp e)
      (brillouinEdgeMidpoint_mem_closedEdgeSet hA hgp e)).cast
      (briVertexPlace_inl_eq hA hgp pInf hpInf_notE v _ (congrArg Subtype.val h1))
      (briVertexPlace_inr_eq hA hgp pInf hpInf_notE e _ rfl)
  else
    (briLiftArc pInf hpInf_notE e (briHalfPath₁ hA hgp e) (briHalfPath₁_sub hA hgp e)
      (brillouinEdgeEndpoint₂_mem_closedEdgeSet hA hgp e)
      (brillouinEdgeMidpoint_mem_closedEdgeSet hA hgp e)).cast
      (briVertexPlace_inl_eq hA hgp pInf hpInf_notE v _
        (congrArg Subtype.val (hv.resolve_left h1)))
      (briVertexPlace_inr_eq hA hgp pInf hpInf_notE e _ rfl)

private noncomputable def briDrawingArc {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2) :
    ∀ ⦃x y : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)⦄,
      (brillouinSubdivGraph hA hgp).Adj x y →
        Path (briVertexPlace hA hgp pInf hpInf_notE x)
          (briVertexPlace hA hgp pInf hpInf_notE y)
  | Sum.inl v, Sum.inr e, h =>
      briHalfArc hA hgp pInf hpInf_notE v e ((brillouinSubdivGraph_adj_inl_inr hA hgp).1 h)
  | Sum.inr e, Sum.inl v, h =>
      (briHalfArc hA hgp pInf hpInf_notE v e ((brillouinSubdivGraph_adj_inr_inl hA hgp).1 h)).symm
  | Sum.inl _, Sum.inl _, h => False.elim ((brillouinSubdivGraph_adj_inl_inl hA hgp).1 h)
  | Sum.inr _, Sum.inr _, h => False.elim ((brillouinSubdivGraph_adj_inr_inr hA hgp).1 h)

private lemma briHalfArc_inj {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (v : ↥(sphericalBrillouinVertices k A)) (e : ↥(sphericalBrillouinEdgePairs k A))
    (hv : v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e) :
    Function.Injective (briHalfArc hA hgp pInf hpInf_notE v e hv) := by
  dsimp [briHalfArc]
  split_ifs
  · rw [Path.cast_coe]
    exact briLiftArc_inj pInf hpInf_notE e (briHalfPath₀ hA hgp e) (briHalfPath₀_sub hA hgp e)
      (brillouinEdgeEndpoint₁_mem_closedEdgeSet hA hgp e)
      (brillouinEdgeMidpoint_mem_closedEdgeSet hA hgp e) (briHalfPath₀_inj hA hgp e)
  · rw [Path.cast_coe]
    exact briLiftArc_inj pInf hpInf_notE e (briHalfPath₁ hA hgp e) (briHalfPath₁_sub hA hgp e)
      (brillouinEdgeEndpoint₂_mem_closedEdgeSet hA hgp e)
      (brillouinEdgeMidpoint_mem_closedEdgeSet hA hgp e) (briHalfPath₁_inj hA hgp e)

private lemma briDrawingArc_inj {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    ⦃x y : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)⦄
    (h : (brillouinSubdivGraph hA hgp).Adj x y) :
    Function.Injective (briDrawingArc hA hgp pInf hpInf_notE h) := by
  cases x <;> cases y
  · exact False.elim ((brillouinSubdivGraph_adj_inl_inl hA hgp).1 h)
  · dsimp [briDrawingArc]
    exact briHalfArc_inj hA hgp pInf hpInf_notE _ _
      ((brillouinSubdivGraph_adj_inl_inr hA hgp).1 h)
  · dsimp [briDrawingArc]
    exact (Path.injective_symm_iff _).2
      (briHalfArc_inj hA hgp pInf hpInf_notE _ _ ((brillouinSubdivGraph_adj_inr_inl hA hgp).1 h))
  · exact False.elim ((brillouinSubdivGraph_adj_inr_inr hA hgp).1 h)

private lemma briHalfArc_ioo {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (v : ↥(sphericalBrillouinVertices k A)) (e : ↥(sphericalBrillouinEdgePairs k A))
    (hv : v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e) :
    briHalfArc hA hgp pInf hpInf_notE v e hv '' Set.Ioo (0 : unitInterval) 1 =
      stereoComplex pInf '' {x : ↥({pInf}ᶜ : Set _) |
        x.1.1 ∈ if v = brillouinEdgeEndpoint₁ hA hgp e
          then brillouinEdgePath hA hgp e '' Set.Ioo 0 brillouinHalfParam
          else brillouinEdgePath hA hgp e '' Set.Ioo brillouinHalfParam 1} := by
  dsimp [briHalfArc]
  split_ifs with h1
  · rw [Path.cast_coe, briLiftArc_ioo, briHalfPath₀_ioo]
  · rw [Path.cast_coe, briLiftArc_ioo, briHalfPath₁_ioo]

private lemma briHalfArc_range_sub {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    (v : ↥(sphericalBrillouinVertices k A)) (e : ↥(sphericalBrillouinEdgePairs k A))
    (hv : v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e) :
    Set.range (briHalfArc hA hgp pInf hpInf_notE v e hv) ⊆
      stereoComplex pInf '' {w : ↥({pInf}ᶜ : Set _) | w.1.1 ∈ closedEdgeSet A e.1.1 e.1.2} := by
  dsimp [briHalfArc]
  split_ifs
  · rw [Path.cast_coe, briLiftArc_range]
    exact Set.image_mono fun _ hw ↦ briHalfPath₀_sub hA hgp e hw
  · rw [Path.cast_coe, briLiftArc_range]
    exact Set.image_mono fun _ hw ↦ briHalfPath₁_sub hA hgp e hw

private lemma briDrawingArc_ioo {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2)
    ⦃x y : ↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)⦄
    (h : (brillouinSubdivGraph hA hgp).Adj x y) :
    ∃ e : ↥(sphericalBrillouinEdgePairs k A),
      (s(x, y) = s(Sum.inl (brillouinEdgeEndpoint₁ hA hgp e), Sum.inr e) ∧
        briDrawingArc hA hgp pInf hpInf_notE h '' Set.Ioo (0 : unitInterval) 1 =
          stereoComplex pInf '' {z : ↥({pInf}ᶜ : Set _) |
            z.1.1 ∈ brillouinEdgePath hA hgp e '' Set.Ioo 0 brillouinHalfParam}) ∨
      (s(x, y) = s(Sum.inl (brillouinEdgeEndpoint₂ hA hgp e), Sum.inr e) ∧
        briDrawingArc hA hgp pInf hpInf_notE h '' Set.Ioo (0 : unitInterval) 1 =
          stereoComplex pInf '' {z : ↥({pInf}ᶜ : Set _) |
            z.1.1 ∈ brillouinEdgePath hA hgp e '' Set.Ioo brillouinHalfParam 1}) := by
  cases x <;> cases y
  · exact False.elim ((brillouinSubdivGraph_adj_inl_inl hA hgp).1 h)
  · rename_i v e
    have h' : v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e :=
      (brillouinSubdivGraph_adj_inl_inr hA hgp).1 h
    refine ⟨e, ?_⟩
    by_cases hv : v = brillouinEdgeEndpoint₁ hA hgp e
    · left
      refine ⟨by rw [hv], ?_⟩
      change briHalfArc hA hgp pInf hpInf_notE v e h' '' Set.Ioo 0 1 = _
      rw [briHalfArc_ioo, ite_eq_left hv]
    · right
      refine ⟨by rw [h'.resolve_left hv], ?_⟩
      change briHalfArc hA hgp pInf hpInf_notE v e h' '' Set.Ioo 0 1 = _
      rw [briHalfArc_ioo, ite_eq_right hv]
  · rename_i e v
    have h' : v = brillouinEdgeEndpoint₁ hA hgp e ∨ v = brillouinEdgeEndpoint₂ hA hgp e :=
      (brillouinSubdivGraph_adj_inr_inl hA hgp).1 h
    refine ⟨e, ?_⟩
    have hinj_half := briHalfArc_inj hA hgp pInf hpInf_notE v e h'
    have hinj_symm := (Path.injective_symm_iff _).2 hinj_half
    have hioo_eq : briDrawingArc hA hgp pInf hpInf_notE h '' Set.Ioo (0 : unitInterval) 1 =
        briHalfArc hA hgp pInf hpInf_notE v e h' '' Set.Ioo (0 : unitInterval) 1 := by
      change (briHalfArc hA hgp pInf hpInf_notE v e h').symm '' Set.Ioo 0 1 = _
      rw [← Path.range_sdiff_endpoints_eq_image_Ioo hinj_symm, Path.symm_range, Set.pair_comm,
        Path.range_sdiff_endpoints_eq_image_Ioo hinj_half]
    by_cases hv : v = brillouinEdgeEndpoint₁ hA hgp e
    · left
      refine ⟨by rw [hv, Sym2.eq_swap], ?_⟩
      rw [hioo_eq, briHalfArc_ioo, ite_eq_left hv]
    · right
      refine ⟨by rw [h'.resolve_left hv, Sym2.eq_swap], ?_⟩
      rw [hioo_eq, briHalfArc_ioo, ite_eq_right hv]
  · exact False.elim ((brillouinSubdivGraph_adj_inr_inr hA hgp).1 h)

private lemma briPlanarDrawing {k : ℕ} (hk2 : 2 ≤ k)
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2) :
    (brillouinSubdivGraph (k := k) hA hgp).IsPlanarDrawing
      (briVertexPlace hA hgp pInf hpInf_notE)
      (briDrawingArc hA hgp pInf hpInf_notE) := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  refine ⟨briVertexPlace_inj hk2 hA hgp pInf hpInf_notE,
    briDrawingArc_inj hA hgp pInf hpInf_notE, ?_, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y
    · exact False.elim ((brillouinSubdivGraph_adj_inl_inl hA hgp).1 h)
    · exact Path.symm_range _
    · exact (Path.symm_range _).symm
    · exact False.elim ((brillouinSubdivGraph_adj_inr_inr hA hgp).1 h)
  · intro x y h w hw
    obtain ⟨e, ⟨_, hioo_eq⟩ | ⟨_, hioo_eq⟩⟩ := briDrawingArc_ioo hA hgp pInf hpInf_notE h <;>
      rw [hioo_eq] at hw
    · rcases hw with ⟨z, ⟨t, ht, htz⟩, hfz⟩
      have hzw := congrArg (fun p ↦ p.1.1) ((stereoComplex pInf).injective hfz)
      rcases w with v | e'
      · have hpt := (htz.trans hzw).trans (brillouinSubdivPt_inl hA hgp v)
        exact Set.disjoint_left.1 (disjoint_sphericalBrillouinVertices_openEdgeSet hk2 e.2)
          v.2 (hpt ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e
            ⟨ht.1, ht.2.trans brillouinHalfParam_mem_Ioo.2⟩)
      · have hpt := (htz.trans hzw).trans
          ((brillouinSubdivPt_inr hA hgp e').trans (brillouinEdgeMidpoint_def hA hgp e'))
        by_cases heq : e' = e
        · subst heq
          have hmt : t = brillouinHalfParam := injective_brillouinEdgePath hA hgp e' hpt
          exact lt_irrefl brillouinHalfParam (hmt ▸ ht.2)
        · have hpt' := (htz.trans hzw).trans (brillouinSubdivPt_inr hA hgp e')
          exact Set.disjoint_left.1
            (disjoint_openEdgeSet_brillouin hk2 e'.2 e.2 (Subtype.val_injective.ne heq))
            (brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e')
            (hpt' ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e
              ⟨ht.1, ht.2.trans brillouinHalfParam_mem_Ioo.2⟩)
    · rcases hw with ⟨z, ⟨t, ht, htz⟩, hfz⟩
      have hzw := congrArg (fun p ↦ p.1.1) ((stereoComplex pInf).injective hfz)
      rcases w with v | e'
      · have hpt := (htz.trans hzw).trans (brillouinSubdivPt_inl hA hgp v)
        exact Set.disjoint_left.1 (disjoint_sphericalBrillouinVertices_openEdgeSet hk2 e.2)
          v.2 (hpt ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e
            ⟨brillouinHalfParam_mem_Ioo.1.trans ht.1, ht.2⟩)
      · have hpt := (htz.trans hzw).trans
          ((brillouinSubdivPt_inr hA hgp e').trans (brillouinEdgeMidpoint_def hA hgp e'))
        by_cases heq : e' = e
        · subst heq
          have hmt : t = brillouinHalfParam := injective_brillouinEdgePath hA hgp e' hpt
          exact lt_irrefl brillouinHalfParam (hmt ▸ ht.1)
        · have hpt' := (htz.trans hzw).trans (brillouinSubdivPt_inr hA hgp e')
          exact Set.disjoint_left.1
            (disjoint_openEdgeSet_brillouin hk2 e'.2 e.2 (Subtype.val_injective.ne heq))
            (brillouinEdgeMidpoint_mem_openEdgeSet hA hgp e')
            (hpt' ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e
              ⟨brillouinHalfParam_mem_Ioo.1.trans ht.1, ht.2⟩)
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hne
    obtain ⟨e₁, ⟨hs₁, hioo₁⟩ | ⟨hs₁, hioo₁⟩⟩ := briDrawingArc_ioo hA hgp pInf hpInf_notE h₁ <;>
      obtain ⟨e₂, ⟨hs₂, hioo₂⟩ | ⟨hs₂, hioo₂⟩⟩ := briDrawingArc_ioo hA hgp pInf hpInf_notE h₂ <;>
      rw [hioo₁, hioo₂, Set.disjoint_left] <;>
      rintro z ⟨z₁, ⟨t₁, ht₁, htz₁⟩, rfl⟩ ⟨z₂, ⟨t₂, ht₂, htz₂⟩, hfz⟩
    · have hz_eq := congrArg (fun p ↦ p.1.1) ((stereoComplex pInf).injective hfz.symm)
      by_cases he : e₁ = e₂
      · subst he; exact hne (hs₁.trans hs₂.symm)
      · exact Set.disjoint_left.1
          (disjoint_openEdgeSet_brillouin hk2 e₁.2 e₂.2 (Subtype.val_injective.ne he))
          (htz₁ ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₁
            ⟨ht₁.1, ht₁.2.trans brillouinHalfParam_mem_Ioo.2⟩)
          ((htz₂.trans hz_eq.symm) ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₂
            ⟨ht₂.1, ht₂.2.trans brillouinHalfParam_mem_Ioo.2⟩)
    · have hz_eq := congrArg (fun p ↦ p.1.1) ((stereoComplex pInf).injective hfz.symm)
      by_cases he : e₁ = e₂
      · subst he
        have ht12 : t₁ = t₂ :=
          injective_brillouinEdgePath hA hgp e₁ (htz₁.trans (hz_eq.trans htz₂.symm))
        exact ht₁.2.not_gt (ht12 ▸ ht₂.1)
      · exact Set.disjoint_left.1
          (disjoint_openEdgeSet_brillouin hk2 e₁.2 e₂.2 (Subtype.val_injective.ne he))
          (htz₁ ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₁
            ⟨ht₁.1, ht₁.2.trans brillouinHalfParam_mem_Ioo.2⟩)
          ((htz₂.trans hz_eq.symm) ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₂
            ⟨brillouinHalfParam_mem_Ioo.1.trans ht₂.1, ht₂.2⟩)
    · have hz_eq := congrArg (fun p ↦ p.1.1) ((stereoComplex pInf).injective hfz.symm)
      by_cases he : e₁ = e₂
      · subst he
        have ht12 : t₁ = t₂ :=
          injective_brillouinEdgePath hA hgp e₁ (htz₁.trans (hz_eq.trans htz₂.symm))
        exact ht₂.2.not_gt (ht12 ▸ ht₁.1)
      · exact Set.disjoint_left.1
          (disjoint_openEdgeSet_brillouin hk2 e₁.2 e₂.2 (Subtype.val_injective.ne he))
          (htz₁ ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₁
            ⟨brillouinHalfParam_mem_Ioo.1.trans ht₁.1, ht₁.2⟩)
          ((htz₂.trans hz_eq.symm) ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₂
            ⟨ht₂.1, ht₂.2.trans brillouinHalfParam_mem_Ioo.2⟩)
    · have hz_eq := congrArg (fun p ↦ p.1.1) ((stereoComplex pInf).injective hfz.symm)
      by_cases he : e₁ = e₂
      · subst he; exact hne (hs₁.trans hs₂.symm)
      · exact Set.disjoint_left.1
          (disjoint_openEdgeSet_brillouin hk2 e₁.2 e₂.2 (Subtype.val_injective.ne he))
          (htz₁ ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₁
            ⟨brillouinHalfParam_mem_Ioo.1.trans ht₁.1, ht₁.2⟩)
          ((htz₂.trans hz_eq.symm) ▸ brillouinEdgePath_mem_openEdgeSet hA hgp e₂
            ⟨brillouinHalfParam_mem_Ioo.1.trans ht₂.1, ht₂.2⟩)

private lemma briPlanarDrawingSet_eq {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2) :
    SimpleGraph.planarDrawingSet (brillouinSubdivGraph hA hgp)
        (briVertexPlace hA hgp pInf hpInf_notE)
        (briDrawingArc hA hgp pInf hpInf_notE) =
      stereoComplex pInf '' {x : ↥({pInf}ᶜ : Set _) |
        x.1.1 ∈ ⋃ e ∈ sphericalBrillouinEdgePairs k A, closedEdgeSet A e.1 e.2} := by
  ext z
  rw [SimpleGraph.mem_planarDrawingSet_iff]
  constructor
  · rintro (⟨x, rfl⟩ | ⟨x, y, h, hz⟩)
    · obtain ⟨e, he_cl⟩ := brillouinSubdivPt_mem_closedEdgeSet hA hgp x
      exact ⟨_, Set.mem_biUnion e.2 he_cl, rfl⟩
    · have hδ_sub : ∃ e : ↥(sphericalBrillouinEdgePairs k A),
          Set.range (briDrawingArc hA hgp pInf hpInf_notE h) ⊆
            stereoComplex pInf '' {w : ↥({pInf}ᶜ : Set _) |
              w.1.1 ∈ closedEdgeSet A e.1.1 e.1.2} := by
        cases x <;> cases y
        · exact False.elim ((brillouinSubdivGraph_adj_inl_inl hA hgp).1 h)
        · rename_i v e
          dsimp [briDrawingArc]
          exact ⟨e, briHalfArc_range_sub hA hgp pInf hpInf_notE v e
            ((brillouinSubdivGraph_adj_inl_inr hA hgp).1 h)⟩
        · rename_i e v
          refine ⟨e, ?_⟩
          dsimp [briDrawingArc]
          rw [Path.symm_range]
          exact briHalfArc_range_sub hA hgp pInf hpInf_notE v e
            ((brillouinSubdivGraph_adj_inr_inl hA hgp).1 h)
        · exact False.elim ((brillouinSubdivGraph_adj_inr_inr hA hgp).1 h)
      obtain ⟨e, he_sub⟩ := hδ_sub
      obtain ⟨w, hw, rfl⟩ := he_sub hz
      exact ⟨w, Set.mem_biUnion e.2 hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e', he', hx_cl⟩ := Set.mem_iUnion₂.1 hx
    let e : ↥(sphericalBrillouinEdgePairs k A) := ⟨e', he'⟩
    have hx_r : x.1.1 ∈ Set.range (brillouinEdgePath hA hgp e) :=
      (range_brillouinEdgePath hA hgp e).symm ▸ hx_cl
    obtain ⟨t, ht⟩ := hx_r
    rcases le_total t brillouinHalfParam with htm | hmt
    · have hx_sub : x.1.1 ∈ Set.range (briHalfPath₀ hA hgp e) := by
        rw [briHalfPath₀_range]
        exact ⟨t, ⟨t.2.1, htm⟩, ht⟩
      have hmem : stereoComplex pInf x ∈
          Set.range (briHalfArc hA hgp pInf hpInf_notE
            (brillouinEdgeEndpoint₁ hA hgp e) e (Or.inl rfl)) := by
        dsimp [briHalfArc]; rw [dite_eq_left rfl, Path.cast_coe, briLiftArc_range]
        exact ⟨x, hx_sub, rfl⟩
      exact Or.inr ⟨Sum.inl (brillouinEdgeEndpoint₁ hA hgp e), Sum.inr e,
        (brillouinSubdivGraph_adj_inl_inr hA hgp).2 (Or.inl rfl), hmem⟩
    · have hx_sub : x.1.1 ∈ Set.range (briHalfPath₁ hA hgp e) := by
        rw [briHalfPath₁_range]
        exact ⟨t, ⟨hmt, t.2.2⟩, ht⟩
      have hmem : stereoComplex pInf x ∈
          Set.range (briHalfArc hA hgp pInf hpInf_notE
            (brillouinEdgeEndpoint₂ hA hgp e) e (Or.inr rfl)) := by
        dsimp [briHalfArc]
        rw [dite_eq_right (brillouinEdgeEndpoint_ne hA hgp e).symm,
          Path.cast_coe, briLiftArc_range]
        exact ⟨x, hx_sub, rfl⟩
      exact Or.inr ⟨Sum.inl (brillouinEdgeEndpoint₂ hA hgp e), Sum.inr e,
        (brillouinSubdivGraph_adj_inl_inr hA hgp).2 (Or.inr rfl), hmem⟩

private lemma briRegions_natCard {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hk2 : 2 ≤ k) (hkn : k ≤ A.card - 1) (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2) :
    Nat.card (ConnectedComponents ↥(SimpleGraph.planarDrawingSet (brillouinSubdivGraph hA hgp)
      (briVertexPlace hA hgp pInf hpInf_notE)
      (briDrawingArc hA hgp pInf hpInf_notE))ᶜ) = (sphericalBrillouinRegions k A).card := by
  have hnat := natCard_connectedComponents_compl_of_sphere_cover pInf
    (briPlanarDrawingSet_eq hA hgp pInf hpInf_notE)
    (fun Q : ↥(sphericalBrillouinRegions k A) ↦
      sphericalVoronoiOpenCell A Q.1.1 ∩ sphericalVoronoiOpenCell A Q.1.2)
    (fun Q p hp ↦ (mem_sphericalVoronoiOpenCell_iff.1 hp.1).1)
    (fun Q ↦ (isOpen_preimage_sphericalVoronoiOpenCell A Q.1.1).inter
      (isOpen_preimage_sphericalVoronoiOpenCell A Q.1.2))
    (fun Q₁ Q₂ hne ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      rcases mem_sphericalBrillouinRegions_iff.1 Q₁.2 with ⟨hQ₁a, hQ₁b, -⟩
      rcases mem_sphericalBrillouinRegions_iff.1 Q₂.2 with ⟨hQ₂a, hQ₂b, -⟩
      have hne' : Q₁.1.1 ≠ Q₂.1.1 ∨ Q₁.1.2 ≠ Q₂.1.2 := by
        by_contra h
        push Not at h
        exact hne (Subtype.ext (Prod.ext h.1 h.2))
      rcases hne' with h | h
      · exact Set.disjoint_left.1 (disjoint_sphericalVoronoiOpenCell hQ₁a hQ₂a h) hp₁.1 hp₂.1
      · exact Set.disjoint_left.1 (disjoint_sphericalVoronoiOpenCell hQ₁b hQ₂b h) hp₁.2 hp₂.2)
    (fun Q ↦ Set.disjoint_iUnion₂_right.2 fun e he ↦ by
      rcases mem_sphericalBrillouinRegions_iff.1 Q.2 with ⟨hQa, hQb, -⟩
      rw [Set.disjoint_left]
      intro p hpQ hp_cl
      rw [mem_sphericalBrillouinEdgePairs_iff] at he
      rcases he with he' | he'
      · exact Set.disjoint_left.1 (disjoint_openCell_closedEdgeSet (by omega) hQa he')
          hpQ.1 hp_cl
      · exact Set.disjoint_left.1 (disjoint_openCell_closedEdgeSet (by omega) hQb he')
          hpQ.2 hp_cl)
    (fun p hp_sp hp_not ↦ by
      have hnot₁ : p ∉ ⋃ e ∈ sphericalVoronoiEdgePairs (k - 1) A, closedEdgeSet A e.1 e.2 :=
        fun h ↦ hp_not (by
          obtain ⟨e, he, hp_cl⟩ := Set.mem_iUnion₂.1 h
          exact Set.mem_biUnion (mem_sphericalBrillouinEdgePairs_iff.2 (Or.inl he)) hp_cl)
      have hnot₂ : p ∉ ⋃ e ∈ sphericalVoronoiEdgePairs k A, closedEdgeSet A e.1 e.2 :=
        fun h ↦ hp_not (by
          obtain ⟨e, he, hp_cl⟩ := Set.mem_iUnion₂.1 h
          exact Set.mem_biUnion (mem_sphericalBrillouinEdgePairs_iff.2 (Or.inr he)) hp_cl)
      obtain ⟨Q₁, hQ₁, hp₁⟩ :=
        mem_openCell_of_notMem_biUnion_closedEdgeSet hgp (by omega) (by omega) hp_sp hnot₁ hA
      obtain ⟨Q₂, hQ₂, hp₂⟩ :=
        mem_openCell_of_notMem_biUnion_closedEdgeSet hgp (by omega) hkn hp_sp hnot₂ hA
      exact ⟨⟨(Q₁, Q₂), mem_sphericalBrillouinRegions_iff.2
        ⟨(mem_sphericalVoronoiRegions_iff.1 hQ₁).1,
         (mem_sphericalVoronoiRegions_iff.1 hQ₂).1, ⟨p, hp₁, hp₂⟩⟩⟩, hp₁, hp₂⟩)
    (fun Q ↦ by
      rcases mem_sphericalBrillouinRegions_iff.1 Q.2 with ⟨-, hQb, hne⟩
      rcases Finset.mem_powersetCard.1 hQb with ⟨hQbA, hQbc⟩
      have hQ₂_ne : Q.1.2.Nonempty := Finset.card_pos.1 (by omega)
      have hAQ₂_ne : (A \ Q.1.2).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQbA]; omega
      exact isConnected_sphericalVoronoiOpenCell_inter_sdiff_singleton hA hgp hQ₂_ne hAQ₂_ne
        hne pInf.1)
  rw [Nat.card_eq_fintype_card (α := ↥(sphericalBrillouinRegions k A)), Fintype.card_coe] at hnat
  exact hnat

end BrillouinPlanarDrawing

/-! ### Euler's Region Formula -/

section BrillouinEuler

/-- Euler's region formula for the spherical order-$k$ Brillouin tessellation (`2 ≤ k ≤ n - 1`):
`r_{Bri,k} = e_{Bri,k} - v_{Bri,k} + 2`. -/
theorem card_sphericalBrillouinRegions_eq {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk2 : 2 ≤ k) (hkn : k ≤ A.card - 1) :
    (sphericalBrillouinRegions k A).card =
      (sphericalBrillouinEdgePairs k A).card - (sphericalBrillouinVertices k A).card + 2 := by
  classical
  obtain ⟨Q₀₁, Q₀₂, pInf₀, hQ₀₁, hQ₀₂, hpInf₁, hpInf₂⟩ :=
    exists_mem_brillouin_openCell_inter hA hgp hk2 hkn
  let pInf : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨pInf₀, (mem_sphericalVoronoiOpenCell_iff.1 hpInf₁).1⟩
  have hpInf_notE : ∀ e ∈ sphericalBrillouinEdgePairs k A, pInf.1 ∉ closedEdgeSet A e.1 e.2 := by
    intro e he
    rw [mem_sphericalBrillouinEdgePairs_iff] at he
    rcases he with he' | he'
    · exact Set.disjoint_left.1 (disjoint_openCell_closedEdgeSet (by omega) hQ₀₁ he') hpInf₁
    · exact Set.disjoint_left.1 (disjoint_openCell_closedEdgeSet (by omega) hQ₀₂ he') hpInf₂
  have hD := briPlanarDrawing hk2 hA hgp pInf hpInf_notE
  have heul := hD.euler_formula
  have hF_card := briRegions_natCard hk2 hkn hA hgp pInf hpInf_notE
  have hconn := brillouinSubdivGraph_connected hk2 hkn hA hgp
  have hc_one : Nat.card (brillouinSubdivGraph (k := k) hA hgp).ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.2 hconn
  have he_card := ncard_edgeSet_brillouinSubdivGraph (k := k) hA hgp
  have hv_card :
      Nat.card (↥(sphericalBrillouinVertices k A) ⊕ ↥(sphericalBrillouinEdgePairs k A)) =
        (sphericalBrillouinVertices k A).card + (sphericalBrillouinEdgePairs k A).card := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥(sphericalBrillouinVertices k A)),
      Nat.card_eq_fintype_card (α := ↥(sphericalBrillouinEdgePairs k A)),
      Fintype.card_coe, Fintype.card_coe]
  have hv_le_e :
      (sphericalBrillouinVertices k A).card ≤ (sphericalBrillouinEdgePairs k A).card := by
    have hv_union : (sphericalBrillouinVertices k A).card ≤
        (sphericalVoronoiVertices (k - 1) A).card + (sphericalVoronoiVertices k A).card := by
      rw [sphericalBrillouinVertices_def]
      exact Finset.card_union_le _ _
    have he_sum : (sphericalBrillouinEdgePairs k A).card =
        (sphericalVoronoiEdgePairs (k - 1) A).card + (sphericalVoronoiEdgePairs k A).card := by
      rw [sphericalBrillouinEdgePairs_def,
        Finset.card_union_of_disjoint (disjoint_sphericalVoronoiEdgePairs_pred hk2 A)]
    have ht1 := two_mul_edges_eq_three_mul_vertices (k := k - 1) hA hgp
    have ht2 := two_mul_edges_eq_three_mul_vertices (k := k) hA hgp
    omega
  rw [hv_card, hF_card, he_card, hc_one] at heul
  omega

end BrillouinEuler

end Papers.arxiv_2204_01077

end
