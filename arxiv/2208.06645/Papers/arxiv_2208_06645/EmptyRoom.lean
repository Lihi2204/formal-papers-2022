module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John K. Aceti, Jeremy Brazas, "Elements of
   higher homotopy groups undetectable by polyhedral approximation", arXiv:2208.06645 (v2),
   https://arxiv.org/abs/2208.06645, DOI: https://doi.org/10.2140/pjm.2023.322.221. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06645.IteratedSubdivision
public import Papers.arxiv_2208_06645.SpanierDefs

import all TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.OfMap
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph
import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Presentation.Basic
import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# The Higher-Dimensional Empty Room Lemma

Formalization of Lemma 3.6 (, lines 315–321 of Aceti–Brazas,
`arXiv:2208.06645v2`): for all `m, n ∈ ℕ` with `n ≥ 1`, any open cover `𝒰` of `X`, and any pointed
continuous map `f : (|\mathrm{sd}^m \Delta_{n+1}|_n, \mathbf{o}) \to (X, x₀)` sending each
`(n + 1)`-simplex boundary into some member of `𝒰`, `f_#` maps `π_n` into `π_n^{Sp}(𝒰, x₀)`.

- **Pullback reduction**: reduces `X : Type u` to `relSpanierGroup n 𝒲 o = ⊤` on
  `K_n = (\mathrm{sd}^m \Delta_{n+1})_n`.
- **Higher dimensions `n = d + 2`** (lines 320–321): contractibility of `|K|` yields
  `(d + 1)`-connectivity of `|K_n|`, bijectivity of Hurewicz, and simplicial cycle decomposition.
- **Dimension `n = 1`** (`\cite{BFThickSpan}`): puncturing 2-simplex barycenters gives a radial
  retraction onto `|K_1|`, and Seifert–van Kampen (`ker_vanKampenLift`) generates the kernel in `𝒲`.

Main declarations: `relSpanierGroup_skeleton_iteratedStandardSimplex_eq_top`,
`range_mapHom_skeleton_iteratedStandardSimplex_le_relSpanierGroup`, and
`mapHom_mem_relSpanierGroup_of_forall_simplex_subset`.

## Source correspondence

- `Revised_arxiv_Spanier_Group_Manuscript.tex` (`arXiv:2208.06645v2`,
  Section 3, , lines 315–321).

## Formalization Notes

None.
-/

public section
noncomputable section

open CategoryTheory Function Metric Set TopologicalSpace
open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)
open scoped Topology Topology.Homotopy Monoid.Coprod

universe u
namespace Papers.arxiv_2208_06645

/-! ### Contractibility of `|\mathrm{sd}^m \Delta_k|` and low-degree skeletal connectivity -/

private theorem contractibleSpace_realization_iteratedStandardSimplex (k m : ℕ) :
    ContractibleSpace (Realization (iteratedBarycentricSubdivision (standardSimplex k) m)) := by
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).contractibleSpace ⟨0, by simp⟩
  have := (realizationTopHomeomorphClosedBall k).contractibleSpace
  exact (iteratedBarycentricSubdivisionHomeomorph (standardSimplex k) m).contractibleSpace
private theorem subsingleton_homotopyGroup_of_contractibleSpace {N Y : Type*}
    [TopologicalSpace Y] [Finite N] [ContractibleSpace Y] (y : Y) :
    Subsingleton (HomotopyGroup N Y y) :=
  let ⟨e⟩ := ContractibleSpace.hequiv_unit Y
  (HomotopyGroup.equivOfHomotopyEquiv (N := N) e y).subsingleton
private theorem subsingleton_homotopyGroup_of_homeomorph {N X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [Finite N] (e : X ≃ₜ Y) (x : X)
    [Subsingleton (HomotopyGroup N Y (e x))] : Subsingleton (HomotopyGroup N X x) :=
  have : Subsingleton (HomotopyGroup N Y (e.toHomotopyEquiv x)) := ‹_›
  (HomotopyGroup.equivOfHomotopyEquiv (N := N) e.toHomotopyEquiv x).subsingleton
private theorem skeleton_realization_connectivity {ι : Type} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [ContractibleSpace (Realization K)] (r : ℕ) (hr : 0 < r)
    (z : Realization (K.skeleton r)) :
    PathConnectedSpace (Realization (K.skeleton r)) ∧
      ∀ k < r, Subsingleton (HomotopyGroup (Fin k) (Realization (K.skeleton r)) z) := by
  let _ := realizationCWComplex K
  let A : Set (Realization K) := range (realizationMap (K.skeleton_le r))
  have hA : (Topology.RelCWComplex.skeletonLT (univ : Set (Realization K)) (r + 1) :
      Set (Realization K)) = A := by
    simpa [Topology.RelCWComplex.skeleton, Nat.cast_add, Nat.cast_one] using
      K.skeleton_realizationCWComplex r
  have hAC : A ⊆ (univ : Set (Realization K)) := subset_univ A
  let eA : Realization (K.skeleton r) ≃ₜ A :=
    (isClosedEmbedding_realizationMap (K.skeleton_le r)).isEmbedding.toHomeomorph
  have : PathConnectedSpace (univ : Set (Realization K)) :=
    (Homeomorph.Set.univ (Realization K)).symm.toHomotopyEquiv.pathConnectedSpace
  have : PathConnectedSpace A :=
    ⟨⟨eA z⟩, fun a b ↦ (TauCeti.joined_skeletonLT_iff hr hA hAC).mp (PathConnectedSpace.joined _ _)⟩
  refine ⟨eA.symm.toHomotopyEquiv.pathConnectedSpace, fun k hk ↦ ?_⟩
  have : Subsingleton (HomotopyGroup (Fin k) (univ : Set (Realization K))
      (ContinuousMap.inclusion hAC (eA z))) := by
    have := subsingleton_homotopyGroup_of_contractibleSpace (N := Fin k)
      ((Homeomorph.Set.univ (Realization K)) (ContinuousMap.inclusion hAC (eA z)))
    exact subsingleton_homotopyGroup_of_homeomorph (Homeomorph.Set.univ (Realization K)) _
  have : Subsingleton (HomotopyGroup (Fin k) A (eA z)) :=
    (TauCeti.injective_homotopyGroupMap_skeletonLT (N := Fin k) (by simpa using hk)
      hA hAC (eA z)).subsingleton
  exact subsingleton_homotopyGroup_of_homeomorph eA z

/-! ### Higher-dimensional case `n = d + 2`: Hurewicz and ordered simplicial homology -/

section HigherDimension

open TauCeti (OrderedSimplicialChain orderedSimplicialChainComplex orderedSimplicialChainComplexMap
  orderedSimplicialHomologyIsoSingularHomology cellularChainComplexRealizationIso
  cellularChainComplexMap cellularSingularHomologyIsoUniv)
open HomologicalComplex (homologyMap)
open HomotopyGroup (hurewiczIntHom hurewiczAddEquiv)

private theorem orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    {α β : Type} [LinearOrder α] [LinearOrder β]
    {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
    (φ : SimplicialMap A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
    (hφ : ∀ q (c : RealizationCell A q), StrictMonoOn φ (↑c.1.1 : Set α)) (q : ℕ) :
    homologyMap (orderedSimplicialChainComplexMap ℤ φ) q ≫
        (orderedSimplicialHomologyIsoSingularHomology B ℤ q).hom =
      (orderedSimplicialHomologyIsoSingularHomology A ℤ q).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom φ.realizationMap) := by
  let _ := realizationCWComplex A; let _ := realizationCWComplex B
  have hinv : (cellularChainComplexRealizationIso A ℤ).inv ≫
      cellularChainComplexMap (univ : Set (Realization A)) (univ : Set (Realization B))
        φ.isCellular_realizationMap (ModuleCat.of ℤ ℤ) =
      orderedSimplicialChainComplexMap ℤ φ ≫ (cellularChainComplexRealizationIso B ℤ).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← φ.cellularChainComplexRealizationIso_hom_naturality hφ,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 : homologyMap (orderedSimplicialChainComplexMap ℤ φ) q ≫
      homologyMap (cellularChainComplexRealizationIso B ℤ).inv q =
      homologyMap (cellularChainComplexRealizationIso A ℤ).inv q ≫
      homologyMap (cellularChainComplexMap (univ : Set (Realization A))
        (univ : Set (Realization B)) φ.isCellular_realizationMap (ModuleCat.of ℤ ℤ)) q := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      (congrArg (fun f ↦ homologyMap f q) hinv).symm
  have h2 := TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality
    (univ : Set (Realization A)) (univ : Set (Realization B)) φ.isCellular_realizationMap
    (ModuleCat.of ℤ ℤ) q
  have h3 := congrArg (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj
    (ModuleCat.of ℤ ℤ)).map) (show TopCat.ofHom (φ.realizationMap.restrictPreimage univ) ≫
      (TopCat.isoOfHomeo (Homeomorph.Set.univ (Realization B))).hom =
      (TopCat.isoOfHomeo (Homeomorph.Set.univ (Realization A))).hom ≫
        TopCat.ofHom φ.realizationMap by ext; rfl)
  rw [Functor.map_comp, Functor.map_comp] at h3
  change homologyMap (orderedSimplicialChainComplexMap ℤ φ) q ≫
      (homologyMap (cellularChainComplexRealizationIso B ℤ).inv q ≫
        (cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) q).hom) =
    (homologyMap (cellularChainComplexRealizationIso A ℤ).inv q ≫
        (cellularSingularHomologyIsoUniv (ModuleCat.of ℤ ℤ) q).hom) ≫
      ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom φ.realizationMap)
  rw [TauCeti.cellularSingularHomologyIsoUniv_hom, TauCeti.cellularSingularHomologyIsoUniv_hom]
  simp only [← Category.assoc]; rw [h1]; simp only [Category.assoc]; rw [reassoc_of% h2]
  exact congrArg _ (congrArg _ h3)
private def subcomplexInclusion {ι : Type} [LinearOrder ι] {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) :
    SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE id ((SimplicialMap.map_le_iff id).mpr fun σ hσ ↦ by
    rw [Finset.image_id, mem_toPreAbstractSimplicialComplex]; exact hLK hσ)
private def subcomplexChainEquiv {ι : Type} {L K : AbstractSimplicialComplex ι}
    (hLK : L ≤ K) {r q : ℕ} (hfull : ∀ σ ∈ K, σ.card ≤ r + 1 → σ ∈ L) (hq : q ≤ r) :
    OrderedSimplicialChain L ℤ q ≃ₗ[ℤ] OrderedSimplicialChain K ℤ q :=
  Finsupp.domLCongr
    { toFun := fun c ↦ ⟨⟨c.1.1, hLK c.1.2⟩, c.2⟩
      invFun := fun c ↦ ⟨⟨c.1.1, hfull c.1.1 c.1.2 (by omega)⟩, c.2⟩
      left_inv := fun _ ↦ RealizationCell.ext rfl, right_inv := fun _ ↦ RealizationCell.ext rfl }
private theorem subcomplexChainEquiv_eq_map {ι : Type} [LinearOrder ι]
    {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) {r q : ℕ}
    (hfull : ∀ σ ∈ K, σ.card ≤ r + 1 → σ ∈ L) (hq : q ≤ r) :
    (subcomplexChainEquiv hLK hfull hq).toLinearMap =
      OrderedSimplicialChain.map ℤ (subcomplexInclusion hLK) q := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  have hmono : StrictMonoOn (subcomplexInclusion hLK) (↑c.1.1 : Set ι) := by
    rw [subcomplexInclusion, SimplicialMap.coe_ofMapLE]; exact strictMonoOn_id
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    subcomplexChainEquiv, Finsupp.domLCongr_single,
    OrderedSimplicialChain.map_single_of_strictMonoOn _ c hmono]
  congr 1; apply RealizationCell.ext; simp [subcomplexInclusion, SimplicialMap.coe_ofMapLE]
private theorem mem_boundary_of_card_le {d : ℕ} {σ : Finset (Fin (d + 4))}
    (hσ : σ ∈ standardSimplex (d + 3)) (hc : σ.card ≤ d + 3) :
    σ ∈ standardSuccSimplexBoundary (d + 2) :=
  mem_standardSuccSimplexBoundary_iff.mpr
    ⟨(standardSimplex (d + 3)).isRelLowerSet_faces.prop_of_mem hσ,
      Finset.ssubset_univ_iff.mpr fun hu ↦ by have := hu ▸ hc; simp at this⟩
private def boundaryFundamentalChain (d : ℕ) :
    OrderedSimplicialChain (standardSuccSimplexBoundary (d + 2)) ℤ (d + 2) :=
  (subcomplexChainEquiv (le_top : standardSuccSimplexBoundary (d + 2) ≤ standardSimplex (d + 3))
    (fun _ ↦ mem_boundary_of_card_le) le_rfl).symm
    (OrderedSimplicialChain.boundary ℤ (d + 2) (Finsupp.single
      (⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩ :
        RealizationCell (standardSimplex (d + 3)) (d + 3)) 1))
private theorem boundary_boundaryFundamentalChain (d : ℕ) :
    OrderedSimplicialChain.boundary ℤ (d + 1) (boundaryFundamentalChain d) = 0 := by
  let hle : standardSuccSimplexBoundary (d + 2) ≤ standardSimplex (d + 3) := le_top
  let e₁ := subcomplexChainEquiv hle (fun _ ↦ mem_boundary_of_card_le) (Nat.le_succ (d + 1))
  let e₂ := subcomplexChainEquiv hle (fun _ ↦ mem_boundary_of_card_le) le_rfl
  apply e₁.injective; rw [map_zero]; change e₁.toLinearMap _ = 0; rw [subcomplexChainEquiv_eq_map]
  have hcomm := LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map (R := ℤ)
    (subcomplexInclusion hle) (d + 1)).symm (boundaryFundamentalChain d)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, ← subcomplexChainEquiv_eq_map hle (fun _ ↦ mem_boundary_of_card_le) le_rfl,
    show e₂.toLinearMap (boundaryFundamentalChain d) = _ from e₂.apply_symm_apply _]
  exact LinearMap.congr_fun (OrderedSimplicialChain.boundary_boundary (R := ℤ) (d + 1)) _
private def cellBoundarySimplicialMap {ι : Type} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {d : ℕ} (cell : RealizationCell K (d + 3)) :
    SimplicialMap (standardSuccSimplexBoundary (d + 2)).toPreAbstractSimplicialComplex
      (K.skeleton (d + 2)).toPreAbstractSimplicialComplex :=
  SimplicialMap.ofMapLE cell.vertexEmbedding <|
    (SimplicialMap.map_le_iff cell.vertexEmbedding).mpr fun σ hσ ↦ by
      obtain ⟨hne, hssub⟩ := mem_standardSuccSimplexBoundary_iff.mp hσ
      have hcard_lt : σ.card < d + 4 := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hssub
      refine mem_skeleton.mpr ⟨K.isRelLowerSet_faces.mem_of_le cell.1.2
        (cell.image_vertexEmbedding ▸ Finset.image_subset_image hssub.subset) (hne.image _), ?_⟩
      rw [Finset.card_image_of_injective _ cell.vertexEmbedding.injective]; omega
private theorem map_skeletonInclusion_map_cellBoundary {ι : Type} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (cell : RealizationCell K (d + 3)) :
    OrderedSimplicialChain.map ℤ (subcomplexInclusion (K.skeleton_le (d + 2))) (d + 2)
        (OrderedSimplicialChain.map ℤ (cellBoundarySimplicialMap cell) (d + 2)
          (boundaryFundamentalChain d)) =
      OrderedSimplicialChain.boundary ℤ (d + 2) (Finsupp.single cell 1) := by
  let hbd : standardSuccSimplexBoundary (d + 2) ≤ standardSimplex (d + 3) := le_top
  let topC : RealizationCell (standardSimplex (d + 3)) (d + 3) :=
    ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩
  let cellFull : SimplicialMap (standardSimplex (d + 3)).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
    SimplicialMap.ofMapLE cell.vertexEmbedding <|
      (SimplicialMap.map_le_iff cell.vertexEmbedding).mpr fun σ hσ ↦
        mem_toPreAbstractSimplicialComplex.mpr (K.isRelLowerSet_faces.mem_of_le cell.1.2
          (cell.image_vertexEmbedding ▸ Finset.image_subset_image (Finset.subset_univ _))
          (Finset.Nonempty.image hσ _))
  have hcomp_sm : (subcomplexInclusion (K.skeleton_le (d + 2))).comp
      (cellBoundarySimplicialMap cell) = cellFull.comp (subcomplexInclusion hbd) :=
    DFunLike.ext _ _ fun _ ↦ by
      simp [subcomplexInclusion, cellBoundarySimplicialMap, cellFull, SimplicialMap.coe_ofMapLE]
  have h1 := LinearMap.congr_fun (OrderedSimplicialChain.map_comp (R := ℤ)
    (cellBoundarySimplicialMap cell) (subcomplexInclusion (K.skeleton_le (d + 2))) (d + 2)).symm
    (boundaryFundamentalChain d)
  have h2 := LinearMap.congr_fun (OrderedSimplicialChain.map_comp (R := ℤ)
    (subcomplexInclusion hbd) cellFull (d + 2)) (boundaryFundamentalChain d)
  have hbd_map : OrderedSimplicialChain.map ℤ (subcomplexInclusion hbd) (d + 2)
      (boundaryFundamentalChain d) = OrderedSimplicialChain.boundary ℤ (d + 2)
      (Finsupp.single topC 1) := by
    rw [← subcomplexChainEquiv_eq_map hbd (fun _ ↦ mem_boundary_of_card_le) le_rfl]
    exact (subcomplexChainEquiv hbd (fun _ ↦ mem_boundary_of_card_le) le_rfl).apply_symm_apply _
  simp only [LinearMap.comp_apply] at h1 h2; rw [h1, hcomp_sm, h2, hbd_map]
  have hcomm := LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map (R := ℤ)
    cellFull (d + 2)).symm (Finsupp.single topC 1)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm, OrderedSimplicialChain.map_single_of_strictMonoOn _ _
    (by rw [SimplicialMap.coe_ofMapLE]; exact cell.strictMono_vertexEmbedding.strictMonoOn _)]
  congr 2; apply RealizationCell.ext; simp [topC, cellFull, SimplicialMap.coe_ofMapLE]
private abbrev chainTermIso {α : Type} [LinearOrder α] (L : AbstractSimplicialComplex α) (q : ℕ) :
    ModuleCat.of ℤ (OrderedSimplicialChain L ℤ q) ≅ (orderedSimplicialChainComplex L ℤ).X q :=
  (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := L) ℤ q)).symm
private theorem orderedChain_d_eq {α : Type} [LinearOrder α] (L : AbstractSimplicialComplex α)
    (q : ℕ) (x : OrderedSimplicialChain L ℤ (q + 1)) :
    (orderedSimplicialChainComplex L ℤ).d (q + 1) q ((chainTermIso L (q + 1)).hom.hom x) =
      (chainTermIso L q).hom.hom (OrderedSimplicialChain.boundary ℤ q x) :=
  ConcreteCategory.congr_hom (show (chainTermIso L (q + 1)).hom ≫
      (orderedSimplicialChainComplex L ℤ).d (q + 1) q =
      ModuleCat.ofHom (OrderedSimplicialChain.boundary ℤ q) ≫ (chainTermIso L q).hom by
    simp [chainTermIso, TauCeti.orderedSimplicialChainComplex_d]) x
private abbrev chainCyclesInclusion {α : Type} [LinearOrder α] (L : AbstractSimplicialComplex α)
    (d : ℕ) : LinearMap.ker (OrderedSimplicialChain.boundary (K := L) ℤ (d + 1)) →ₗ[ℤ]
      (orderedSimplicialChainComplex L ℤ).X (d + 2) :=
  (chainTermIso L (d + 2)).hom.hom ∘ₗ Submodule.subtype _
private theorem chainCyclesInclusion_d {α : Type} [LinearOrder α] (L : AbstractSimplicialComplex α)
    (d : ℕ) (z : LinearMap.ker (OrderedSimplicialChain.boundary (K := L) ℤ (d + 1))) :
    (orderedSimplicialChainComplex L ℤ).d (d + 2) (d + 1) (chainCyclesInclusion L d z) = 0 := by
  change (orderedSimplicialChainComplex L ℤ).d _ _ ((chainTermIso L (d + 2)).hom.hom z.1) = 0
  rw [orderedChain_d_eq, z.2, map_zero]
private def chainHomologyLinearMap {α : Type} [LinearOrder α] (L : AbstractSimplicialComplex α)
    (d : ℕ) :
    LinearMap.ker (OrderedSimplicialChain.boundary (K := L) ℤ (d + 1)) →ₗ[ℤ]
      ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) (d + 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization L)) :=
  (orderedSimplicialHomologyIsoSingularHomology L ℤ (d + 2)).hom.hom ∘ₗ
    (orderedSimplicialChainComplex L ℤ).moduleCatHomologyClass (m := d + 1) (by simp)
      (chainCyclesInclusion L d) (chainCyclesInclusion_d L d)
private theorem chainHomologyLinearMap_surjective {α : Type} [LinearOrder α]
    (L : AbstractSimplicialComplex α) (d : ℕ) : Function.Surjective (chainHomologyLinearMap L d) :=
  (orderedSimplicialHomologyIsoSingularHomology L ℤ (d + 2)).toLinearEquiv.surjective.comp
    ((orderedSimplicialChainComplex L ℤ).moduleCatHomologyClass_surjective
      (m := d + 1) (by simp) (chainCyclesInclusion L d) (chainCyclesInclusion_d L d) fun x hx ↦
      ⟨⟨(chainTermIso L (d + 2)).inv.hom x, (chainTermIso L (d + 1)).toLinearEquiv.injective <| by
          rw [map_zero]; change (chainTermIso L (d + 1)).hom.hom _ = 0
          rwa [← orderedChain_d_eq L (d + 1), (chainTermIso L (d + 2)).inv_hom_id_apply]⟩,
        (chainTermIso L (d + 2)).inv_hom_id_apply x⟩)
private theorem chainHomologyLinearMap_naturality {α β : Type} [LinearOrder α] [LinearOrder β]
    {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β}
    (φ : SimplicialMap A.toPreAbstractSimplicialComplex B.toPreAbstractSimplicialComplex)
    (hφ : ∀ q (c : RealizationCell A q), StrictMonoOn φ (↑c.1.1 : Set α)) (d : ℕ)
    (z : LinearMap.ker (OrderedSimplicialChain.boundary (K := A) ℤ (d + 1))) :
    (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) (d + 2)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom φ.realizationMap)).hom
      (chainHomologyLinearMap A d z) =
    chainHomologyLinearMap B d
      ⟨OrderedSimplicialChain.map ℤ φ (d + 2) z.1, by
        simpa [z.2] using LinearMap.congr_fun
          (OrderedSimplicialChain.boundary_comp_map (R := ℤ) φ (d + 1)) z.1⟩ := by
  let g := (OrderedSimplicialChain.map ℤ φ (d + 2)).restrict
    (p := LinearMap.ker (OrderedSimplicialChain.boundary (K := A) ℤ (d + 1)))
    (q := LinearMap.ker (OrderedSimplicialChain.boundary (K := B) ℤ (d + 1))) fun w hw ↦ by
      simpa [LinearMap.mem_ker.mp hw] using LinearMap.congr_fun
        (OrderedSimplicialChain.boundary_comp_map (R := ℤ) φ (d + 1)) w
  have hhom := HomologicalComplex.homologyMap_moduleCatHomologyClass (n := d + 2) (m := d + 1)
    (by simp) (chainCyclesInclusion A d) (chainCyclesInclusion_d A d)
    (orderedSimplicialChainComplexMap ℤ φ) (chainCyclesInclusion B d) (chainCyclesInclusion_d B d)
    g (fun w ↦ ConcreteCategory.congr_hom (show (chainTermIso A (d + 2)).hom ≫
        (orderedSimplicialChainComplexMap ℤ φ).f (d + 2) =
        ModuleCat.ofHom (OrderedSimplicialChain.map ℤ φ (d + 2)) ≫ (chainTermIso B (d + 2)).hom by
      simp [chainTermIso, TauCeti.orderedSimplicialChainComplexMap_f]) w.1) z
  exact (ConcreteCategory.congr_hom
    (orderedSimplicialHomologyIsoSingularHomology_hom_naturality φ hφ (d + 2)).symm
    ((orderedSimplicialChainComplex A ℤ).moduleCatHomologyClass (m := d + 1) (by simp)
      (chainCyclesInclusion A d) (chainCyclesInclusion_d A d) z)).trans
    (by rw [ConcreteCategory.comp_apply, hhom]; rfl)
private theorem exists_boundary_eq_of_contractibleSpace {ι : Type} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [ContractibleSpace (Realization K)] (d : ℕ)
    {z : OrderedSimplicialChain K ℤ (d + 2)}
    (hz : OrderedSimplicialChain.boundary ℤ (d + 1) z = 0) :
    ∃ c : OrderedSimplicialChain K ℤ (d + 3), OrderedSimplicialChain.boundary ℤ (d + 2) c = z := by
  let C := orderedSimplicialChainComplex K ℤ
  have := ModuleCat.subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ ℤ)
    (TopCat.of (Realization K)) (d + 1)
  have : Subsingleton (C.homology (d + 2)) :=
    (orderedSimplicialHomologyIsoSingularHomology K ℤ (d + 2)).toLinearEquiv.subsingleton
  let x : C.X (d + 2) := (chainTermIso K (d + 2)).hom.hom z
  have hx : C.d (d + 2) (d + 1) x = 0 := by
    change C.d _ _ ((chainTermIso K (d + 2)).hom.hom z) = 0; rw [orderedChain_d_eq, hz, map_zero]
  obtain ⟨y, hy⟩ := (C.moduleCat_homologyπ_eq_zero_iff (m := d + 3) (by simp)
    (C.moduleCatCyclesMk x (d + 1) (by simp) hx)).mp (Subsingleton.elim _ _)
  have hdy : C.d (d + 3) (d + 2) y = x := by simpa using congrArg (C.iCycles (d + 2)) hy
  refine ⟨(chainTermIso K (d + 3)).inv.hom y, (chainTermIso K (d + 2)).toLinearEquiv.injective ?_⟩
  change (chainTermIso K (d + 2)).hom.hom _ = x
  rwa [← orderedChain_d_eq K (d + 2), (chainTermIso K (d + 3)).inv_hom_id_apply]

private theorem relSpanierGroup_skeleton_succ_succ_eq_top (m d : ℕ)
    (𝒲 : OpenCover (Realization
      ((iteratedBarycentricSubdivision (standardSimplex (d + 3)) m).skeleton (d + 2))))
    (h𝒲 : ∀ σ ∈ iteratedBarycentricSubdivision (standardSimplex (d + 3)) m, σ.card = d + 4 →
      ∃ W ∈ 𝒲, ∀ z : Realization
        ((iteratedBarycentricSubdivision (standardSimplex (d + 3)) m).skeleton (d + 2)),
        z.1.support ⊆ σ → z ∈ W) :
    relSpanierGroup (d + 2) 𝒲
      (vertex ((iteratedBarycentricSubdivision (standardSimplex (d + 3)) m).skeleton (d + 2))
        (iteratedSingletonVertex (standardSimplex (d + 3)) m 0)) = ⊤ := by
  let ι := iteratedSubdivisionVertex (standardSimplex (d + 3)) m
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let K := iteratedBarycentricSubdivision (standardSimplex (d + 3)) m; let Kn := K.skeleton (d + 2)
  let o : Realization Kn := vertex Kn (iteratedSingletonVertex (standardSimplex (d + 3)) m 0)
  have := contractibleSpace_realization_iteratedStandardSimplex (d + 3) m
  obtain ⟨hpc_Kn, hconn_Kn⟩ := skeleton_realization_connectivity K (d + 2) (by omega) o
  let _ : PathConnectedSpace (Realization Kn) := hpc_Kn
  let hurEquiv := hurewiczAddEquiv (X := Realization Kn) (x := o) (n := d) hconn_Kn
  let hurHom := hurewiczIntHom (Realization Kn) o (d + 1)
  let M_sp := (relSpanierGroup (d + 2) 𝒲 o).toAddSubgroup.map hurHom
  let Bd := standardSuccSimplexBoundary (d + 2)
  let o_bd := standardSuccSimplexBoundaryOrigin (d + 2)
  have hconn_bd (k) (hk : k < d + 2) :
      Subsingleton (HomotopyGroup (Fin k) (Realization Bd) o_bd) := by
    let e_sp := pointedSimplexBoundaryHomeomorphSphere (d + 2)
    have := TauCeti.subsingleton_homotopyGroup_sphere_of_lt (N := Fin k) (n := d + 2) (by simp)
      (by simpa using hk) (e_sp o_bd)
    exact subsingleton_homotopyGroup_of_homeomorph e_sp o_bd
  let hurBd := hurewiczAddEquiv (n := d) hconn_bd
  let ζ₀ : LinearMap.ker (OrderedSimplicialChain.boundary (K := Bd) ℤ (d + 1)) :=
    ⟨boundaryFundamentalChain d, boundary_boundaryFundamentalChain d⟩
  let ζ₀_sing := chainHomologyLinearMap Bd d ζ₀
  let α₀ : π_ (d + 2) (Realization Bd) o_bd := Additive.toMul (hurBd.symm ζ₀_sing)
  have hα₀ : hurewiczIntHom (Realization Bd) o_bd (d + 1) (Additive.ofMul α₀) = ζ₀_sing := by
    have heq := hurBd.apply_symm_apply ζ₀_sing
    rwa [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply,
      ← HomotopyGroup.hurewiczIntHom_apply] at heq
  let term : RealizationCell K (d + 3) →
      LinearMap.ker (OrderedSimplicialChain.boundary (K := Kn) ℤ (d + 1)) :=
    fun cell ↦ ⟨OrderedSimplicialChain.map ℤ (cellBoundarySimplicialMap cell) (d + 2) ζ₀.1, by
      simpa [ζ₀.2] using LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map
        (R := ℤ) (cellBoundarySimplicialMap cell) (d + 1)) ζ₀.1⟩
  have hcell_mem (cell : RealizationCell K (d + 3)) :
      chainHomologyLinearMap Kn d (term cell) ∈ M_sp := by
    obtain ⟨W, hW_mem, hW_sub⟩ := h𝒲 cell.1.1 cell.1.2 cell.2
    let g := (cellBoundarySimplicialMap cell).realizationMap
    have hgW (x) : g x ∈ W := hW_sub (g x) <| by
      rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
        cellBoundarySimplicialMap, SimplicialMap.coe_ofMapLE, ← cell.image_vertexEmbedding]
      exact Finset.image_subset_image (Finset.subset_univ _)
    let Ws : Set (Realization Kn) := W
    let gW : C(Realization Bd, Ws) := ⟨fun x ↦ ⟨g x, hgW x⟩, g.continuous.subtype_mk hgW⟩
    let y₀ : Realization Kn := g o_bd; let p_cell : Path o y₀ := PathConnectedSpace.somePath o y₀
    let yW : Ws := ⟨y₀, hgW o_bd⟩
    let a_W : π_ (d + 2) Ws yW := HomotopyGroup.mapHom gW rfl α₀
    let β_cell : π_ (d + 2) (Realization Kn) o := pathConjugateEquiv (d + 2) p_cell
      (HomotopyGroup.mapHom (x := yW) (y := y₀) (ContinuousMap.subtypeVal (s := Ws)) rfl a_W)
    have hcomp_g : HomotopyGroup.mapHom (x := yW) (y := y₀)
        (ContinuousMap.subtypeVal (s := Ws)) rfl a_W =
        HomotopyGroup.map g (rfl : g o_bd = y₀) α₀ :=
      DFunLike.congr_fun (HomotopyGroup.mapHom_comp (N := Fin (d + 2)) (x := o_bd) (y := yW)
        (z := y₀) (ContinuousMap.subtypeVal (s := Ws)) rfl gW rfl) α₀
    rw [← chainHomologyLinearMap_naturality (cellBoundarySimplicialMap cell)
      (fun _ _ ↦ by rw [cellBoundarySimplicialMap, SimplicialMap.coe_ofMapLE]
                    exact cell.strictMono_vertexEmbedding.strictMonoOn _) d ζ₀]
    refine ⟨Additive.ofMul β_cell,
      pathConjugateEquiv_mapHom_mem_relSpanierGroup (d + 2) p_cell hW_mem (hgW o_bd) a_W, ?_⟩
    dsimp only [β_cell, hurHom]
    rw [pathConjugateEquiv_def, TauCeti.homotopyGroupMulEquivOfPath_apply, hcomp_g,
      HomotopyGroup.hurewiczIntHom_homotopyGroupTransport,
      HomotopyGroup.hurewiczIntHom_map g (rfl : g o_bd = y₀) α₀, hα₀]
  have hM_top (η) : η ∈ M_sp := by
    obtain ⟨z, rfl⟩ := chainHomologyLinearMap_surjective Kn d η
    obtain ⟨c, hc⟩ := exists_boundary_eq_of_contractibleSpace K d (z :=
        OrderedSimplicialChain.map ℤ (subcomplexInclusion (K.skeleton_le (d + 2))) (d + 2) z.1) <|
      by simpa [z.2] using LinearMap.congr_fun (OrderedSimplicialChain.boundary_comp_map
        (R := ℤ) (subcomplexInclusion (K.skeleton_le (d + 2))) (d + 1)) z.1
    have hz_eq : z = ∑ cell ∈ c.support, c cell • term cell := by
      let e_sk := subcomplexChainEquiv (K.skeleton_le (d + 2))
        (fun _ hσ hc ↦ mem_skeleton.mpr ⟨hσ, hc⟩) (le_rfl : d + 2 ≤ d + 2)
      apply Subtype.ext; apply e_sk.injective
      change e_sk.toLinearMap z.1 =
        e_sk.toLinearMap ((LinearMap.ker _).subtype (∑ cell ∈ c.support, c cell • term cell))
      rw [subcomplexChainEquiv_eq_map, ← hc]; conv_lhs => rw [← c.sum_single]
      rw [Finsupp.sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun cell _ ↦ ?_
      rw [show Finsupp.single cell (c cell) = c cell • Finsupp.single cell (1 : ℤ) by ext; simp,
        map_zsmul, map_zsmul, map_zsmul]
      exact congrArg (c cell • ·) (map_skeletonInclusion_map_cellBoundary cell).symm
    rw [hz_eq, map_sum]
    exact M_sp.sum_mem fun cell _ ↦ by
      rw [map_zsmul]; exact M_sp.zsmul_mem (hcell_mem cell) (c cell)
  rw [eq_top_iff]; intro a _
  obtain ⟨b, hb, hhur⟩ := hM_top (hurHom (Additive.ofMul a))
  have hinj_hur : Function.Injective hurHom := fun x y hxy ↦ hurEquiv.injective <| by
    rwa [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply,
      ← HomotopyGroup.hurewiczIntHom_apply, HomotopyGroup.hurewiczAddEquiv_apply,
      HomotopyGroup.hurewiczHom_apply, ← HomotopyGroup.hurewiczIntHom_apply]
  obtain rfl : b = Additive.ofMul a := hinj_hur hhur; exact hb

end HigherDimension

/-! ### Dimension-one case `n = 1`: punctured 2-simplices and Seifert–van Kampen -/

section DimensionOne

open FundamentalGroup (fundamentalGroupMulEquivOfPath mapOfEq)
open HomotopyGroup (pi1MulEquivFundamentalGroup)

private theorem pi1MulEquivFundamentalGroup_pathConjugateEquiv {Y : Type*} [TopologicalSpace Y]
    {x₀ y₀ : Y} (γ : Path x₀ y₀) (a : π_ 1 Y y₀) :
    pi1MulEquivFundamentalGroup (pathConjugateEquiv 1 γ a) =
      (fundamentalGroupMulEquivOfPath γ).symm (pi1MulEquivFundamentalGroup a) := by
  rw [pathConjugateEquiv_def, TauCeti.homotopyGroupMulEquivOfPath_apply]
  induction a using Quotient.inductionOn with
  | h f =>
    rw [TauCeti.homotopyGroupTransport_mk]
    let q : Path y₀ y₀ := genLoopEquivOfUnique (Fin 1) f
    let r : Path x₀ x₀ := genLoopEquivOfUnique (Fin 1) (TauCeti.GenLoop.transport γ.symm f)
    let H := TauCeti.GenLoop.collarHomotopyAlong γ.symm f
    let K_hom : (q : C(unitInterval, Y)).Homotopy (r : C(unitInterval, Y)) :=
      { toFun := fun ts ↦ H.toHomotopy (ts.1, fun _ ↦ ts.2)
        continuous_toFun := H.toHomotopy.continuous.comp (by fun_prop)
        map_zero_left := fun _ ↦ by simp [q, genLoopEquivOfUnique]
        map_one_left := fun _ ↦ by simp [r, genLoopEquivOfUnique] }
    have hK := (Path.Homotopic.map_trans_evalAt K_hom Path.id).pathCast q.source.symm r.target.symm
    rw [Path.cast_trans (Path.id.map q.continuous) (K_hom.evalAt 1)
        q.source.symm q.target.symm r.target.symm,
      Path.cast_trans (K_hom.evalAt 0) (Path.id.map r.continuous)
        q.source.symm r.source.symm r.target.symm,
      show (Path.id.map q.continuous).cast q.source.symm q.target.symm = q by ext; rfl,
      show (Path.id.map r.continuous).cast r.source.symm r.target.symm = r by ext; rfl,
      show (K_hom.evalAt 0).cast q.source.symm r.source.symm = γ.symm by
        ext t; exact H.map_boundary t (fun _ ↦ 0) ⟨0, Or.inl rfl⟩,
      show (K_hom.evalAt 1).cast q.target.symm r.target.symm = γ.symm by
        ext t; exact H.map_boundary t (fun _ ↦ 1) ⟨0, Or.inr rfl⟩] at hK
    change FundamentalGroup.fromPath (.mk r) =
      (fundamentalGroupMulEquivOfPath γ).symm (FundamentalGroup.fromPath (.mk q))
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    refine CategoryTheory.End.ext ?_
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    exact (Path.Homotopic.refl_trans r).symm |>.trans
      ((Path.Homotopic.trans_symm γ).symm.hcomp (Path.Homotopic.refl r)) |>.trans
      (Path.Homotopic.trans_assoc γ γ.symm r) |>.trans ((Path.Homotopic.refl γ).hcomp hK.symm)
private theorem relSpanierGroup_one_normal {Y : Type*} [TopologicalSpace Y] (𝒲 : OpenCover Y)
    (x₀ : Y) : (relSpanierGroup 1 𝒲 x₀).Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  let γ : FundamentalGroup Y x₀ := pi1MulEquivFundamentalGroup g
  have hconj : g * h * g⁻¹ = γ • h := pi1MulEquivFundamentalGroup.injective <| by
    rw [TauCeti.pi1MulEquivFundamentalGroup_smul, MulAut.conj_apply, map_mul, map_mul, map_inv]
  rw [hconj]; obtain ⟨γ_q⟩ := γ; obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ_q
  let φ := pathConjugateEquiv 1 p.symm
  rw [show (FundamentalGroup.fromPath (.mk p) : FundamentalGroup Y x₀) • h = φ h by
    rw [TauCeti.fundamentalGroup_smul_eq_homotopyGroupMulEquivOfPath]
    simp [φ, pathConjugateEquiv_def]]
  have hmap_le : (relSpanierGroup 1 𝒲 x₀).map φ.toMonoidHom ≤ relSpanierGroup 1 𝒲 x₀ := by
    rw [Subgroup.map_le_iff_le_comap]; conv_lhs => rw [relSpanierGroup_def]
    refine iSup₂_le fun U hU ↦ iSup₂_le fun y₀ hy₀ ↦ iSup_le fun α z hz ↦ ?_
    obtain ⟨a, rfl⟩ := (mem_pathConjSubgroup_iff 1 α U hy₀).mp hz
    rw [Subgroup.mem_comap]
    change pathConjugateEquiv 1 p.symm (pathConjugateEquiv 1 α _) ∈ relSpanierGroup 1 𝒲 x₀
    rw [← pathConjugateEquiv_trans]
    exact pathConjugateEquiv_mapHom_mem_relSpanierGroup 1 (p.symm.trans α) hU hy₀ a
  exact hmap_le ⟨h, hh, rfl⟩
private theorem normal_comap {G H : Type*} [Group G] [Group H] {N : Subgroup H} [hN : N.Normal]
    (f : G →* H) : (N.comap f).Normal :=
  ⟨fun _ hx g ↦ by rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact hN.conj_mem _ hx (f g)⟩
private def subtypeSubsetHomeomorph {X : Type*} [TopologicalSpace X] {P S : Set X} (hSP : S ⊆ P) :
    {y : P | y.1 ∈ S} ≃ₜ S :=
  { toFun := fun y ↦ ⟨y.1.1, y.2⟩, invFun := fun x ↦ ⟨⟨x.1, hSP x.2⟩, x.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
private theorem fundamentalGroupMap_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : X)
    (γ : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x γ =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x γ) :=
  CategoryTheory.End.ext (FundamentalGroupoid.map_comp_map g f γ.asHom)
private theorem bijective_fundamentalGroupMap_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (e : C(X, Y)) x) :=
  (funext fun g ↦ by rw [← FundamentalGroup.mapOfEq_rfl (e : C(X, Y)),
    FundamentalGroup.homeomorphMulEquiv_apply] :
    ⇑(FundamentalGroup.map (e : C(X, Y)) x) = ⇑(FundamentalGroup.homeomorphMulEquiv e x)) ▸
    (FundamentalGroup.homeomorphMulEquiv e x).bijective
private theorem ker_fundamentalGroupMap_subset_normalClosure {Y : Type*} [TopologicalSpace Y]
    {A B : Set Y} {x : Y} (hxA : x ∈ A) (hxB : x ∈ B) (hCover : interior A ∪ interior B = univ)
    (hA : IsPathConnected A) (hB : IsPathConnected B) (hAB : IsPathConnected (A ∩ B)) :
    (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩).ker ≤
      Subgroup.normalClosure (range (mapOfEq (x := ⟨x, mem_inter hxA hxB⟩) (y := ⟨x, hxA⟩)
        (ContinuousMap.inclusion inter_subset_left) rfl)) := by
  intro g hg
  let M : Subgroup (FundamentalGroup A ⟨x, hxA⟩) := Subgroup.normalClosure
    (range (mapOfEq (x := ⟨x, mem_inter hxA hxB⟩) (y := ⟨x, hxA⟩)
      (ContinuousMap.inclusion inter_subset_left) rfl))
  have : M.Normal := Subgroup.normalClosure_normal
  let oneHom : FundamentalGroup B ⟨x, hxB⟩ →* FundamentalGroup A ⟨x, hxA⟩ := 1
  let proj := Monoid.Coprod.lift (MonoidHom.id (FundamentalGroup A ⟨x, hxA⟩)) oneHom
  have : (M.comap proj).Normal := normal_comap proj
  have hproj_inl (u) : proj (Monoid.Coprod.inl u) = u :=
    DFunLike.congr_fun (Monoid.Coprod.lift_comp_inl (MonoidHom.id _) oneHom) u
  have hproj_inr (v) : proj (Monoid.Coprod.inr v) = 1 :=
    DFunLike.congr_fun (Monoid.Coprod.lift_comp_inr (MonoidHom.id _) oneHom) v
  have hrel_le : TauCeti.vanKampenRelations A B x hxA hxB ≤ M.comap proj := by
    rw [TauCeti.vanKampenRelations_def]; refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨h, rfl⟩
    erw [Subgroup.mem_comap, map_mul, map_inv, hproj_inl, hproj_inr, inv_one, mul_one]
    exact Subgroup.subset_normalClosure ⟨h, DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl _) h⟩
  have hinl_ker : Monoid.Coprod.inl g ∈ (TauCeti.vanKampenLift A B x hxA hxB).ker := by
    rwa [MonoidHom.mem_ker, TauCeti.vanKampenLift_apply_inl]
  rw [TauCeti.ker_vanKampenLift hxA hxB hCover hA hB hAB] at hinl_ker
  exact hproj_inl g ▸ hrel_le hinl_ker
private theorem continuous_finset_inf' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t _ hne ih =>
    simp_rw [Finset.inf'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
private abbrev TopSimplex2 {ι : Type} (K : AbstractSimplicialComplex ι) :=
  {σ : Finset ι // σ ∈ K ∧ σ.card = 3}
private def barycenter2 {ι : Type} (K : AbstractSimplicialComplex ι) {σ : Finset ι}
    (hσ : σ ∈ K) : Realization K :=
  ⟨faceBarycenter K ⟨σ, hσ⟩, mem_realization_iff.mpr ⟨σ, hσ, faceBarycenter_mem K ⟨σ, hσ⟩⟩⟩
private theorem barycenter2_apply {ι : Type} [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = 3) (v : ι) :
    (barycenter2 K hσ).1 v = if v ∈ σ then (1 / 3 : ℝ) else 0 := by
  rw [barycenter2, faceBarycenter_apply, hcard]; norm_num
private theorem support_barycenter2 {ι : Type} (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = 3) : (barycenter2 K hσ).1.support = σ := by
  classical
  ext v; rw [Finsupp.mem_support_iff, barycenter2_apply K hσ hcard]; split_ifs with hv <;> simp [hv]
private def openSimplex2 {ι : Type} (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    Set (Realization K) := {x : Realization K | x.1.support = σ}
private theorem isOpen_openSimplex2 {ι : Type} (K : AbstractSimplicialComplex ι)
    (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) {σ : Finset ι} (hcard : σ.card = 3) :
    IsOpen (openSimplex2 K σ) := by
  have heq : openSimplex2 K σ = ⋂ v ∈ σ, K.openStarRealization v := by
    ext x
    simp only [openSimplex2, mem_ofPred_eq, mem_iInter, K.mem_openStarRealization_iff_mem_support]
    exact ⟨fun hx v hv ↦ hx ▸ hv, fun hsub ↦ (Finset.eq_of_subset_of_card_le hsub
      ((hmax x.1.support (support_mem K x)).trans hcard.symm.le)).symm⟩
  exact heq ▸ isOpen_biInter_finset fun v _ ↦ K.isOpen_openStarRealization v
private theorem openSimplex2_topology {ι : Type} (K : AbstractSimplicialComplex ι)
    {σ : Finset ι} (hσ : σ ∈ K) (hcard : σ.card = 3) :
    IsSimplyConnected (openSimplex2 K σ) ∧
      IsPathConnected (openSimplex2 K σ \ {barycenter2 K hσ}) := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_eq_finset (α := Fin 3) (s := σ) hcard.symm
  have hf_img : Finset.univ.image f = σ := by rwa [Finset.map_eq_image] at hf
  have hfK : Finset.univ.image f ∈ K := hf_img ▸ hσ
  let e := simplexClosedBallHomeomorph K f hfK
  let e_open : ball (0 : Fin 2 → ℝ) 1 ≃ₜ openSimplex2 K σ :=
    { toFun := fun v ↦ ⟨(e ⟨v.1, ball_subset_closedBall v.2⟩).1,
        ((simplexClosedBallHomeomorph_support_eq_iff K f hfK _).mpr
          (mem_ball_zero_iff.mp v.2)).trans hf_img⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, by rw [y.2, hf_img]⟩).1,
        mem_ball_zero_iff.mpr ((norm_simplexClosedBallHomeomorph_symm_lt_one_iff K f hfK _).mpr
          (y.2.trans hf_img.symm))⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨v.1, ball_subset_closedBall v.2⟩)
      right_inv := fun y ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, by rw [y.2, hf_img]⟩)
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  let b_D : openSimplex2 K σ := ⟨barycenter2 K hσ, support_barycenter2 K hσ hcard⟩
  let p₀ : ball (0 : Fin 2 → ℝ) 1 := e_open.symm b_D
  obtain ⟨r, hr, hball_r⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds p₀.2)
  have hrank : 1 < Module.rank ℝ (Fin 2 → ℝ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; norm_num
  have : PathConnectedSpace ↥(ball (0 : Fin 2 → ℝ) 1 \ {p₀.1}) :=
    ((convex_ball (0 : Fin 2 → ℝ) 1).starConvex p₀.2).pathConnectedSpace_diff_singleton hrank
      (half_pos hr) ((sphere_subset_closedBall.trans
        (closedBall_subset_ball (half_lt_self hr))).trans hball_r)
  have hrange : range (fun v : ↥(ball (0 : Fin 2 → ℝ) 1 \ {p₀.1}) ↦ (e_open ⟨v.1, v.2.1⟩).1) =
      openSimplex2 K σ \ {barycenter2 K hσ} := by
    ext x; constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(e_open ⟨v.1, v.2.1⟩).2, fun hx ↦ v.2.2 (mem_singleton_iff.mpr (congrArg Subtype.val
        (e_open.symm_apply_eq.mpr (Subtype.ext (mem_singleton_iff.mp hx) : _ = b_D).symm).symm))⟩
    · rintro ⟨hxD, hxne⟩; let w := e_open.symm ⟨x, hxD⟩
      exact ⟨⟨w.1, w.2, fun hw ↦ hxne (mem_singleton_iff.mpr (congrArg Subtype.val
        (e_open.symm.injective (Subtype.ext (mem_singleton_iff.mp hw)))))⟩,
        congrArg Subtype.val (e_open.apply_symm_apply ⟨x, hxD⟩)⟩
  exact ⟨e_open.symm.toHomotopyEquiv.simplyConnectedSpace_iff.mpr
    ((convex_ball (0 : Fin 2 → ℝ) 1).isSimplyConnected ⟨0, by simp⟩).simplyConnectedSpace,
    hrange ▸ isPathConnected_range (by fun_prop)⟩
private def puncturedRealization {ι : Type} (K : AbstractSimplicialComplex ι)
    (T : Finset (TopSimplex2 K)) : Set (Realization K) :=
  {x : Realization K | ∀ s ∈ T, x ≠ barycenter2 K s.2.1}
private theorem skeleton_mem_puncturedRealization {ι : Type} (K : AbstractSimplicialComplex ι)
    (T : Finset (TopSimplex2 K)) (z : Realization (K.skeleton 1)) :
    realizationMap (K.skeleton_le 1) z ∈ puncturedRealization K T := fun s _ heq ↦ by
  have hle : (realizationMap (K.skeleton_le 1) z).1.support.card ≤ 2 := by
    rw [realizationMap_val]; exact (mem_skeleton.mp (support_mem (K.skeleton 1) z)).2
  rw [heq, support_barycenter2 K s.2.1 s.2.2, s.2.2] at hle; omega
private def puncturedInclusion {ι : Type} (K : AbstractSimplicialComplex ι)
    [Fintype (TopSimplex2 K)] (T : Finset (TopSimplex2 K)) :
    C(puncturedRealization K Finset.univ, puncturedRealization K T) :=
  ContinuousMap.inclusion fun _ hx s _ ↦ hx s (Finset.mem_univ s)
private def puncturedInsertHomeomorph {ι : Type} (K : AbstractSimplicialComplex ι)
    [DecidableEq (TopSimplex2 K)] {T : Finset (TopSimplex2 K)} (s : TopSimplex2 K) :
    puncturedRealization K (insert s T) ≃ₜ
      ({y : puncturedRealization K T | y.1 ≠ barycenter2 K s.2.1} : Set _) :=
  { toFun := fun z ↦ ⟨⟨z.1, fun t ht ↦ z.2 t (Finset.mem_insert_of_mem ht)⟩,
      z.2 s (Finset.mem_insert_self s T)⟩
    invFun := fun y ↦ ⟨y.1.1, fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | htT
      exacts [y.2, y.1.2 t htT]⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }

section RadialRetract

variable {ι : Type} [Fintype ι] {K : AbstractSimplicialComplex ι}

private def baryMin (x : Realization K) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset ι).powersetCard 3,
    if hs : s.Nonempty then s.inf' hs (fun v ↦ x.1 v) else 0
private theorem continuous_baryMin (K : AbstractSimplicialComplex ι) :
    Continuous (baryMin (K := K)) := by
  classical
  unfold baryMin
  refine Finset.induction_on ((Finset.univ : Finset ι).powersetCard 3)
    (by simpa using continuous_const) fun s t hst ih ↦ ?_
  simp_rw [Finset.sum_insert hst]; refine Continuous.add ?_ ih
  split_ifs with hs
  · exact continuous_finset_inf' hs fun v _ ↦
      (continuous_apply v).comp (continuous_realization_coe K)
  · exact continuous_const
private theorem baryMin_eq (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) (x : Realization K) :
    baryMin x = if h : x.1.support.card = 3 then
      x.1.support.inf' (Finset.card_pos.mp (by omega)) (fun v ↦ x.1 v) else 0 := by
  classical
  have hzero (s : Finset ι) (hs : s.card = 3) (hne : s ≠ x.1.support) (hs_ne : s.Nonempty) :
      s.inf' hs_ne (fun v ↦ x.1 v) = 0 := by
    obtain ⟨w, hw_s, hw_not⟩ := Finset.not_subset.mp fun hsub ↦ hne
      (Finset.eq_of_subset_of_card_le hsub ((hmax _ (support_mem K x)).trans hs.symm.le))
    exact le_antisymm ((Finset.inf'_le (fun v ↦ x.1 v) hw_s).trans_eq
      (Finsupp.notMem_support_iff.mp hw_not))
      (Finset.le_inf' _ _ fun v _ ↦ Realization.nonneg K x v)
  split_ifs with hc
  · rw [baryMin, Finset.sum_eq_single x.1.support]
    · simp [Finset.card_pos.mp (by omega : 0 < x.1.support.card)]
    · intro s hs hne; split_ifs with hs_ne
      exacts [hzero s (Finset.mem_powersetCard.mp hs).2 hne hs_ne, rfl]
    · exact fun hnot ↦ (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩)).elim
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsc := (Finset.mem_powersetCard.mp hs).2
    split_ifs with hs_ne; exacts [hzero s hsc (fun heq ↦ hc (heq ▸ hsc)) hs_ne, rfl]
private theorem baryMin_lt_third (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) {x : Realization K}
    (hx : ∀ s : TopSimplex2 K, x ≠ barycenter2 K s.2.1) : baryMin x < 1 / 3 := by
  classical
  rw [baryMin_eq hmax]; split_ifs with h
  · by_contra hge; push Not at hge
    have hsum : ∑ v ∈ x.1.support, x.1 v = 1 := by
      simpa [Finsupp.sum] using Realization.sum_eq_one K x
    have hdiff : ∑ v ∈ x.1.support, (x.1 v - 1 / 3) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, h]; norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
      sub_nonneg.mpr (hge.trans (Finset.inf'_le (fun w ↦ x.1 w) hv))).mp hdiff
    refine hx ⟨x.1.support, support_mem K x, h⟩ (Subtype.ext ?_)
    ext v; rw [barycenter2_apply K (support_mem K x) h]
    by_cases hv : v ∈ x.1.support
    · simp [hv, sub_eq_zero.mp (hall v hv)]
    · simp [hv, Finsupp.notMem_support_iff.mp hv]
  · norm_num
private def radialRetractFinsupp (x : Realization K) : ι →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ max 0 (x.1 v - baryMin x) / (1 - 3 * baryMin x)
private theorem support_radialRetractFinsupp_subset (hmax : ∀ ρ ∈ K, ρ.card ≤ 3)
    (x : Realization K) : (radialRetractFinsupp x).support ⊆ x.1.support := fun v hv ↦ by
  have hm_nonneg : 0 ≤ baryMin x := by
    rw [baryMin_eq hmax]; split_ifs
    exacts [Finset.le_inf' _ _ fun w _ ↦ Realization.nonneg K x w, le_rfl]
  by_contra hnot
  exact Finsupp.mem_support_iff.mp hv (show max 0 (x.1 v - baryMin x) / (1 - 3 * baryMin x) = 0 by
    rw [Finsupp.notMem_support_iff.mp hnot, max_eq_left (by linarith), zero_div])
private theorem radialRetractFinsupp_of_card_ne_three (hmax : ∀ ρ ∈ K, ρ.card ≤ 3)
    {x : Realization K} (hc : x.1.support.card ≠ 3) : radialRetractFinsupp x = x.1 := by
  ext v; change max 0 (x.1 v - baryMin x) / (1 - 3 * baryMin x) = x.1 v
  simp [baryMin_eq hmax, hc, max_eq_right (Realization.nonneg K x v)]
private theorem radialRetractFinsupp_mem_skeleton (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) {x : Realization K}
    (hx : ∀ s : TopSimplex2 K, x ≠ barycenter2 K s.2.1) :
    radialRetractFinsupp x ∈ (standardGeometricComplex (K.skeleton 1)).space := by
  classical
  by_cases hc : x.1.support.card = 3
  · rw [TauCeti.mem_standardGeometricComplex_space_iff]
    have hden_pos : 0 < 1 - 3 * baryMin x := by have := baryMin_lt_third hmax hx; linarith
    have hsum : (radialRetractFinsupp x).sum (fun _ r ↦ r) = 1 := by
      rw [Finsupp.sum_of_support_subset _ (support_radialRetractFinsupp_subset hmax x) _
        (fun _ _ ↦ rfl)]
      have hon (v) (hv : v ∈ x.1.support) :
          radialRetractFinsupp x v = (x.1 v - baryMin x) / (1 - 3 * baryMin x) := by
        change max 0 (x.1 v - baryMin x) / (1 - 3 * baryMin x) = _
        rw [max_eq_right]
        rw [baryMin_eq hmax]; split_ifs
        exact sub_nonneg.mpr (Finset.inf'_le (fun w ↦ x.1 w) hv)
      have hxsum : ∑ v ∈ x.1.support, x.1 v = 1 := by
        simpa [Finsupp.sum] using Realization.sum_eq_one K x
      rw [Finset.sum_congr rfl hon, ← Finset.sum_div, Finset.sum_sub_distrib, hxsum,
        Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat, div_self hden_pos.ne']
    obtain ⟨v₀, hv₀, hmin_eq⟩ := x.1.support.exists_mem_eq_inf'
      (Finset.card_pos.mp (by omega)) (fun v ↦ x.1 v)
    have hv₀_not : v₀ ∉ (radialRetractFinsupp x).support := by
      rw [Finsupp.mem_support_iff, not_not]
      change max 0 (x.1 v₀ - baryMin x) / (1 - 3 * baryMin x) = 0
      rw [baryMin_eq hmax]; split_ifs; rw [← hmin_eq, sub_self, max_self, zero_div]
    have hsub_erase : (radialRetractFinsupp x).support ⊆ x.1.support.erase v₀ := fun w hw ↦
      Finset.mem_erase.mpr
        ⟨fun hwv ↦ hv₀_not (hwv ▸ hw), support_radialRetractFinsupp_subset hmax x hw⟩
    have hcard_le : (radialRetractFinsupp x).support.card ≤ 2 :=
      (Finset.card_le_card hsub_erase).trans (by rw [Finset.card_erase_of_mem hv₀, hc])
    refine ⟨fun _ ↦ div_nonneg (le_max_left _ _) hden_pos.le, hsum, mem_skeleton.mpr ⟨?_, hcard_le⟩⟩
    exact K.isRelLowerSet_faces.mem_of_le (support_mem K x)
      (support_radialRetractFinsupp_subset hmax x)
      (Finsupp.support_nonempty_iff.mpr fun h0 ↦ by rw [h0] at hsum; simp at hsum)
  · rw [radialRetractFinsupp_of_card_ne_three hmax hc,
      TauCeti.mem_standardGeometricComplex_space_iff]
    have hle := hmax x.1.support (support_mem K x)
    exact ⟨Realization.nonneg K x, Realization.sum_eq_one K x,
      mem_skeleton.mpr ⟨support_mem K x, by omega⟩⟩
private def radialRetract (K : AbstractSimplicialComplex ι) [Fintype (TopSimplex2 K)]
    (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) :
    C(puncturedRealization K Finset.univ, Realization (K.skeleton 1)) where
  toFun x := ⟨radialRetractFinsupp x.1,
    radialRetractFinsupp_mem_skeleton hmax fun s ↦ x.2 s (Finset.mem_univ s)⟩
  continuous_toFun := by
    rw [((K.skeleton 1).isClosedEmbedding_realization_coe
      (Set.toFinite (K.skeleton 1).faces)).isInducing.continuous_iff]
    have hb : Continuous (fun x : puncturedRealization K Finset.univ ↦ baryMin x.1) :=
      (continuous_baryMin K).comp continuous_subtype_val
    refine continuous_pi fun v ↦ (continuous_const.max (((continuous_apply v).comp
      ((continuous_realization_coe K).comp continuous_subtype_val)).sub hb)).div
      (continuous_const.sub (continuous_const.mul hb)) fun x ↦ by
        have := baryMin_lt_third hmax fun s ↦ x.2 s (Finset.mem_univ s); linarith
private theorem radialRetract_skeleton (K : AbstractSimplicialComplex ι) [Fintype (TopSimplex2 K)]
    (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) (z : Realization (K.skeleton 1)) :
    radialRetract K hmax
      ⟨realizationMap (K.skeleton_le 1) z,
        skeleton_mem_puncturedRealization K Finset.univ z⟩ = z :=
  Subtype.ext <| (radialRetractFinsupp_of_card_ne_three hmax <| by
    rw [realizationMap_val]; have := (mem_skeleton.mp (support_mem (K.skeleton 1) z)).2
    omega).trans (realizationMap_val _ z)

end RadialRetract

private theorem punctured_openSimplex2_cover {ι : Type} [Finite ι]
    (K : AbstractSimplicialComplex ι) (hmax : ∀ ρ ∈ K, ρ.card ≤ 3)
    {T : Finset (TopSimplex2 K)} {s : TopSimplex2 K} (hsT : s ∉ T) :
    let Y := puncturedRealization K T
    let A : Set Y := {y : Y | y.1 ≠ barycenter2 K s.2.1}
    let B : Set Y := {y : Y | y.1 ∈ openSimplex2 K s.1}
    IsOpen A ∧ IsOpen B ∧ interior A ∪ interior B = univ ∧
      IsSimplyConnected B ∧ IsPathConnected (A ∩ B) := by
  intro Y A B; let _ : Fintype ι := Fintype.ofFinite ι
  have : T2Space (Realization K) :=
    (K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)).isEmbedding.t2Space
  have hDs_sub : openSimplex2 K s.1 ⊆ Y := fun x hx t ht heq ↦
    hsT ((Subtype.ext (hx.symm.trans (heq ▸ support_barycenter2 K t.2.1 t.2.2))) ▸ ht)
  have hAo : IsOpen A := isOpen_ne.preimage continuous_subtype_val
  have hBo : IsOpen B := (isOpen_openSimplex2 K hmax s.2.2).preimage continuous_subtype_val
  have hCover : interior A ∪ interior B = univ := by
    rw [hAo.interior_eq, hBo.interior_eq]; ext y; simp only [mem_union, mem_univ, iff_true]
    exact (Classical.em (y.1 = barycenter2 K s.2.1)).symm.imp_right fun hy ↦ by
      change y.1 ∈ openSimplex2 K s.1; rw [hy]; exact support_barycenter2 K s.2.1 s.2.2
  obtain ⟨hsc_D, hpc_D_diff⟩ := openSimplex2_topology K s.2.1 s.2.2
  have : PathConnectedSpace ↥(openSimplex2 K s.1 \ {barycenter2 K s.2.1}) :=
    isPathConnected_iff_pathConnectedSpace.mp hpc_D_diff
  refine ⟨hAo, hBo, hCover,
    (subtypeSubsetHomeomorph hDs_sub).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
      hsc_D.simplyConnectedSpace, ?_⟩
  rw [show A ∩ B = {y : Y | y.1 ∈ openSimplex2 K s.1 \ {barycenter2 K s.2.1}} by
    ext; exact and_comm]
  exact isPathConnected_iff_pathConnectedSpace.mpr
    (subtypeSubsetHomeomorph (sdiff_subset.trans hDs_sub)).symm.toHomotopyEquiv.pathConnectedSpace
private theorem punctured_step_pushoff {ι : Type} [Finite ι]
    (K : AbstractSimplicialComplex ι) (hmax : ∀ ρ ∈ K, ρ.card ≤ 3)
    {T : Finset (TopSimplex2 K)} {s : TopSimplex2 K} (hsT : s ∉ T)
    {a b : puncturedRealization K T} (ha : a.1 ≠ barycenter2 K s.2.1)
    (hb : b.1 ≠ barycenter2 K s.2.1) (γ : Path a b) :
    ∃ δ : Path a b, range δ ⊆ {y : puncturedRealization K T | y.1 ≠ barycenter2 K s.2.1} ∧
      γ.Homotopic δ := by
  obtain ⟨hAo, hBo, _, hsc_B, hAB_pc⟩ := punctured_openSimplex2_cover K hmax hsT
  let A : Set (puncturedRealization K T) := {y | y.1 ≠ barycenter2 K s.2.1}
  let B : Set (puncturedRealization K T) := {y | y.1 ∈ openSimplex2 K s.1}
  have hcover (y : puncturedRealization K T) : A ∈ 𝓝 y ∨ ∃ _ : Unit, B ∈ 𝓝 y :=
    (Classical.em (y.1 = barycenter2 K s.2.1)).symm.imp (hAo.mem_nhds ·) fun hy ↦
      ⟨(), hBo.mem_nhds
        (by change y.1 ∈ openSimplex2 K s.1; rw [hy]; exact support_barycenter2 K s.2.1 s.2.2)⟩
  exact Path.exists_range_subset_homotopic (W := fun _ : Unit ↦ B) hcover (fun _ ↦ hsc_B)
    (fun _ ↦ inter_comm A B ▸ hAB_pc) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) ha hb γ
private def liftPuncturedPath {ι : Type} {K : AbstractSimplicialComplex ι}
    [DecidableEq (TopSimplex2 K)] {T : Finset (TopSimplex2 K)} {s : TopSimplex2 K}
    {x y : puncturedRealization K (insert s T)}
    (δ : Path (⟨x.1, fun t ht ↦ x.2 t (Finset.mem_insert_of_mem ht)⟩ : puncturedRealization K T)
      ⟨y.1, fun t ht ↦ y.2 t (Finset.mem_insert_of_mem ht)⟩)
    (hδ : range δ ⊆ {z : puncturedRealization K T | z.1 ≠ barycenter2 K s.2.1}) : Path x y :=
  { toFun := fun u ↦ ⟨(δ u).1, fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | htT
      exacts [hδ (mem_range_self u), (δ u).2 t htT]⟩
    continuous_toFun := by fun_prop, source' := by ext; simp, target' := by ext; simp }
private theorem pathConnectedSpace_puncturedRealization {ι : Type} [Finite ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) [ContractibleSpace (Realization K)]
    (hmax : ∀ ρ ∈ K, ρ.card ≤ 3) (T : Finset (TopSimplex2 K)) :
    PathConnectedSpace (puncturedRealization K T) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ((Homeomorph.setCongr (show puncturedRealization K ∅ = univ by
      ext; simp [puncturedRealization])).trans
      (Homeomorph.Set.univ (Realization K))).symm.toHomotopyEquiv.pathConnectedSpace
  | @insert s T hsT ih =>
    refine ⟨⟨⟨realizationMap (K.skeleton_le 1) (vertex (K.skeleton 1) (Classical.arbitrary ι)),
        skeleton_mem_puncturedRealization K (insert s T) _⟩⟩, fun x y ↦ ?_⟩
    obtain ⟨δ, hδ_range, -⟩ := punctured_step_pushoff K hmax hsT
      (x.2 s (Finset.mem_insert_self s T)) (y.2 s (Finset.mem_insert_self s T))
      (ih.joined ⟨x.1, fun t ht ↦ x.2 t (Finset.mem_insert_of_mem ht)⟩
        ⟨y.1, fun t ht ↦ y.2 t (Finset.mem_insert_of_mem ht)⟩).somePath
    exact ⟨liftPuncturedPath δ hδ_range⟩
private theorem punctured_insert_subset {ι : Type} (K : AbstractSimplicialComplex ι)
    [DecidableEq (TopSimplex2 K)] (s : TopSimplex2 K) (T : Finset (TopSimplex2 K)) :
    puncturedRealization K (insert s T) ⊆ puncturedRealization K T :=
  fun _ hz t ht ↦ hz t (Finset.mem_insert_of_mem ht)
private theorem surjective_fundamentalGroupMap_punctured_step {ι : Type} [Finite ι]
    (K : AbstractSimplicialComplex ι) [DecidableEq (TopSimplex2 K)] (hmax : ∀ ρ ∈ K, ρ.card ≤ 3)
    {T : Finset (TopSimplex2 K)} {s : TopSimplex2 K} (hsT : s ∉ T)
    (x : puncturedRealization K (insert s T)) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (punctured_insert_subset K s T)) x) := by
  intro ⟨g_q⟩
  induction g_q using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨δ, hδ_range, hγδ⟩ := punctured_step_pushoff K hmax hsT
      (x.2 s (Finset.mem_insert_self s T)) (x.2 s (Finset.mem_insert_self s T)) γ
    let δ_ins : Path x x := liftPuncturedPath δ hδ_range
    refine ⟨FundamentalGroup.fromPath (.mk δ_ins), CategoryTheory.End.ext ?_⟩
    change Path.Homotopic.Quotient.map (.mk δ_ins) _ = .mk γ
    rw [← Path.Homotopic.Quotient.mk_map,
      show δ_ins.map (ContinuousMap.inclusion _).continuous = δ by ext; rfl,
      Path.Homotopic.Quotient.eq]
    exact hγδ.symm
private theorem radialRetract_loop_mem {ι : Type} [Fintype ι] (K : AbstractSimplicialComplex ι)
    [Fintype (TopSimplex2 K)] (hmax : ∀ ρ ∈ K, ρ.card ≤ 3)
    (𝒲 : OpenCover (Realization (K.skeleton 1))) {o : Realization (K.skeleton 1)}
    {o_full : puncturedRealization K Finset.univ} (hRo : radialRetract K hmax o_full = o)
    {Z : Type*} [TopologicalSpace Z] (z₀ : Z) (f : C(Z, puncturedRealization K Finset.univ))
    (β : Path o_full (f z₀)) {W : Opens (Realization (K.skeleton 1))} (hW_mem : W ∈ 𝒲)
    (hR_W : ∀ z : Z, radialRetract K hmax (f z) ∈ W) (h : FundamentalGroup Z z₀) :
    (fundamentalGroupMulEquivOfPath β).symm (FundamentalGroup.map f z₀ h) ∈
      ((relSpanierGroup 1 𝒲 o).map pi1MulEquivFundamentalGroup.toMonoidHom).comap
        (mapOfEq (radialRetract K hmax) hRo) := by
  let R := radialRetract K hmax; let y_q := R (f z₀); let Ws : Set (Realization (K.skeleton 1)) := W
  let yW : Ws := ⟨y_q, hR_W z₀⟩
  let f_W : C(Z, Ws) := ⟨fun z ↦ ⟨R (f z), hR_W z⟩, by fun_prop⟩
  let α_path : Path o y_q := (β.map R.continuous).cast hRo.symm rfl
  let h_pi1 : π_ 1 Z z₀ := pi1MulEquivFundamentalGroup.symm h
  let a_W : π_ 1 Ws yW := HomotopyGroup.mapHom f_W rfl h_pi1
  let sp_elem : π_ 1 (Realization (K.skeleton 1)) o := pathConjugateEquiv 1 α_path
    (HomotopyGroup.mapHom (x := yW) (y := y_q) (ContinuousMap.subtypeVal (s := Ws)) rfl a_W)
  rw [Subgroup.mem_comap]
  refine ⟨sp_elem, pathConjugateEquiv_mapHom_mem_relSpanierGroup 1 α_path hW_mem (hR_W z₀) a_W, ?_⟩
  change pi1MulEquivFundamentalGroup sp_elem = _
  rw [pi1MulEquivFundamentalGroup_pathConjugateEquiv]
  have hpi1_val : pi1MulEquivFundamentalGroup (HomotopyGroup.mapHom
      (x := yW) (y := y_q) (ContinuousMap.subtypeVal (s := Ws)) rfl a_W) =
      FundamentalGroup.map R (f z₀) (FundamentalGroup.map f z₀ h) := by
    have hc := DFunLike.congr_fun (HomotopyGroup.mapHom_comp (N := Fin 1) (x := z₀) (y := yW)
      (z := y_q) (ContinuousMap.subtypeVal (s := Ws)) rfl f_W rfl) h_pi1
    simp only [MonoidHom.comp_apply] at hc
    rw [hc, HomotopyGroup.mapHom_apply,
      show pi1MulEquivFundamentalGroup _ = HomotopyGroup.pi1EquivFundamentalGroup _ from rfl,
      HomotopyGroup.pi1EquivFundamentalGroup_map,
      show HomotopyGroup.pi1EquivFundamentalGroup h_pi1 = h from
        pi1MulEquivFundamentalGroup.apply_symm_apply h,
      FundamentalGroup.mapOfEq_congr (show (ContinuousMap.subtypeVal _).comp f_W = R.comp f by
        ext; rfl) _ rfl h, FundamentalGroup.mapOfEq_rfl, fundamentalGroupMap_comp]
  rw [hpi1_val]
  have h_nat : FundamentalGroup.map R o_full
      ((fundamentalGroupMulEquivOfPath β).symm (FundamentalGroup.map f z₀ h)) =
      (fundamentalGroupMulEquivOfPath (β.map R.continuous)).symm
        (FundamentalGroup.map R (f z₀) (FundamentalGroup.map f z₀ h)) := by
    apply (fundamentalGroupMulEquivOfPath (β.map R.continuous)).injective
    rw [MulEquiv.apply_symm_apply, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath R β,
      MulEquiv.apply_symm_apply]
  clear sp_elem a_W f_W hpi1_val; subst hRo
  rw [show α_path = β.map R.continuous by ext; rfl, FundamentalGroup.mapOfEq_rfl, h_nat]

private theorem relSpanierGroup_skeleton_one_eq_top (m : ℕ)
    (𝒲 : OpenCover (Realization
      ((iteratedBarycentricSubdivision (standardSimplex 2) m).skeleton 1)))
    (h𝒲 : ∀ σ ∈ iteratedBarycentricSubdivision (standardSimplex 2) m, σ.card = 3 →
      ∃ W ∈ 𝒲, ∀ z : Realization
        ((iteratedBarycentricSubdivision (standardSimplex 2) m).skeleton 1),
        z.1.support ⊆ σ → z ∈ W) :
    relSpanierGroup 1 𝒲
      (vertex ((iteratedBarycentricSubdivision (standardSimplex 2) m).skeleton 1)
        (iteratedSingletonVertex (standardSimplex 2) m 0)) = ⊤ := by
  classical
  let ι := iteratedSubdivisionVertex (standardSimplex 2) m; let _ : Fintype ι := Fintype.ofFinite ι
  let K := iteratedBarycentricSubdivision (standardSimplex 2) m; let Kn := K.skeleton 1
  let _ : Fintype (TopSimplex2 K) := Fintype.ofFinite (TopSimplex2 K)
  let o : Realization Kn := vertex Kn (iteratedSingletonVertex (standardSimplex 2) m 0)
  have := contractibleSpace_realization_iteratedStandardSimplex 2 m
  have hmax : ∀ ρ ∈ K, ρ.card ≤ 3 :=
    card_le_of_mem_iteratedBarycentricSubdivision (standardSimplex 2)
      (fun σ _ ↦ by simpa using Finset.card_le_univ σ) m
  let R := radialRetract K hmax; let X_full := puncturedRealization K Finset.univ
  have : PathConnectedSpace X_full := pathConnectedSpace_puncturedRealization K hmax Finset.univ
  let ι_Kn : C(Realization Kn, X_full) :=
    ⟨fun z ↦ ⟨realizationMap (K.skeleton_le 1) z,
        skeleton_mem_puncturedRealization K Finset.univ z⟩,
      (isClosedEmbedding_realizationMap (K.skeleton_le 1)).continuous.subtype_mk _⟩
  let o_full : X_full := ι_Kn o; have hRo : R o_full = o := radialRetract_skeleton K hmax o
  have : (relSpanierGroup 1 𝒲 o).Normal := relSpanierGroup_one_normal 𝒲 o
  have : ((relSpanierGroup 1 𝒲 o).map pi1MulEquivFundamentalGroup.toMonoidHom).Normal :=
    Subgroup.Normal.map inferInstance _ pi1MulEquivFundamentalGroup.surjective
  let N_sp := ((relSpanierGroup 1 𝒲 o).map pi1MulEquivFundamentalGroup.toMonoidHom).comap
    (mapOfEq R hRo)
  have : N_sp.Normal := normal_comap _
  have hind : ∀ (c : ℕ) (T : Finset (TopSimplex2 K)), (Finset.univ \ T).card = c →
      (∀ x : X_full, Function.Surjective (FundamentalGroup.map (puncturedInclusion K T) x)) ∧
        (FundamentalGroup.map (puncturedInclusion K T) o_full).ker ≤ N_sp := by
    intro c; induction c with
    | zero =>
      intro T hcard
      obtain rfl : T = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ T)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))
      have hid : puncturedInclusion K Finset.univ = ContinuousMap.id X_full := by ext; rfl
      have hmap_id (x : X_full) (g : FundamentalGroup X_full x) :
          FundamentalGroup.map (puncturedInclusion K Finset.univ) x g = g := by
        rw [← FundamentalGroup.mapOfEq_rfl]
        exact (FundamentalGroup.mapOfEq_congr hid rfl rfl g).trans
          (FundamentalGroup.mapOfEq_id rfl g)
      exact ⟨fun x g ↦ ⟨g, hmap_id x g⟩, fun g hg ↦ by
        rw [MonoidHom.mem_ker, hmap_id o_full g] at hg; exact hg ▸ N_sp.one_mem⟩
    | succ c ih =>
      intro T hcard
      obtain ⟨s, hs_diff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ T).card)
      have hsT : s ∉ T := (Finset.mem_sdiff.mp hs_diff).2
      obtain ⟨hsurj_ins, hker_ins⟩ := ih (insert s T) (by
        rw [show Finset.univ \ insert s T = (Finset.univ \ T).erase s by ext; simp,
          Finset.card_erase_of_mem hs_diff, hcard]; rfl)
      let step_inc := ContinuousMap.inclusion (punctured_insert_subset K s T)
      have hsurj_T (x : X_full) :
          Function.Surjective (FundamentalGroup.map (puncturedInclusion K T) x) := fun g ↦ by
        obtain ⟨g₁, rfl⟩ := surjective_fundamentalGroupMap_punctured_step K hmax hsT
          (puncturedInclusion K (insert s T) x) g
        obtain ⟨g₀, rfl⟩ := hsurj_ins x g₁
        exact ⟨g₀, fundamentalGroupMap_comp step_inc (puncturedInclusion K (insert s T)) x g₀⟩
      refine ⟨hsurj_T, ?_⟩
      obtain ⟨q_raw, hq_raw⟩ := (openSimplex2_topology K s.2.1 s.2.2).2.nonempty
      let q_full : X_full := ⟨q_raw, fun t _ heq ↦ by
        obtain rfl : s = t := Subtype.ext
          (hq_raw.1.symm.trans (heq ▸ support_barycenter2 K t.2.1 t.2.2))
        exact hq_raw.2 (mem_singleton_iff.mpr heq)⟩
      let β : Path o_full q_full := PathConnectedSpace.somePath o_full q_full
      let eqv_β := fundamentalGroupMulEquivOfPath β; let N_q := N_sp.map eqv_β.toMonoidHom
      have : N_q.Normal := Subgroup.Normal.map inferInstance _ eqv_β.surjective
      have hih_q : (FundamentalGroup.map (puncturedInclusion K (insert s T)) q_full).ker ≤ N_q :=
        fun g_q hg_q ↦ ⟨eqv_β.symm g_q, hker_ins <| by
          rw [MonoidHom.mem_ker]
          apply (fundamentalGroupMulEquivOfPath
            (β.map (puncturedInclusion K (insert s T)).continuous)).injective
          rw [map_one, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath
            (puncturedInclusion K (insert s T)) β]
          change FundamentalGroup.map (puncturedInclusion K (insert s T)) q_full
            (eqv_β (eqv_β.symm g_q)) = 1
          rwa [eqv_β.apply_symm_apply], eqv_β.apply_symm_apply g_q⟩
      obtain ⟨_, _, hCover, hsc_B, hAB_pc⟩ := punctured_openSimplex2_cover K hmax hsT
      let Y := puncturedRealization K T; let A : Set Y := {y : Y | y.1 ≠ barycenter2 K s.2.1}
      let B : Set Y := {y : Y | y.1 ∈ openSimplex2 K s.1}
      let eA := puncturedInsertHomeomorph K (T := T) s
      have : PathConnectedSpace (puncturedRealization K (insert s T)) :=
        pathConnectedSpace_puncturedRealization K hmax (insert s T)
      let q_Y : Y := puncturedInclusion K T q_full
      have hqA : q_Y ∈ A := fun heq ↦ hq_raw.2 (mem_singleton_iff.mpr heq)
      have hqB : q_Y ∈ B := hq_raw.1
      let eA_map : C(puncturedRealization K (insert s T), A) := eA
      let φ_A : C(X_full, A) := eA_map.comp (puncturedInclusion K (insert s T))
      let φ_A_hom : FundamentalGroup X_full q_full →* FundamentalGroup A ⟨q_Y, hqA⟩ :=
        mapOfEq φ_A rfl
      have hsurj_φA : Function.Surjective φ_A_hom := by
        change Function.Surjective (mapOfEq φ_A rfl)
        rw [FundamentalGroup.mapOfEq_rfl,
          show ⇑(FundamentalGroup.map φ_A q_full) = _ ∘ _ from
            funext (fundamentalGroupMap_comp eA_map _ q_full)]
        exact (bijective_fundamentalGroupMap_of_homeomorph eA _).surjective.comp (hsurj_ins q_full)
      have hker_φA : φ_A_hom.ker ≤ N_q := fun g_q hg_q ↦ hih_q <| by
        rw [MonoidHom.mem_ker] at hg_q ⊢; change mapOfEq φ_A rfl g_q = 1 at hg_q
        rw [FundamentalGroup.mapOfEq_rfl, fundamentalGroupMap_comp] at hg_q
        exact (bijective_fundamentalGroupMap_of_homeomorph eA _).injective
          (hg_q.trans (map_one _).symm)
      have hrel_in_Nq : range (mapOfEq (x := ⟨q_Y, mem_inter hqA hqB⟩) (y := ⟨q_Y, hqA⟩)
          (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A)) rfl) ⊆
          (N_q.map φ_A_hom : Set _) := by
        rintro _ ⟨h, rfl⟩
        let lift_full : C(↥(A ∩ B), X_full) :=
          ⟨fun z ↦ ⟨z.1.1, fun t _ heq ↦ by
              obtain rfl : s = t := Subtype.ext
                (z.2.2.symm.trans (heq ▸ support_barycenter2 K t.2.1 t.2.2))
              exact z.2.1 heq⟩, by fun_prop⟩
        have hcomp_lift : φ_A.comp lift_full =
            ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A) := by ext; rfl
        let z₀ : ↥(A ∩ B) := ⟨q_Y, mem_inter hqA hqB⟩
        let h_full := FundamentalGroup.map lift_full z₀ h
        obtain ⟨W, hW_mem, hW_sub⟩ := h𝒲 s.1 s.2.1 s.2.2
        refine ⟨h_full, ⟨eqv_β.symm h_full, radialRetract_loop_mem K hmax 𝒲 hRo z₀ lift_full β
          hW_mem (fun z ↦ hW_sub _
            (z.2.2 ▸ support_radialRetractFinsupp_subset hmax (lift_full z).1)) h,
          eqv_β.apply_symm_apply h_full⟩, ?_⟩
        dsimp only [φ_A_hom, h_full]; rw [← FundamentalGroup.mapOfEq_rfl lift_full]
        exact (FundamentalGroup.mapOfEq_comp φ_A lift_full (rfl : lift_full z₀ = q_full)
          (rfl : φ_A q_full = ⟨q_Y, hqA⟩) h).trans (FundamentalGroup.mapOfEq_congr hcomp_lift _ _ h)
      intro g hg; let g_q := eqv_β g
      have hg_Y : FundamentalGroup.map (puncturedInclusion K T) q_full g_q = 1 := by
        have h1 := FundamentalGroup.map_fundamentalGroupMulEquivOfPath (puncturedInclusion K T) β g
        change FundamentalGroup.map (puncturedInclusion K T) q_full g_q = _ at h1
        rw [h1, MonoidHom.mem_ker.mp hg, map_one]
      have hg_A_ker : φ_A_hom g_q ∈
          (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨q_Y, hqA⟩).ker := by
        have hcomp_Y : (ContinuousMap.subtypeVal A).comp φ_A = puncturedInclusion K T := by ext; rfl
        rw [MonoidHom.mem_ker, ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.subtypeVal A)]
        exact (FundamentalGroup.mapOfEq_comp (ContinuousMap.subtypeVal A) φ_A
          (rfl : φ_A q_full = ⟨q_Y, hqA⟩) (rfl : (ContinuousMap.subtypeVal A) ⟨q_Y, hqA⟩ = q_Y)
          g_q).trans ((FundamentalGroup.mapOfEq_congr hcomp_Y _ rfl g_q).trans
          ((DFunLike.congr_fun (FundamentalGroup.mapOfEq_rfl (puncturedInclusion K T)) g_q).trans
          hg_Y))
      have : (N_q.map φ_A_hom).Normal := Subgroup.Normal.map inferInstance _ hsurj_φA
      obtain ⟨n_q, hn_q, hφ_eq⟩ := Subgroup.normalClosure_le_normal hrel_in_Nq
        (ker_fundamentalGroupMap_subset_normalClosure hqA hqB hCover
          (isPathConnected_iff_pathConnectedSpace.mpr eA.toHomotopyEquiv.pathConnectedSpace)
          hsc_B.isPathConnected hAB_pc hg_A_ker)
      have hdiff_ker : g_q * n_q⁻¹ ∈ φ_A_hom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hφ_eq, mul_inv_cancel]
      obtain ⟨n₀, hn₀, hβ_eq⟩ := show g_q ∈ N_q by simpa using N_q.mul_mem (hker_φA hdiff_ker) hn_q
      exact eqv_β.injective hβ_eq ▸ hn₀
  have : Subsingleton
      (FundamentalGroup (puncturedRealization K ∅) (puncturedInclusion K ∅ o_full)) := by
    have heq_univ : puncturedRealization K ∅ = univ := by ext; simp [puncturedRealization]
    let e_u := (Homeomorph.setCongr heq_univ).trans (Homeomorph.Set.univ (Realization K))
    have : Subsingleton (π_ 1 (Realization K) (e_u (puncturedInclusion K ∅ o_full))) :=
      subsingleton_homotopyGroup_of_contractibleSpace _
    have : Subsingleton (FundamentalGroup (Realization K) (e_u (puncturedInclusion K ∅ o_full))) :=
      pi1MulEquivFundamentalGroup.symm.subsingleton
    exact (FundamentalGroup.homeomorphMulEquiv e_u _).subsingleton
  rw [eq_top_iff]; intro a _
  let g_full := FundamentalGroup.map ι_Kn o (pi1MulEquivFundamentalGroup a)
  obtain ⟨b, hb, hb_eq⟩ := (hind (Finset.univ \ ∅).card ∅ rfl).2
    (MonoidHom.mem_ker.mpr (Subsingleton.elim (FundamentalGroup.map _ _ g_full) 1))
  have hR_ι : R.comp ι_Kn = ContinuousMap.id (Realization Kn) :=
    ContinuousMap.ext (radialRetract_skeleton K hmax)
  have hmap_id : mapOfEq R hRo g_full = pi1MulEquivFundamentalGroup a := by
    dsimp only [g_full]; rw [← FundamentalGroup.mapOfEq_rfl ι_Kn, FundamentalGroup.mapOfEq_comp]
    exact (FundamentalGroup.mapOfEq_congr hR_ι _ rfl _).trans (FundamentalGroup.mapOfEq_id rfl _)
  exact (pi1MulEquivFundamentalGroup.injective (hb_eq.trans hmap_id)) ▸ hb

end DimensionOne

/-! ### Main theorems: Lemma 3.6 -/

/-- **Intrinsic Empty Room Lemma on `(|\mathrm{sd}^m \Delta_{n+1}|_n, \mathbf{o})`**: for all
`m, n : ℕ` with `n ≥ 1`, if an open cover `𝒲` of `|\mathrm{sd}^m \Delta_{n+1}|_n` contains the
boundary `∂σ` of every `(n + 1)`-simplex `σ` of `\mathrm{sd}^m \Delta_{n+1}`, then
`π_n^{Sp}(𝒲, \mathbf{o}) = ⊤`. -/
theorem relSpanierGroup_skeleton_iteratedStandardSimplex_eq_top (m n : ℕ) [NeZero n]
    (𝒲 : OpenCover (Realization
      ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n)))
    (h𝒲 : ∀ σ ∈ iteratedBarycentricSubdivision (standardSimplex (n + 1)) m, σ.card = n + 2 →
      ∃ W ∈ 𝒲, ∀ z : Realization
        ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n),
        z.1.support ⊆ σ → z ∈ W) :
    relSpanierGroup n 𝒲
      (vertex ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n)
        (iteratedSingletonVertex (standardSimplex (n + 1)) m 0)) = ⊤ := by
  obtain ⟨_ | d, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exacts [relSpanierGroup_skeleton_one_eq_top m 𝒲 h𝒲,
    relSpanierGroup_skeleton_succ_succ_eq_top m d 𝒲 h𝒲]

/-- **Empty Room Lemma**: for all `m, n : ℕ` with `n ≥ 1`, any open cover `𝒰` of `X`, and any
pointed continuous map `f : (|\mathrm{sd}^m \Delta_{n+1}|_n, \mathbf{o}) \to (X, x₀)` sending the
boundary `∂σ` of every `(n + 1)`-simplex `σ` of `\mathrm{sd}^m \Delta_{n+1}` into some member of
`𝒰`, the induced image `f_#(π_n(|\mathrm{sd}^m \Delta_{n+1}|_n, \mathbf{o}))` is contained in the
relative Spanier group `π_n^{Sp}(𝒰, x₀)`. -/
theorem range_mapHom_skeleton_iteratedStandardSimplex_le_relSpanierGroup (m n : ℕ) [NeZero n]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (𝒰 : OpenCover X)
    (f : C(Realization ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n),
      X))
    (hf : f (vertex ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n)
      (iteratedSingletonVertex (standardSimplex (n + 1)) m 0)) = x₀)
    (hcov : ∀ σ ∈ iteratedBarycentricSubdivision (standardSimplex (n + 1)) m, σ.card = n + 2 →
      ∃ U ∈ 𝒰, ∀ z : Realization
        ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n),
        z.1.support ⊆ σ → f z ∈ U) :
    (HomotopyGroup.mapHom f hf).range ≤ relSpanierGroup n 𝒰 x₀ := by
  have htop : relSpanierGroup n (𝒰.comap f) _ = ⊤ :=
    relSpanierGroup_skeleton_iteratedStandardSimplex_eq_top m n (𝒰.comap f) fun σ hσ hcard ↦ by
      obtain ⟨U, hU, hU_map⟩ := hcov σ hσ hcard
      exact ⟨U.comap f, OpenCover.mem_comap_iff.mpr ⟨U, hU, rfl⟩, fun z hz ↦ hU_map z hz⟩
  rw [← Subgroup.map_top (HomotopyGroup.mapHom f hf), ← htop]
  exact map_relSpanierGroup_comap_le n f hf 𝒰

/-- Every class `a : π_n(|\mathrm{sd}^m \Delta_{n+1}|_n, \mathbf{o})` maps under `f_#` into
`π_n^{Sp}(𝒰, x₀)` when `f` maps each `(n + 1)`-simplex boundary into a member of `𝒰`. -/
theorem mapHom_mem_relSpanierGroup_of_forall_simplex_subset (m n : ℕ) [NeZero n]
    {X : Type u} [TopologicalSpace X] {x₀ : X} (𝒰 : OpenCover X)
    (f : C(Realization ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n),
      X))
    (hf : f (vertex ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n)
      (iteratedSingletonVertex (standardSimplex (n + 1)) m 0)) = x₀)
    (hcov : ∀ σ ∈ iteratedBarycentricSubdivision (standardSimplex (n + 1)) m, σ.card = n + 2 →
      ∃ U ∈ 𝒰, ∀ z : Realization
        ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n),
        z.1.support ⊆ σ → f z ∈ U)
    (a : π_ n (Realization
      ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n))
      (vertex ((iteratedBarycentricSubdivision (standardSimplex (n + 1)) m).skeleton n)
        (iteratedSingletonVertex (standardSimplex (n + 1)) m 0))) :
    HomotopyGroup.mapHom f hf a ∈ relSpanierGroup n 𝒰 x₀ :=
  range_mapHom_skeleton_iteratedStandardSimplex_le_relSpanierGroup m n 𝒰 f hf hcov ⟨a, rfl⟩

end Papers.arxiv_2208_06645
end
end
