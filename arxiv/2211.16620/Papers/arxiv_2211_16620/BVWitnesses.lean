module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "TetraFreeQ: tetrahedra-free quadrature on polyhedral elements", arXiv:2211.16620 (v1),
   https://arxiv.org/abs/2211.16620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import Papers.arxiv_2211_16620.PolyhedralWitnesses
public import Papers.arxiv_2211_16620.TetraFreeQ
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Analysis.BoundedVariation.VariationMeasure

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Perimeter
import TauCeti.Analysis.BoundedVariation.PolarDecomposition
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# BV Variation Measure, Outer Normal Identification, and Unit-Cube Witness

Identifies the pushed-forward total-variation measure and measure-theoretic outer normal of any
bounded nonempty 3D convex polyhedron with pairwise distinct unit outer normals, and uses them to
construct a joint non-vacuity witness for `tetrafreeQ_bvDomain` on the unit cube `[0, 1]^3` under
standard Lean axioms.

## Main declarations

* `variationMeasure_closedPolyhedron_map_val`: pushes forward the BV variation measure
  `TauCeti.variationMeasure volume ⊤ ((closedPolyhedron ν c).indicator 1)` along `Subtype.val` to
  `∑ i, (μHE[2]).restrict (polyhedronFacet ν c i)`.
* `outerNormal_closedPolyhedron_ae`: proves that
  `TauCeti.outerNormal volume ⊤ (closedPolyhedron ν c)` agrees
  `(μHE[2]).restrict (polyhedronFacet ν c i)`-almost everywhere with `ν i` on each facet.
* `unitCube_bvDomain_tetrafreeQ_witness`: joint non-vacuity instantiation of `tetrafreeQ_bvDomain`
  on `[0, 1]^3`, producing a degree-`n` positive interior quadrature rule with conditioning `1`.

## Source correspondence

`polyhedra_APNUM.tex` (`arXiv:2211.16620v1`):
* Section 2.1 BV formulation (`lines 245--304`): `variationMeasure_closedPolyhedron_map_val`,
  `outerNormal_closedPolyhedron_ae`, `unitCube_bvDomain_tetrafreeQ_witness`.

## Formalization notes

None in this module; see `Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean`.
-/

public section

namespace Papers.arxiv_2211_16620

open Bornology EuclideanGeometry Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped Distributions ENNReal EuclideanGeometry Matrix RealInnerProductSpace Topology

noncomputable section

private lemma measurableSet_openPolyhedronFacet {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Finite ι]
    (ν : ι → F) (c : ι → ℝ) (i : ι) :
    MeasurableSet (openPolyhedronFacet ν c i) := by
  have heq : openPolyhedronFacet ν c i =
      polyhedronFacet ν c i ∩ ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.1⟫ < c j.1} := by
    ext z
    simp only [mem_openPolyhedronFacet_iff, mem_inter_iff, mem_polyhedronFacet_iff, mem_iInter,
      mem_ofPred_eq, Subtype.forall, and_assoc]
  rw [heq]
  exact (measurableSet_polyhedronFacet ν c i).inter (MeasurableSet.iInter fun _ ↦
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)

private lemma totalVariationOn_openPolyhedron_le {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (U : Opens (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.totalVariationOn volume U ((openPolyhedron ν c).indicator 1) ≤
      (∑ i : ι, (μHE[2]).restrict (polyhedronFacet ν c i))
        (U : Set (EuclideanSpace ℝ (Fin 3))) := by
  refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    φ.contDiff.of_le (by simp)
  have hind_eq : (fun x ↦ TestFunction.divergenceCLM φ x * (openPolyhedron ν c).indicator 1 x) =
      (openPolyhedron ν c).indicator (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) := by
    ext x
    by_cases hx : x ∈ openPolyhedron ν c <;> simp [hx]
  rw [hind_eq, integral_indicator (isOpen_openPolyhedron ν c).measurableSet,
    TauCeti.setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport
      hν hdist c hφ_c1 φ.hasCompactSupport,
    finrank_euclideanSpace_fin]
  simp only [Nat.reduceSub, FunLike.coe_sum, Finset.sum_apply]
  refine (Real.ofReal_le_eNorm _).trans
    ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_indicator_one U.isOpen.measurableSet]
  refine lintegral_mono fun x ↦ ?_
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin 3)))
  · rw [indicator_of_mem hxU, Pi.one_apply, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul (hφ x) (hν i).le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxU (φ.tsupport_subset h)
    simp [hxU, hφ0]

private lemma isFiniteMeasure_facetSum {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) :
    IsFiniteMeasure (∑ i : ι, (μHE[2]).restrict (polyhedronFacet ν c i)) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_sum, Finset.sum_apply, Measure.restrict_apply_univ]
  refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
  have htop := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top hν c hbdd i
  rwa [finrank_euclideanSpace_fin] at htop

private lemma locallyIntegrableOn_and_fin_openPolyhedron {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) :
    LocallyIntegrableOn ((openPolyhedron ν c).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) volume ∧
      ∀ K, IsCompact K →
        K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) →
        ∃ U : Opens (EuclideanSpace ℝ (Fin 3)), K ⊆ (U : Set (EuclideanSpace ℝ (Fin 3))) ∧
          TauCeti.totalVariationOn volume U ((openPolyhedron ν c).indicator 1) ≠ ⊤ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have : IsFiniteMeasure (∑ i : ι, (μHE[2]).restrict (polyhedronFacet ν c i)) :=
    isFiniteMeasure_facetSum hν c hbdd
  refine ⟨locallyIntegrableOn_indicator_const
    (isOpen_openPolyhedron ν c).measurableSet.nullMeasurableSet 1, fun _ _ hK ↦ ⟨⊤, hK, ?_⟩⟩
  exact ne_top_of_le_ne_top (measure_lt_top _ Set.univ).ne
    (totalVariationOn_openPolyhedron_le hν hdist c (⊤ : Opens (EuclideanSpace ℝ (Fin 3))))

private lemma variationMeasure_openPolyhedron_map_val {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty) :
    (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        ((openPolyhedron ν c).indicator 1)).map Subtype.val =
      ∑ i : ι, (μHE[2]).restrict (polyhedronFacet ν c i) := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ∑ i : ι, (μHE[2]).restrict (polyhedronFacet ν c i)
  let lam : Measure (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :=
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
      ((openPolyhedron ν c).indicator 1)
  have : IsFiniteMeasure μ₀ := by
    dsimp only [μ₀]
    exact isFiniteMeasure_facetSum hν c hbdd
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_fin_openPolyhedron hν hdist c hbdd
  have hemb : MeasurableEmbedding
      (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) :=
    (⊤ : Opens (EuclideanSpace ℝ (Fin 3))).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have : (μ₀.comap (Subtype.val :
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3))).OuterRegular :=
    Measure.OuterRegular.comap' μ₀ continuous_subtype_val hemb
  have hcomap : μ₀.comap (Subtype.val :
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) = lam := by
    refine TauCeti.eq_variationMeasure hu hfin fun U _ ↦ ?_
    have himg : Subtype.val '' (((↑) :
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        (U : Set (EuclideanSpace ℝ (Fin 3)))) = (U : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x; simp
    rw [hemb.comap_apply, himg]
    refine le_antisymm ?_ (totalVariationOn_openPolyhedron_le hν hdist c U)
    let U_facet : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦
      ⋂ (j : ι) (_ : j ≠ i), {z : EuclideanSpace ℝ (Fin 3) | ⟪z, ν j⟫ < c j}
    have hUfacet_open : ∀ i, IsOpen (U_facet i) := fun i ↦ by
      have heq : U_facet i =
          ⋂ j : {j : ι // j ≠ i}, {z : EuclideanSpace ℝ (Fin 3) | ⟪z, ν j.1⟫ < c j.1} := by
        ext z; simp [U_facet]
      rw [heq]
      exact isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hpiece : ∀ i : ι, ((μHE[2]).restrict (polyhedronFacet ν c i))
          (U : Set (EuclideanSpace ℝ (Fin 3))) =
        lam (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ openPolyhedronFacet ν c i)) := by
      intro i
      have hdiff0 : μHE[2] (polyhedronFacet ν c i \ openPolyhedronFacet ν c i) = 0 := by
        have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i
        rwa [finrank_euclideanSpace_fin] at h
      have hsub_f : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx ↦ ⟨hx.1, hx.2.1⟩
      have hmeas_eq : ((μHE[2]).restrict (polyhedronFacet ν c i))
            (U : Set (EuclideanSpace ℝ (Fin 3))) =
          μHE[2] ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ openPolyhedronFacet ν c i) := by
        rw [Measure.restrict_apply U.isOpen.measurableSet]
        refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ hsub_f))
        have hcov : (U : Set (EuclideanSpace ℝ (Fin 3))) ∩ polyhedronFacet ν c i ⊆
            ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ openPolyhedronFacet ν c i) ∪
              (polyhedronFacet ν c i \ openPolyhedronFacet ν c i) := fun x ⟨hxU, hxf⟩ ↦ by
          by_cases hxo : x ∈ openPolyhedronFacet ν c i
          · exact Or.inl ⟨hxU, hxo⟩
          · exact Or.inr ⟨hxf, hxo⟩
        exact (measure_mono hcov).trans ((measure_union_le _ _).trans (by simp [hdiff0]))
      let V : Opens (EuclideanSpace ℝ (Fin 3)) :=
        ⟨(U : Set (EuclideanSpace ℝ (Fin 3))) ∩ U_facet i, U.isOpen.inter (hUfacet_open i)⟩
      have hV_tv : TauCeti.totalVariationOn volume V ((openPolyhedron ν c).indicator 1) =
          μHE[2] ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ openPolyhedronFacet ν c i) := by
        have hae_ind : (openPolyhedron ν c).indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
            volume.restrict V]
            ({z : EuclideanSpace ℝ (Fin 3) | ⟪z, ν i⟫ < c i}).indicator 1 := by
          refine ae_restrict_of_forall_mem V.isOpen.measurableSet fun x ⟨_, hxU⟩ ↦ ?_
          have heqv : x ∈ openPolyhedron ν c ↔
              x ∈ {z : EuclideanSpace ℝ (Fin 3) | ⟪z, ν i⟫ < c i} := by
            simp only [mem_openPolyhedron_iff, mem_ofPred_eq]
            refine ⟨fun h ↦ h i, fun hi j ↦ ?_⟩
            by_cases hji : j = i
            · subst hji; exact hi
            · exact mem_iInter₂.1 hxU j hji
          by_cases hx : x ∈ openPolyhedron ν c
          · rw [indicator_of_mem hx, indicator_of_mem (heqv.1 hx)]
          · rw [indicator_of_notMem hx, indicator_of_notMem (mt heqv.2 hx)]
        rw [TauCeti.totalVariationOn_congr_ae hae_ind, ← TauCeti.perimeter_def,
          TauCeti.perimeter_setOf_inner_lt (hν i) (c i) V, finrank_euclideanSpace_fin]
        congr 1
        rw [openPolyhedronFacet_eq_of_nonempty hne i]
        ext x
        simp only [V, Opens.coe_mk, mem_inter_iff, mem_iInter, mem_ofPred_eq, U_facet]
        tauto
      have hlam_eq : lam (((↑) :
            (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹' (V : Set _)) =
          lam (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
            ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ openPolyhedronFacet ν c i)) := by
        refine measure_congr ?_
        have hfr_ae : ∀ᵐ y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ∂lam,
            (y : EuclideanSpace ℝ (Fin 3)) ∈ frontier (openPolyhedron ν c) :=
          TauCeti.ae_mem_reducedBoundary.mono fun y hy ↦ TauCeti.reducedBoundary_subset_frontier hy
        filter_upwards [hfr_ae] with y hy_fr
        refine ⟨fun ⟨hyU, hyUf⟩ ↦ ?_, fun ⟨hyU, hyo⟩ ↦ ⟨hyU, mem_iInter₂.2 hyo.2.2⟩⟩
        have hy_cl : (y : EuclideanSpace ℝ (Fin 3)) ∈ closedPolyhedron ν c :=
          closure_openPolyhedron_subset_closedPolyhedron ν c (frontier_subset_closure hy_fr)
        have hy_not : (y : EuclideanSpace ℝ (Fin 3)) ∉ openPolyhedron ν c := by
          rw [(isOpen_openPolyhedron ν c).frontier_eq] at hy_fr
          exact hy_fr.2
        have hyi : ⟪(y : EuclideanSpace ℝ (Fin 3)), ν i⟫ = c i := by
          refine le_antisymm (hy_cl i) (not_lt.1 fun hlt ↦ hy_not fun j ↦ ?_)
          by_cases hji : j = i
          · subst hji; exact hlt
          · exact mem_iInter₂.1 hyUf j hji
        exact ⟨hyU, hy_fr, hyi, fun j hji ↦ mem_iInter₂.1 hyUf j hji⟩
      rw [hmeas_eq, ← hV_tv, ← TauCeti.variationMeasure_preimage_coe hu hfin (le_top : V ≤ ⊤),
        hlam_eq]
    simp only [μ₀, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [hpiece]
    let S : ι → Set (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) := fun i ↦
      ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        ((U : Set (EuclideanSpace ℝ (Fin 3))) ∩ openPolyhedronFacet ν c i)
    have hS_disj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      exact ((TauCeti.pairwise_disjoint_openPolyhedronFacet ν c hij).mono
        inter_subset_right inter_subset_right).preimage Subtype.val
    have hS_meas : ∀ i, MeasurableSet (S i) := fun i ↦
      (U.isOpen.measurableSet.inter (measurableSet_openPolyhedronFacet ν c i)).preimage
        continuous_subtype_val.measurable
    calc ∑ i : ι, lam (S i)
        = ∑' i : ι, lam (S i) := (tsum_fintype _).symm
      _ = lam (⋃ i : ι, S i) := (measure_iUnion hS_disj hS_meas).symm
      _ ≤ lam (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
            (U : Set (EuclideanSpace ℝ (Fin 3)))) :=
          measure_mono (iUnion_subset fun i ↦ preimage_mono inter_subset_left)
      _ = TauCeti.totalVariationOn volume U ((openPolyhedron ν c).indicator 1) :=
          TauCeti.variationMeasure_preimage_coe hu hfin (le_top : U ≤ ⊤)
  have hrange : Set.range (Subtype.val :
      (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) = Set.univ := by
    ext x; simp
  change lam.map Subtype.val = μ₀
  rw [← hcomap, hemb.map_comap, hrange, Measure.restrict_univ]

/-- **BV variation measure identification for 3D bounded convex polyhedra**: the pushforward of
`TauCeti.variationMeasure volume ⊤ ((closedPolyhedron ν c).indicator 1)` to `ℝ^3` equals the sum
of 2-dimensional Euclidean Hausdorff measures restricted to the boundary facets. -/
theorem variationMeasure_closedPolyhedron_map_val {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty) :
    (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        ((closedPolyhedron ν c).indicator 1)).map Subtype.val =
      ∑ i : ι, (μHE[2]).restrict (polyhedronFacet ν c i) := by
  rw [TauCeti.variationMeasure_congr_ae (ae_restrict_of_ae
    (indicator_ae_eq_of_ae_eq_set (ae_eq_volume_openPolyhedron_closedPolyhedron hne).symm))]
  exact variationMeasure_openPolyhedron_map_val hν hdist c hbdd hne

/-- **BV outer normal identification for 3D bounded convex polyhedra**: on each boundary facet
`polyhedronFacet ν c i`, the measure-theoretic outer normal
`TauCeti.outerNormal volume ⊤ (closedPolyhedron ν c)` agrees `μHE[2]`-a.e. with `ν i`. -/
theorem outerNormal_closedPolyhedron_ae {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin 3)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) (hne : (openPolyhedron ν c).Nonempty) (i : ι) :
    ∀ᵐ x ∂((μHE[2]).restrict (polyhedronFacet ν c i)),
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        (closedPolyhedron ν c) x = ν i := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [TauCeti.outerNormal_congr_ae (ae_restrict_of_ae
    (ae_eq_volume_openPolyhedron_closedPolyhedron hne).symm)]
  let lam : Measure (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) :=
    TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
      ((openPolyhedron ν c).indicator 1)
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_fin_openPolyhedron hν hdist c hbdd
  have hmap : lam.map Subtype.val = ∑ j : ι, (μHE[2]).restrict (polyhedronFacet ν c j) :=
    variationMeasure_openPolyhedron_map_val hν hdist c hbdd hne
  have hemb : MeasurableEmbedding
      (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) :=
    (⊤ : Opens (EuclideanSpace ℝ (Fin 3))).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have : IsFiniteMeasure (∑ j : ι, (μHE[2]).restrict (polyhedronFacet ν c j)) :=
    isFiniteMeasure_facetSum hν c hbdd
  have : IsFiniteMeasure lam := by
    refine ⟨?_⟩
    have huniv : (lam.map Subtype.val) Set.univ = lam Set.univ := by
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [← huniv, hmap]
    exact measure_lt_top _ Set.univ
  let σ : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    ∑ j : ι, (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      openPolyhedronFacet ν c j).indicator (fun _ ↦ -ν j) y
  have hσ_meas : Measurable σ := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator ?_
    exact (measurableSet_openPolyhedronFacet ν c j).preimage continuous_subtype_val.measurable
  have hσ_open : ∀ (j : ι) (y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))),
      (y : EuclideanSpace ℝ (Fin 3)) ∈ openPolyhedronFacet ν c j → σ y = -ν j :=
    fun j y hy ↦ by
      dsimp only [σ]
      rw [Finset.sum_eq_single j]
      · simp [hy]
      · intro k _ hkj
        have hnot : (y : EuclideanSpace ℝ (Fin 3)) ∉ openPolyhedronFacet ν c k := fun hyk ↦
          Set.disjoint_left.1 (TauCeti.pairwise_disjoint_openPolyhedronFacet ν c hkj) hyk hy
        simp [hnot]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hσ_norm : ∀ y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ‖σ y‖ ≤ 1 := fun y ↦ by
    by_cases hex : ∃ j : ι, (y : EuclideanSpace ℝ (Fin 3)) ∈ openPolyhedronFacet ν c j
    · obtain ⟨j, hj⟩ := hex
      rw [hσ_open j y hj, norm_neg, hν j]
    · push Not at hex
      have h0 : σ y = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
      simp [h0]
  have hσ_loc : LocallyIntegrable σ lam :=
    (Integrable.of_bound hσ_meas.aestronglyMeasurable 1
      (Eventually.of_forall hσ_norm)).locallyIntegrable
  have hpair : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), EuclideanSpace ℝ (Fin 3)),
      ∫ x, TestFunction.divergenceCLM φ x * (openPolyhedron ν c).indicator 1 x =
        -∫ y, ⟪φ y.1, σ y⟫ ∂lam := by
    intro φ
    have hφ_c1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
      φ.contDiff.of_le (by simp)
    have hind_eq : (fun x ↦ TestFunction.divergenceCLM φ x * (openPolyhedron ν c).indicator 1 x) =
        (openPolyhedron ν c).indicator (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) x :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) := by
      ext x
      by_cases hx : x ∈ openPolyhedron ν c <;> simp [hx]
    rw [hind_eq, integral_indicator (isOpen_openPolyhedron ν c).measurableSet,
      TauCeti.setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport
        hν hdist c hφ_c1 φ.hasCompactSupport,
      finrank_euclideanSpace_fin]
    have hinner_sum : (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦ ⟪φ y.1, σ y⟫) =
        fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦ ∑ j : ι,
          (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
            openPolyhedronFacet ν c j).indicator
            (fun z : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦ ⟪φ z.1, -ν j⟫) y := by
      ext y
      simp only [σ, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ openPolyhedronFacet ν c j <;> simp [hy]
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    have hint_j : ∀ j ∈ Finset.univ, Integrable
        (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦
          (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
            openPolyhedronFacet ν c j).indicator
            (fun z : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦ ⟪φ z.1, -ν j⟫) y) lam :=
      fun j _ ↦ by
        refine Integrable.of_bound ?_ M (Eventually.of_forall fun y ↦ ?_)
        · exact ((φ.continuous.comp continuous_subtype_val).inner
            continuous_const).aestronglyMeasurable.indicator
            ((measurableSet_openPolyhedronFacet ν c j).preimage continuous_subtype_val.measurable)
        · by_cases hy : y ∈ Subtype.val ⁻¹' openPolyhedronFacet ν c j
          · rw [indicator_of_mem hy, inner_neg_right, norm_neg]
            calc ‖⟪φ y.1, ν j⟫‖
                ≤ ‖φ y.1‖ * ‖ν j‖ := norm_inner_le_norm _ _
              _ = ‖φ y.1‖ := by rw [hν j, mul_one]
              _ ≤ M := hM y.1
          · rw [indicator_of_notMem hy, norm_zero]
            exact (norm_nonneg _).trans (hM y.1)
    rw [hinner_sum, integral_finsetSum _ hint_j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmeas_open : MeasurableSet (openPolyhedronFacet ν c j) :=
      measurableSet_openPolyhedronFacet ν c j
    have hind_pre : (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦
          (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
            openPolyhedronFacet ν c j).indicator
            (fun z : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦ ⟪φ z.1, -ν j⟫) y) =
        fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ↦
          (openPolyhedronFacet ν c j).indicator
            (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪φ x, -ν j⟫) y.1 := by
      ext y; by_cases hy : (y : EuclideanSpace ℝ (Fin 3)) ∈ openPolyhedronFacet ν c j <;> simp [hy]
    rw [hind_pre, ← hemb.integral_map, hmap, integral_indicator hmeas_open]
    have hrest_eq : (Measure.restrictₗ (openPolyhedronFacet ν c j))
        (∑ k : ι, (μHE[2]).restrict (polyhedronFacet ν c k)) =
        (μHE[2]).restrict (openPolyhedronFacet ν c j) := by
      rw [map_sum, Finset.sum_eq_single j]
      · refine (Measure.restrict_restrict hmeas_open).trans ?_
        congr 1
        exact Set.inter_eq_self_of_subset_left fun x hx ↦ ⟨hx.1, hx.2.1⟩
      · intro k _ hkj
        change ((μHE[2]).restrict (polyhedronFacet ν c k)).restrict
          (openPolyhedronFacet ν c j) = 0
        rw [Measure.restrict_restrict hmeas_open]
        have hinter_empty : openPolyhedronFacet ν c j ∩ polyhedronFacet ν c k = ∅ :=
          Set.eq_empty_of_forall_notMem fun x ⟨hxj, hxk⟩ ↦ (hxj.2.2 k hkj).ne hxk.2
        rw [hinter_empty, Measure.restrict_empty]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    change _ = -∫ x, ⟪φ x, -ν j⟫ ∂(Measure.restrictₗ (openPolyhedronFacet ν c j))
      (∑ k : ι, (μHE[2]).restrict (polyhedronFacet ν c k))
    rw [hrest_eq]
    have hdiff0 : μHE[2] (polyhedronFacet ν c j \ openPolyhedronFacet ν c j) = 0 := by
      have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c j
      rwa [finrank_euclideanSpace_fin] at h
    have hs0 : openPolyhedronFacet ν c j \ polyhedronFacet ν c j = ∅ :=
      Set.sdiff_eq_empty.2 fun x hx ↦ ⟨hx.1, hx.2.1⟩
    have hae_set : openPolyhedronFacet ν c j =ᵐ[μHE[2]] polyhedronFacet ν c j :=
      ae_eq_set.2 ⟨by rw [hs0, measure_empty], hdiff0⟩
    rw [setIntegral_congr_set hae_set]
    simp_rw [inner_neg_right, integral_neg, neg_neg]
  have hae_lam : ∀ᵐ y : (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) ∂lam,
      (y : EuclideanSpace ℝ (Fin 3)) ∈ openPolyhedronFacet ν c i →
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        (openPolyhedron ν c) y.1 = ν i := by
    filter_upwards [TauCeti.ae_outerNormal_eq, TauCeti.ae_eq_polarDensity hu hfin hσ_loc hpair]
      with y hy1 hy2 hyi
    rw [hy1, ← hy2, hσ_open i y hyi, neg_neg]
  obtain ⟨M, hNM, hM_meas, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae_lam)
  have hM_map0 : (lam.map Subtype.val) (Subtype.val '' M) = 0 := by
    rw [Measure.map_apply continuous_subtype_val.measurable (hemb.measurableSet_image' hM_meas),
      Subtype.val_injective.preimage_image M, hM0]
  have hcompl0 : ((μHE[2]).restrict (polyhedronFacet ν c i)) (polyhedronFacet ν c i)ᶜ = 0 := by
    simp [Measure.restrict_apply (measurableSet_polyhedronFacet ν c i).compl]
  have hdiff_i0 : ((μHE[2]).restrict (polyhedronFacet ν c i))
      (polyhedronFacet ν c i \ openPolyhedronFacet ν c i) = 0 := by
    have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i
    rw [finrank_euclideanSpace_fin] at h
    exact le_zero_iff.1 (Measure.restrict_le_self _ |>.trans_eq h)
  have hM_i0 : ((μHE[2]).restrict (polyhedronFacet ν c i)) (Subtype.val '' M) = 0 := by
    have hle : ((μHE[2]).restrict (polyhedronFacet ν c i)) (Subtype.val '' M) ≤
        (∑ k : ι, (μHE[2]).restrict (polyhedronFacet ν c k)) (Subtype.val '' M) := by
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.single_le_sum
        (f := fun k : ι ↦ ((μHE[2]).restrict (polyhedronFacet ν c k)) (Subtype.val '' M))
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    rw [← hmap, hM_map0] at hle
    exact le_zero_iff.1 hle
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null (measure_union_null hcompl0 hdiff_i0) hM_i0)
  intro x hx
  by_cases hxf : x ∈ polyhedronFacet ν c i
  · by_cases hxo : x ∈ openPolyhedronFacet ν c i
    · exact Or.inr ⟨⟨x, trivial⟩, hNM fun h ↦ hx (h hxo), rfl⟩
    · exact Or.inl (Or.inr ⟨hxf, hxo⟩)
  · exact Or.inl (Or.inl hxf)

/-- **Joint non-vacuity instantiation of `tetrafreeQ_bvDomain` on `[0, 1]^3`**:
verifies compactness, interior nonemptiness, topological regularity, finite perimeter, BV variation
measure decomposition, and facet outer-normal identification on the unit cube `[0, 1]^3`, returning
an explicit exact degree-`n` positive interior quadrature rule `(ν, Q, w)` with `1 ≤ ν ≤ N_n` and
`quadConditioning w = 1`. -/
theorem unitCube_bvDomain_tetrafreeQ_witness (n : ℕ) :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
      closedPolyhedron (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3)
    ∃ (ν : ℕ) (Q : Fin ν → EuclideanSpace ℝ (Fin 3)) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧
      (∀ j, Q j ∈ Ω) ∧ (∀ j, 0 < w j) ∧ quadConditioning w = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = quadEval Q w p := by
  intro Ω
  let νf := TauCeti.unitCubeNormal 3
  let cf := TauCeti.unitCubeThreshold 3
  have hνf : ∀ i, ‖νf i‖ = 1 := TauCeti.norm_unitCubeNormal 3
  have hdist : Pairwise fun i j ↦ νf i ≠ νf j := TauCeti.pairwise_ne_unitCubeNormal 3
  have hne : (openPolyhedron νf cf).Nonempty :=
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3).1
  have hbdd : IsBounded (openPolyhedron νf cf) :=
    (TauCeti.nonempty_and_isBounded_openPolyhedron_unitCube 3).2
  have hνf0 : ∀ i, νf i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hνf i ▸ one_ne_zero)
  have hΩ_comp : IsCompact Ω := isCompact_closedPolyhedron_of_bounded_nonempty hbdd hne
  have hΩ_int : (interior Ω).Nonempty := by
    rwa [interior_closedPolyhedron hνf0 cf]
  have hΩ_reg : closure (interior Ω) = Ω := closure_interior_closedPolyhedron_eq hνf0 hne
  have hmeas : (TauCeti.variationMeasure volume
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω.indicator 1)).map Subtype.val =
      ∑ i : Fin 3 ⊕ Fin 3, (μHE[2]).restrict (polyhedronFacet νf cf i) :=
    variationMeasure_closedPolyhedron_map_val hνf hdist cf hbdd hne
  have hΩ_per : TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω < ⊤ := by
    obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_fin_openPolyhedron hνf hdist cf hbdd
    have hae : Ω.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict ⊤]
        (openPolyhedron νf cf).indicator 1 :=
      ae_restrict_of_ae (indicator_ae_eq_of_ae_eq_set
        (ae_eq_volume_openPolyhedron_closedPolyhedron hne).symm)
    rw [TauCeti.perimeter_def, TauCeti.totalVariationOn_congr_ae hae,
      ← TauCeti.variationMeasure_univ hu hfin]
    have huniv : ((TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
        ((openPolyhedron νf cf).indicator 1)).map Subtype.val) Set.univ =
        TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3)))
          ((openPolyhedron νf cf).indicator 1) Set.univ := by
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, Set.preimage_univ]
    rw [← huniv, variationMeasure_openPolyhedron_map_val hνf hdist cf hbdd hne]
    have : IsFiniteMeasure (∑ i : Fin 3 ⊕ Fin 3, (μHE[2]).restrict (polyhedronFacet νf cf i)) :=
      isFiniteMeasure_facetSum hνf cf hbdd
    exact measure_lt_top _ Set.univ
  have hface_eq : ∀ i : Fin 3 ⊕ Fin 3,
      (faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (boxFacePoly 0 1 i).enclosedRegion) = polyhedronFacet νf cf i := fun i ↦ by
    change (faceRototranslation (TauCeti.norm_unitCubeNormal 3 i)
        (TauCeti.unitCubeThreshold 3 i)).symm ''
      (planeEmbed3 '' (boxFacePoly 0 1 i).enclosedRegion) =
      polyhedronFacet (TauCeti.unitCubeNormal 3) (TauCeti.unitCubeThreshold 3) i
    simpa only [← cBox_zero_one] using (polyhedronFacet_cBox_eq zero_lt_one i).symm
  have hmeasure : (TauCeti.variationMeasure volume
        (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) (Ω.indicator 1)).map Subtype.val =
      ∑ i : Fin 3 ⊕ Fin 3, (μHE[2]).restrict ((faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (boxFacePoly 0 1 i).enclosedRegion)) := by
    simpa only [hface_eq] using hmeas
  have hnormal : ∀ i : Fin 3 ⊕ Fin 3, ∀ᵐ x ∂((μHE[2]).restrict
      ((faceRototranslation (hνf i) (cf i)).symm ''
        (planeEmbed3 '' (boxFacePoly 0 1 i).enclosedRegion))),
      TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) Ω x = νf i := fun i ↦ by
    rw [hface_eq i]
    exact outerNormal_closedPolyhedron_ae hνf hdist cf hbdd hne i
  have hΩ_ne : Nonempty Ω := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, fun i ↦ (hx i).le⟩⟩
  obtain ⟨P, hP⟩ := TopologicalSpace.exists_dense_seq Ω
  obtain ⟨_, _, _, _, _, _, ν, Q, w, _, _, _, _, _, _, _, _,
      h1_le, hle_dim, _, hw_pos, hcond, hexact⟩ :=
    tetrafreeQ_bvDomain hΩ_comp hΩ_int hΩ_reg hΩ_per hνf cf (boxFacePoly 0 1)
      (fun i ↦ isSimple_boxFacePoly zero_lt_one i) hmeasure hnormal
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_ne_one) n hP
  exact ⟨ν, fun j ↦ (Q j).1, w, h1_le, hle_dim, fun j ↦ (Q j).2, hw_pos, hcond,
    fun p hp ↦ by simpa only [quadEval_apply] using hexact p hp⟩

end

end Papers.arxiv_2211_16620

end
