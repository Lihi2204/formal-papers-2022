module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Monetary Utility Functions
   on $C_b(X)$ Spaces", arXiv:2209.08137, https://arxiv.org/abs/2209.08137. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Ordered
public import Papers.arxiv_2209_08137.Topology

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Compact-Space Functional-Analytic Duality Bridge

This module formalizes the compact-space functional-analytic duality bridge used in Freddy
Delbaen's *"Monetary Utility Functions on $C_b(X)$ Spaces"* (`arXiv:2209.08137`, Sections 3 and 5):

## Main declarations

* `Papers.arxiv_2209_08137.stoneCechLinearIsometryEquiv`: the canonical isometric linear
  isomorphism `(X →ᵇ ℝ) ≃ₗᵢ[ℝ] C(StoneCech X, ℝ)` identifying bounded continuous functions on a
  topological space `X` with continuous functions on its Stone–Čech compactification `StoneCech X`.
* `Papers.arxiv_2209_08137.compactSpace_probabilityMeasure_of_compact`: weak$^*$ compactness of
  `ProbabilityMeasure Y` when `Y` is compact Hausdorff.
* `Papers.arxiv_2209_08137.probToWeakDual`, `isInducing_probToWeakDual`, and
  `isClosedEmbedding_probToWeakDual`: the canonical weak$^*$ linear embedding of
  `ProbabilityMeasure Y` into `WeakDual ℝ C(Y, ℝ)`.
* `Papers.arxiv_2209_08137.exists_continuousMap_sep_closed_convex_prob` and
  `exists_continuousMap_sep_closed_convex_prob_prod`: weak$^*$ Hahn–Banach separation of a point
  from a closed convex subset of `ProbabilityMeasure Y` or `ProbabilityMeasure Y × ℝ`.
* `Papers.arxiv_2209_08137.cone_bipolar_probabilityMeasure`: the cone bipolar theorem on
  `C(Y, ℝ)` via Hahn–Banach separation and the Riesz–Markov–Kakutani representation theorem.
* `Papers.arxiv_2209_08137.conjugatePenalty` and `fenchel_moreau_concave_monetary`: the
  Fenchel–Moreau conjugate penalty and variational representation for concave monetary utility
  functions on `C(Y, ℝ)`.

## Source correspondence

* Section 2 (line 219) and Section 3 (line 236): identification `C_b(X) = C(βX)` via
  `stoneCechLinearIsometryEquiv`.
* Section 2 (line 233) and Section 3 (lines 236–241, 249–253): weak$^*$ compactness of `𝒫(Y)`,
  weak$^*$ Hahn–Banach separation (`exists_continuousMap_sep_closed_convex_prob`), and the cone
  bipolar representation (`cone_bipolar_probabilityMeasure`).
* Section 5 (lines 298–307, 328–335): the Fenchel conjugate penalty `c(μ)`, its weak$^*$ lower
  semicontinuity and epigraph convexity, Fenchel–Moreau duality on `C(Y, ℝ)`
  (`fenchel_moreau_concave_monetary`), and weak$^*$ Hahn–Banach separation on `𝒫(Y) × ℝ`
  (`exists_continuousMap_sep_closed_convex_prob_prod`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2209_08137

section StoneCech

variable (X : Type*) [TopologicalSpace X]

/-- The canonical linear equivalence `(X →ᵇ ℝ) ≃ₗ[ℝ] C(StoneCech X, ℝ)` extending each bounded
continuous function on `X` continuously to the Stone–Čech compactification `StoneCech X`. -/
noncomputable def stoneCechLinearEquiv : (X →ᵇ ℝ) ≃ₗ[ℝ] C(StoneCech X, ℝ) where
  toFun := stoneCechExtendBcf
  invFun g :=
    { toFun := fun x ↦ g (stoneCechUnit x)
      continuous_toFun := g.continuous.comp continuous_stoneCechUnit
      map_bounded' := by
        obtain ⟨C, hC⟩ := (BoundedContinuousFunction.mkOfCompact g).map_bounded'
        exact ⟨C, fun x₁ x₂ ↦ hC (stoneCechUnit x₁) (stoneCechUnit x₂)⟩ }
  left_inv f := by
    ext x
    exact stoneCechExtendBcf_stoneCechUnit f x
  right_inv g := by
    apply DFunLike.coe_injective
    apply stoneCech_hom_ext (stoneCechExtendBcf _).continuous g.continuous
    ext x
    exact stoneCechExtendBcf_stoneCechUnit _ x
  map_add' f₁ f₂ := by
    apply DFunLike.coe_injective
    apply stoneCech_hom_ext (stoneCechExtendBcf _).continuous
      (stoneCechExtendBcf f₁ + stoneCechExtendBcf f₂).continuous
    ext x
    simp
  map_smul' c f := by
    apply DFunLike.coe_injective
    apply stoneCech_hom_ext (stoneCechExtendBcf _).continuous
      (c • stoneCechExtendBcf f).continuous
    ext x
    simp

/-- The canonical isometric linear equivalence `(X →ᵇ ℝ) ≃ₗᵢ[ℝ] C(StoneCech X, ℝ)` identifying
bounded continuous functions on `X` with continuous functions on `StoneCech X`. -/
noncomputable def stoneCechLinearIsometryEquiv : (X →ᵇ ℝ) ≃ₗᵢ[ℝ] C(StoneCech X, ℝ) where
  toLinearEquiv := stoneCechLinearEquiv X
  norm_map' f := by
    apply le_antisymm
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro y
      have hcl : IsClosed {z : StoneCech X | ‖stoneCechExtendBcf f z‖ ≤ ‖f‖} :=
        isClosed_le (continuous_norm.comp (stoneCechExtendBcf f).continuous) continuous_const
      have hsub : range (stoneCechUnit : X → StoneCech X) ⊆
          {z : StoneCech X | ‖stoneCechExtendBcf f z‖ ≤ ‖f‖} := by
        rintro _ ⟨x, rfl⟩
        simp only [mem_ofPred_eq, stoneCechExtendBcf_stoneCechUnit]
        exact f.norm_coe_le_norm x
      have huniv : ({z : StoneCech X | ‖stoneCechExtendBcf f z‖ ≤ ‖f‖}) = univ := by
        refine eq_univ_of_univ_subset ?_
        rw [← denseRange_stoneCechUnit.closure_eq]
        exact hcl.closure_subset_iff.2 hsub
      have hy_mem : y ∈ {z : StoneCech X | ‖stoneCechExtendBcf f z‖ ≤ ‖f‖} :=
        huniv.symm ▸ mem_univ y
      exact hy_mem
    · rw [BoundedContinuousFunction.norm_le (norm_nonneg (stoneCechLinearEquiv X f))]
      intro x
      have h := (stoneCechLinearEquiv X f).norm_coe_le_norm (stoneCechUnit x)
      have heval : stoneCechLinearEquiv X f (stoneCechUnit x) = f x :=
        stoneCechExtendBcf_stoneCechUnit f x
      rwa [heval] at h

@[simp]
theorem stoneCechLinearIsometryEquiv_apply_stoneCechUnit (f : X →ᵇ ℝ) (x : X) :
    stoneCechLinearIsometryEquiv X f (stoneCechUnit x) = f x :=
  stoneCechExtendBcf_stoneCechUnit f x

@[simp]
theorem stoneCechLinearIsometryEquiv_symm_apply (g : C(StoneCech X, ℝ)) (x : X) :
    (stoneCechLinearIsometryEquiv X).symm g x = g (stoneCechUnit x) :=
  rfl

@[simp]
theorem stoneCechLinearIsometryEquiv_const (a : ℝ) :
    stoneCechLinearIsometryEquiv X (BoundedContinuousFunction.const X a) =
      ContinuousMap.const (StoneCech X) a := by
  apply DFunLike.coe_injective
  apply stoneCech_hom_ext (stoneCechLinearIsometryEquiv X _).continuous continuous_const
  ext x
  simp

/-- Nonnegativity on `StoneCech X` is equivalent to nonnegativity on `X` under
`stoneCechLinearIsometryEquiv`. -/
theorem stoneCechLinearIsometryEquiv_nonneg_iff (f : X →ᵇ ℝ) :
    0 ≤ stoneCechLinearIsometryEquiv X f ↔ 0 ≤ f := by
  constructor
  · intro h x
    simpa using h (stoneCechUnit x)
  · intro h y
    have hcl : IsClosed {z : StoneCech X | 0 ≤ stoneCechLinearIsometryEquiv X f z} :=
      isClosed_le continuous_const (stoneCechLinearIsometryEquiv X f).continuous
    have hsub : range (stoneCechUnit : X → StoneCech X) ⊆
        {z : StoneCech X | 0 ≤ stoneCechLinearIsometryEquiv X f z} := by
      rintro _ ⟨x, rfl⟩
      simpa using h x
    have huniv : ({z : StoneCech X | 0 ≤ stoneCechLinearIsometryEquiv X f z}) = univ := by
      refine eq_univ_of_univ_subset ?_
      rw [← denseRange_stoneCechUnit.closure_eq]
      exact hcl.closure_subset_iff.2 hsub
    have hy_mem : y ∈ {z : StoneCech X | 0 ≤ stoneCechLinearIsometryEquiv X f z} :=
      huniv.symm ▸ mem_univ y
    exact hy_mem

/-- Pointwise order on `C(StoneCech X, ℝ)` is equivalent to pointwise order on `X →ᵇ ℝ` under
`stoneCechLinearIsometryEquiv`. -/
theorem stoneCechLinearIsometryEquiv_le_iff (f₁ f₂ : X →ᵇ ℝ) :
    stoneCechLinearIsometryEquiv X f₁ ≤ stoneCechLinearIsometryEquiv X f₂ ↔ f₁ ≤ f₂ := by
  constructor
  · intro h x
    have hx := h (stoneCechUnit x)
    simpa using hx
  · intro h y
    have hdiff : 0 ≤ f₂ - f₁ := sub_nonneg.2 h
    have h0 := (stoneCechLinearIsometryEquiv_nonneg_iff X (f₂ - f₁)).2 hdiff y
    rw [map_sub] at h0
    exact sub_nonneg.1 h0

end StoneCech

section WeakStarCompact

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The space of Borel probability measures on a compact Hausdorff space is compact in the
weak$^*$ topology. -/
theorem compactSpace_probabilityMeasure_of_compact : CompactSpace (ProbabilityMeasure Y) :=
  inferInstance

/-- Embed a Borel probability measure on a compact Hausdorff space `Y` into `WeakDual ℝ C(Y, ℝ)`
via integration `g ↦ ∫ y, g y ∂μ`. -/
noncomputable def probToWeakDual (μ : ProbabilityMeasure Y) : WeakDual ℝ C(Y, ℝ) :=
  LinearMap.mkContinuous
    { toFun g := ∫ y, g y ∂μ
      map_add' g₁ g₂ := integral_add
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' r g := integral_smul r g }
    1
    fun g ↦ by
      rw [one_mul]
      calc ‖∫ y, g y ∂μ‖
        _ ≤ ‖g‖ * (μ : Measure Y).real univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ g.norm_coe_le_norm y)
        _ = ‖g‖ := by simp [Measure.real]

omit [T2Space Y] in
@[simp]
theorem probToWeakDual_apply (μ : ProbabilityMeasure Y) (g : C(Y, ℝ)) :
    probToWeakDual μ g = ∫ y, g y ∂μ :=
  rfl

omit [T2Space Y] in
/-- `probToWeakDual` is continuous from `ProbabilityMeasure Y` to `WeakDual ℝ C(Y, ℝ)`. -/
theorem continuous_probToWeakDual : Continuous (probToWeakDual (Y := Y)) :=
  WeakDual.continuous_of_continuous_eval fun g ↦
    ProbabilityMeasure.continuous_integral_continuousMap g

private def weakDualToBCNNFun (L : WeakDual ℝ C(Y, ℝ)) (f : Y →ᵇ ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (L ⟨fun y ↦ (f y : ℝ), NNReal.continuous_coe.comp f.continuous⟩)

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem continuous_weakDualToBCNNFun : Continuous (weakDualToBCNNFun (Y := Y)) :=
  continuous_pi fun f ↦ continuous_real_toNNReal.comp
    (WeakDual.eval_continuous (⟨fun y ↦ (f y : ℝ), NNReal.continuous_coe.comp f.continuous⟩ :
      C(Y, ℝ)))

omit [T2Space Y] in
private theorem weakDualToBCNNFun_probToWeakDual (μ : ProbabilityMeasure Y) :
    weakDualToBCNNFun (probToWeakDual μ) = (μ.toWeakDualBCNN : (Y →ᵇ ℝ≥0) → ℝ≥0) := by
  ext f
  simp only [weakDualToBCNNFun, probToWeakDual_apply, ProbabilityMeasure.coe_toWeakDualBCNN,
    FiniteMeasure.testAgainstNN]
  have hint : Integrable (fun y ↦ (f y : ℝ)) (μ : Measure Y) :=
    (NNReal.continuous_coe.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlin : (∫ y, (⟨fun z ↦ (f z : ℝ), NNReal.continuous_coe.comp f.continuous⟩ : C(Y, ℝ)) y
      ∂(μ : Measure Y)) = ∫ y, (f y : ℝ) ∂(μ : Measure Y) := rfl
  rw [hlin, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ NNReal.coe_nonneg _)
    hint.aestronglyMeasurable]
  simp [ENNReal.ofReal_coe_nnreal]

omit [T2Space Y] in
/-- The weak$^*$ topology on `ProbabilityMeasure Y` is induced by `probToWeakDual`. -/
theorem isInducing_probToWeakDual : Topology.IsInducing (probToWeakDual (Y := Y)) := by
  have hind₁ : Topology.IsInducing
      (fun L : WeakDual ℝ≥0 (Y →ᵇ ℝ≥0) ↦ (L : (Y →ᵇ ℝ≥0) → ℝ≥0)) :=
    ⟨rfl⟩
  have hind₂ : Topology.IsInducing (ProbabilityMeasure.toWeakDualBCNN (Ω := Y)) :=
    (⟨rfl⟩ : Topology.IsInducing (FiniteMeasure.toWeakDualBCNN (Ω := Y))).comp
      (ProbabilityMeasure.toFiniteMeasure_isEmbedding Y).isInducing
  have hind₃ : Topology.IsInducing (weakDualToBCNNFun ∘ (probToWeakDual (Y := Y))) := by
    have hcomp : weakDualToBCNNFun ∘ (probToWeakDual (Y := Y)) =
        (fun L : WeakDual ℝ≥0 (Y →ᵇ ℝ≥0) ↦ (L : (Y →ᵇ ℝ≥0) → ℝ≥0)) ∘
          ProbabilityMeasure.toWeakDualBCNN :=
      funext weakDualToBCNNFun_probToWeakDual
    rw [hcomp]
    exact hind₁.comp hind₂
  exact Topology.IsInducing.of_comp continuous_probToWeakDual continuous_weakDualToBCNNFun hind₃

/-- When `Y` satisfies `HasOuterApproxClosed Y` (in particular whenever `Y` is metrizable),
`probToWeakDual` is a closed topological embedding of `ProbabilityMeasure Y` into
`WeakDual ℝ C(Y, ℝ)`. -/
theorem isClosedEmbedding_probToWeakDual [HasOuterApproxClosed Y] :
    Topology.IsClosedEmbedding (probToWeakDual (Y := Y)) where
  toIsInducing := isInducing_probToWeakDual
  injective _ _ h := (isInducing_probToWeakDual.inseparable_iff.1 (h ▸ Inseparable.refl _)).eq
  isClosed_range := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image continuous_probToWeakDual).isClosed

omit [T2Space Y] in
/-- If `W` is closed in `ProbabilityMeasure Y` and `μ₀ ∉ W`, then `probToWeakDual μ₀` lies
outside `probToWeakDual '' W`. -/
theorem notMem_image_probToWeakDual_of_isClosed {W : Set (ProbabilityMeasure Y)}
    (hW : IsClosed W) {μ₀ : ProbabilityMeasure Y} (hμ₀ : μ₀ ∉ W) :
    probToWeakDual μ₀ ∉ probToWeakDual '' W := by
  rintro ⟨μ, hμW, heq⟩
  have hinsep : Inseparable μ₀ μ :=
    isInducing_probToWeakDual.inseparable_iff.1 (heq ▸ Inseparable.refl _)
  apply hμ₀
  rw [← hW.closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hU' : U ∈ 𝓝 μ := by rwa [← hinsep.nhds_eq]
  exact ⟨μ, mem_of_mem_nhds hU', hμW⟩

/-- Weak$^*$ Hahn–Banach separation on `ProbabilityMeasure Y`: for a closed subset `W` whose
image in `WeakDual ℝ C(Y, ℝ)` is convex and a measure `μ₀ ∉ W`, there exists `f : C(Y, ℝ)`
strictly negative against `μ₀` and nonnegative on `W`. -/
theorem exists_continuousMap_sep_closed_convex_prob {W : Set (ProbabilityMeasure Y)}
    (hW_closed : IsClosed W) (hW_conv : Convex ℝ (probToWeakDual '' W))
    {μ₀ : ProbabilityMeasure Y} (hμ₀ : μ₀ ∉ W) :
    ∃ f : C(Y, ℝ), ∫ y, f y ∂μ₀ < 0 ∧ ∀ μ ∈ W, 0 ≤ ∫ y, f y ∂μ := by
  obtain rfl | hW_ne := W.eq_empty_or_nonempty
  · refine ⟨-1, ?_, by simp⟩
    simp
  have hW'_closed : IsClosed (probToWeakDual '' W) :=
    (hW_closed.isCompact.image continuous_probToWeakDual).isClosed
  have hnotMem : probToWeakDual μ₀ ∉ probToWeakDual '' W :=
    notMem_image_probToWeakDual_of_isClosed hW_closed hμ₀
  have : LocallyConvexSpace ℝ (WeakDual ℝ C(Y, ℝ)) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ C(Y, ℝ))))
  obtain ⟨φ, u, hφ₀, hφW⟩ := geometric_hahn_banach_point_closed hW_conv hW'_closed hnotMem
  obtain ⟨f₀, hf₀⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ C(Y, ℝ)) φ
  have hφ_eval : ∀ L : WeakDual ℝ C(Y, ℝ), φ L = L f₀ := fun L ↦ by
    rw [← hf₀]
    rfl
  refine ⟨f₀ - ContinuousMap.const Y u, ?_, ?_⟩
  · have hsub : ∫ y, (f₀ - ContinuousMap.const Y u) y ∂μ₀ = ∫ y, f₀ y ∂μ₀ - u := by
      simp only [ContinuousMap.coe_sub, Pi.sub_apply]
      rw [integral_sub
        (f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((ContinuousMap.const Y u).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp
    rw [hsub]
    have hlt : ∫ y, f₀ y ∂μ₀ < u := by
      simpa [hφ_eval] using hφ₀
    linarith
  · intro μ hμ
    have hsub : ∫ y, (f₀ - ContinuousMap.const Y u) y ∂μ = ∫ y, f₀ y ∂μ - u := by
      simp only [ContinuousMap.coe_sub, Pi.sub_apply]
      rw [integral_sub
        (f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((ContinuousMap.const Y u).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp
    rw [hsub]
    have hgt : u < ∫ y, f₀ y ∂μ := by
      simpa [hφ_eval] using hφW (probToWeakDual μ) ⟨μ, hμ, rfl⟩
    linarith

private noncomputable def prodToWeakDual (p : ProbabilityMeasure Y × ℝ) :
    WeakDual ℝ C(Y, ℝ) × ℝ :=
  (probToWeakDual p.1, p.2)

private theorem isClosed_image_prodToWeakDual {W : Set (ProbabilityMeasure Y × ℝ)}
    (hW : IsClosed W) : IsClosed (prodToWeakDual '' W) := by
  have : CompactSpace (ProbabilityMeasure Y) := compactSpace_probabilityMeasure_of_compact
  rw [isClosed_iff_ultrafilter]
  intro x ℱ hxℱ hWℱ
  obtain ⟨𝒰, h𝒰W, h𝒰map⟩ : ∃ 𝒰 : Ultrafilter (ProbabilityMeasure Y × ℝ),
      W ∈ 𝒰 ∧ 𝒰.map prodToWeakDual = ℱ := by
    let F₀ : Filter (ProbabilityMeasure Y × ℝ) :=
      Filter.comap prodToWeakDual (ℱ : Filter (WeakDual ℝ C(Y, ℝ) × ℝ)) ⊓ 𝓟 W
    have hne : F₀.NeBot := by
      rw [Filter.neBot_iff, Ne, Filter.inf_principal_eq_bot, Filter.mem_comap]
      rintro ⟨S, hSℱ, hSW⟩
      have hdisj : Disjoint (prodToWeakDual '' W) S := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, hpW, heq⟩ hpS
        subst heq
        exact hSW hpS (by simp [hpW])
      have hempty : (∅ : Set (WeakDual ℝ C(Y, ℝ) × ℝ)) ∈ (ℱ : Filter _) := by
        rw [← Set.bot_eq_empty, ← hdisj.eq_bot]
        exact Filter.inter_mem hWℱ hSℱ
      exact Filter.empty_notMem _ hempty
    obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_le F₀
    have h𝒰₁ : (𝒰 : Filter (ProbabilityMeasure Y × ℝ)) ≤
        Filter.comap prodToWeakDual (ℱ : Filter (WeakDual ℝ C(Y, ℝ) × ℝ)) :=
      le_trans h𝒰 inf_le_left
    have h𝒰₂ : (𝒰 : Filter (ProbabilityMeasure Y × ℝ)) ≤ 𝓟 W :=
      le_trans h𝒰 inf_le_right
    refine ⟨𝒰, h𝒰₂ (Filter.mem_principal_self W), ?_⟩
    exact Ultrafilter.eq_of_le (Filter.map_le_iff_le_comap.2 h𝒰₁)
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.fst)
    (by rw [Filter.le_principal_iff]; exact Filter.univ_mem)
  have ht : (𝒰.map Prod.snd : Filter ℝ) ≤ 𝓝 x.2 := by
    have hsnd : 𝒰.map Prod.snd = ℱ.map Prod.snd := by
      rw [← h𝒰map, Ultrafilter.map_map]
      rfl
    rw [hsnd]
    exact (Filter.map_mono hxℱ).trans continuous_snd.continuousAt
  have h𝒰_lim : (𝒰 : Filter (ProbabilityMeasure Y × ℝ)) ≤ 𝓝 (μ, x.2) := by
    rw [nhds_prod_eq]
    exact Filter.le_prod.2 ⟨hμ, ht⟩
  have hmemW : (μ, x.2) ∈ W := hW.mem_of_tendsto h𝒰_lim h𝒰W
  have heq_x : prodToWeakDual (μ, x.2) = x := by
    apply tendsto_nhds_unique (f := prodToWeakDual) (l := 𝒰)
    · exact ((continuous_probToWeakDual.prodMap continuous_id).tendsto (μ, x.2)).comp h𝒰_lim
    · rw [← h𝒰map] at hxℱ
      exact hxℱ
  exact ⟨(μ, x.2), hmemW, heq_x⟩

/-- Weak$^*$ Hahn–Banach separation on `ProbabilityMeasure Y × ℝ`: for a nonempty closed subset `W`
whose weak$^*$ image is convex, upward-closed, and bounded below in the second coordinate, and
`(μ₀, t₀) ∉ W`, there exists `f : C(Y, ℝ)` strictly separating `(μ₀, t₀)` from `W`. -/
theorem exists_continuousMap_sep_closed_convex_prob_prod {W : Set (ProbabilityMeasure Y × ℝ)}
    (hW_closed : IsClosed W) (hW_ne : W.Nonempty)
    (hW_conv : Convex ℝ ((fun p : ProbabilityMeasure Y × ℝ ↦ (probToWeakDual p.1, p.2)) '' W))
    (hW_up : ∀ p ∈ W, ∀ s : ℝ, 0 ≤ s → (p.1, p.2 + s) ∈ W)
    (hW_bdd : ∃ M : ℝ, ∀ p ∈ W, M ≤ p.2)
    {μ₀ : ProbabilityMeasure Y} {t₀ : ℝ} (h₀ : (μ₀, t₀) ∉ W) :
    ∃ f : C(Y, ℝ), ∫ y, f y ∂μ₀ + t₀ < 0 ∧ ∀ p ∈ W, 0 ≤ ∫ y, f y ∂p.1 + p.2 := by
  have hind : Topology.IsInducing (prodToWeakDual (Y := Y)) :=
    isInducing_probToWeakDual.prodMap Topology.IsInducing.id
  have hnotMem : prodToWeakDual (μ₀, t₀) ∉ prodToWeakDual '' W := by
    rintro ⟨p, hpW, heq⟩
    have hinsep : Inseparable (μ₀, t₀) p :=
      hind.inseparable_iff.1 (heq ▸ Inseparable.refl _)
    apply h₀
    rw [← hW_closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    have hU' : U ∈ 𝓝 p := by rwa [← hinsep.nhds_eq]
    exact ⟨p, mem_of_mem_nhds hU', hpW⟩
  have : LocallyConvexSpace ℝ (WeakDual ℝ C(Y, ℝ)) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ C(Y, ℝ))))
  obtain ⟨Φ, u, hΦ₀, hΦW⟩ :=
    geometric_hahn_banach_point_closed hW_conv (isClosed_image_prodToWeakDual hW_closed) hnotMem
  let φ₁ : StrongDual ℝ (WeakDual ℝ C(Y, ℝ)) :=
    Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ C(Y, ℝ)) ℝ)
  let α : ℝ := Φ (0, 1)
  have hΦ_decomp : ∀ (L : WeakDual ℝ C(Y, ℝ)) (t : ℝ), Φ (L, t) = φ₁ L + α * t := by
    intro L t
    have hpair : (L, t) = (L, (0 : ℝ)) + t • ((0 : WeakDual ℝ C(Y, ℝ)), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  obtain ⟨f₀, hf₀⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ C(Y, ℝ)) φ₁
  have hφ₁_eval : ∀ L : WeakDual ℝ C(Y, ℝ), φ₁ L = L f₀ := fun L ↦ by
    rw [← hf₀]
    rfl
  have hsep₀ : ∫ y, f₀ y ∂μ₀ + α * t₀ < u := by
    simpa [prodToWeakDual, hΦ_decomp, hφ₁_eval] using hΦ₀
  have hsepW : ∀ p ∈ W, u < ∫ y, f₀ y ∂p.1 + α * p.2 := fun p hp ↦ by
    simpa [prodToWeakDual, hΦ_decomp, hφ₁_eval] using hΦW (prodToWeakDual p) ⟨p, hp, rfl⟩
  have hα_nonneg : 0 ≤ α := by
    by_contra hα_neg
    push Not at hα_neg
    obtain ⟨p₁, hp₁⟩ := hW_ne
    let s : ℝ := max 0 ((u - (∫ y, f₀ y ∂p₁.1 + α * p₁.2)) / α) + 1
    have hs_pos : 0 < s := by positivity
    have hlt := hsepW (p₁.1, p₁.2 + s) (hW_up p₁ hp₁ s hs_pos.le)
    have hdiv : (u - (∫ y, f₀ y ∂p₁.1 + α * p₁.2)) / α < s := by
      dsimp [s]
      linarith [le_max_right (0 : ℝ) ((u - (∫ y, f₀ y ∂p₁.1 + α * p₁.2)) / α)]
    have hmul : α * s < u - (∫ y, f₀ y ∂p₁.1 + α * p₁.2) := by
      rw [mul_comm]
      exact (div_lt_iff_of_neg hα_neg).1 hdiv
    linarith
  obtain ⟨M, hM⟩ := hW_bdd
  obtain ⟨α', hα'_pos, hsep₀', hsepW'⟩ :
      ∃ α' : ℝ, 0 < α' ∧ ∫ y, f₀ y ∂μ₀ + α' * t₀ < u ∧
        ∀ p ∈ W, u ≤ ∫ y, f₀ y ∂p.1 + α' * p.2 := by
    rcases hα_nonneg.eq_or_lt with hα0 | hα_pos
    · have hsep₀_0 : ∫ y, f₀ y ∂μ₀ < u := by
        simpa [← hα0] using hsep₀
      have : CompactSpace (ProbabilityMeasure Y) := compactSpace_probabilityMeasure_of_compact
      let K₀ : Set (ProbabilityMeasure Y × ℝ) := W ∩ (univ ×ˢ Set.Icc M 0)
      have hK₀_comp : IsCompact K₀ :=
        (isCompact_univ.prod isCompact_Icc).inter_left hW_closed
      obtain ⟨m, hm_pos, hm_le⟩ :
          ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K₀, m ≤ ∫ y, f₀ y ∂p.1 - u := by
        rcases K₀.eq_empty_or_nonempty with hK₀_empty | hK₀_ne
        · exact ⟨1, zero_lt_one, by simp [hK₀_empty]⟩
        · obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hK₀_comp.exists_isMinOn hK₀_ne
            ((ProbabilityMeasure.continuous_integral_continuousMap f₀).comp continuous_fst |>.sub
              continuous_const).continuousOn
          have hp_min_lt : u < ∫ y, f₀ y ∂p_min.1 := by
            simpa [← hα0] using hsepW p_min hp_min_mem.1
          exact ⟨∫ y, f₀ y ∂p_min.1 - u, sub_pos.2 hp_min_lt,
            fun p hp ↦ hp_min_le hp⟩
      let δ : ℝ := min ((u - ∫ y, f₀ y ∂μ₀) / (|t₀| + 1)) (m / (|M| + 1))
      have hδ_pos : 0 < δ :=
        lt_min (div_pos (sub_pos.2 hsep₀_0) (by positivity)) (div_pos hm_pos (by positivity))
      refine ⟨δ, hδ_pos, ?_, ?_⟩
      · have hδ_le₁ : δ ≤ (u - ∫ y, f₀ y ∂μ₀) / (|t₀| + 1) := min_le_left _ _
        have h1 : δ * t₀ < δ * (|t₀| + 1) :=
          mul_lt_mul_of_pos_left (by linarith [le_abs_self t₀]) hδ_pos
        have h2 : δ * (|t₀| + 1) ≤ u - ∫ y, f₀ y ∂μ₀ :=
          (le_div_iff₀ (by positivity)).1 hδ_le₁
        exact add_lt_of_lt_sub_left (h1.trans_le h2)
      · intro p hp
        have hp_lt : u < ∫ y, f₀ y ∂p.1 := by
          simpa [← hα0] using hsepW p hp
        rcases le_total 0 p.2 with hp2_nonneg | hp2_nonpos
        · have hmul : 0 ≤ δ * p.2 := mul_nonneg hδ_pos.le hp2_nonneg
          linarith [hp_lt.le, hmul]
        · have hpK₀ : p ∈ K₀ := ⟨hp, ⟨mem_univ _, hM p hp, hp2_nonpos⟩⟩
          have hδ_le₂ : δ ≤ m / (|M| + 1) := min_le_right _ _
          have h1 : δ * (|M| + 1) ≤ m := (le_div_iff₀ (by positivity)).1 hδ_le₂
          have h2 : -(|M| + 1) ≤ p.2 := by linarith [hM p hp, neg_abs_le M]
          have h3 : -m ≤ δ * p.2 := by
            calc -m ≤ -(δ * (|M| + 1)) := neg_le_neg h1
              _ = δ * -(|M| + 1) := by ring
              _ ≤ δ * p.2 := mul_le_mul_of_nonneg_left h2 hδ_pos.le
          have h4 : u - ∫ y, f₀ y ∂p.1 ≤ -m := by
            simpa [neg_sub] using neg_le_neg (hm_le p hpK₀)
          exact sub_le_iff_le_add'.1 (h4.trans h3)
    · exact ⟨α, hα_pos, hsep₀, fun p hp ↦ (hsepW p hp).le⟩
  refine ⟨(α'⁻¹) • f₀ - ContinuousMap.const Y (u / α'), ?_, ?_⟩
  · have hint : ∫ y, ((α'⁻¹) • f₀ - ContinuousMap.const Y (u / α')) y ∂μ₀ =
        (∫ y, f₀ y ∂μ₀ - u) / α' := by
      simp only [ContinuousMap.coe_sub, Pi.sub_apply]
      rw [integral_sub
        (((α'⁻¹) • f₀).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((ContinuousMap.const Y (u / α')).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [div_eq_inv_mul, integral_const_mul]
      ring
    rw [hint]
    have h1 : (∫ y, f₀ y ∂μ₀ - u) / α' + t₀ = (∫ y, f₀ y ∂μ₀ - u + α' * t₀) / α' := by
      rw [add_div, mul_div_cancel_left₀ _ hα'_pos.ne']
    rw [h1, div_neg_iff]
    exact Or.inr ⟨by linarith, hα'_pos⟩
  · intro p hp
    have hint : ∫ y, ((α'⁻¹) • f₀ - ContinuousMap.const Y (u / α')) y ∂p.1 =
        (∫ y, f₀ y ∂p.1 - u) / α' := by
      simp only [ContinuousMap.coe_sub, Pi.sub_apply]
      rw [integral_sub
        (((α'⁻¹) • f₀).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((ContinuousMap.const Y (u / α')).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [div_eq_inv_mul, integral_const_mul]
      ring
    rw [hint]
    have h1 : (∫ y, f₀ y ∂p.1 - u) / α' + p.2 = (∫ y, f₀ y ∂p.1 - u + α' * p.2) / α' := by
      rw [add_div, mul_div_cancel_left₀ _ hα'_pos.ne']
    rw [h1, div_nonneg_iff]
    exact Or.inl ⟨by linarith [hsepW' p hp], hα'_pos.le⟩

end WeakStarCompact

section ConeBipolar

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y]

private theorem exists_prob_sep_cone {K : Set C(Y, ℝ)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_zero : (0 : C(Y, ℝ)) ∈ K)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ f ∈ K, c • f ∈ K)
    (hK_nonneg : ∀ f : C(Y, ℝ), 0 ≤ f → f ∈ K)
    {g₀ : C(Y, ℝ)} (hg₀ : g₀ ∉ K) :
    ∃ μ : ProbabilityMeasure Y, (∀ f ∈ K, 0 ≤ ∫ y, f y ∂μ) ∧ ∫ y, g₀ y ∂μ < 0 := by
  obtain ⟨φ, u, hφ₀, hφK⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hg₀
  have hu_neg : u < 0 := by simpa using hφK 0 hK_zero
  have hφ_cone : ∀ f ∈ K, 0 ≤ φ f := by
    intro f hf
    by_contra hneg
    push Not at hneg
    let c : ℝ := (u - 1) / φ f
    have hc_pos : 0 < c := div_pos_of_neg_of_neg (by linarith) hneg
    have hlt := hφK (c • f) (hK_smul c hc_pos.le f hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at hlt
    linarith
  have hφ_nonneg : ∀ h : C(Y, ℝ), 0 ≤ h → 0 ≤ φ h := fun h hh ↦ hφ_cone h (hK_nonneg h hh)
  have hφ1_pos : 0 < φ 1 := by
    have hbdd : 0 ≤ ‖g₀‖ • (1 : C(Y, ℝ)) + g₀ := by
      intro y
      have hnorm : |g₀ y| ≤ ‖g₀‖ := by
        simpa [Real.norm_eq_abs] using g₀.norm_coe_le_norm y
      change (0 : ℝ) ≤ ‖g₀‖ * 1 + g₀ y
      linarith [neg_abs_le (g₀ y), hnorm]
    have hle := hφ_nonneg _ hbdd
    rw [map_add, map_smul, smul_eq_mul] at hle
    have h0 : φ g₀ < 0 := hφ₀.trans hu_neg
    have hmul : 0 < ‖g₀‖ * φ 1 := by linarith
    exact (mul_pos_iff_of_pos_left (by
      by_contra hnorm
      have hnorm0 : ‖g₀‖ = 0 := le_antisymm (not_lt.1 hnorm) (norm_nonneg g₀)
      rw [hnorm0, zero_mul] at hmul
      exact lt_irrefl 0 hmul)).1 hmul
  obtain ⟨ν, hν, -, hν_int⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div φ.toLinearMap hφ1_pos hφ_nonneg
  refine ⟨⟨ν, hν⟩, ?_, ?_⟩
  · intro f hf
    change ∫ y, f y ∂ν ≥ 0
    rw [hν_int]
    exact div_nonneg (hφ_cone f hf) hφ1_pos.le
  · change ∫ y, g₀ y ∂ν < 0
    rw [hν_int]
    exact div_neg_of_neg_of_pos (hφ₀.trans hu_neg) hφ1_pos

/-- **Cone Bipolar Theorem** on `C(Y, ℝ)` for a compact Hausdorff space `Y`: if `K ⊆ C(Y, ℝ)` is
a norm-closed convex cone containing all nonnegative continuous functions and excluding `-1`,
then its dual slice `S = {μ ∈ 𝒫(Y) | ∀ f ∈ K, 0 ≤ ∫ f dμ}` is nonempty, weak$^*$ closed, and
convex, and `K = {f ∈ C(Y, ℝ) | ∀ μ ∈ S, 0 ≤ ∫ f dμ}`. -/
theorem cone_bipolar_probabilityMeasure {K : Set C(Y, ℝ)}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_zero : (0 : C(Y, ℝ)) ∈ K)
    (hK_smul : ∀ c : ℝ, 0 ≤ c → ∀ f ∈ K, c • f ∈ K)
    (hK_nonneg : ∀ f : C(Y, ℝ), 0 ≤ f → f ∈ K)
    (hK_neg_one : (-1 : C(Y, ℝ)) ∉ K) :
    let S : Set (ProbabilityMeasure Y) := {μ | ∀ f ∈ K, 0 ≤ ∫ y, f y ∂μ}
    S.Nonempty ∧ IsClosed S ∧ Convex ℝ (probToWeakDual '' S) ∧
      K = {f : C(Y, ℝ) | ∀ μ ∈ S, 0 ≤ ∫ y, f y ∂μ} := by
  intro S
  obtain ⟨μ₀, hμ₀S, -⟩ :=
    exists_prob_sep_cone hK_closed hK_conv hK_zero hK_smul hK_nonneg hK_neg_one
  refine ⟨⟨μ₀, hμ₀S⟩, ?_, ?_, ?_⟩
  · have hS_eq : S = ⋂ f ∈ K, {μ : ProbabilityMeasure Y | 0 ≤ ∫ y, f y ∂μ} := by
      ext μ
      simp [S]
    rw [hS_eq]
    exact isClosed_biInter fun f _ ↦
      isClosed_le continuous_const (ProbabilityMeasure.continuous_integral_continuousMap f)
  · rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
    let ν : Measure Y := ENNReal.ofReal a • (μ₁ : Measure Y) + ENNReal.ofReal b • (μ₂ : Measure Y)
    have hν : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    have hν_int : ∀ g : C(Y, ℝ), ∫ y, g y ∂ν = a * ∫ y, g y ∂μ₁ + b * ∫ y, g y ∂μ₂ := by
      intro g
      have hg₁ : Integrable g (μ₁ : Measure Y) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg₂ : Integrable g (μ₂ : Measure Y) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      dsimp [ν]
      rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
        (hg₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
      simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    refine ⟨⟨ν, hν⟩, ?_, ?_⟩
    · intro f hf
      change 0 ≤ ∫ y, f y ∂ν
      rw [hν_int]
      exact add_nonneg (mul_nonneg ha (hμ₁ f hf)) (mul_nonneg hb (hμ₂ f hf))
    · refine ContinuousLinearMap.ext fun g ↦ ?_
      change probToWeakDual ⟨ν, hν⟩ g = a * probToWeakDual μ₁ g + b * probToWeakDual μ₂ g
      simp only [probToWeakDual_apply]
      change ∫ y, g y ∂ν = a * ∫ y, g y ∂(μ₁ : Measure Y) + b * ∫ y, g y ∂(μ₂ : Measure Y)
      exact hν_int g
  · ext f
    simp only [mem_ofPred_eq]
    refine ⟨fun hf μ hμ ↦ hμ f hf, fun hall ↦ ?_⟩
    by_contra hfK
    obtain ⟨μ, hμS, hneg⟩ := exists_prob_sep_cone hK_closed hK_conv hK_zero hK_smul hK_nonneg hfK
    exact not_le_of_gt hneg (hall μ hμS)

end ConeBipolar

section FenchelMoreau

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- The Fenchel conjugate penalty function `c : ProbabilityMeasure Y → ℝ≥0∞` associated with a
concave monetary utility `v : C(Y, ℝ) → ℝ`, defined as
`c(μ) = sup { ∫ (-f) dμ | f ∈ C(Y, ℝ), 0 ≤ v f }`. -/
noncomputable def conjugatePenalty (v : C(Y, ℝ) → ℝ) (μ : ProbabilityMeasure Y) : ℝ≥0∞ :=
  ⨆ f ∈ {g : C(Y, ℝ) | 0 ≤ v g}, ENNReal.ofReal (∫ y, (-f y) ∂μ)

omit [T2Space Y] in
/-- Monetary invariance yields the alternative variational formula
`c(μ) = sup_{f ∈ C(Y, ℝ)} (v f - ∫ f dμ)`. -/
theorem conjugatePenalty_eq_iSup {v : C(Y, ℝ) → ℝ}
    (hv_mon : ∀ (f : C(Y, ℝ)) (a : ℝ), v (f + ContinuousMap.const Y a) = v f + a)
    (μ : ProbabilityMeasure Y) :
    conjugatePenalty v μ = ⨆ f : C(Y, ℝ), ENNReal.ofReal (v f - ∫ y, f y ∂μ) := by
  apply le_antisymm
  · refine iSup₂_le fun f hf ↦ le_iSup_of_le f (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ y, (-f y) ∂μ = -∫ y, f y ∂μ := integral_neg (fun y ↦ f y)
    linarith [show 0 ≤ v f from hf]
  · refine iSup_le fun g ↦ ?_
    let f : C(Y, ℝ) := g + ContinuousMap.const Y (-v g)
    have hf_acc : f ∈ {h : C(Y, ℝ) | 0 ≤ v h} := by
      simp [f, hv_mon]
    refine le_iSup₂_of_le f hf_acc (ENNReal.ofReal_le_ofReal ?_)
    have hint : ∫ y, (-f y) ∂μ = v g - ∫ y, g y ∂μ := by
      have hfun : (fun y ↦ -f y) = (fun y ↦ (-g) y + v g) := by
        ext y
        simp [f]
        ring
      rw [hfun, integral_add
        ((-g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const (v g))]
      simp [integral_neg, sub_eq_neg_add]
    exact hint.ge

omit [T2Space Y] in
/-- The Fenchel conjugate penalty `conjugatePenalty v` is weak$^*$ lower semicontinuous on
`ProbabilityMeasure Y`. -/
theorem lowerSemicontinuous_conjugatePenalty {v : C(Y, ℝ) → ℝ}
    (hv_mon : ∀ (f : C(Y, ℝ)) (a : ℝ), v (f + ContinuousMap.const Y a) = v f + a) :
    LowerSemicontinuous (conjugatePenalty v) := by
  have heq : conjugatePenalty v =
      fun μ : ProbabilityMeasure Y ↦ ⨆ f : C(Y, ℝ), ENNReal.ofReal (v f - ∫ y, f y ∂μ) :=
    funext (conjugatePenalty_eq_iSup hv_mon)
  rw [heq]
  refine lowerSemicontinuous_iSup fun f ↦ ?_
  exact (ENNReal.continuous_ofReal.comp
    (continuous_const.sub
      (ProbabilityMeasure.continuous_integral_continuousMap f))).lowerSemicontinuous

omit [T2Space Y] in
/-- The weak$^*$ image of the epigraph
`{(μ, t) ∈ ProbabilityMeasure Y × ℝ | 0 ≤ t ∧ c(μ) ≤ t}` is convex in `WeakDual ℝ C(Y, ℝ) × ℝ`. -/
theorem convex_epigraph_conjugatePenalty (v : C(Y, ℝ) → ℝ) :
    Convex ℝ ((fun p : ProbabilityMeasure Y × ℝ ↦ (probToWeakDual p.1, p.2)) ''
      {p : ProbabilityMeasure Y × ℝ | 0 ≤ p.2 ∧ conjugatePenalty v p.1 ≤ ENNReal.ofReal p.2}) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
  let ν : Measure Y := ENNReal.ofReal a • (p₁.1 : Measure Y) + ENNReal.ofReal b • (p₂.1 : Measure Y)
  have hν : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hν_int : ∀ g : C(Y, ℝ), ∫ y, g y ∂ν = a * ∫ y, g y ∂p₁.1 + b * ∫ y, g y ∂p₂.1 := by
    intro g
    have hg₁ : Integrable g (p₁.1 : Measure Y) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hg₂ : Integrable g (p₂.1 : Measure Y) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp [ν]
    rw [integral_add_measure (hg₁.smul_measure ENNReal.ofReal_ne_top)
      (hg₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  let μ : ProbabilityMeasure Y := ⟨ν, hν⟩
  refine ⟨(μ, a * p₁.2 + b * p₂.2), ⟨add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1),
    ?_⟩, ?_⟩
  · refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ y, (-f y) ∂p₁.1 ≤ p₁.2 :=
      (ENNReal.ofReal_le_ofReal_iff hp₁.1).1 ((le_iSup₂ f hf).trans hp₁.2)
    have h2 : ∫ y, (-f y) ∂p₂.1 ≤ p₂.2 :=
      (ENNReal.ofReal_le_ofReal_iff hp₂.1).1 ((le_iSup₂ f hf).trans hp₂.2)
    have hint : ∫ y, (-f y) ∂μ = a * ∫ y, (-f y) ∂p₁.1 + b * ∫ y, (-f y) ∂p₂.1 := by
      simpa [μ] using hν_int (-f)
    rw [hint]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · exact Prod.ext
      (ContinuousLinearMap.ext fun g ↦ by
        change probToWeakDual ⟨ν, hν⟩ g = a * probToWeakDual p₁.1 g + b * probToWeakDual p₂.1 g
        simp only [probToWeakDual_apply]
        change ∫ y, g y ∂ν = a * ∫ y, g y ∂(p₁.1 : Measure Y) + b * ∫ y, g y ∂(p₂.1 : Measure Y)
        exact hν_int g)
      (by simp [Prod.smul_mk])

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem continuous_of_monetary_mono {v : C(Y, ℝ) → ℝ}
    (hv_mon : ∀ (f : C(Y, ℝ)) (a : ℝ), v (f + ContinuousMap.const Y a) = v f + a)
    (hv_mono : ∀ f g : C(Y, ℝ), f ≤ g → v f ≤ v g) :
    Continuous v := by
  refine Metric.continuous_iff.2 fun f ε hε ↦ ⟨ε, hε, fun g hfg ↦ ?_⟩
  rw [dist_eq_norm] at hfg ⊢
  have hle1 : g ≤ f + ContinuousMap.const Y ‖g - f‖ := by
    intro y
    have h := (g - f).norm_coe_le_norm y
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at h
    change g y ≤ f y + ‖g - f‖
    linarith [le_abs_self (g y - f y)]
  have hle2 : f ≤ g + ContinuousMap.const Y ‖g - f‖ := by
    intro y
    have h := (g - f).norm_coe_le_norm y
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at h
    change f y ≤ g y + ‖g - f‖
    linarith [neg_abs_le (g y - f y)]
  have hv1 : v g ≤ v f + ‖g - f‖ := (hv_mono g _ hle1).trans_eq (hv_mon f ‖g - f‖)
  have hv2 : v f ≤ v g + ‖g - f‖ := (hv_mono f _ hle2).trans_eq (hv_mon g ‖g - f‖)
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

private theorem exists_prob_fenchel_approx {v : C(Y, ℝ) → ℝ}
    (hv_conc : ConcaveOn ℝ Set.univ v)
    (hv_nonneg : ∀ f : C(Y, ℝ), 0 ≤ f → 0 ≤ v f)
    (hv_mon : ∀ (f : C(Y, ℝ)) (a : ℝ), v (f + ContinuousMap.const Y a) = v f + a)
    (hv_mono : ∀ f g : C(Y, ℝ), f ≤ g → v f ≤ v g)
    (f₀ : C(Y, ℝ)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ μ : ProbabilityMeasure Y,
      ((∫ y, f₀ y ∂μ : ℝ) : EReal) + (conjugatePenalty v μ : EReal) ≤
        ((v f₀ + ε : ℝ) : EReal) := by
  let hypo : Set (C(Y, ℝ) × ℝ) := {p | p.2 ≤ v p.1}
  have hhypo_conv : Convex ℝ hypo := by
    rintro ⟨f₁, r₁⟩ hr₁ ⟨f₂, r₂⟩ hr₂ a b ha hb hab
    simp only [hypo, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
    calc a * r₁ + b * r₂
      _ ≤ a * v f₁ + b * v f₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
      _ ≤ v (a • f₁ + b • f₂) := hv_conc.2 (mem_univ f₁) (mem_univ f₂) ha hb hab
  have hcont : Continuous v := continuous_of_monetary_mono hv_mon hv_mono
  have hhypo_int : (interior hypo).Nonempty := by
    refine ⟨(0, v 0 - 1), mem_interior.2 ⟨{p : C(Y, ℝ) × ℝ | p.2 < v p.1},
      fun p hp ↦ show p.2 ≤ v p.1 from le_of_lt hp,
      isOpen_lt continuous_snd (hcont.comp continuous_fst), by simp⟩⟩
  have hnotMem_int : (f₀, v f₀ + ε) ∉ interior hypo := fun hmem ↦ by
    have hle : v f₀ + ε ≤ v f₀ := interior_subset hmem
    linarith
  obtain ⟨Φ, hΦne, hΦmax⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hhypo_conv hnotMem_int hhypo_int
  let φ : StrongDual ℝ C(Y, ℝ) := Φ.comp (ContinuousLinearMap.inl ℝ C(Y, ℝ) ℝ)
  let α : ℝ := Φ (0, 1)
  have hΦ_decomp : ∀ (f : C(Y, ℝ)) (r : ℝ), Φ (f, r) = φ f + α * r := by
    intro f r
    have hpair : (f, r) = (f, (0 : ℝ)) + r • ((0 : C(Y, ℝ)), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hle_all : ∀ f : C(Y, ℝ), φ f + α * v f ≤ φ f₀ + α * (v f₀ + ε) := fun f ↦ by
    have h := hΦmax (f, v f) (show v f ≤ v f from le_rfl)
    simp only [hΦ_decomp] at h
    exact h
  have hα_nonneg : 0 ≤ α := by
    by_contra hα_neg
    push Not at hα_neg
    let r : ℝ := min (v 0) ((φ f₀ + α * (v f₀ + ε) - φ 0 + 1) / α)
    have hr_le : r ≤ v 0 := min_le_left _ _
    have hlt : (φ f₀ + α * (v f₀ + ε) - φ 0 + 1) / α < (φ f₀ + α * (v f₀ + ε) - φ 0) / α := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (lt_add_one _) (inv_lt_zero.2 hα_neg)
    have hgt : φ f₀ + α * (v f₀ + ε) < φ 0 + α * r := by
      have hr_lt : r < (φ f₀ + α * (v f₀ + ε) - φ 0) / α := (min_le_right _ _).trans_lt hlt
      rw [lt_div_iff_of_neg hα_neg] at hr_lt
      linarith
    have hle := hΦmax (0, r) hr_le
    simp only [hΦ_decomp] at hle
    linarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg fun hα0 ↦ hΦne ?_
    have hφ0 : φ = 0 := by
      ext h
      have hpos : φ (f₀ + h) ≤ φ f₀ := by simpa [← hα0] using hle_all (f₀ + h)
      have hneg : φ (f₀ - h) ≤ φ f₀ := by simpa [← hα0] using hle_all (f₀ - h)
      rw [map_add] at hpos
      rw [map_sub] at hneg
      simp only [zero_apply]
      linarith
    exact DFunLike.ext Φ 0 fun ⟨f, r⟩ ↦ by simp [hΦ_decomp, hφ0, ← hα0]
  have hφ_nonpos : ∀ h : C(Y, ℝ), 0 ≤ h → φ h ≤ 0 := by
    intro h hh
    by_contra hpos
    push Not at hpos
    let t : ℝ := (α * ε + 1) / φ h
    have ht_pos : 0 < t := div_pos (by positivity) hpos
    have hmono : v f₀ ≤ v (f₀ + t • h) := hv_mono f₀ (f₀ + t • h) fun y ↦ by
      have hhy : 0 ≤ h y := hh y
      change f₀ y ≤ f₀ y + t * h y
      linarith [mul_nonneg ht_pos.le hhy]
    have hle := hΦmax (f₀ + t • h, v f₀) hmono
    simp only [hΦ_decomp, map_add, map_smul, smul_eq_mul] at hle
    have hmul : t * φ h = α * ε + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith
  have hnegφ1 : 0 < (-φ) 1 := by
    have hle := hle_all (f₀ + 1)
    have hv1 : v (f₀ + 1) = v f₀ + 1 := hv_mon f₀ 1
    rw [hv1, map_add] at hle
    simp only [neg_apply]
    nlinarith
  obtain ⟨ν, hν, -, hν_int⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div (-φ).toLinearMap hnegφ1
      fun h hh ↦ neg_nonneg.2 (hφ_nonpos h hh)
  have hnegφ1_eq : (-φ) 1 = α := by
    have ha_le : ∀ a : ℝ, a * (φ 1 + α) ≤ α * ε := by
      intro a
      have hle := hle_all (f₀ + ContinuousMap.const Y a)
      have hca : ContinuousMap.const Y a = a • (1 : C(Y, ℝ)) := by ext; simp
      rw [hv_mon, hca, map_add, map_smul, smul_eq_mul] at hle
      linarith
    have hsum0 : φ 1 + α = 0 := by
      by_contra hne
      have h := ha_le ((α * ε + 1) / (φ 1 + α))
      rw [div_mul_cancel₀ _ hne] at h
      linarith
    change -φ 1 = α
    linarith
  let μ : ProbabilityMeasure Y := ⟨ν, hν⟩
  have hint_f₀ : ∫ y, f₀ y ∂μ = -φ f₀ / α := by
    change ∫ y, f₀ y ∂ν = -φ f₀ / α
    rw [hν_int, ← hnegφ1_eq]
    rfl
  have hc_le : conjugatePenalty v μ ≤ ENNReal.ofReal ((v f₀ + ε) - ∫ y, f₀ y ∂μ) := by
    rw [conjugatePenalty_eq_iSup hv_mon]
    refine iSup_le fun f ↦ ENNReal.ofReal_le_ofReal ?_
    have hint_f : ∫ y, f y ∂μ = -φ f / α := by
      change ∫ y, f y ∂ν = -φ f / α
      rw [hν_int, ← hnegφ1_eq]
      rfl
    rw [hint_f, hint_f₀]
    have hle := hle_all f
    have hdiv : (φ f - φ f₀) / α ≤ (v f₀ + ε) - v f := by
      rw [div_le_iff₀ hα_pos]
      linarith
    linarith [show -φ f / α = -(φ f / α) by ring, show -φ f₀ / α = -(φ f₀ / α) by ring,
      show (φ f - φ f₀) / α = φ f / α - φ f₀ / α by ring]
  refine ⟨μ, ?_⟩
  have hv0 : 0 ≤ v 0 := hv_nonneg 0 le_rfl
  have hnonneg_rhs : 0 ≤ (v f₀ + ε) - ∫ y, f₀ y ∂μ := by
    have hle0 := hle_all 0
    simp only [map_zero, zero_add] at hle0
    have hpos_num : 0 ≤ φ f₀ + α * (v f₀ + ε) := by nlinarith
    have hdiv : 0 ≤ (φ f₀ + α * (v f₀ + ε)) / α := div_nonneg hpos_num hα_pos.le
    rw [hint_f₀]
    linarith [show (φ f₀ + α * (v f₀ + ε)) / α = φ f₀ / α + (v f₀ + ε) by
        rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne'],
      show -φ f₀ / α = -(φ f₀ / α) by ring]
  have hc_top : conjugatePenalty v μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc_le
  have hc_real : (conjugatePenalty v μ).toReal ≤ (v f₀ + ε) - ∫ y, f₀ y ∂μ :=
    ENNReal.toReal_le_of_le_ofReal hnonneg_rhs hc_le
  calc ((∫ y, f₀ y ∂μ : ℝ) : EReal) + (conjugatePenalty v μ : EReal)
    _ = ((∫ y, f₀ y ∂μ + (conjugatePenalty v μ).toReal : ℝ) : EReal) := by
        rw [← EReal.coe_ennreal_toReal hc_top, ← EReal.coe_add]
    _ ≤ ((v f₀ + ε : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)

/-- **Fenchel–Moreau Duality** for concave monetary utility functions on `C(Y, ℝ)` over a compact
Hausdorff space `Y`: for every `f : C(Y, ℝ)`,
`(v f : EReal) = ⨅ μ : ProbabilityMeasure Y, ∫ f dμ + c(μ)`, and the infimum is attained at a
probability measure `μ` with finite penalty `c(μ) < ∞`. -/
theorem fenchel_moreau_concave_monetary {v : C(Y, ℝ) → ℝ}
    (hv_conc : ConcaveOn ℝ Set.univ v)
    (hv_nonneg : ∀ f : C(Y, ℝ), 0 ≤ f → 0 ≤ v f)
    (hv_mon : ∀ (f : C(Y, ℝ)) (a : ℝ), v (f + ContinuousMap.const Y a) = v f + a)
    (hv_mono : ∀ f g : C(Y, ℝ), f ≤ g → v f ≤ v g)
    (f : C(Y, ℝ)) :
    (v f : EReal) = ⨅ μ : ProbabilityMeasure Y,
      ((∫ y, f y ∂μ : ℝ) : EReal) + (conjugatePenalty v μ : EReal) ∧
    ∃ μ : ProbabilityMeasure Y,
      conjugatePenalty v μ ≠ ⊤ ∧ v f = ∫ y, f y ∂μ + (conjugatePenalty v μ).toReal := by
  let F : ProbabilityMeasure Y → EReal := fun μ ↦
    ((∫ y, f y ∂μ : ℝ) : EReal) + (conjugatePenalty v μ : EReal)
  have hle_all : ∀ μ : ProbabilityMeasure Y, (v f : EReal) ≤ F μ := by
    intro μ
    dsimp [F]
    by_cases htop : conjugatePenalty v μ = ⊤
    · simp [htop]
    · have h0 : ENNReal.ofReal (v f - ∫ y, f y ∂μ) ≤ conjugatePenalty v μ := by
        rw [conjugatePenalty_eq_iSup hv_mon]
        exact le_iSup (fun g : C(Y, ℝ) ↦ ENNReal.ofReal (v g - ∫ y, g y ∂μ)) f
      have hreal : v f - ∫ y, f y ∂μ ≤ (conjugatePenalty v μ).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal htop).1 h0
      rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hF_lsc : LowerSemicontinuous F := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    induction r using EReal.rec with
    | bot =>
      have huniv : F ⁻¹' Ioi ⊥ = univ := by
        ext μ
        simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, F]
        by_cases htop : conjugatePenalty v μ = ⊤
        · simp [htop]
        · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add]
          exact EReal.bot_lt_coe _
      rw [huniv]
      exact isOpen_univ
    | coe a =>
      have heq : F ⁻¹' Ioi (a : EReal) =
          {μ : ProbabilityMeasure Y | a < ∫ y, f y ∂μ} ∪
            ⋃ q : ℝ, ({μ : ProbabilityMeasure Y | a - ∫ y, f y ∂μ < q} ∩
              {μ : ProbabilityMeasure Y | ENNReal.ofReal q < conjugatePenalty v μ}) := by
        ext μ
        simp only [mem_preimage, mem_Ioi, mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff, F]
        by_cases htop : conjugatePenalty v μ = ⊤
        · simp only [htop, EReal.coe_ennreal_top, EReal.coe_add_top, EReal.coe_lt_top, true_iff]
          exact Or.inr ⟨(a - ∫ y, f y ∂μ) + 1, by linarith, by simp⟩
        · rw [← EReal.coe_ennreal_toReal htop, ← EReal.coe_add, EReal.coe_lt_coe_iff]
          constructor
          · intro hlt
            by_cases ha : a < ∫ y, f y ∂μ
            · exact Or.inl ha
            · push Not at ha
              right
              let q : ℝ := (a - ∫ y, f y ∂μ + (conjugatePenalty v μ).toReal) / 2
              have hq_nonneg : 0 ≤ q := by
                have hc_nonneg : 0 ≤ (conjugatePenalty v μ).toReal := ENNReal.toReal_nonneg
                dsimp [q]
                linarith
              refine ⟨q, by dsimp [q]; linarith, ?_⟩
              rw [ENNReal.ofReal_lt_iff_lt_toReal hq_nonneg htop]
              dsimp [q]
              linarith
          · rintro (ha | ⟨q, hq1, hq2⟩)
            · linarith [ENNReal.toReal_nonneg (a := conjugatePenalty v μ)]
            · by_cases hq_nonneg : 0 ≤ q
              · rw [ENNReal.ofReal_lt_iff_lt_toReal hq_nonneg htop] at hq2
                linarith
              · push Not at hq_nonneg
                linarith [ENNReal.toReal_nonneg (a := conjugatePenalty v μ)]
      rw [heq]
      refine IsOpen.union
        (isOpen_lt continuous_const (ProbabilityMeasure.continuous_integral_continuousMap f))
        (isOpen_iUnion fun q ↦ IsOpen.inter
          (isOpen_lt (continuous_const.sub
            (ProbabilityMeasure.continuous_integral_continuousMap f)) continuous_const)
          ((lowerSemicontinuous_iff_isOpen_preimage.1
            (lowerSemicontinuous_conjugatePenalty hv_mon)) (ENNReal.ofReal q)))
    | top =>
      have hemp : F ⁻¹' Ioi ⊤ = ∅ := by
        ext μ
        simp
      rw [hemp]
      exact isOpen_empty
  have hex_strict : ∃ μ₀ : ProbabilityMeasure Y, F μ₀ ≤ (v f : EReal) := by
    by_contra hall_gt
    push Not at hall_gt
    have hex_sep : ∀ μ : ProbabilityMeasure Y, ∃ r : EReal, (v f : EReal) < r ∧ r < F μ :=
      fun μ ↦ exists_between (hall_gt μ)
    choose r hr_gt hr_lt using hex_sep
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun μ ↦ F ⁻¹' Ioi (r μ))
      (fun μ ↦ (lowerSemicontinuous_iff_isOpen_preimage.1 hF_lsc) (r μ))
      (fun μ _ ↦ mem_iUnion.2 ⟨μ, hr_lt μ⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨μ₁, _⟩ := exists_prob_fenchel_approx hv_conc hv_nonneg hv_mon hv_mono f
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hcov := hs (mem_univ μ₁)
      simp only [mem_iUnion, exists_prop] at hcov
      obtain ⟨μ, hμs, _⟩ := hcov
      exact ⟨μ, hμs⟩
    let r_min : EReal := s.inf' hs_ne r
    have hr_min_gt : (v f : EReal) < r_min := (Finset.lt_inf'_iff hs_ne).2 fun μ _ ↦ hr_gt μ
    rcases exists_between hr_min_gt with ⟨w, hw1, hw2⟩
    induction w using EReal.rec with
    | bot => exact not_lt_of_ge bot_le hw1
    | top => exact not_lt_of_ge le_top hw2
    | coe a =>
      rw [EReal.coe_lt_coe_iff] at hw1
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a - v f))
      let ε : ℝ := min (1 / 2) (1 / ((n : ℝ) + 1))
      have hε_pos : 0 < ε := by positivity
      have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨μn, hμn⟩ :=
        exists_prob_fenchel_approx hv_conc hv_nonneg hv_mon hv_mono f hε_pos hε_lt1
      have hε_lt : v f + ε < a := by
        have h1 : 1 / ((n : ℝ) + 1) < a - v f := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : 1 < (n : ℝ) * (a - v f) := (div_lt_iff₀ (by linarith)).1 hn
          nlinarith
        linarith [min_le_right (1 / 2) (1 / ((n : ℝ) + 1))]
      have hcov := hs (mem_univ μn)
      simp only [mem_iUnion, mem_preimage, mem_Ioi, exists_prop] at hcov
      obtain ⟨μ', hμ's, hμ'lt⟩ := hcov
      have hr_le : r_min ≤ r μ' := Finset.inf'_le _ hμ's
      have hle_a : F μn ≤ (a : EReal) := hμn.trans (EReal.coe_le_coe_iff.2 hε_lt.le)
      exact not_lt_of_ge (hle_a.trans (hw2.le.trans hr_le)) hμ'lt
  obtain ⟨μ₀, hFμ₀_le⟩ := hex_strict
  have hFμ₀_eq : F μ₀ = (v f : EReal) := le_antisymm hFμ₀_le (hle_all μ₀)
  have hcμ₀_top : conjugatePenalty v μ₀ ≠ ⊤ := by
    intro htop
    simp [F, htop] at hFμ₀_eq
  have hv_eq : v f = ∫ y, f y ∂μ₀ + (conjugatePenalty v μ₀).toReal := by
    have h : ((∫ y, f y ∂μ₀ : ℝ) : EReal) + (conjugatePenalty v μ₀ : EReal) = (v f : EReal) :=
      hFμ₀_eq
    rw [← EReal.coe_ennreal_toReal hcμ₀_top, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    exact h.symm
  refine ⟨le_antisymm (le_iInf hle_all) (iInf_le_of_le μ₀ hFμ₀_le), μ₀, hcμ₀_top, hv_eq⟩

end FenchelMoreau

end Papers.arxiv_2209_08137
