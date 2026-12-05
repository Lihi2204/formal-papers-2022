module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v1),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.ConeCorrelationMeasures
public import Papers.arxiv_2212_11902.ConeDensity
public import Papers.arxiv_2212_11902.ConeKTransformOps

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.MeasureTheory.Integral.Bind

/-!
# `L¹` Extension of the Cone `K`-Transform, Dual Operator `K^*`, and `⋆`-Convolution

This module formalizes the remaining `L¹`-extension, dual-operator, and `⋆`-convolution results of
Sections 4.1–4.3 of *Classical gases with singular densities* (`arXiv:2212.11902v1`), covering both
locally finite (`ℳ_lf(𝕂_0)`) and mark-locally finite (`ℳ_mlf(𝕂_0)`) correlation measures `ρ_μ` as
well as the modified measure `ρ̃_μ`, all proved under standard Lean axioms.

## Main declarations

- **Function-space & mark-local finiteness bridges**:
  `isBoundedBoundedSupportK_indicator`, `isCompactMarkSupportK_indicator`,
  `IsCompactMarkSupportK.isBoundedLocalSupportPi_unreflectFun`,
  `isCompactMarkSupportK_subset_inter_reflectFun`,
  `isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato`,
  `isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_hasFiniteLocalMomentsPi`,
  `exists_seq_isCompactMarkSupportK_tendsto_eLpNorm_one`,
  `dense_isCompactMarkSupportK_L1_of_coneCorrelationMeasure`.
- **Duality on `B_cm`, `B_bs`, `B̃_bs`, pre-kernel integration, and `K^*`**:
  `integrable_coneCorrelationMeasure_of_isCompactMarkSupportK`,
  `integrable_kTransformK_of_isCompactMarkSupportK`,
  `integral_coneCorrelationMeasure_of_isCompactMarkSupportK`,
  `integrable_coneCorrelationMeasure_of_isBoundedBoundedSupportK`,
  `integrable_kTransformK_of_isBoundedBoundedSupportK`,
  `integral_coneCorrelationMeasure_of_isBoundedBoundedSupportK`,
  `integrable_tildeConeMeasure_coneCorrelationMeasure_of_isModifiedBoundedSupportK`,
  `integral_tildeConeMeasure_coneCorrelationMeasure_of_isModifiedBoundedSupportK`,
  `integrable_conePreKernel_toReal`, `coneCorrelationMeasure_toReal_eq_integral_conePreKernel`,
  `coneCorrelationMeasure_eq_integral_conePreKernel`, `kTransformDualK`.
- **`L¹` extension and continuity of `kTransformK`**:
  `abs_kTransformK_le_kTransformK_abs`,
  `ae_summable_finSubCone_of_integrable_coneCorrelationMeasure`,
  `ae_summable_norm_finSubCone_of_integrable_coneCorrelationMeasure`,
  `integrable_kTransformK_abs_of_integrable_coneCorrelationMeasure`,
  `integrable_kTransformK_of_integrable_coneCorrelationMeasure`,
  `integral_kTransformK_eq_integral_coneCorrelationMeasure`,
  `l1Norm_kTransformK_le`, `lintegral_norm_kTransformK_le`, `eLpNorm_one_kTransformK_le`,
  `tendsto_integral_abs_kTransformK_sub`, `tendsto_eLpNorm_one_kTransformK`,
  `exists_integrable_tendsto_kTransformK_of_isCompactMarkSupportK`,
  `exists_integrable_tendsto_kTransformK_of_isBoundedBoundedSupportK`.
- **`⋆`-convolution on `B_cm(𝕂_0)` and `L¹(𝕂_0, ρ_μ)`**:
  `isBoundedBoundedSupportPi_starConvPi`, `isCompactMarkSupportK_starConvK`,
  `kTransformKENN_ofReal_starConvK_of_nonneg`, `kTransformK_starConvK_of_nonneg`,
  `integrable_starConvK_of_integrable_abs`, `integrable_kTransformK_starConvK`,
  `ae_kTransformK_starConvK_of_integrable_abs`, `ae_kTransformK_starConvK_of_integrable`,
  `ae_eq_kTransformK_starConvK_mul`,
  `integral_coneCorrelationMeasure_starConvK_of_isCompactMarkSupportK`.

## Source correspondence

- `main.tex` (`arXiv:2212.11902v1`):
  - Section 4.1 (lines 1020–1022): `B_cm(𝕂_0) ⊂ B_ls(𝕂_0) ∩ ℛ B_ls(Π_0)`, density in `L¹` and
    `L¹(ρ̃)`, and the `L¹`-extension plan.
  - Section 4.2 (lines 1143–1189): `K^*`, duality on `B_cm(𝕂_0)` and `B_bs(𝕂_0)`, and `L¹`
    extension of `K_𝕂` (cone analogues of Definition 3.17, Lemma 3.18, Theorem 3.19,
    Proposition 3.20).
  - Section 4.3 (`\label{loc_finite_pi_k}`, lines 1230–1245):
    `isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato`.

## Formalization Notes

None (extending the sharp `ℬ_cm` / `B_cm` / `L¹` domains established in `ConeCorrelationMeasures`
and `ConeDensity`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

private lemma real_enorm_eq_ofReal_abs (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := by
  rw [← eNorm_norm, Real.norm_eq_abs, Real.eNorm_eq_ofReal (abs_nonneg x)]

private lemma isCompactMarkConeSet_measurableSet_local {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) : MeasurableSet A :=
  (isBoundedFiniteConeSet_iff.mp (isCompactMarkConeSet_iff.mp hA).1).1

/-! ### 1. Indicator spaces, `B_cm` reflection inclusion, and mark-local finiteness -/

section IndicatorAndMarkLocal

/-- Every bounded Borel set `A ∈ ℬ_b(𝕂_0(ℝ^d))` has indicator `1_A ∈ B_bs(𝕂_0(ℝ^d))`. -/
theorem isBoundedBoundedSupportK_indicator {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsBoundedFiniteConeSet A) :
    IsBoundedBoundedSupportK (A.indicator (1 : FiniteRadonCone d → ℝ)) := by
  rcases isBoundedFiniteConeSet_iff.mp hA with ⟨hAm, Λ, hΛc, N, hAsub⟩
  refine isBoundedBoundedSupportK_iff.mpr
    ⟨measurable_const.indicator hAm, Λ, hΛc.isClosed.measurableSet,
      hΛc.isClosed.closure_eq.symm ▸ hΛc, N, 1, zero_lt_one, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ A
  · obtain ⟨n, hn, hcard, hsupp⟩ := mem_iUnion₂.mp (hAsub hξ)
    have hc : ξ ∈ {η : FiniteRadonCone d | η.card ≤ N} := by
      change ξ.card ≤ N
      exact (mem_coneNPoint.mp hcard).le.trans hn
    simp [hξ, hsupp, hc]
  · have hnn : 0 ≤ (coneSupportedIn d Λ).indicator (1 : FiniteRadonCone d → ℝ) ξ *
        {η : FiniteRadonCone d | η.card ≤ N}.indicator (1 : FiniteRadonCone d → ℝ) ξ :=
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) ξ)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) ξ)
    simpa [hξ] using hnn

/-- Every compact-mark bounded Borel set `A ∈ ℬ_cm(𝕂_0(ℝ^d))` has indicator
`1_A ∈ B_cm(𝕂_0(ℝ^d))`. -/
theorem isCompactMarkSupportK_indicator {d : ℕ} {A : Set (FiniteRadonCone d)}
    (hA : IsCompactMarkConeSet A) :
    IsCompactMarkSupportK (A.indicator (1 : FiniteRadonCone d → ℝ)) := by
  rcases isCompactMarkConeSet_iff.mp hA with ⟨hAb, I, hIc, hmark⟩
  rcases isBoundedFiniteConeSet_iff.mp hAb with ⟨_, Λ, hΛc, N, hAsub⟩
  refine isCompactMarkSupportK_iff.mpr
    ⟨isBoundedBoundedSupportK_indicator hAb, I, hIc, Λ, hΛc.isClosed.measurableSet,
      hΛc.isClosed.closure_eq.symm ▸ hΛc, N, 1, zero_lt_one, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ A
  · obtain ⟨n, hn, hcard, hsupp⟩ := mem_iUnion₂.mp (hAsub hξ)
    have hc : ξ ∈ {η : FiniteRadonCone d | η.card ≤ N} := by
      change ξ.card ≤ N
      exact (mem_coneNPoint.mp hcard).le.trans hn
    have hmp : markIndicatorProd I ξ = 1 := by
      rw [markIndicatorProd_def]
      refine Finset.prod_eq_one fun x _ ↦ ?_
      exact indicator_of_mem (hmark ξ hξ ⟨x.1, FiniteRadonCone.mem_supportFinset.mp x.2⟩) 1
    simp [hξ, hsupp, hc, hmp]
  · have hnn : 0 ≤ (1 : ℝ) * (coneSupportedIn d Λ).indicator 1 ξ *
        {η : FiniteRadonCone d | η.card ≤ N}.indicator 1 ξ * markIndicatorProd I ξ :=
      mul_nonneg
        (mul_nonneg (mul_nonneg zero_le_one (indicator_nonneg (fun _ _ ↦ zero_le_one) ξ))
          (indicator_nonneg (fun _ _ ↦ zero_le_one) ξ))
        (markIndicatorProd_nonneg I ξ)
    simpa [hξ] using hnn

/-- For `G ∈ B_cm(𝕂_0(ℝ^d))`, its reflection pullback `ℛ⁻¹ G` lies in `B_ls(Π_0)`
(`main.tex` line 1022). -/
theorem IsCompactMarkSupportK.isBoundedLocalSupportPi_unreflectFun {d : ℕ}
    {G : FiniteRadonCone d → ℝ} (hG : IsCompactMarkSupportK G) :
    IsBoundedLocalSupportPi (unreflectFun G) :=
  (isCompactMarkSupportK_iff_isBoundedBoundedSupportPi.mp hG).isBoundedLocalSupportPi

/-- For `G ∈ B_cm(𝕂_0(ℝ^d))`, its reflection pullback `ℛ⁻¹ G` lies in `B^0_ls(Π_0)`. -/
theorem IsCompactMarkSupportK.isLocallySupportedPi_unreflectFun {d : ℕ}
    {G : FiniteRadonCone d → ℝ} (hG : IsCompactMarkSupportK G) :
    IsLocallySupportedPi (unreflectFun G) :=
  hG.isBoundedLocalSupportPi_unreflectFun.isLocallySupportedPi

/-- Inclusion `B_cm(𝕂_0(ℝ^d)) ⊂ B_ls(𝕂_0(ℝ^d)) ∩ ℛ(B_ls(Π_0(ℝ^d_0 × ℝ^d)))`
(`main.tex` line 1022). -/
theorem isCompactMarkSupportK_subset_inter_reflectFun (d : ℕ) :
    {G : FiniteRadonCone d → ℝ | IsCompactMarkSupportK G} ⊆
      {G : FiniteRadonCone d → ℝ | IsBoundedLocalSupportK G} ∩
        (reflectFun '' {F : FinitePlatoSpace d → ℝ | IsBoundedLocalSupportPi F}) :=
  fun G hG ↦ ⟨hG.isBoundedLocalSupportK, unreflectFun G,
    hG.isBoundedLocalSupportPi_unreflectFun, reflectFun_unreflectFun G⟩

/-- **Proposition 4.23** (`\label{loc_finite_pi_k}`, `main.tex` lines 1230–1245): for any measure
`μ` on `𝕂(ℝ^d)`, its correlation measure `ρ_μ` is mark-locally finite on `𝕂_0(ℝ^d)` if and only
if the pullback correlation measure `ρ_{μ ∘ ℛ}` is locally finite on `Π_0(ℝ^d_0 × ℝ^d)`. -/
theorem isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) :
    IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ) ↔
      IsLocallyFiniteMeasurePi0 (platoCorrMeasure (μ.map reflectEquiv.symm)) := by
  rw [isMarkLocallyFiniteMeasureK0_iff,
    isLocallyFiniteMeasurePi0_iff_forall_isBoundedFinitePlatoSet]
  constructor
  · intro hμ A hA
    have hAm : MeasurableSet A :=
      (isBoundedFinitePlatoSet_iff.mp hA).1
    rw [← coneCorrelationMeasure_image_reflectFiniteEquiv μ hAm]
    exact hμ _ (isCompactMarkConeSet_image_iff.mpr hA)
  · intro hμ B hB
    rw [← platoCorrMeasure_preimage_reflectFiniteEquiv μ
      (isCompactMarkConeSet_measurableSet_local hB)]
    exact hμ _ (isBoundedFinitePlatoSet_preimage_iff.mpr hB)

/-- For a probability measure `μ` on `𝕂(ℝ^d)`, `coneCorrelationMeasure μ` is mark-locally finite
if and only if `μ.map ℛ⁻¹` belongs to `ℳ^1_fm(Π(ℝ^d_0 × ℝ^d))`. -/
theorem isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_hasFiniteLocalMomentsPi {d : ℕ}
    (μ : Measure (DiscreteRadonCone d)) [IsProbabilityMeasure μ] :
    IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ) ↔
      HasFiniteLocalMomentsPi (μ.map reflectEquiv.symm) := by
  have hprob : IsProbabilityMeasure (μ.map reflectEquiv.symm) :=
    isProbabilityMeasure_iff.mpr (by
      rw [Measure.map_apply measurable_reflectEquiv_symm MeasurableSet.univ,
        preimage_univ, measure_univ])
  rw [isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_plato μ,
    isLocallyFiniteMeasurePi0_platoCorrMeasure_iff (μ.map reflectEquiv.symm),
    hasFiniteLocalMomentsPi_iff, and_iff_right hprob]

/-- Every probability measure `μ ∈ ℳ^1_fm(𝕂(ℝ^d))` induces `μ.map ℛ⁻¹ ∈ ℳ^1_fm(Π)`. -/
theorem hasFiniteLocalMomentsPi_map_reflectEquiv_symm_of_hasFiniteLocalMomentsK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} [IsProbabilityMeasure μ] (hμ : HasFiniteLocalMomentsK μ) :
    HasFiniteLocalMomentsPi (μ.map reflectEquiv.symm) :=
  (isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure_iff_hasFiniteLocalMomentsPi μ).mp
    (isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure hμ)

/-- Every `G ∈ L¹(𝕂_0(ℝ^d), ρ)` is approximated in `eLpNorm · 1 ρ` by a sequence in
`B_cm(𝕂_0(ℝ^d))`. -/
theorem exists_seq_isCompactMarkSupportK_tendsto_eLpNorm_one {d : ℕ}
    {ρ : Measure (FiniteRadonCone d)} {G : FiniteRadonCone d → ℝ} (hG : Integrable G ρ) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) ρ) ∧
      Tendsto (fun n ↦ eLpNorm (Gₙ n - G) 1 ρ) atTop (𝓝 0) := by
  obtain ⟨Gₙ, hcm, hint, htend⟩ := exists_seq_isCompactMarkSupportK_tendsto_L1 hG
  refine ⟨Gₙ, hcm, hint, ?_⟩
  have heq : ∀ n, eLpNorm (Gₙ n - G) 1 ρ = ENNReal.ofReal (∫ η, |Gₙ n η - G η| ∂ρ) := fun n ↦ by
    have hdiff : Integrable (fun η ↦ |Gₙ n η - G η|) ρ := ((hint n).sub hG).abs
    rw [eLpNorm_one_eq_lintegral_eNorm ((hint n).sub hG).1,
      ofReal_integral_eq_lintegral_ofReal hdiff (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun η ↦ real_enorm_eq_ofReal_abs (Gₙ n η - G η)
  simp_rw [heq]
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal htend

/-- Density of `B_cm(𝕂_0(ℝ^d))` in `L¹(𝕂_0(ℝ^d), ρ_μ)` whenever `ρ_μ` is mark-locally finite. -/
theorem dense_isCompactMarkSupportK_L1_of_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ)) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsCompactMarkSupportK G} ↦
      (memLp_one_iff_integrable.mpr (integrable_of_isCompactMarkSupportK hμ H.2)).toLp H.1) :=
  dense_isCompactMarkSupportK_L1 hμ

/-- Density of `B_cm(𝕂_0(ℝ^d))` in `L¹(𝕂_0(ℝ^d), ρ_μ)` for every `μ ∈ ℳ^1_fm(𝕂(ℝ^d))`. -/
theorem dense_isCompactMarkSupportK_L1_of_hasFiniteLocalMomentsK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} [IsProbabilityMeasure μ] (hμ : HasFiniteLocalMomentsK μ) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsCompactMarkSupportK G} ↦
      (memLp_one_iff_integrable.mpr
        (integrable_of_isCompactMarkSupportK
          (isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure hμ) H.2)).toLp H.1) :=
  dense_isCompactMarkSupportK_L1 (isMarkLocallyFiniteMeasureK0_coneCorrelationMeasure hμ)

/-- Density of `B_cm(𝕂_0(ℝ^d))` in `L¹(𝕂_0(ℝ^d), ρ̃_μ)` for every `μ ∈ ℳ^1_fm(𝕂(ℝ^d))`. -/
theorem dense_isCompactMarkSupportK_L1_tilde_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} [IsProbabilityMeasure μ] (hμ : HasFiniteLocalMomentsK μ) :
    Dense (range fun H : {G : FiniteRadonCone d → ℝ // IsCompactMarkSupportK G} ↦
      (memLp_one_iff_integrable.mpr
        (integrable_of_isCompactMarkSupportK
          (isMarkLocallyFiniteMeasureK0_tildeConeMeasure
            (isLocallyFiniteMeasureK0_coneCorrelationMeasure hμ)) H.2)).toLp H.1) :=
  dense_isCompactMarkSupportK_L1_tilde (isLocallyFiniteMeasureK0_coneCorrelationMeasure hμ)

end IndicatorAndMarkLocal

/-! ### 2. Duality on `B_cm`, `B_bs`, `B̃_bs`, pre-kernel integration, and `K^*` -/

section DualityAndPreKernel

/-- If `ρ_μ` is mark-locally finite on `𝕂_0(ℝ^d)` and `G ∈ B_cm(𝕂_0(ℝ^d))`, then
`G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem integrable_coneCorrelationMeasure_of_isCompactMarkSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsCompactMarkSupportK G) :
    Integrable G (coneCorrelationMeasure μ) :=
  integrable_of_isCompactMarkSupportK hμ hG

/-- If `ρ_μ` is mark-locally finite on `𝕂_0(ℝ^d)` and `G ∈ B_cm(𝕂_0(ℝ^d))`, then
`K_𝕂 G ∈ L¹(𝕂(ℝ^d), μ)`. -/
theorem integrable_kTransformK_of_isCompactMarkSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsCompactMarkSupportK G) :
    Integrable (kTransformK G) μ := by
  have hInt := integrable_coneCorrelationMeasure_of_isCompactMarkSupportK hμ hG
  rw [coneCorrelationMeasure_def] at hInt
  simpa only [integral_coneKernel_eq_kTransformK G] using
    Measure.integrable_integral_bind (coneKernel d).measurable hInt

/-- Duality identity `∫ G dρ_μ = ∫ (K_𝕂 G) dμ` for mark-locally finite `ρ_μ` and
`G ∈ B_cm(𝕂_0(ℝ^d))`. -/
theorem integral_coneCorrelationMeasure_of_isCompactMarkSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsCompactMarkSupportK G) :
    ∫ ξ, G ξ ∂(coneCorrelationMeasure μ) = ∫ η, kTransformK G η ∂μ := by
  have hInt := integrable_coneCorrelationMeasure_of_isCompactMarkSupportK hμ hG
  rw [coneCorrelationMeasure_def] at hInt ⊢
  rw [Measure.integral_bind (coneKernel d).aemeasurable hInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦
    integral_coneKernel_of_isBoundedLocalSupportK hG.isBoundedLocalSupportK η)

/-- Reflection form of duality on `B_cm(𝕂_0(ℝ^d))` (`main.tex` line 1022):
`∫ G dρ_μ = ∫ K_Π(ℛ⁻¹ G) d(μ ∘ ℛ)`. -/
theorem integral_coneCorrelationMeasure_of_isCompactMarkSupportK_eq_plato {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsCompactMarkSupportK G) :
    ∫ ξ, G ξ ∂(coneCorrelationMeasure μ) =
      ∫ γ, kTransformPi (unreflectFun G) γ ∂(μ.map reflectEquiv.symm) := by
  rw [integral_coneCorrelationMeasure_of_isCompactMarkSupportK hμ hG]
  have hint := integrable_kTransformK_of_isCompactMarkSupportK hμ hG
  have hmeas : AEStronglyMeasurable (kTransformPi (unreflectFun G)) (μ.map reflectEquiv.symm) :=
    (measurable_kTransformPi hG.isLocallySupportedPi_unreflectFun).aestronglyMeasurable
  rw [integral_map measurable_reflectEquiv_symm.aemeasurable hmeas]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦
    kTransformK_eq_kTransformPi_unreflectFun G η)

/-- If `ρ_μ` is locally finite on `𝕂_0(ℝ^d)` and `G ∈ B_bs(𝕂_0(ℝ^d))`, then
`G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem integrable_coneCorrelationMeasure_of_isBoundedBoundedSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsBoundedBoundedSupportK G) :
    Integrable G (coneCorrelationMeasure μ) :=
  integrable_of_isBoundedBoundedSupportK hμ hG

/-- If `ρ_μ` is locally finite on `𝕂_0(ℝ^d)` and `G ∈ B_bs(𝕂_0(ℝ^d))`, then
`K_𝕂 G ∈ L¹(𝕂(ℝ^d), μ)` (with `μ`-a.e. absolute convergence). -/
theorem integrable_kTransformK_of_isBoundedBoundedSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsBoundedBoundedSupportK G) :
    Integrable (kTransformK G) μ := by
  have hInt := integrable_coneCorrelationMeasure_of_isBoundedBoundedSupportK hμ hG
  rw [coneCorrelationMeasure_def] at hInt
  simpa only [integral_coneKernel_eq_kTransformK G] using
    Measure.integrable_integral_bind (coneKernel d).measurable hInt

/-- Duality identity `∫ G dρ_μ = ∫ (K_𝕂 G) dμ` for locally finite `ρ_μ` and `G ∈ B_bs(𝕂_0(ℝ^d))`. -/
theorem integral_coneCorrelationMeasure_of_isBoundedBoundedSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsBoundedBoundedSupportK G) :
    ∫ ξ, G ξ ∂(coneCorrelationMeasure μ) = ∫ η, kTransformK G η ∂μ := by
  have hInt := integrable_coneCorrelationMeasure_of_isBoundedBoundedSupportK hμ hG
  rw [coneCorrelationMeasure_def] at hInt ⊢
  rw [Measure.integral_bind (coneKernel d).aemeasurable hInt]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦
    integral_coneKernel_eq_kTransformK G η)

/-- If `ρ_μ` is locally finite on `𝕂_0(ℝ^d)` and `G ∈ B̃_bs(𝕂_0(ℝ^d))`, then
`G ∈ L¹(𝕂_0(ℝ^d), ρ̃_μ)`. -/
theorem integrable_tildeConeMeasure_coneCorrelationMeasure_of_isModifiedBoundedSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsModifiedBoundedSupportK G) :
    Integrable G (tildeConeMeasure (coneCorrelationMeasure μ)) :=
  integrable_tildeConeMeasure_of_isModifiedBoundedSupportK hμ hG

/-- Duality identity for the modified measure `ρ̃_μ`: if `ρ_μ` is locally finite and
`G ∈ B̃_bs(𝕂_0(ℝ^d))`, then `K_𝕂(G · f) ∈ L¹(μ)` and
`∫ G dρ̃_μ = ∫ K_𝕂(G · f) dμ`. -/
theorem integral_tildeConeMeasure_coneCorrelationMeasure_of_isModifiedBoundedSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : FiniteRadonCone d → ℝ} (hG : IsModifiedBoundedSupportK G) :
    Integrable (kTransformK (fun ξ ↦ G ξ * invVelProd ξ)) μ ∧
      ∫ ξ, G ξ ∂(tildeConeMeasure (coneCorrelationMeasure μ)) =
        ∫ η, kTransformK (fun ξ ↦ G ξ * invVelProd ξ) η ∂μ := by
  have hInt : Integrable (fun ξ ↦ G ξ * invVelProd ξ) (coneCorrelationMeasure μ) :=
    integrable_tildeConeMeasure_iff.mp
      (integrable_tildeConeMeasure_of_isModifiedBoundedSupportK hμ hG)
  rw [integral_tildeConeMeasure]
  rw [coneCorrelationMeasure_def] at hInt ⊢
  refine ⟨?_, ?_⟩
  · simpa only [integral_coneKernel_eq_kTransformK (fun ξ ↦ G ξ * invVelProd ξ)] using
      Measure.integrable_integral_bind (coneKernel d).measurable hInt
  · rw [Measure.integral_bind (coneKernel d).aemeasurable hInt]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η ↦
      integral_coneKernel_eq_kTransformK (fun ξ ↦ G ξ * invVelProd ξ) η)

/-- For mark-locally finite `ρ_μ` and `A ∈ ℬ_cm(𝕂_0(ℝ^d))`, `η ↦ (conePreKernel A η).toReal`
belongs to `L¹(𝕂(ℝ^d), μ)`. -/
theorem integrable_conePreKernel_toReal {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {A : Set (FiniteRadonCone d)} (hA : IsCompactMarkConeSet A) :
    Integrable (fun η ↦ (conePreKernel A η).toReal) μ := by
  have heq : (fun η ↦ (conePreKernel A η).toReal) = kTransformK (A.indicator 1) := by
    ext η
    have hnn : 0 ≤ kTransformK (A.indicator 1) η :=
      kTransformK_nonneg (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) η
    rw [conePreKernel_eq_ofReal_kTransformK hA η, ENNReal.toReal_ofReal hnn]
  rw [heq]
  exact integrable_kTransformK_of_isCompactMarkSupportK hμ (isCompactMarkSupportK_indicator hA)

/-- Real evaluation `(ρ_μ(A)).toReal = ∫ (𝒦(A, η)).toReal dμ` on compact-mark bounded Borel sets
`A ∈ ℬ_cm(𝕂_0(ℝ^d))`. -/
theorem coneCorrelationMeasure_toReal_eq_integral_conePreKernel {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {A : Set (FiniteRadonCone d)} (hA : IsCompactMarkConeSet A) :
    (coneCorrelationMeasure μ A).toReal = ∫ η, (conePreKernel A η).toReal ∂μ := by
  have h1 := integral_coneCorrelationMeasure_of_isCompactMarkSupportK hμ
    (isCompactMarkSupportK_indicator hA)
  rw [integral_indicator_one (isCompactMarkConeSet_measurableSet_local hA), Measure.real_def] at h1
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_))
  dsimp only
  have hnn : 0 ≤ kTransformK (A.indicator 1) η :=
    kTransformK_nonneg (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) η
  rw [conePreKernel_eq_ofReal_kTransformK hA η, ENNReal.toReal_ofReal hnn]

/-- Direct integral representation `ρ_μ(A) = ENNReal.ofReal (∫ (𝒦(A, η)).toReal dμ)` for
mark-locally finite `ρ_μ` and `A ∈ ℬ_cm(𝕂_0(ℝ^d))`. -/
theorem coneCorrelationMeasure_eq_integral_conePreKernel {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {A : Set (FiniteRadonCone d)} (hA : IsCompactMarkConeSet A) :
    coneCorrelationMeasure μ A = ENNReal.ofReal (∫ η, (conePreKernel A η).toReal ∂μ) := by
  have hfin : coneCorrelationMeasure μ A < ⊤ := (isMarkLocallyFiniteMeasureK0_iff.mp hμ) A hA
  rw [← coneCorrelationMeasure_toReal_eq_integral_conePreKernel hμ hA,
    ENNReal.ofReal_toReal hfin.ne]

/-- Dual operator `K^* : ℳ^1_fm(𝕂(ℝ^d)) → ℳ_lf(𝕂_0(ℝ^d))` sending `μ` to its correlation
measure `ρ_μ`. -/
def kTransformDualK {d : ℕ}
    (μ : {ν : Measure (DiscreteRadonCone d) //
      IsProbabilityMeasure ν ∧ HasFiniteLocalMomentsK ν}) :
    {ρ : Measure (FiniteRadonCone d) // IsLocallyFiniteMeasureK0 ρ} :=
  ⟨coneCorrelationMeasure μ.1,
    @isLocallyFiniteMeasureK0_coneCorrelationMeasure d μ.1 μ.2.1 μ.2.2⟩

/-- Defining equation for `kTransformDualK`. -/
theorem kTransformDualK_def {d : ℕ}
    (μ : {ν : Measure (DiscreteRadonCone d) //
      IsProbabilityMeasure ν ∧ HasFiniteLocalMomentsK ν}) :
    kTransformDualK μ =
      ⟨coneCorrelationMeasure μ.1,
        @isLocallyFiniteMeasureK0_coneCorrelationMeasure d μ.1 μ.2.1 μ.2.2⟩ :=
  (rfl)

@[simp, grind =]
theorem coe_kTransformDualK {d : ℕ}
    (μ : {ν : Measure (DiscreteRadonCone d) //
      IsProbabilityMeasure ν ∧ HasFiniteLocalMomentsK ν}) :
    (kTransformDualK μ).1 = coneCorrelationMeasure μ.1 := (rfl)

end DualityAndPreKernel

/-! ### 3. `L¹` extension and continuity of `K_𝕂` (cone analogues of Lemma 3.18 & Thm. 3.19) -/

section L1Extension

/-- Pointwise triangle inequality `|(K_𝕂 G)(η)| ≤ (K_𝕂 |G|)(η)` for every `G : 𝕂_0 → ℝ` and
`η ∈ 𝕂(ℝ^d)`. -/
theorem abs_kTransformK_le_kTransformK_abs {d : ℕ} (G : FiniteRadonCone d → ℝ)
    (η : DiscreteRadonCone d) :
    |kTransformK G η| ≤ kTransformK (fun ξ ↦ |G ξ|) η := by
  rw [← integral_coneKernel_eq_kTransformK G η,
    ← integral_coneKernel_eq_kTransformK (fun ξ ↦ |G ξ|) η, ← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm G

/-- For every `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, the series `∑_{ξ ⋐ η} ‖G(ξ)‖` converges for `μ`-almost
every `η ∈ 𝕂(ℝ^d)`. -/
theorem ae_summable_norm_finSubCone_of_integrable_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (coneCorrelationMeasure μ)) :
    ∀ᵐ η ∂μ, Summable (fun ξ : FinSubCone η ↦ ‖G ξ.1‖) := by
  rw [coneCorrelationMeasure_def] at hG
  filter_upwards [((Measure.integrable_bind_iff (coneKernel d).measurable hG.1).mp hG).1]
    with η hη
  exact integrable_coneKernel_iff.mp hη

/-- For every `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, the series `∑_{ξ ⋐ η} G(ξ)` converges for `μ`-almost
every `η ∈ 𝕂(ℝ^d)`. -/
theorem ae_summable_finSubCone_of_integrable_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (coneCorrelationMeasure μ)) :
    ∀ᵐ η ∂μ, Summable (fun ξ : FinSubCone η ↦ G ξ.1) :=
  (ae_summable_norm_finSubCone_of_integrable_coneCorrelationMeasure hG).mono fun _ hs ↦ hs.of_norm

/-- For every `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, `K_𝕂 |G|` belongs to `L¹(𝕂(ℝ^d), μ)`. -/
theorem integrable_kTransformK_abs_of_integrable_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (coneCorrelationMeasure μ)) :
    Integrable (kTransformK (fun ξ ↦ |G ξ|)) μ := by
  rw [coneCorrelationMeasure_def] at hG
  have h := ((Measure.integrable_bind_iff (coneKernel d).measurable hG.1).mp hG).2
  simpa only [Real.norm_eq_abs, integral_coneKernel_eq_kTransformK (fun ξ ↦ |G ξ|)] using h

/-- For every `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, `K_𝕂 G` belongs to `L¹(𝕂(ℝ^d), μ)`. -/
theorem integrable_kTransformK_of_integrable_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (coneCorrelationMeasure μ)) :
    Integrable (kTransformK G) μ := by
  rw [coneCorrelationMeasure_def] at hG
  simpa only [integral_coneKernel_eq_kTransformK G] using
    Measure.integrable_integral_bind (coneKernel d).measurable hG

/-- Extension of the duality identity `∫ (K_𝕂 G) dμ = ∫ G dρ_μ` to all `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem integral_kTransformK_eq_integral_coneCorrelationMeasure {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {G : FiniteRadonCone d → ℝ}
    (hG : Integrable G (coneCorrelationMeasure μ)) :
    ∫ η, kTransformK G η ∂μ = ∫ ξ, G ξ ∂(coneCorrelationMeasure μ) := by
  rw [coneCorrelationMeasure_def] at hG ⊢
  rw [Measure.integral_bind (coneKernel d).aemeasurable hG]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun η ↦
    integral_coneKernel_eq_kTransformK G η)).symm

/-- `L¹` norm bound `∫ |K_𝕂 G| dμ ≤ ∫ (K_𝕂 |G|) dμ` and `∫ (K_𝕂 |G|) dμ = ∫ |G| dρ_μ` for
`G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem l1Norm_kTransformK_le {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G : FiniteRadonCone d → ℝ} (hG : Integrable G (coneCorrelationMeasure μ)) :
    ∫ η, |kTransformK G η| ∂μ ≤ ∫ η, kTransformK (fun ξ ↦ |G ξ|) η ∂μ ∧
      ∫ η, kTransformK (fun ξ ↦ |G ξ|) η ∂μ = ∫ ξ, |G ξ| ∂(coneCorrelationMeasure μ) :=
  ⟨integral_mono (integrable_kTransformK_of_integrable_coneCorrelationMeasure hG).abs
      (integrable_kTransformK_abs_of_integrable_coneCorrelationMeasure hG)
      (abs_kTransformK_le_kTransformK_abs G),
    integral_kTransformK_eq_integral_coneCorrelationMeasure hG.abs⟩

/-- Direct `L¹` contraction `∫ |K_𝕂 G| dμ ≤ ∫ |G| dρ_μ` for `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem integral_abs_kTransformK_le {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G : FiniteRadonCone d → ℝ} (hG : Integrable G (coneCorrelationMeasure μ)) :
    ∫ η, |kTransformK G η| ∂μ ≤ ∫ ξ, |G ξ| ∂(coneCorrelationMeasure μ) :=
  (l1Norm_kTransformK_le hG).1.trans_eq (l1Norm_kTransformK_le hG).2

/-- Lebesgue `eNorm` contraction `∫⁻ ‖K_𝕂 G‖ₑ dμ ≤ ∫⁻ ‖G‖ₑ dρ_μ` for `G ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem lintegral_norm_kTransformK_le {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G : FiniteRadonCone d → ℝ} (hG : Integrable G (coneCorrelationMeasure μ)) :
    ∫⁻ η, ‖kTransformK G η‖ₑ ∂μ ≤ ∫⁻ ξ, ‖G ξ‖ₑ ∂(coneCorrelationMeasure μ) := by
  have h1 : ∀ η : DiscreteRadonCone d,
      ‖kTransformK G η‖ₑ ≤ ENNReal.ofReal (kTransformK (fun ξ ↦ |G ξ|) η) := fun η ↦ by
    rw [real_enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_kTransformK_le_kTransformK_abs G η)
  have hIntAbs := integrable_kTransformK_abs_of_integrable_coneCorrelationMeasure hG
  have hnn : 0 ≤ᶠ[ae μ] kTransformK (fun ξ ↦ |G ξ|) :=
    Filter.Eventually.of_forall fun η ↦ kTransformK_nonneg (fun _ ↦ abs_nonneg _) η
  have hnnG : 0 ≤ᶠ[ae (coneCorrelationMeasure μ)] fun ξ ↦ |G ξ| :=
    Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
  calc ∫⁻ η, ‖kTransformK G η‖ₑ ∂μ
      ≤ ∫⁻ η, ENNReal.ofReal (kTransformK (fun ξ ↦ |G ξ|) η) ∂μ := lintegral_mono h1
    _ = ENNReal.ofReal (∫ η, kTransformK (fun ξ ↦ |G ξ|) η ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hIntAbs hnn).symm
    _ = ENNReal.ofReal (∫ ξ, |G ξ| ∂(coneCorrelationMeasure μ)) := by
          rw [(l1Norm_kTransformK_le hG).2]
    _ = ∫⁻ ξ, ENNReal.ofReal |G ξ| ∂(coneCorrelationMeasure μ) :=
          ofReal_integral_eq_lintegral_ofReal hG.abs hnnG
    _ = ∫⁻ ξ, ‖G ξ‖ₑ ∂(coneCorrelationMeasure μ) :=
          lintegral_congr fun ξ ↦ (real_enorm_eq_ofReal_abs (G ξ)).symm

/-- Contraction bound `‖K_𝕂 G‖_{L¹(μ)} ≤ ‖G‖_{L¹(ρ_μ)}` in `eLpNorm` for `G ∈ L¹(𝕂_0, ρ_μ)`. -/
theorem eLpNorm_one_kTransformK_le {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G : FiniteRadonCone d → ℝ} (hG : Integrable G (coneCorrelationMeasure μ)) :
    eLpNorm (kTransformK G) 1 μ ≤ eLpNorm G 1 (coneCorrelationMeasure μ) := by
  have hm := (integrable_kTransformK_of_integrable_coneCorrelationMeasure hG).1
  rw [eLpNorm_one_eq_lintegral_eNorm hm, eLpNorm_one_eq_lintegral_eNorm hG.1]
  exact lintegral_norm_kTransformK_le hG

/-- Continuity of `K_𝕂 : L¹(𝕂_0(ℝ^d), ρ_μ) → L¹(𝕂(ℝ^d), μ)` in Bochner `L¹`-norm. -/
theorem tendsto_integral_abs_kTransformK_sub {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G : ℕ → FiniteRadonCone d → ℝ} {H : FiniteRadonCone d → ℝ}
    (hG : ∀ n, Integrable (G n) (coneCorrelationMeasure μ))
    (hH : Integrable H (coneCorrelationMeasure μ))
    (htend : Tendsto (fun n ↦ ∫ ξ, |G n ξ - H ξ| ∂(coneCorrelationMeasure μ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ η, |kTransformK (G n) η - kTransformK H η| ∂μ) atTop (𝓝 0) := by
  have hae : ∀ n, (fun η ↦ |kTransformK (G n) η - kTransformK H η|) =ᵐ[μ]
      fun η ↦ |kTransformK (G n - H) η| := fun n ↦ by
    filter_upwards [ae_summable_finSubCone_of_integrable_coneCorrelationMeasure (hG n),
      ae_summable_finSubCone_of_integrable_coneCorrelationMeasure hH] with η hsG hsH
    change |kTransformK (G n) η - kTransformK H η| = |kTransformK (fun ξ ↦ G n ξ - H ξ) η|
    rw [kTransformK_def, kTransformK_def, kTransformK_def, ← hsG.tsum_sub hsH]
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) htend
  rw [integral_congr_ae (hae n)]
  exact integral_abs_kTransformK_le ((hG n).sub hH)

/-- Continuity of `K_𝕂 : L¹(𝕂_0(ℝ^d), ρ_μ) → L¹(𝕂(ℝ^d), μ)` in `eLpNorm`. -/
theorem tendsto_eLpNorm_one_kTransformK {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G : ℕ → FiniteRadonCone d → ℝ} {H : FiniteRadonCone d → ℝ}
    (hG : ∀ n, Integrable (G n) (coneCorrelationMeasure μ))
    (hH : Integrable H (coneCorrelationMeasure μ))
    (htend : Tendsto (fun n ↦ eLpNorm (G n - H) 1 (coneCorrelationMeasure μ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (kTransformK (G n) - kTransformK H) 1 μ) atTop (𝓝 0) := by
  have hae : ∀ n, (kTransformK (G n) - kTransformK H : DiscreteRadonCone d → ℝ) =ᵐ[μ]
      kTransformK (G n - H) := fun n ↦ by
    filter_upwards [ae_summable_finSubCone_of_integrable_coneCorrelationMeasure (hG n),
      ae_summable_finSubCone_of_integrable_coneCorrelationMeasure hH] with η hsG hsH
    change kTransformK (G n) η - kTransformK H η = kTransformK (fun ξ ↦ G n ξ - H ξ) η
    rw [kTransformK_def, kTransformK_def, kTransformK_def, ← hsG.tsum_sub hsH]
  have hle : ∀ n, eLpNorm (kTransformK (G n) - kTransformK H) 1 μ ≤
      eLpNorm (G n - H) 1 (coneCorrelationMeasure μ) := fun n ↦ by
    rw [eLpNorm_congr_ae (hae n)]
    exact eLpNorm_one_kTransformK_le ((hG n).sub hH)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ ↦ (0 : ℝ≥0∞))
    tendsto_const_nhds htend (fun _ ↦ zero_le) hle

/-- If `ρ_μ` is mark-locally finite and a sequence `G_n ∈ B_cm(𝕂_0(ℝ^d))` converges in
`L¹(𝕂_0(ℝ^d), ρ_μ)` to `H`, then every `K_𝕂 G_n ∈ L¹(𝕂(ℝ^d), μ)` and `K_𝕂 G_n → K_𝕂 H` in
`L¹(𝕂(ℝ^d), μ)`. -/
theorem exists_integrable_tendsto_kTransformK_of_isCompactMarkSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : ℕ → FiniteRadonCone d → ℝ} (hG : ∀ n, IsCompactMarkSupportK (G n))
    {H : FiniteRadonCone d → ℝ} (hH : Integrable H (coneCorrelationMeasure μ))
    (htend : Tendsto (fun n ↦ eLpNorm (G n - H) 1 (coneCorrelationMeasure μ)) atTop (𝓝 0)) :
    (∀ n, Integrable (kTransformK (G n)) μ) ∧
      Integrable (kTransformK H) μ ∧
      Tendsto (fun n ↦ eLpNorm (kTransformK (G n) - kTransformK H) 1 μ) atTop (𝓝 0) :=
  ⟨fun n ↦ integrable_kTransformK_of_isCompactMarkSupportK hμ (hG n),
    integrable_kTransformK_of_integrable_coneCorrelationMeasure hH,
    tendsto_eLpNorm_one_kTransformK
      (fun n ↦ integrable_coneCorrelationMeasure_of_isCompactMarkSupportK hμ (hG n)) hH htend⟩

/-- If `ρ_μ` is locally finite and a sequence `G_n ∈ B_bs(𝕂_0(ℝ^d))` converges in
`L¹(𝕂_0(ℝ^d), ρ_μ)` to `H`, then every `K_𝕂 G_n ∈ L¹(𝕂(ℝ^d), μ)` and `K_𝕂 G_n → K_𝕂 H` in
`L¹(𝕂(ℝ^d), μ)`. -/
theorem exists_integrable_tendsto_kTransformK_of_isBoundedBoundedSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G : ℕ → FiniteRadonCone d → ℝ} (hG : ∀ n, IsBoundedBoundedSupportK (G n))
    {H : FiniteRadonCone d → ℝ} (hH : Integrable H (coneCorrelationMeasure μ))
    (htend : Tendsto (fun n ↦ eLpNorm (G n - H) 1 (coneCorrelationMeasure μ)) atTop (𝓝 0)) :
    (∀ n, Integrable (kTransformK (G n)) μ) ∧
      Integrable (kTransformK H) μ ∧
      Tendsto (fun n ↦ eLpNorm (kTransformK (G n) - kTransformK H) 1 μ) atTop (𝓝 0) :=
  ⟨fun n ↦ integrable_kTransformK_of_isBoundedBoundedSupportK hμ (hG n),
    integrable_kTransformK_of_integrable_coneCorrelationMeasure hH,
    tendsto_eLpNorm_one_kTransformK
      (fun n ↦ integrable_coneCorrelationMeasure_of_isBoundedBoundedSupportK hμ (hG n)) hH htend⟩

/-- Every `H ∈ L¹(𝕂_0(ℝ^d), ρ_μ)` is approximated by a sequence `G_n ∈ B_cm(𝕂_0(ℝ^d))` such that
`K_𝕂 G_n → K_𝕂 H` in `L¹(𝕂(ℝ^d), μ)` and each `K_𝕂 G_n` pulls back to `K_Π (ℛ⁻¹ G_n) ∘ ℛ⁻¹`. -/
theorem exists_seq_isCompactMarkSupportK_tendsto_kTransformK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {H : FiniteRadonCone d → ℝ}
    (hH : Integrable H (coneCorrelationMeasure μ)) :
    ∃ Gₙ : ℕ → FiniteRadonCone d → ℝ,
      (∀ n, IsCompactMarkSupportK (Gₙ n)) ∧
      (∀ n, Integrable (Gₙ n) (coneCorrelationMeasure μ)) ∧
      (∀ n, Integrable (kTransformK (Gₙ n)) μ) ∧
      Tendsto (fun n ↦ ∫ η, |kTransformK (Gₙ n) η - kTransformK H η| ∂μ) atTop (𝓝 0) := by
  obtain ⟨Gₙ, hcm, hint, htend⟩ := exists_seq_isCompactMarkSupportK_tendsto_L1 hH
  exact ⟨Gₙ, hcm, hint,
    fun n ↦ integrable_kTransformK_of_integrable_coneCorrelationMeasure (hint n),
    tendsto_integral_abs_kTransformK_sub hint hH htend⟩

end L1Extension

/-! ### 4. `⋆`-convolution on `B_cm(𝕂_0)` and `L¹(𝕂_0, ρ_μ)` -/

section StarConvL1

private lemma abs_starConvK_le {d : ℕ} (G₁ G₂ : FiniteRadonCone d → ℝ)
    (ξ : FiniteRadonCone d) :
    |starConvK G₁ G₂ ξ| ≤ starConvK (fun η ↦ |G₁ η|) (fun η ↦ |G₂ η|) ξ := by
  rw [starConvK_def, starConvK_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  rw [abs_mul]

private lemma starConvK_nonneg {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) (ξ : FiniteRadonCone d) :
    0 ≤ starConvK G₁ G₂ ξ := by
  rw [starConvK_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (h₁ _) (h₂ _)

private lemma starConvK_sub_left {d : ℕ} (G₁ H₁ G₂ : FiniteRadonCone d → ℝ)
    (ξ : FiniteRadonCone d) :
    starConvK (fun η ↦ G₁ η - H₁ η) G₂ ξ = starConvK G₁ G₂ ξ - starConvK H₁ G₂ ξ := by
  simp_rw [starConvK_def, sub_mul]
  exact Finset.sum_sub_distrib _ _

private lemma starConvK_sub_right {d : ℕ} (G₁ G₂ H₂ : FiniteRadonCone d → ℝ)
    (ξ : FiniteRadonCone d) :
    starConvK G₁ (fun η ↦ G₂ η - H₂ η) ξ = starConvK G₁ G₂ ξ - starConvK G₁ H₂ ξ := by
  simp_rw [starConvK_def, mul_sub]
  exact Finset.sum_sub_distrib _ _

private lemma window_mem_finSubCone {d : ℕ} {η : DiscreteRadonCone d} (ξ : FinSubCone η)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    (ξ.1.window S).support ⊆ η.support ∧
      ∀ x ∈ (ξ.1.window S).support, (ξ.1.window S).velAt x = η.velAt x := by
  refine ⟨by rw [FiniteRadonCone.support_window]; exact inter_subset_left.trans ξ.2.1,
    fun x hx ↦ ?_⟩
  rw [FiniteRadonCone.support_window] at hx
  rw [FiniteRadonCone.velAt_window_of_mem _ _ hx.2, ξ.2.2 x hx.1]

private lemma starConvPi_eq_sum_powerset_pair {d : ℕ}
    [DecidableEq (PhaseSpace d)]
    {F₁ F₂ : FinitePlatoSpace d → ℝ}
    (h₁ : IsLocallySupportedPi F₁) (h₂ : IsLocallySupportedPi F₂)
    (γ : FinitePlatoSpace d) :
    starConvPi F₁ F₂ γ =
      ∑ p ∈ (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
          (fun p ↦ p.1 ∪ p.2 = γ.toFinset),
        F₁ (γ.window (p.1 : Set (PhaseSpace d))) *
          F₂ (γ.window (p.2 : Set (PhaseSpace d))) := by
  let S := γ.toFinset
  let f₁ (t : Finset (PhaseSpace d)) : ℝ := F₁ (γ.window (t : Set (PhaseSpace d)))
  let f₂ (t : Finset (PhaseSpace d)) : ℝ := F₂ (γ.window (t : Set (PhaseSpace d)))
  have hinner : ∀ F (s : Finset (PhaseSpace d)), s ∈ S.powerset →
      kTransformPi F (γ.toPlato.window (s : Set (PhaseSpace d))) =
        ∑ t ∈ s.powerset, F (γ.window (t : Set (PhaseSpace d))) := fun F s hs ↦ by
    rw [← FinitePlatoSpace.toPlato_window, kTransformPi_toPlato_eq_sum_powerset,
      FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)]
    refine Finset.sum_congr rfl fun t ht ↦ congrArg F (FinitePlatoSpace.ext_pts ?_)
    simp only [FinitePlatoSpace.pts_window, inter_assoc,
      inter_eq_right.mpr (Finset.coe_subset.mpr (Finset.mem_powerset.mp ht))]
  have hpow_neg : ∀ R : Finset (PhaseSpace d),
      ∑ r ∈ R.powerset, (-1 : ℝ) ^ r.card = if R = ∅ then 1 else 0 := fun R ↦ by
    have hsum : ∑ r ∈ R.powerset, (-1 : ℝ) ^ r.card = ∏ _ ∈ R, ((-1 : ℝ) + 1) := by
      rw [Finset.prod_add]; simp [Finset.prod_const]
    rw [hsum, neg_add_cancel, Finset.prod_const]
    rcases R.eq_empty_or_nonempty with rfl | hR
    · simp
    · simp [hR.ne_empty, zero_pow hR.card_pos.ne']
  have hcoeff : ∀ U ∈ S.powerset,
      ∑ s ∈ S.powerset.filter (fun s ↦ U ⊆ s), (-1 : ℝ) ^ (S.card - s.card) =
        if U = S then 1 else 0 := fun U hU ↦ by
    have hUS := Finset.mem_powerset.mp hU
    have hbij : ∑ s ∈ S.powerset.filter (fun s ↦ U ⊆ s), (-1 : ℝ) ^ (S.card - s.card) =
        ∑ r ∈ (S \ U).powerset, (-1 : ℝ) ^ r.card := by
      refine Finset.sum_bij (fun s _ ↦ S \ s) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_powerset] at hs
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff Subset.rfl hs.2
      · intro s₁ hs₁ s₂ hs₂ heq
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro r hr
        have hr_sub := Finset.mem_powerset.mp hr
        refine ⟨S \ r, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          fun x hx ↦ Finset.mem_sdiff.mpr ⟨hUS hx, fun hxr ↦
            (Finset.mem_sdiff.mp (hr_sub hxr)).2 hx⟩⟩,
          Finset.sdiff_sdiff_eq_self (hr_sub.trans Finset.sdiff_subset)⟩
      · intro s hs
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)]
    rw [hbij, hpow_neg]
    simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases h : U = S
    · subst h; simp
    · have hnot : ¬ S ⊆ U := fun hsub ↦ h (Finset.Subset.antisymm hUS hsub)
      simp [h, hnot]
  calc starConvPi F₁ F₂ γ
      = kTransformInvPi (kTransformPi (starConvPi F₁ F₂)) γ :=
          (congrFun (kTransformInvPi_kTransformPi (starConvPi F₁ F₂)) γ).symm
    _ = ∑ s ∈ S.powerset, (-1 : ℝ) ^ (S.card - s.card) *
          ((∑ t₁ ∈ s.powerset, f₁ t₁) * (∑ t₂ ∈ s.powerset, f₂ t₂)) := by
          rw [kTransformInvPi_def, FinitePlatoSpace.card_def]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [kTransformPi_starConvPi h₁ h₂, hinner F₁ s hs, hinner F₂ s hs]
    _ = ∑ s ∈ S.powerset, ∑ p ∈ S.powerset ×ˢ S.powerset,
          (if p.1 ∪ p.2 ⊆ s then (-1 : ℝ) ^ (S.card - s.card) * (f₁ p.1 * f₂ p.2) else 0) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsS := Finset.mem_powerset.mp hs
          rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext p
          simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun ⟨hp1, hp2⟩ ↦ ⟨⟨hp1.trans hsS, hp2.trans hsS⟩, Finset.union_subset hp1 hp2⟩,
            fun ⟨_, hsub⟩ ↦ Finset.union_subset_iff.mp hsub⟩
    _ = ∑ p ∈ S.powerset ×ˢ S.powerset,
          (f₁ p.1 * f₂ p.2) *
            ∑ s ∈ S.powerset.filter (fun s ↦ p.1 ∪ p.2 ⊆ s), (-1 : ℝ) ^ (S.card - s.card) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S), f₁ p.1 * f₂ p.2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp' := Finset.mem_product.mp hp
          have hU : p.1 ∪ p.2 ∈ S.powerset := Finset.mem_powerset.mpr
            (Finset.union_subset (Finset.mem_powerset.mp hp'.1) (Finset.mem_powerset.mp hp'.2))
          rw [hcoeff (p.1 ∪ p.2) hU]
          split_ifs <;> simp

/-- Closure of `B_bs(Π_0)` under `starConvPi`. -/
theorem isBoundedBoundedSupportPi_starConvPi {d : ℕ} {F₁ F₂ : FinitePlatoSpace d → ℝ}
    (h₁ : IsBoundedBoundedSupportPi F₁) (h₂ : IsBoundedBoundedSupportPi F₂) :
    IsBoundedBoundedSupportPi (starConvPi F₁ F₂) := by
  classical
  rcases isBoundedBoundedSupportPi_iff.mp h₁ with ⟨hm₁, Λ₁, hΛ₁m, hΛ₁c, N₁, C₁, hC₁, hbd₁⟩
  rcases isBoundedBoundedSupportPi_iff.mp h₂ with ⟨hm₂, Λ₂, hΛ₂m, hΛ₂c, N₂, C₂, hC₂, hbd₂⟩
  let C : ℝ := ((4 : ℝ) ^ (N₁ + N₂)) * C₁ * C₂
  have hC : 0 < C := mul_pos (mul_pos (pow_pos (by norm_num) _) hC₁) hC₂
  have hzero_of : ∀ {F : FinitePlatoSpace d → ℝ} {Λ : Set (PhaseSpace d)} {N : ℕ} {C₀ : ℝ},
      (∀ ξ, |F ξ| ≤ C₀ * (platoSupportedIn d Λ).indicator 1 ξ *
        {η : FinitePlatoSpace d | η.card ≤ N}.indicator 1 ξ) →
      ∀ ξ, (ξ ∉ platoSupportedIn d Λ ∨ ¬ ξ.card ≤ N) → F ξ = 0 := by
    intro F Λ N C₀ hbd ξ hnot
    have hb := hbd ξ
    rcases hnot with hs | hc
    · exact abs_nonpos_iff.mp (by simpa [hs] using hb)
    · by_cases hs : ξ ∈ platoSupportedIn d Λ
      · exact abs_nonpos_iff.mp (by simpa [hs, hc] using hb)
      · exact abs_nonpos_iff.mp (by simpa [hs] using hb)
  have hle_of : ∀ {F : FinitePlatoSpace d → ℝ} {Λ : Set (PhaseSpace d)} {N : ℕ} {C₀ : ℝ},
      0 ≤ C₀ →
      (∀ ξ, |F ξ| ≤ C₀ * (platoSupportedIn d Λ).indicator 1 ξ *
        {η : FinitePlatoSpace d | η.card ≤ N}.indicator 1 ξ) →
      ∀ ξ, |F ξ| ≤ C₀ := by
    intro F Λ N C₀ hC₀ hbd ξ
    have h1 : (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ) ξ ≤ 1 :=
      indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    have h2 : ({η : FinitePlatoSpace d | η.card ≤ N}).indicator
        (1 : FinitePlatoSpace d → ℝ) ξ ≤ 1 :=
      indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    exact (hbd ξ).trans ((mul_le_of_le_one_right
      (mul_nonneg hC₀ (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) h2).trans
      (mul_le_of_le_one_right hC₀ h1))
  refine isBoundedBoundedSupportPi_iff.mpr
    ⟨measurable_starConvPi hm₁ hm₂, Λ₁ ∪ Λ₂, hΛ₁m.union hΛ₂m,
      (closure_union (s := Λ₁) (t := Λ₂)).symm ▸ (hΛ₁c.union hΛ₂c), N₁ + N₂, C, hC, fun γ ↦ ?_⟩
  rw [starConvPi_eq_sum_powerset_pair h₁.isBoundedLocalSupportPi.isLocallySupportedPi
    h₂.isBoundedLocalSupportPi.isLocallySupportedPi γ]
  let P := (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).filter
    fun p ↦ p.1 ∪ p.2 = γ.toFinset
  have hterm_zero : ∀ p ∈ P, (γ ∉ platoSupportedIn d (Λ₁ ∪ Λ₂) ∨ ¬ γ.card ≤ N₁ + N₂) →
      F₁ (γ.window (p.1 : Set (PhaseSpace d))) *
        F₂ (γ.window (p.2 : Set (PhaseSpace d))) = 0 := by
    intro p hp hnot
    have hp_mem := Finset.mem_filter.mp hp
    have hp_prod := Finset.mem_product.mp hp_mem.1
    have hp₁ : (p.1 : Set (PhaseSpace d)) ⊆ γ.pts :=
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hp_prod.1)).trans
        (FinitePlatoSpace.coe_toFinset γ).le
    have hp₂ : (p.2 : Set (PhaseSpace d)) ⊆ γ.pts :=
      (Finset.coe_subset.mpr (Finset.mem_powerset.mp hp_prod.2)).trans
        (FinitePlatoSpace.coe_toFinset γ).le
    have hw₁_pts : (γ.window (p.1 : Set (PhaseSpace d))).pts = (p.1 : Set (PhaseSpace d)) := by
      rw [FinitePlatoSpace.pts_window, inter_eq_right.mpr hp₁]
    have hw₂_pts : (γ.window (p.2 : Set (PhaseSpace d))).pts = (p.2 : Set (PhaseSpace d)) := by
      rw [FinitePlatoSpace.pts_window, inter_eq_right.mpr hp₂]
    have hw₁_card : (γ.window (p.1 : Set (PhaseSpace d))).card = p.1.card := by
      rw [FinitePlatoSpace.card_def,
        FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hp_prod.1)]
    have hw₂_card : (γ.window (p.2 : Set (PhaseSpace d))).card = p.2.card := by
      rw [FinitePlatoSpace.card_def,
        FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hp_prod.2)]
    by_cases h1 : γ.window (p.1 : Set (PhaseSpace d)) ∈ platoSupportedIn d Λ₁ ∧ p.1.card ≤ N₁
    · by_cases h2 : γ.window (p.2 : Set (PhaseSpace d)) ∈ platoSupportedIn d Λ₂ ∧ p.2.card ≤ N₂
      · exfalso
        rcases hnot with hΛ | hN
        · refine hΛ (mem_platoSupportedIn.mpr ?_)
          rw [← FinitePlatoSpace.coe_toFinset, ← hp_mem.2, Finset.coe_union]
          exact union_subset
            ((hw₁_pts ▸ mem_platoSupportedIn.mp h1.1).trans subset_union_left)
            ((hw₂_pts ▸ mem_platoSupportedIn.mp h2.1).trans subset_union_right)
        · refine hN ?_
          rw [FinitePlatoSpace.card_def, ← hp_mem.2]
          exact (Finset.card_union_le p.1 p.2).trans (add_le_add h1.2 h2.2)
      · rw [not_and] at h2
        have h2' : γ.window (p.2 : Set (PhaseSpace d)) ∉ platoSupportedIn d Λ₂ ∨
            ¬ (γ.window (p.2 : Set (PhaseSpace d))).card ≤ N₂ := by
          rw [hw₂_card]; exact not_and_or.mp (fun ha ↦ h2 ha.1 ha.2)
        rw [hzero_of hbd₂ _ h2', mul_zero]
    · rw [not_and] at h1
      have h1' : γ.window (p.1 : Set (PhaseSpace d)) ∉ platoSupportedIn d Λ₁ ∨
          ¬ (γ.window (p.1 : Set (PhaseSpace d))).card ≤ N₁ := by
        rw [hw₁_card]; exact not_and_or.mp (fun ha ↦ h1 ha.1 ha.2)
      rw [hzero_of hbd₁ _ h1', zero_mul]
  have hnn : 0 ≤ C * (platoSupportedIn d (Λ₁ ∪ Λ₂)).indicator 1 γ *
      {η : FinitePlatoSpace d | η.card ≤ N₁ + N₂}.indicator 1 γ :=
    mul_nonneg (mul_nonneg hC.le (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  by_cases hsupp : γ ∈ platoSupportedIn d (Λ₁ ∪ Λ₂)
  · by_cases hcard : γ.card ≤ N₁ + N₂
    · simp only [hsupp, indicator_of_mem, Pi.one_apply, mul_one, mem_ofPred_eq, hcard]
      have hterm_bd : ∀ p ∈ P,
          |F₁ (γ.window (p.1 : Set (PhaseSpace d))) *
              F₂ (γ.window (p.2 : Set (PhaseSpace d)))| ≤ C₁ * C₂ := fun p _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hle_of hC₁.le hbd₁ _) (hle_of hC₂.le hbd₂ _) (abs_nonneg _) hC₁.le
      have hP_card : P.card ≤ 4 ^ (N₁ + N₂) := by
        calc P.card ≤ (γ.toFinset.powerset ×ˢ γ.toFinset.powerset).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ γ.card * 2 ^ γ.card := by
              rw [Finset.card_product, Finset.card_powerset, FinitePlatoSpace.card_def]
          _ = 4 ^ γ.card := by rw [← mul_pow]; norm_num
          _ ≤ 4 ^ (N₁ + N₂) := Nat.pow_le_pow_right (by norm_num) hcard
      calc |∑ p ∈ P, F₁ (γ.window (p.1 : Set (PhaseSpace d))) *
              F₂ (γ.window (p.2 : Set (PhaseSpace d)))|
          ≤ ∑ p ∈ P, |F₁ (γ.window (p.1 : Set (PhaseSpace d))) *
              F₂ (γ.window (p.2 : Set (PhaseSpace d)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P, C₁ * C₂ := Finset.sum_le_sum hterm_bd
        _ = (P.card : ℝ) * (C₁ * C₂) := by simp
        _ ≤ (4 : ℝ) ^ (N₁ + N₂) * (C₁ * C₂) := by gcongr; exact_mod_cast hP_card
        _ = C := by dsimp only [C]; ring
    · rw [Finset.sum_eq_zero fun p hp ↦ hterm_zero p hp (Or.inr hcard), abs_zero]
      exact hnn
  · rw [Finset.sum_eq_zero fun p hp ↦ hterm_zero p hp (Or.inl hsupp), abs_zero]
    exact hnn

/-- Closure of `B_cm(𝕂_0(ℝ^d))` under `⋆`-convolution. -/
theorem isCompactMarkSupportK_starConvK {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : IsCompactMarkSupportK G₁) (h₂ : IsCompactMarkSupportK G₂) :
    IsCompactMarkSupportK (starConvK G₁ G₂) := by
  rw [isCompactMarkSupportK_iff_isBoundedBoundedSupportPi] at h₁ h₂ ⊢
  have heq : unreflectFun (starConvK G₁ G₂) = starConvPi (unreflectFun G₁) (unreflectFun G₂) :=
    funext fun γ ↦ by rw [unreflectFun_apply, starConvK_reflectFiniteEquiv]
  rw [heq]
  exact isBoundedBoundedSupportPi_starConvPi h₁ h₂

/-- Extended nonnegative `⋆`-convolution identity `K_𝕂(G₁ ⋆ G₂) = K_𝕂 G₁ · K_𝕂 G₂` for arbitrary
nonnegative functions `G₁, G₂ : 𝕂_0(ℝ^d) → ℝ` and every `η ∈ 𝕂(ℝ^d)`. -/
theorem kTransformKENN_ofReal_starConvK_of_nonneg {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) (η : DiscreteRadonCone d) :
    kTransformKENN (fun ξ ↦ ENNReal.ofReal (starConvK G₁ G₂ ξ)) η =
      kTransformKENN (fun ξ ↦ ENNReal.ofReal (G₁ ξ)) η *
        kTransformKENN (fun ξ ↦ ENNReal.ofReal (G₂ ξ)) η := by
  have hconv : (fun ξ ↦ ENNReal.ofReal (starConvK G₁ G₂ ξ)) =
      starConvKENN (fun ξ ↦ ENNReal.ofReal (G₁ ξ)) (fun ξ ↦ ENNReal.ofReal (G₂ ξ)) := by
    ext ξ
    rw [starConvK_def, starConvKENN_def,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (h₁ _) (h₂ _))]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_mul (h₁ _)
  rw [hconv]
  exact kTransformKENN_starConvKENN _ _ η

/-- For nonnegative functions `G₁, G₂ : 𝕂_0(ℝ^d) → ℝ` and every `η ∈ 𝕂(ℝ^d)`, if both
`K_𝕂 G₁(η)` and `K_𝕂 G₂(η)` converge then `K_𝕂(G₁ ⋆ G₂)(η)` converges and equals
`(K_𝕂 G₁)(η) · (K_𝕂 G₂)(η)`. -/
theorem kTransformK_starConvK_of_nonneg {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : ∀ ξ, 0 ≤ G₁ ξ) (h₂ : ∀ ξ, 0 ≤ G₂ ξ) {η : DiscreteRadonCone d}
    (hs₁ : Summable fun ξ : FinSubCone η ↦ G₁ ξ.1)
    (hs₂ : Summable fun ξ : FinSubCone η ↦ G₂ ξ.1) :
    Summable (fun ξ : FinSubCone η ↦ starConvK G₁ G₂ ξ.1) ∧
      kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  have henn := kTransformKENN_ofReal_starConvK_of_nonneg h₁ h₂ η
  have hts₁ := ENNReal.ofReal_tsum_of_nonneg (f := fun ξ : FinSubCone η ↦ G₁ ξ.1)
    (fun ξ ↦ h₁ ξ.1) hs₁
  have hts₂ := ENNReal.ofReal_tsum_of_nonneg (f := fun ξ : FinSubCone η ↦ G₂ ξ.1)
    (fun ξ ↦ h₂ ξ.1) hs₂
  have hmul := ENNReal.ofReal_mul (p := ∑' ξ : FinSubCone η, G₁ ξ.1)
    (q := ∑' ξ : FinSubCone η, G₂ ξ.1) (tsum_nonneg fun ξ ↦ h₁ ξ.1)
  rw [kTransformKENN_def, kTransformKENN_def, kTransformKENN_def,
    ← hts₁, ← hts₂, ← hmul] at henn
  have hne_top : (∑' ξ : FinSubCone η, ENNReal.ofReal (starConvK G₁ G₂ ξ.1)) ≠ ⊤ := by
    rw [henn]; exact ENNReal.ofReal_ne_top
  have hsum_nn : Summable (fun ξ : FinSubCone η ↦ Real.toNNReal (starConvK G₁ G₂ ξ.1)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hne_top)
  have hsum : Summable (fun ξ : FinSubCone η ↦ starConvK G₁ G₂ ξ.1) :=
    (NNReal.summable_coe.mpr hsum_nn).congr fun ξ ↦
      Real.coe_toNNReal _ (starConvK_nonneg h₁ h₂ ξ.1)
  refine ⟨hsum, ?_⟩
  have htsc := ENNReal.ofReal_tsum_of_nonneg
    (f := fun ξ : FinSubCone η ↦ starConvK G₁ G₂ ξ.1)
    (fun ξ ↦ starConvK_nonneg h₁ h₂ ξ.1) hsum
  rw [← htsc] at henn
  have htr := congrArg ENNReal.toReal henn
  have hnn_c : 0 ≤ ∑' ξ : FinSubCone η, starConvK G₁ G₂ ξ.1 :=
    tsum_nonneg fun ξ ↦ starConvK_nonneg h₁ h₂ ξ.1
  have hnn_m : 0 ≤ (∑' ξ : FinSubCone η, G₁ ξ.1) * (∑' ξ : FinSubCone η, G₂ ξ.1) :=
    mul_nonneg (tsum_nonneg fun ξ ↦ h₁ ξ.1) (tsum_nonneg fun ξ ↦ h₂ ξ.1)
  rwa [ENNReal.toReal_ofReal hnn_c, ENNReal.toReal_ofReal hnn_m,
    ← kTransformK_def, ← kTransformK_def, ← kTransformK_def] at htr

private lemma kTransformK_starConvK_of_summable_abs {d : ℕ} {G₁ G₂ : FiniteRadonCone d → ℝ}
    {η : DiscreteRadonCone d}
    (hs₁ : Summable fun ξ : FinSubCone η ↦ |G₁ ξ.1|)
    (hs₂ : Summable fun ξ : FinSubCone η ↦ |G₂ ξ.1|) :
    Summable (fun ξ : FinSubCone η ↦ |starConvK G₁ G₂ ξ.1|) ∧
      kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  let P₁ : FiniteRadonCone d → ℝ := fun ξ ↦ max (G₁ ξ) 0
  let N₁ : FiniteRadonCone d → ℝ := fun ξ ↦ max (-G₁ ξ) 0
  let P₂ : FiniteRadonCone d → ℝ := fun ξ ↦ max (G₂ ξ) 0
  let N₂ : FiniteRadonCone d → ℝ := fun ξ ↦ max (-G₂ ξ) 0
  have hP₁_nn : ∀ ξ, 0 ≤ P₁ ξ := fun _ ↦ le_max_right _ _
  have hN₁_nn : ∀ ξ, 0 ≤ N₁ ξ := fun _ ↦ le_max_right _ _
  have hP₂_nn : ∀ ξ, 0 ≤ P₂ ξ := fun _ ↦ le_max_right _ _
  have hN₂_nn : ∀ ξ, 0 ≤ N₂ ξ := fun _ ↦ le_max_right _ _
  have hsP₁ : Summable (fun ξ : FinSubCone η ↦ P₁ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hP₁_nn _)
      (fun ξ ↦ max_le (le_abs_self _) (abs_nonneg _)) hs₁
  have hsN₁ : Summable (fun ξ : FinSubCone η ↦ N₁ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hN₁_nn _)
      (fun ξ ↦ max_le (neg_le_abs _) (abs_nonneg _)) hs₁
  have hsP₂ : Summable (fun ξ : FinSubCone η ↦ P₂ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hP₂_nn _)
      (fun ξ ↦ max_le (le_abs_self _) (abs_nonneg _)) hs₂
  have hsN₂ : Summable (fun ξ : FinSubCone η ↦ N₂ ξ.1) :=
    Summable.of_nonneg_of_le (fun _ ↦ hN₂_nn _)
      (fun ξ ↦ max_le (neg_le_abs _) (abs_nonneg _)) hs₂
  obtain ⟨hPP_s, hPP_eq⟩ := kTransformK_starConvK_of_nonneg hP₁_nn hP₂_nn hsP₁ hsP₂
  obtain ⟨hPN_s, hPN_eq⟩ := kTransformK_starConvK_of_nonneg hP₁_nn hN₂_nn hsP₁ hsN₂
  obtain ⟨hNP_s, hNP_eq⟩ := kTransformK_starConvK_of_nonneg hN₁_nn hP₂_nn hsN₁ hsP₂
  obtain ⟨hNN_s, hNN_eq⟩ := kTransformK_starConvK_of_nonneg hN₁_nn hN₂_nn hsN₁ hsN₂
  obtain ⟨habs_s, _⟩ := kTransformK_starConvK_of_nonneg
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) hs₁ hs₂
  have hs_conv_abs : Summable (fun ξ : FinSubCone η ↦ |starConvK G₁ G₂ ξ.1|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ξ ↦ abs_starConvK_le G₁ G₂ ξ.1) habs_s
  refine ⟨hs_conv_abs, ?_⟩
  have hG₁_eq : G₁ = fun ξ ↦ P₁ ξ - N₁ ξ :=
    funext fun ξ ↦ (max_zero_sub_max_neg_zero_eq_self (G₁ ξ)).symm
  have hG₂_eq : G₂ = fun ξ ↦ P₂ ξ - N₂ ξ :=
    funext fun ξ ↦ (max_zero_sub_max_neg_zero_eq_self (G₂ ξ)).symm
  have hconv_decomp : ∀ ξ : FiniteRadonCone d,
      starConvK G₁ G₂ ξ =
        (starConvK P₁ P₂ ξ - starConvK P₁ N₂ ξ) -
          (starConvK N₁ P₂ ξ - starConvK N₁ N₂ ξ) := fun ξ ↦ by
    conv_lhs => rw [hG₁_eq, hG₂_eq]
    rw [starConvK_sub_left, starConvK_sub_right, starConvK_sub_right]
  have hK₁ : kTransformK G₁ η = kTransformK P₁ η - kTransformK N₁ η := by
    conv_lhs => rw [hG₁_eq]
    rw [kTransformK_def, kTransformK_def, kTransformK_def, hsP₁.tsum_sub hsN₁]
  have hK₂ : kTransformK G₂ η = kTransformK P₂ η - kTransformK N₂ η := by
    conv_lhs => rw [hG₂_eq]
    rw [kTransformK_def, kTransformK_def, kTransformK_def, hsP₂.tsum_sub hsN₂]
  rw [kTransformK_def]
  simp_rw [hconv_decomp]
  rw [(hPP_s.sub hPN_s).tsum_sub (hNP_s.sub hNN_s), hPP_s.tsum_sub hPN_s, hNP_s.tsum_sub hNN_s,
    ← kTransformK_def, ← kTransformK_def, ← kTransformK_def, ← kTransformK_def,
    hPP_eq, hPN_eq, hNP_eq, hNN_eq, hK₁, hK₂]
  ring

private lemma kTransformK_starConvK_of_summable_starConv_abs {d : ℕ}
    {G₁ G₂ : FiniteRadonCone d → ℝ} {η : DiscreteRadonCone d}
    (hs : Summable fun ξ : FinSubCone η ↦ starConvK (fun ζ ↦ |G₁ ζ|) (fun ζ ↦ |G₂ ζ|) ξ.1) :
    Summable (fun ξ : FinSubCone η ↦ |starConvK G₁ G₂ ξ.1|) ∧
      kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  have hs_abs : Summable (fun ξ : FinSubCone η ↦ |starConvK G₁ G₂ ξ.1|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun ξ ↦ abs_starConvK_le G₁ G₂ ξ.1) hs
  by_cases h₁0 : ∀ ξ : FinSubCone η, G₁ ξ.1 = 0
  · refine ⟨hs_abs, ?_⟩
    have hc0 : ∀ ξ : FinSubCone η, starConvK G₁ G₂ ξ.1 = 0 := fun ξ ↦ by
      rw [starConvK_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [h₁0 ⟨_, window_mem_finSubCone ξ ((p.1 : Set _) ∪ p.2.1)⟩, zero_mul]
    simp [kTransformK_def, h₁0, hc0]
  · by_cases h₂0 : ∀ ξ : FinSubCone η, G₂ ξ.1 = 0
    · refine ⟨hs_abs, ?_⟩
      have hc0 : ∀ ξ : FinSubCone η, starConvK G₁ G₂ ξ.1 = 0 := fun ξ ↦ by
        rw [starConvK_def]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [h₂0 ⟨_, window_mem_finSubCone ξ ((p.2.1 : Set _) ∪ p.2.2)⟩, mul_zero]
      simp [kTransformK_def, h₂0, hc0]
    · push Not at h₁0 h₂0
      obtain ⟨ξ₁, hξ₁⟩ := h₁0
      obtain ⟨ξ₂, hξ₂⟩ := h₂0
      have henn := kTransformKENN_ofReal_starConvK_of_nonneg
        (G₁ := fun ζ ↦ |G₁ ζ|) (G₂ := fun ζ ↦ |G₂ ζ|)
        (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) η
      have htsc := ENNReal.ofReal_tsum_of_nonneg
        (f := fun ξ : FinSubCone η ↦ starConvK (fun ζ ↦ |G₁ ζ|) (fun ζ ↦ |G₂ ζ|) ξ.1)
        (fun ξ ↦ starConvK_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) ξ.1) hs
      rw [kTransformKENN_def, ← htsc] at henn
      have hprod_lt : kTransformKENN (fun ξ ↦ ENNReal.ofReal |G₁ ξ|) η *
          kTransformKENN (fun ξ ↦ ENNReal.ofReal |G₂ ξ|) η < ⊤ := by
        rw [← henn]; exact ENNReal.ofReal_lt_top
      have hpos₁ : 0 < kTransformKENN (fun ξ ↦ ENNReal.ofReal |G₁ ξ|) η := by
        rw [kTransformKENN_def]
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hξ₁)).trans_le
          (le_tsum (fun ξ : FinSubCone η ↦ ENNReal.ofReal |G₁ ξ.1|) ξ₁)
      have hpos₂ : 0 < kTransformKENN (fun ξ ↦ ENNReal.ofReal |G₂ ξ|) η := by
        rw [kTransformKENN_def]
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hξ₂)).trans_le
          (le_tsum (fun ξ : FinSubCone η ↦ ENNReal.ofReal |G₂ ξ.1|) ξ₂)
      have hne₁ : kTransformKENN (fun ξ ↦ ENNReal.ofReal |G₁ ξ|) η ≠ ⊤ :=
        fun htop ↦ hprod_lt.ne (by rw [htop, ENNReal.top_mul hpos₂.ne'])
      have hne₂ : kTransformKENN (fun ξ ↦ ENNReal.ofReal |G₂ ξ|) η ≠ ⊤ :=
        fun htop ↦ hprod_lt.ne (by rw [htop, ENNReal.mul_top hpos₁.ne'])
      have hs₁ : Summable (fun ξ : FinSubCone η ↦ |G₁ ξ.1|) := by
        rw [kTransformKENN_def] at hne₁
        have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp
          (by simpa only [ENNReal.ofReal] using hne₁)
        exact (NNReal.summable_coe.mpr hnn).congr fun ξ ↦ Real.coe_toNNReal _ (abs_nonneg _)
      have hs₂ : Summable (fun ξ : FinSubCone η ↦ |G₂ ξ.1|) := by
        rw [kTransformKENN_def] at hne₂
        have hnn := ENNReal.tsum_coe_ne_top_iff_summable.mp
          (by simpa only [ENNReal.ofReal] using hne₂)
        exact (NNReal.summable_coe.mpr hnn).congr fun ξ ↦ Real.coe_toNNReal _ (abs_nonneg _)
      exact kTransformK_starConvK_of_summable_abs hs₁ hs₂

/-- If `G₁, G₂ : 𝕂_0(ℝ^d) → ℝ` are measurable and `|G₁| ⋆ |G₂| ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, then
`G₁ ⋆ G₂ ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem integrable_starConvK_of_integrable_abs {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G₁ G₂ : FiniteRadonCone d → ℝ} (h₁ : Measurable G₁) (h₂ : Measurable G₂)
    (hInt : Integrable (starConvK (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (coneCorrelationMeasure μ)) :
    Integrable (starConvK G₁ G₂) (coneCorrelationMeasure μ) :=
  hInt.mono' (measurable_starConvK h₁ h₂).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]; exact abs_starConvK_le G₁ G₂ ξ)

/-- If `G₁, G₂ : 𝕂_0(ℝ^d) → ℝ` are measurable and `|G₁| ⋆ |G₂| ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, then
`K_𝕂(G₁ ⋆ G₂) ∈ L¹(𝕂(ℝ^d), μ)`. -/
theorem integrable_kTransformK_starConvK_of_integrable_abs {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)} {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : Measurable G₁) (h₂ : Measurable G₂)
    (hInt : Integrable (starConvK (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (coneCorrelationMeasure μ)) :
    Integrable (kTransformK (starConvK G₁ G₂)) μ :=
  integrable_kTransformK_of_integrable_coneCorrelationMeasure
    (integrable_starConvK_of_integrable_abs h₁ h₂ hInt)

/-- If `ρ_μ` is mark-locally finite and `G₁, G₂ ∈ B_cm(𝕂_0(ℝ^d))`, then
`K_𝕂(G₁ ⋆ G₂) ∈ L¹(𝕂(ℝ^d), μ)` (and `G₁ ⋆ G₂ ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`). -/
theorem integrable_kTransformK_starConvK {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G₁ G₂ : FiniteRadonCone d → ℝ} (h₁ : IsCompactMarkSupportK G₁)
    (h₂ : IsCompactMarkSupportK G₂) :
    Integrable (starConvK G₁ G₂) (coneCorrelationMeasure μ) ∧
      Integrable (kTransformK (starConvK G₁ G₂)) μ :=
  ⟨integrable_coneCorrelationMeasure_of_isCompactMarkSupportK hμ
      (isCompactMarkSupportK_starConvK h₁ h₂),
    integrable_kTransformK_of_isCompactMarkSupportK hμ (isCompactMarkSupportK_starConvK h₁ h₂)⟩

/-- If `|G₁| ⋆ |G₂| ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, then for `μ`-almost every `η ∈ 𝕂(ℝ^d)` the series for
`K_𝕂(G₁ ⋆ G₂)(η)` converges absolutely and equals `(K_𝕂 G₁)(η) · (K_𝕂 G₂)(η)`. -/
theorem ae_kTransformK_starConvK_of_integrable_abs {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G₁ G₂ : FiniteRadonCone d → ℝ}
    (hInt : Integrable (starConvK (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (coneCorrelationMeasure μ)) :
    ∀ᵐ η ∂μ, Summable (fun ξ : FinSubCone η ↦ |starConvK G₁ G₂ ξ.1|) ∧
      kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  filter_upwards [ae_summable_norm_finSubCone_of_integrable_coneCorrelationMeasure hInt] with η hs
  refine kTransformK_starConvK_of_summable_starConv_abs (hs.congr fun ξ ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (starConvK_nonneg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) ξ.1)]

/-- If `G₁, G₂ ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, then for `μ`-almost every `η ∈ 𝕂(ℝ^d)` the series for
`K_𝕂 G₁`, `K_𝕂 G₂`, and `K_𝕂(G₁ ⋆ G₂)` converge absolutely and
`K_𝕂(G₁ ⋆ G₂)(η) = (K_𝕂 G₁)(η) · (K_𝕂 G₂)(η)`. -/
theorem ae_kTransformK_starConvK_of_integrable {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h₁ : Integrable G₁ (coneCorrelationMeasure μ))
    (h₂ : Integrable G₂ (coneCorrelationMeasure μ)) :
    ∀ᵐ η ∂μ, Summable (fun ξ : FinSubCone η ↦ |starConvK G₁ G₂ ξ.1|) ∧
      kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  filter_upwards [ae_summable_norm_finSubCone_of_integrable_coneCorrelationMeasure h₁,
    ae_summable_norm_finSubCone_of_integrable_coneCorrelationMeasure h₂] with η hs₁ hs₂
  exact kTransformK_starConvK_of_summable_abs
    (by simpa only [Real.norm_eq_abs] using hs₁)
    (by simpa only [Real.norm_eq_abs] using hs₂)

/-- Unified `μ`-almost sure `⋆`-convolution identity `K_𝕂(G₁ ⋆ G₂) = K_𝕂 G₁ · K_𝕂 G₂` under any
of the three sufficient conditions:
1. `G₁, G₂ ∈ B_ls(𝕂_0(ℝ^d))`,
2. `|G₁| ⋆ |G₂| ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`, or
3. `G₁, G₂ ∈ L¹(𝕂_0(ℝ^d), ρ_μ)`. -/
theorem ae_eq_kTransformK_starConvK_mul {d : ℕ} {μ : Measure (DiscreteRadonCone d)}
    {G₁ G₂ : FiniteRadonCone d → ℝ}
    (h : (IsBoundedLocalSupportK G₁ ∧ IsBoundedLocalSupportK G₂) ∨
      Integrable (starConvK (fun ξ ↦ |G₁ ξ|) (fun ξ ↦ |G₂ ξ|)) (coneCorrelationMeasure μ) ∨
      (Integrable G₁ (coneCorrelationMeasure μ) ∧ Integrable G₂ (coneCorrelationMeasure μ))) :
    ∀ᵐ η ∂μ, kTransformK (starConvK G₁ G₂) η = kTransformK G₁ η * kTransformK G₂ η := by
  rcases h with ⟨h₁, h₂⟩ | hInt | ⟨h₁, h₂⟩
  · exact Filter.Eventually.of_forall (kTransformK_starConvK h₁ h₂)
  · exact (ae_kTransformK_starConvK_of_integrable_abs hInt).mono fun _ hη ↦ hη.2
  · exact (ae_kTransformK_starConvK_of_integrable h₁ h₂).mono fun _ hη ↦ hη.2

/-- Expectation product formula for `B_cm(𝕂_0(ℝ^d))` under mark-locally finite correlation measures:
`∫ (G₁ ⋆ G₂) dρ_μ = ∫ (K_𝕂 G₁)(η) (K_𝕂 G₂)(η) dμ(η)`. -/
theorem integral_coneCorrelationMeasure_starConvK_of_isCompactMarkSupportK {d : ℕ}
    {μ : Measure (DiscreteRadonCone d)}
    (hμ : IsMarkLocallyFiniteMeasureK0 (coneCorrelationMeasure μ))
    {G₁ G₂ : FiniteRadonCone d → ℝ} (h₁ : IsCompactMarkSupportK G₁)
    (h₂ : IsCompactMarkSupportK G₂) :
    ∫ ξ, starConvK G₁ G₂ ξ ∂(coneCorrelationMeasure μ) =
      ∫ η, kTransformK G₁ η * kTransformK G₂ η ∂μ := by
  rw [integral_coneCorrelationMeasure_of_isCompactMarkSupportK hμ
    (isCompactMarkSupportK_starConvK h₁ h₂)]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (kTransformK_starConvK h₁.isBoundedLocalSupportK h₂.isBoundedLocalSupportK))

end StarConvL1

/-! ### 5. Non-vacuity instantiation on a finite-atom Dirac measure -/

section NonVacuity

/-- Concrete non-trivial instantiation of `kTransformDualK` on the single-atom Dirac probability
measure `δ_{v δ_x}` on `𝕂(ℝ^d)`. -/
theorem kTransformDualK_dirac_single_isMarkLocallyFinite {d : ℕ} (v : PuncturedEuclidean d)
    (x : EuclideanSpace ℝ (Fin d)) :
    let ξ := FiniteRadonCone.single v x
    let μ : {ν : Measure (DiscreteRadonCone d) //
        IsProbabilityMeasure ν ∧ HasFiniteLocalMomentsK ν} :=
      ⟨Measure.dirac ξ.toCone, inferInstance, hasFiniteLocalMomentsK_dirac_toCone ξ⟩
    IsLocallyFiniteMeasureK0 (kTransformDualK μ).1 ∧
      IsMarkLocallyFiniteMeasureK0 (kTransformDualK μ).1 := by
  intro ξ μ
  exact ⟨(kTransformDualK μ).2, (kTransformDualK μ).2.isMarkLocallyFiniteMeasureK0⟩

end NonVacuity

end Papers.arxiv_2212_11902
