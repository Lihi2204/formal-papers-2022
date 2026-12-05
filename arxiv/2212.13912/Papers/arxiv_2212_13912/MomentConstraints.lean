module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sarah Boufelja Y., Anthony Quinn, Martin Corless, Robert Shorten,
"Fully Probabilistic Design for Optimal Transport", arXiv:2212.13912 (v1),
https://arxiv.org/abs/2212.13912. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_13912.OptimalTransport
public import Papers.arxiv_2212_13912.FullyProbabilisticDesign
public import Papers.arxiv_2212_13912.MainTheorem
public import Papers.arxiv_2212_13912.StrongConvexity

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.Compact

/-!
# Moment-Constrained Knowledge Sets and Non-Degenerate Domain Realization

Formalization of Section 5 (, Eq. (12), lines 363–366) of Boufelja Y., Quinn,
Corless, and Shorten, *Fully Probabilistic Design for Optimal Transport* (`arXiv:2212.13912v1`),
defining knowledge-constrained coupling sets augmented with linear moment inequalities, proving
convexity, the FPD–OT equivalence and uniqueness on moment-constrained coupling sets, and
exhibiting a concrete non-degenerate `Bool × Bool` counting-measure model verifying:

1. Joint satisfiability of all Main Theorem, Corollary, Remark 2, and Section 5 hypotheses.
2. Strict refinement `momentConstraintSet μ ν χ η ⊂ couplingSet μ ν` (the independent product
   coupling `μ.prod ν` violates the moment bound while the diagonal coupling satisfies it).
3. Non-membership of the extended Gibbs / Boltzmann ideal design `π^I ∉ couplingSet μ ν` (and
   `π^I ∉ momentConstraintSet μ ν χ η`), confirming the standing FPD premise in Section 3
   (line 285).
4. Existence and uniqueness (`∃!`) of the moment-constrained FPD–OT minimizer on `Bool × Bool`.

## Main declarations

- **Measure- and density-level moment-constrained coupling sets (Eq. (12))**:
  `Papers.arxiv_2212_13912.momentConstraintSet`,
  `Papers.arxiv_2212_13912.momentConstraintSet_def`,
  `Papers.arxiv_2212_13912.mem_momentConstraintSet_iff`,
  `Papers.arxiv_2212_13912.momentConstraintSet_subset_couplingSet`,
  `Papers.arxiv_2212_13912.convex_momentConstraintSet`,
  `Papers.arxiv_2212_13912.aeDensityMomentConstraintSet`,
  `Papers.arxiv_2212_13912.aeDensityMomentConstraintSet_def`,
  `Papers.arxiv_2212_13912.mem_aeDensityMomentConstraintSet_iff`,
  `Papers.arxiv_2212_13912.aeDensityMomentConstraintSet_subset_aeDensityCouplingSet`,
  `Papers.arxiv_2212_13912.convex_aeDensityMomentConstraintSet`,
  `Papers.arxiv_2212_13912.densityMomentConstraintSet`,
  `Papers.arxiv_2212_13912.densityMomentConstraintSet_def`,
  `Papers.arxiv_2212_13912.mem_densityMomentConstraintSet_iff`,
  `Papers.arxiv_2212_13912.densityMomentConstraintSet_subset_aeDensityMomentConstraintSet`,
  `Papers.arxiv_2212_13912.densityMeasure_mem_momentConstraintSet_iff`.
- **FPD–OT equivalence and uniqueness on `momentConstraintSet`**:
  `Papers.arxiv_2212_13912.fpdMinimizerSet_extendedGibbsMeasure_momentConstraintSet_eq`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_boltzmannMeasure_momentConstraintSet_eq`,
  `Papers.arxiv_2212_13912.densityFPDMinimizerSet_extendedGibbsDensity_momentConstraintSet_eq`,
  `Papers.arxiv_2212_13912.subsingleton_fpdMinimizerSet_momentConstraintSet`,
  `Papers.arxiv_2212_13912.subsingleton_regOTMinimizerSet_momentConstraintSet`.
- **Concrete non-degenerate `Bool × Bool` realization & non-vacuity checks**:
  `Papers.arxiv_2212_13912.exampleMarginalDensity`,
  `Papers.arxiv_2212_13912.exampleDiagDensity`,
  `Papers.arxiv_2212_13912.exampleProdDensity`,
  `Papers.arxiv_2212_13912.exampleCost`,
  `Papers.arxiv_2212_13912.exampleDiag_mem_densityMomentConstraintSet`,
  `Papers.arxiv_2212_13912.exampleProd_not_mem_densityMomentConstraintSet`,
  `Papers.arxiv_2212_13912.exampleExtendedGibbsDensity_not_mem_densityCouplingSet`,
  `Papers.arxiv_2212_13912.exampleExtendedGibbsMeasure_not_mem_couplingSet`,
  `Papers.arxiv_2212_13912.existsUnique_example_momentConstrained_fpdOT`,
  `Papers.arxiv_2212_13912.existsUnique_example_boltzmann_fpdOT`.

## Source correspondence

- `Fully_Probabilistic_Design_for_Optimal_Transport.tex`,
  Section 3 (line 285) and Section 5 (, Eq. (12), lines 363–366,
  `arXiv:2212.13912v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13912

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Moment-Constrained Coupling Sets -/

/-- **Measure-level moment-constrained coupling set**: couplings `π` of `μ` and `ν` satisfying the
linear moment bound `∫⁻ z, χ z ∂π ≤ η`. -/
def momentConstraintSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) (χ : ΩS × ΩT → ℝ≥0∞) (η : ℝ≥0∞) :
    Set (Measure (ΩS × ΩT)) :=
  {π ∈ couplingSet μ ν | ∫⁻ z, χ z ∂π ≤ η}

/-- Definitional unfolding of `momentConstraintSet`. -/
theorem momentConstraintSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) (χ : ΩS × ΩT → ℝ≥0∞) (η : ℝ≥0∞) :
    momentConstraintSet μ ν χ η = {π ∈ couplingSet μ ν | ∫⁻ z, χ z ∂π ≤ η} := by
  rfl

/-- Membership characterization for `momentConstraintSet`. -/
@[simp, grind =]
theorem mem_momentConstraintSet_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} {χ : ΩS × ΩT → ℝ≥0∞} {η : ℝ≥0∞}
    {π : Measure (ΩS × ΩT)} :
    π ∈ momentConstraintSet μ ν χ η ↔ π ∈ couplingSet μ ν ∧ ∫⁻ z, χ z ∂π ≤ η :=
  Iff.rfl

/-- `momentConstraintSet μ ν χ η` refines `couplingSet μ ν`. -/
theorem momentConstraintSet_subset_couplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) (χ : ΩS × ΩT → ℝ≥0∞) (η : ℝ≥0∞) :
    momentConstraintSet μ ν χ η ⊆ couplingSet μ ν :=
  fun _ hπ ↦ (mem_momentConstraintSet_iff.1 hπ).1

/-- `momentConstraintSet μ ν χ η` is convex under `ℝ≥0`-convex combinations. -/
theorem convex_momentConstraintSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) (χ : ΩS × ΩT → ℝ≥0∞) (η : ℝ≥0∞) :
    Convex ℝ≥0 (momentConstraintSet μ ν χ η) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  rw [mem_momentConstraintSet_iff] at hπ₁ hπ₂ ⊢
  refine ⟨convex_couplingSet μ ν hπ₁.1 hπ₂.1 ha hb hab, ?_⟩
  rw [lintegral_add_measure, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
    lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  calc (a : ℝ≥0∞) * ∫⁻ z, χ z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, χ z ∂π₂
      ≤ (a : ℝ≥0∞) * η + (b : ℝ≥0∞) * η :=
        add_le_add (by gcongr; exact hπ₁.2) (by gcongr; exact hπ₂.2)
    _ = ((a : ℝ≥0∞) + b) * η := (add_mul _ _ _).symm
    _ = η := by rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- **Almost-everywhere density moment-constrained coupling set**: joint probability densities
`π ∈ aeDensityCouplingSet lamS lamT μ ν` such that `π * χ` is integrable and
`∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η`. -/
def aeDensityMomentConstraintSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ)
    (χ : ΩS × ΩT → ℝ) (η : ℝ) : Set (ΩS × ΩT → ℝ) :=
  {π ∈ aeDensityCouplingSet lamS lamT μ ν |
    Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) ∧
      ∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η}

/-- Definitional unfolding of `aeDensityMomentConstraintSet`. -/
theorem aeDensityMomentConstraintSet_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ)
    (χ : ΩS × ΩT → ℝ) (η : ℝ) :
    aeDensityMomentConstraintSet lamS lamT μ ν χ η =
      {π ∈ aeDensityCouplingSet lamS lamT μ ν |
        Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) ∧
          ∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η} := by
  rfl

/-- Membership characterization for `aeDensityMomentConstraintSet`. -/
@[simp, grind =]
theorem mem_aeDensityMomentConstraintSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {χ : ΩS × ΩT → ℝ} {η : ℝ} {π : ΩS × ΩT → ℝ} :
    π ∈ aeDensityMomentConstraintSet lamS lamT μ ν χ η ↔
      π ∈ aeDensityCouplingSet lamS lamT μ ν ∧
        Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) ∧
          ∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η :=
  Iff.rfl

/-- `aeDensityMomentConstraintSet` refines `aeDensityCouplingSet`. -/
theorem aeDensityMomentConstraintSet_subset_aeDensityCouplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ)
    (χ : ΩS × ΩT → ℝ) (η : ℝ) :
    aeDensityMomentConstraintSet lamS lamT μ ν χ η ⊆ aeDensityCouplingSet lamS lamT μ ν :=
  fun _ hπ ↦ (mem_aeDensityMomentConstraintSet_iff.1 hπ).1

/-- Under `s`-finiteness of `lamS` and `lamT`, `aeDensityMomentConstraintSet` is convex over `ℝ`. -/
theorem convex_aeDensityMomentConstraintSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) [SFinite lamS] [SFinite lamT]
    (μ : ΩS → ℝ) (ν : ΩT → ℝ) (χ : ΩS × ΩT → ℝ) (η : ℝ) :
    Convex ℝ (aeDensityMomentConstraintSet lamS lamT μ ν χ η) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  rw [mem_aeDensityMomentConstraintSet_iff] at hπ₁ hπ₂ ⊢
  obtain ⟨hc₁, hint₁, hle₁⟩ := hπ₁
  obtain ⟨hc₂, hint₂, hle₂⟩ := hπ₂
  rw [mem_aeDensityCouplingSet_iff] at hc₁ hc₂
  have hprob : InformationTheory.IsProbDensity (lamS.prod lamT) (a • π₁ + b • π₂) := by
    rw [InformationTheory.isProbDensity_iff]
    refine ⟨(hc₁.1.aemeasurable.const_smul a).add (hc₂.1.aemeasurable.const_smul b), ?_,
      (hc₁.1.integrable.smul a).add (hc₂.1.integrable.smul b), ?_⟩
    · filter_upwards [hc₁.1.ae_nonneg, hc₂.1.ae_nonneg] with z hz₁ hz₂
      exact add_nonneg (mul_nonneg ha hz₁) (mul_nonneg hb hz₂)
    · rw [Pi.add_def, integral_add (hc₁.1.integrable.smul a) (hc₂.1.integrable.smul b),
        Pi.smul_def, Pi.smul_def]
      simp_rw [smul_eq_mul, integral_const_mul, hc₁.1.integral_eq_one, hc₂.1.integral_eq_one,
        mul_one, hab]
  have hc_mix : a • π₁ + b • π₂ ∈ aeDensityCouplingSet lamS lamT μ ν := by
    rw [mem_aeDensityCouplingSet_iff]
    refine ⟨hprob, ?_, ?_⟩
    · filter_upwards [hc₁.2.1, hc₂.2.1, hc₁.1.integrable.prod_left_ae,
        hc₂.1.integrable.prod_left_ae] with y hy₁ hy₂ hi₁ hi₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul,
        integral_const_mul, hy₁, hy₂, ← add_mul, hab, one_mul]
    · filter_upwards [hc₁.2.2, hc₂.2.2, hc₁.1.integrable.prod_right_ae,
        hc₂.1.integrable.prod_right_ae] with x hx₁ hx₂ hi₁ hi₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul,
        integral_const_mul, hx₁, hx₂, ← add_mul, hab, one_mul]
  have hint_mix : Integrable (fun z ↦ (a • π₁ + b • π₂) z * χ z) (lamS.prod lamT) := by
    have heq : (fun z ↦ (a • π₁ + b • π₂) z * χ z) =
        fun z ↦ a * (π₁ z * χ z) + b * (π₂ z * χ z) := by
      ext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (hint₁.const_mul a).add (hint₂.const_mul b)
  refine ⟨hc_mix, hint_mix, ?_⟩
  have heq : (fun z ↦ (a • π₁ + b • π₂) z * χ z) =
      fun z ↦ a * (π₁ z * χ z) + b * (π₂ z * χ z) := by
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, integral_add (hint₁.const_mul a) (hint₂.const_mul b), integral_const_mul,
    integral_const_mul]
  calc a * ∫ z, π₁ z * χ z ∂lamS.prod lamT + b * ∫ z, π₂ z * χ z ∂lamS.prod lamT
      ≤ a * η + b * η := add_le_add (mul_le_mul_of_nonneg_left hle₁ ha)
          (mul_le_mul_of_nonneg_left hle₂ hb)
    _ = (a + b) * η := (add_mul a b η).symm
    _ = η := by rw [hab, one_mul]

/-- **Everywhere-marginal density moment-constrained coupling set**: joint probability densities in
`densityCouplingSet lamS lamT μ ν` satisfying `∫ π * χ d(lamS ⊗ lamT) ≤ η`. -/
def densityMomentConstraintSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ)
    (χ : ΩS × ΩT → ℝ) (η : ℝ) : Set (ΩS × ΩT → ℝ) :=
  {π ∈ densityCouplingSet lamS lamT μ ν |
    Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) ∧
      ∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η}

/-- Definitional unfolding of `densityMomentConstraintSet`. -/
theorem densityMomentConstraintSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ)
    (χ : ΩS × ΩT → ℝ) (η : ℝ) :
    densityMomentConstraintSet lamS lamT μ ν χ η =
      {π ∈ densityCouplingSet lamS lamT μ ν |
        Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) ∧
          ∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η} := by
  rfl

/-- Membership characterization for `densityMomentConstraintSet`. -/
@[simp, grind =]
theorem mem_densityMomentConstraintSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {χ : ΩS × ΩT → ℝ} {η : ℝ} {π : ΩS × ΩT → ℝ} :
    π ∈ densityMomentConstraintSet lamS lamT μ ν χ η ↔
      π ∈ densityCouplingSet lamS lamT μ ν ∧
        Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) ∧
          ∫ z, π z * χ z ∂(lamS.prod lamT) ≤ η :=
  Iff.rfl

/-- Every strict density moment-constrained plan belongs to `aeDensityMomentConstraintSet`. -/
theorem densityMomentConstraintSet_subset_aeDensityMomentConstraintSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ)
    (χ : ΩS × ΩT → ℝ) (η : ℝ) :
    densityMomentConstraintSet lamS lamT μ ν χ η ⊆
      aeDensityMomentConstraintSet lamS lamT μ ν χ η :=
  fun _ hπ ↦ ⟨densityCouplingSet_subset_aeDensityCouplingSet lamS lamT μ ν hπ.1, hπ.2⟩

/-- Measure-density equivalence for moment-constrained coupling sets under `σ`-finiteness and
nonnegativity of `χ ≥ 0` and `η ≥ 0`. -/
theorem densityMeasure_mem_momentConstraintSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SigmaFinite lamS] [SigmaFinite lamT]
    {π : ΩS × ΩT → ℝ} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {χ : ΩS × ΩT → ℝ} {η : ℝ}
    (hπ : InformationTheory.IsProbDensity (lamS.prod lamT) π)
    (hμ : InformationTheory.IsProbDensity lamS μ)
    (hν : InformationTheory.IsProbDensity lamT ν)
    (hχ_meas : Measurable χ) (hχ0 : ∀ z, 0 ≤ χ z) (hη : 0 ≤ η) :
    densityMeasure (lamS.prod lamT) π ∈
        momentConstraintSet (densityMeasure lamS μ) (densityMeasure lamT ν)
          (fun z ↦ ENNReal.ofReal (χ z)) (ENNReal.ofReal η) ↔
      π ∈ aeDensityMomentConstraintSet lamS lamT μ ν χ η := by
  rw [mem_momentConstraintSet_iff, isCoupling_densityMeasure_iff hπ hμ hν,
    mem_aeDensityMomentConstraintSet_iff,
    lintegral_densityMeasure_ofReal hπ.aemeasurable hπ.ae_nonneg χ]
  refine and_congr_right fun _ ↦ ?_
  have hprod_meas : AEStronglyMeasurable (fun z ↦ π z * χ z) (lamS.prod lamT) :=
    (hπ.aemeasurable.mul hχ_meas.aemeasurable).aestronglyMeasurable
  have hprod_nn : 0 ≤ᵐ[lamS.prod lamT] fun z ↦ π z * χ z :=
    hπ.ae_nonneg.mono fun z hz ↦ mul_nonneg hz (hχ0 z)
  constructor
  · intro hle
    have hlt_top : ∫⁻ z, ENNReal.ofReal (π z * χ z) ∂lamS.prod lamT < ⊤ :=
      hle.trans_lt ENNReal.ofReal_lt_top
    have hint : Integrable (fun z ↦ π z * χ z) (lamS.prod lamT) :=
      (lintegral_ofReal_ne_top_iff_integrable hprod_meas hprod_nn).1 hlt_top.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hint hprod_nn,
      ENNReal.ofReal_le_ofReal_iff hη] at hle
    exact ⟨hint, hle⟩
  · rintro ⟨hint, hle⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint hprod_nn]
    exact ENNReal.ofReal_le_ofReal hle

/-! ### FPD–OT Equivalence and Uniqueness on `momentConstraintSet` -/

/-- **FPD–OT equivalence on moment-constrained coupling sets**: FPD with ideal design
`extendedGibbsMeasure φ c ε` over `momentConstraintSet μ ν χ η` coincides with reference-regularised
OT over `momentConstraintSet μ ν χ η`. -/
theorem fpdMinimizerSet_extendedGibbsMeasure_momentConstraintSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {χ : ΩS × ΩT → ℝ≥0∞} {η : ℝ≥0∞}
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (extendedGibbsMeasure φ c ε) (momentConstraintSet μ ν χ η) =
      regOTMinimizerSet (fun z ↦ ENNReal.ofReal (c z)) ε φ (momentConstraintSet μ ν χ η) :=
  fpdMinimizerSet_extendedGibbsMeasure_eq
    (fun _ hγ ↦ (mem_couplingSet_iff.1 (mem_momentConstraintSet_iff.1 hγ).1).isProbabilityMeasure)
    hc_meas hc hε

/-- **Boltzmann specialization on moment-constrained coupling sets**: on a nonzero finite reference
space, FPD with `boltzmannMeasure lam c ε` over `momentConstraintSet μ ν χ η` coincides with
Boltzmann–Shannon entropy-regularised OT. -/
theorem fpdMinimizerSet_boltzmannMeasure_momentConstraintSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {χ : ΩS × ΩT → ℝ≥0∞} {η : ℝ≥0∞}
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (boltzmannMeasure lam c ε) (momentConstraintSet μ ν χ η) =
      boltzmannRegOTMinimizerSet lam (fun z ↦ ENNReal.ofReal (c z)) ε
        (momentConstraintSet μ ν χ η) :=
  fpdMinimizerSet_boltzmannMeasure_eq h0 htop
    (fun _ hγ ↦ (mem_couplingSet_iff.1 (mem_momentConstraintSet_iff.1 hγ).1).isProbabilityMeasure)
    hc_meas hc hε

/-- **Density-level FPD–OT equivalence on `densityMomentConstraintSet`**. -/
theorem densityFPDMinimizerSet_extendedGibbsDensity_momentConstraintSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {χ : ΩS × ΩT → ℝ} {η : ℝ}
    {c φ : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂(lamS.prod lamT) = 1)
    (hacK : ∀ σ ∈ densityMomentConstraintSet lamS lamT μ ν χ η,
      densityMeasure (lamS.prod lamT) σ ≪ densityMeasure (lamS.prod lamT) φ)
    (hintcK : ∀ σ ∈ densityMomentConstraintSet lamS lamT μ ν χ η,
      Integrable (fun z ↦ c z * σ z) (lamS.prod lamT))
    (hintKLK : ∀ σ ∈ densityMomentConstraintSet lamS lamT μ ν χ η,
      Integrable (fun z ↦ σ z * Real.log (σ z / φ z)) (lamS.prod lamT)) :
    densityFPDMinimizerSet (lamS.prod lamT)
        (extendedGibbsDensity (lamS.prod lamT) c φ ε)
        (densityMomentConstraintSet lamS lamT μ ν χ η) =
      densityRegOTMinimizerSet (lamS.prod lamT) c ε φ
        (densityMomentConstraintSet lamS lamT μ ν χ η) :=
  densityFPDMinimizerSet_extendedGibbsDensity_eq hc_meas hc hε hφ_meas hφ0 hφ1
    (fun _ hσ ↦ (mem_densityCouplingSet_iff.1 (mem_densityMomentConstraintSet_iff.1 hσ).1).1)
    hacK hintcK hintKLK

/-- **Uniqueness of FPD minimizers on `momentConstraintSet`**: whenever at least one moment-feasible
coupling has finite KL divergence against `πI`, `fpdMinimizerSet πI (momentConstraintSet μ ν χ η)`
is a subsingleton. -/
theorem subsingleton_fpdMinimizerSet_momentConstraintSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {πI : Measure (ΩS × ΩT)} [IsFiniteMeasure πI]
    {χ : ΩS × ΩT → ℝ≥0∞} {η : ℝ≥0∞}
    (hfin : ∃ γ ∈ momentConstraintSet μ ν χ η, fpdObj πI γ ≠ ⊤) :
    (fpdMinimizerSet πI (momentConstraintSet μ ν χ η)).Subsingleton :=
  subsingleton_fpdMinimizerSet (convex_momentConstraintSet μ ν χ η)
    (fun _ hγ ↦ (mem_couplingSet_iff.1 (mem_momentConstraintSet_iff.1 hγ).1).isProbabilityMeasure)
    hfin

/-- **Uniqueness of regularised OT minimizers on `momentConstraintSet`** when `0 < ε`. -/
theorem subsingleton_regOTMinimizerSet_momentConstraintSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {φ : Measure (ΩS × ΩT)} [IsFiniteMeasure φ]
    {c χ : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {η : ℝ≥0∞}
    (hε : 0 < ε)
    (hfin : ∃ γ ∈ momentConstraintSet μ ν χ η, regOTObj c ε φ γ ≠ ⊤) :
    (regOTMinimizerSet c ε φ (momentConstraintSet μ ν χ η)).Subsingleton :=
  subsingleton_regOTMinimizerSet (convex_momentConstraintSet μ ν χ η)
    (fun _ hγ ↦ (mem_couplingSet_iff.1 (mem_momentConstraintSet_iff.1 hγ).1).isProbabilityMeasure)
    hε hfin

/-! ### Non-Degenerate `Bool × Bool` Realization & Joint Non-Vacuity -/

private lemma count_prod_count_bool :
    (Measure.count : Measure Bool).prod (Measure.count : Measure Bool) = Measure.count := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.count_apply (hs.prod ht), Measure.count_apply hs, Measure.count_apply ht,
    Set.encard_prod, ENat.toENNReal_mul]

private lemma integral_prod_count_bool (f : Bool × Bool → ℝ) :
    ∫ z, f z ∂((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) =
      f (false, false) + f (false, true) + f (true, false) + f (true, true) := by
  rw [count_prod_count_bool, integral_count]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f false + f true := by
  rw [integral_count, Fintype.sum_bool]
  ring

/-- Non-uniform marginal probability density `(1/3, 2/3)` on `Bool` with respect to counting
measure. -/
def exampleMarginalDensity : Bool → ℝ
  | false => 1 / 3
  | true => 2 / 3

/-- Diagonal joint probability density coupling `exampleMarginalDensity` with itself. -/
def exampleDiagDensity : Bool × Bool → ℝ
  | (false, false) => 1 / 3
  | (true, true) => 2 / 3
  | _ => 0

/-- Independent product probability density of `exampleMarginalDensity` with itself. -/
def exampleProdDensity : Bool × Bool → ℝ :=
  fun z ↦ exampleMarginalDensity z.1 * exampleMarginalDensity z.2

/-- Strict off-diagonal cost / moment potential `χ(x, y) = c(x, y) = 1` if `x ≠ y` and `0` if
`x = y`. -/
def exampleCost : Bool × Bool → ℝ
  | (false, false) => 0
  | (true, true) => 0
  | _ => 1

/-- `exampleMarginalDensity` is a probability density with respect to counting measure on `Bool`. -/
theorem isProbDensity_exampleMarginalDensity :
    InformationTheory.IsProbDensity Measure.count exampleMarginalDensity := by
  rw [InformationTheory.isProbDensity_iff]
  refine ⟨(measurable_of_countable _).aemeasurable, ae_of_all _ fun b ↦ ?_,
    Integrable.of_finite, ?_⟩
  · cases b <;> norm_num [exampleMarginalDensity]
  · rw [integral_count_bool]
    norm_num [exampleMarginalDensity]

/-- `exampleDiagDensity` belongs to `densityMomentConstraintSet` with moment threshold `η = 1 / 6`,
demonstrating non-emptiness of `Π_K`. -/
theorem exampleDiag_mem_densityMomentConstraintSet :
    exampleDiagDensity ∈ densityMomentConstraintSet
      Measure.count Measure.count exampleMarginalDensity exampleMarginalDensity
      exampleCost (1 / 6) := by
  have hfin : IsFiniteMeasure
      ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) := by
    rw [count_prod_count_bool]
    infer_instance
  rw [mem_densityMomentConstraintSet_iff, mem_densityCouplingSet_iff,
    InformationTheory.isProbDensity_iff]
  refine ⟨⟨⟨(measurable_of_countable _).aemeasurable, ae_of_all _ fun z ↦ ?_,
      Integrable.of_finite, ?_⟩, fun y ↦ ?_, fun x ↦ ?_⟩, Integrable.of_finite, ?_⟩
  · rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleDiagDensity]
  · rw [integral_prod_count_bool]
    norm_num [exampleDiagDensity]
  · cases y <;> rw [integral_count_bool] <;> norm_num [exampleDiagDensity, exampleMarginalDensity]
  · cases x <;> rw [integral_count_bool] <;> norm_num [exampleDiagDensity, exampleMarginalDensity]
  · rw [integral_prod_count_bool]
    norm_num [exampleDiagDensity, exampleCost]

/-- `exampleProdDensity` lies in `densityCouplingSet` yet violates the moment bound `η = 1 / 6`
(since its off-diagonal mass is `4 / 9 > 1 / 6`), proving that `Π_K` strictly refines `Π(μ, ν)`. -/
theorem exampleProd_not_mem_densityMomentConstraintSet :
    exampleProdDensity ∈ densityCouplingSet
        Measure.count Measure.count exampleMarginalDensity exampleMarginalDensity ∧
      exampleProdDensity ∉ densityMomentConstraintSet
        Measure.count Measure.count exampleMarginalDensity exampleMarginalDensity
        exampleCost (1 / 6) := by
  refine ⟨prod_mem_densityCouplingSet
    isProbDensity_exampleMarginalDensity isProbDensity_exampleMarginalDensity, ?_⟩
  rw [mem_densityMomentConstraintSet_iff]
  rintro ⟨_, _, hle⟩
  rw [integral_prod_count_bool] at hle
  norm_num [exampleProdDensity, exampleMarginalDensity, exampleCost] at hle

/-- **FPD premise check (`π^I ∉ Π(μ, ν)`)**: for `ε = 1` and reference density
`exampleProdDensity`, the extended Gibbs ideal density `π^I` does **not** have marginal
`exampleMarginalDensity`, hence lies outside `densityCouplingSet` (and
`densityMomentConstraintSet`). -/
theorem exampleExtendedGibbsDensity_not_mem_densityCouplingSet :
    extendedGibbsDensity (Measure.count.prod Measure.count) exampleCost exampleProdDensity 1 ∉
      densityCouplingSet Measure.count Measure.count
        exampleMarginalDensity exampleMarginalDensity := by
  rw [mem_densityCouplingSet_iff]
  rintro ⟨_, _, hfst⟩
  have hfalse := hfst false
  rw [integral_count_bool] at hfalse
  simp only [extendedGibbsDensity_apply, densityGibbsNormConst_def, integral_prod_count_bool,
    gibbsKernel_apply, exampleCost, exampleProdDensity, exampleMarginalDensity] at hfalse
  norm_num at hfalse
  have hexp_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hdenom : 0 < 1 / 9 + Real.exp (-1) * (2 / 9) + Real.exp (-1) * (2 / 9) + 4 / 9 := by
    linarith
  field_simp [hdenom.ne'] at hfalse
  linarith

/-- Measure-level counterpart: the extended Gibbs ideal measure on `Bool × Bool` does **not**
belong to `couplingSet` (nor to `momentConstraintSet`), confirming `π^I ∉ Π_K` on genuine
measures. -/
theorem exampleExtendedGibbsMeasure_not_mem_couplingSet :
    let lam := (Measure.count : Measure Bool).prod (Measure.count : Measure Bool)
    let μ := densityMeasure Measure.count exampleMarginalDensity
    let φ := densityMeasure lam exampleProdDensity
    extendedGibbsMeasure φ exampleCost 1 ∉ couplingSet μ μ := by
  intro lam μ φ hmem
  have hprob_marg := isProbDensity_exampleMarginalDensity
  have hprob_prod : InformationTheory.IsProbDensity lam exampleProdDensity :=
    (mem_densityCouplingSet_iff.1 (prod_mem_densityCouplingSet hprob_marg hprob_marg)).1
  have hprob_gibbs := isProbDensity_extendedGibbsDensity
    (ν := lam) (c := exampleCost) (φ := exampleProdDensity) (ε := 1)
    (measurable_of_countable _)
    (fun z ↦ by rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleCost])
    zero_lt_one
    (measurable_of_countable _)
    (fun z ↦ by rcases z with ⟨_ | _, _ | _⟩ <;>
      norm_num [exampleProdDensity, exampleMarginalDensity])
    hprob_prod.integral_eq_one
  have heq : extendedGibbsMeasure φ exampleCost 1 =
      densityMeasure lam (extendedGibbsDensity lam exampleCost exampleProdDensity 1) := by
    dsimp only [φ]
    rw [densityMeasure_def, densityMeasure_def]
    exact extendedGibbsMeasure_withDensity_eq (measurable_of_countable _)
      (measurable_of_countable _)
      (fun z ↦ by rcases z with ⟨_ | _, _ | _⟩ <;>
        norm_num [exampleProdDensity, exampleMarginalDensity])
  rw [heq, isCoupling_densityMeasure_iff hprob_gibbs hprob_marg hprob_marg,
    mem_aeDensityCouplingSet_iff] at hmem
  have hfst_all : ∀ x : Bool,
      ∫ y, extendedGibbsDensity lam exampleCost exampleProdDensity 1 (x, y) ∂Measure.count =
        exampleMarginalDensity x := by
    intro x
    by_contra hne
    have hnull : (Measure.count : Measure Bool) {x} = 0 := by
      refine measure_mono_null (fun b hb ↦ ?_) (ae_iff.1 hmem.2.2)
      rw [mem_singleton_iff.1 hb]
      exact hne
    simp at hnull
  have hsnd_all : ∀ y : Bool,
      ∫ x, extendedGibbsDensity lam exampleCost exampleProdDensity 1 (x, y) ∂Measure.count =
        exampleMarginalDensity y := by
    intro y
    by_contra hne
    have hnull : (Measure.count : Measure Bool) {y} = 0 := by
      refine measure_mono_null (fun b hb ↦ ?_) (ae_iff.1 hmem.2.1)
      rw [mem_singleton_iff.1 hb]
      exact hne
    simp at hnull
  exact exampleExtendedGibbsDensity_not_mem_densityCouplingSet
    (mem_densityCouplingSet_iff.2 ⟨hprob_gibbs, hsnd_all, hfst_all⟩)

private def exampleParamDensity (t : ℝ) : Bool × Bool → ℝ
  | (false, false) => 1 / 3 - t
  | (false, true) => t
  | (true, false) => t
  | (true, true) => 2 / 3 - t

private lemma continuous_exampleParamDensity (z : Bool × Bool) :
    Continuous fun t : ℝ ↦ exampleParamDensity t z := by
  rcases z with ⟨_ | _, _ | _⟩ <;> simp only [exampleParamDensity] <;> fun_prop

private lemma exampleParamDensity_mem_densityMomentConstraintSet {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 12)) :
    exampleParamDensity t ∈ densityMomentConstraintSet
      Measure.count Measure.count exampleMarginalDensity exampleMarginalDensity
      exampleCost (1 / 6) := by
  have hfin : IsFiniteMeasure
      ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) := by
    rw [count_prod_count_bool]
    infer_instance
  rcases ht with ⟨ht0, ht1⟩
  rw [mem_densityMomentConstraintSet_iff, mem_densityCouplingSet_iff,
    InformationTheory.isProbDensity_iff]
  refine ⟨⟨⟨(measurable_of_countable _).aemeasurable, ae_of_all _ fun z ↦ ?_,
      Integrable.of_finite, ?_⟩, fun y ↦ ?_, fun x ↦ ?_⟩, Integrable.of_finite, ?_⟩
  · rcases z with ⟨_ | _, _ | _⟩ <;> simp only [exampleParamDensity] <;> linarith
  · rw [integral_prod_count_bool]
    simp only [exampleParamDensity]
    ring
  · cases y <;> rw [integral_count_bool] <;>
      simp only [exampleParamDensity, exampleMarginalDensity] <;> ring
  · cases x <;> rw [integral_count_bool] <;>
      simp only [exampleParamDensity, exampleMarginalDensity] <;> ring
  · rw [integral_prod_count_bool]
    simp only [exampleParamDensity, exampleCost]
    linarith

private lemma densityMeasure_count_singleton_bool (p : Bool → ℝ) (b : Bool) :
    densityMeasure Measure.count p {b} = ENNReal.ofReal (p b) := by
  rw [densityMeasure_apply _ _ (measurableSet_singleton b), lintegral_singleton,
    Measure.count_singleton, mul_one]

private lemma densityMeasure_prod_count_singleton_bool (p : Bool × Bool → ℝ) (z : Bool × Bool) :
    densityMeasure ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)) p {z} =
      ENNReal.ofReal (p z) := by
  rw [count_prod_count_bool, densityMeasure_apply _ _ (measurableSet_singleton z),
    lintegral_singleton, Measure.count_singleton, mul_one]

private lemma eq_exampleParamDensity_of_mem_momentConstraintSet
    {γ : Measure (Bool × Bool)}
    (hγ : γ ∈ momentConstraintSet
      (densityMeasure Measure.count exampleMarginalDensity)
      (densityMeasure Measure.count exampleMarginalDensity)
      (fun z ↦ ENNReal.ofReal (exampleCost z))
      (ENNReal.ofReal (1 / 6))) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 / 12),
      γ = densityMeasure ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool))
        (exampleParamDensity t) := by
  obtain ⟨hcoup, hmom⟩ := mem_momentConstraintSet_iff.1 hγ
  rw [mem_couplingSet_iff] at hcoup
  have hμ_prob : IsProbabilityMeasure (densityMeasure Measure.count exampleMarginalDensity) :=
    isProbabilityMeasure_densityMeasure isProbDensity_exampleMarginalDensity
  have hγ_prob : IsProbabilityMeasure γ := hcoup.isProbabilityMeasure
  have hfst_f : γ (Prod.fst ⁻¹' {false}) = ENNReal.ofReal (1 / 3) := by
    have h1 := congrArg (fun m : Measure Bool ↦ m {false}) hcoup.fst_eq
    rw [Measure.fst_apply (measurableSet_singleton false),
      densityMeasure_count_singleton_bool] at h1
    simpa [exampleMarginalDensity] using h1
  have hfst_t : γ (Prod.fst ⁻¹' {true}) = ENNReal.ofReal (2 / 3) := by
    have h1 := congrArg (fun m : Measure Bool ↦ m {true}) hcoup.fst_eq
    rw [Measure.fst_apply (measurableSet_singleton true),
      densityMeasure_count_singleton_bool] at h1
    simpa [exampleMarginalDensity] using h1
  have hsnd_f : γ (Prod.snd ⁻¹' {false}) = ENNReal.ofReal (1 / 3) := by
    have h1 := congrArg (fun m : Measure Bool ↦ m {false}) hcoup.snd_eq
    rw [Measure.snd_apply (measurableSet_singleton false),
      densityMeasure_count_singleton_bool] at h1
    simpa [exampleMarginalDensity] using h1
  have hf_split : (Prod.fst ⁻¹' ({false} : Set Bool) : Set (Bool × Bool)) =
      {(false, false)} ∪ {(false, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have ht_split : (Prod.fst ⁻¹' ({true} : Set Bool) : Set (Bool × Bool)) =
      {(true, false)} ∪ {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hsf_split : (Prod.snd ⁻¹' ({false} : Set Bool) : Set (Bool × Bool)) =
      {(false, false)} ∪ {(true, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hrow_f : γ {(false, false)} + γ {(false, true)} = ENNReal.ofReal (1 / 3) := by
    rw [← measure_union (by simp) (measurableSet_singleton _), ← hf_split, hfst_f]
  have hrow_t : γ {(true, false)} + γ {(true, true)} = ENNReal.ofReal (2 / 3) := by
    rw [← measure_union (by simp) (measurableSet_singleton _), ← ht_split, hfst_t]
  have hcol_f : γ {(false, false)} + γ {(true, false)} = ENNReal.ofReal (1 / 3) := by
    rw [← measure_union (by simp) (measurableSet_singleton _), ← hsf_split, hsnd_f]
  have hcost_sum : γ {(false, true)} + γ {(true, false)} ≤ ENNReal.ofReal (1 / 6) := by
    rw [lintegral_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool] at hmom
    simpa [exampleCost, add_comm] using hmom
  have hrow_f_real : γ.real {(false, false)} + γ.real {(false, true)} = 1 / 3 := by
    have h := congrArg ENNReal.toReal hrow_f
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by norm_num)] at h
  have hrow_t_real : γ.real {(true, false)} + γ.real {(true, true)} = 2 / 3 := by
    have h := congrArg ENNReal.toReal hrow_t
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by norm_num)] at h
  have hcol_f_real : γ.real {(false, false)} + γ.real {(true, false)} = 1 / 3 := by
    have h := congrArg ENNReal.toReal hcol_f
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by norm_num)] at h
  have hcost_real : γ.real {(false, true)} + γ.real {(true, false)} ≤ 1 / 6 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost_sum
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_ofReal (by norm_num)] at h
  set t := γ.real {(false, true)}
  have ht0 : 0 ≤ t := measureReal_nonneg
  have htf : γ.real {(true, false)} = t := by linarith
  have ht1 : t ≤ 1 / 12 := by linarith
  have hff : γ.real {(false, false)} = 1 / 3 - t := by linarith
  have htt : γ.real {(true, true)} = 2 / 3 - t := by linarith
  refine ⟨t, ⟨ht0, ht1⟩, Measure.ext_of_singleton fun z ↦ ?_⟩
  rw [densityMeasure_prod_count_singleton_bool, ← ENNReal.ofReal_toReal (measure_ne_top γ {z}),
    ← MeasureTheory.measureReal_def]
  rcases z with ⟨_ | _, _ | _⟩
  · simp [exampleParamDensity, hff]
  · simp [exampleParamDensity, t]
  · simp [exampleParamDensity, htf]
  · simp [exampleParamDensity, htt]

/-- **Joint intended-domain non-vacuity and existence-uniqueness check**: on
`(Bool × Bool, Measure.count)` with non-uniform marginals `(1/3, 2/3)`, off-diagonal cost and
moment constraint `η = 1 / 6`, the moment-constrained coupling set `Π_K` is nonempty, strictly
smaller than `couplingSet μ μ`, excludes `π^I`, has FPD minimizer set equal to the regularised OT
minimizer set, and admits a unique moment-constrained FPD–OT minimizer (`∃!`). -/
theorem existsUnique_example_momentConstrained_fpdOT :
    let lam := (Measure.count : Measure Bool).prod (Measure.count : Measure Bool)
    let μ := densityMeasure Measure.count exampleMarginalDensity
    let φ := densityMeasure lam exampleProdDensity
    let K := momentConstraintSet μ μ (fun z ↦ ENNReal.ofReal (exampleCost z))
      (ENNReal.ofReal (1 / 6))
    K.Nonempty ∧
      (∃ γ ∈ couplingSet μ μ, γ ∉ K) ∧
      extendedGibbsMeasure φ exampleCost 1 ∉ K ∧
      fpdMinimizerSet (extendedGibbsMeasure φ exampleCost 1) K =
        regOTMinimizerSet (fun z ↦ ENNReal.ofReal (exampleCost z)) 1 φ K ∧
      (∃! π, π ∈ fpdMinimizerSet (extendedGibbsMeasure φ exampleCost 1) K) := by
  intro lam μ φ K
  have hprob_marg := isProbDensity_exampleMarginalDensity
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hprob_marg
  have hprob_prod : InformationTheory.IsProbDensity lam exampleProdDensity :=
    (mem_densityCouplingSet_iff.1 (prod_mem_densityCouplingSet hprob_marg hprob_marg)).1
  have hφ_prob : IsProbabilityMeasure φ := isProbabilityMeasure_densityMeasure hprob_prod
  have hc_meas : Measurable exampleCost := measurable_of_countable _
  have hc_nn : ∀ z, 0 ≤ exampleCost z := fun z ↦ by
    rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleCost]
  have hφ_meas : Measurable exampleProdDensity := measurable_of_countable _
  have hφ_nn : ∀ z, 0 ≤ exampleProdDensity z := fun z ↦ by
    rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleProdDensity, exampleMarginalDensity]
  have hφ_pos : ∀ z, 0 < exampleProdDensity z := fun z ↦ by
    rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleProdDensity, exampleMarginalDensity]
  have hdiag_ae : exampleDiagDensity ∈
      aeDensityMomentConstraintSet Measure.count Measure.count
        exampleMarginalDensity exampleMarginalDensity exampleCost (1 / 6) :=
    densityMomentConstraintSet_subset_aeDensityMomentConstraintSet _ _ _ _ _ _
      exampleDiag_mem_densityMomentConstraintSet
  have hdiag_prob : InformationTheory.IsProbDensity lam exampleDiagDensity :=
    (mem_aeDensityCouplingSet_iff.1 (mem_aeDensityMomentConstraintSet_iff.1 hdiag_ae).1).1
  have hdiag_K : densityMeasure lam exampleDiagDensity ∈ K :=
    (densityMeasure_mem_momentConstraintSet_iff hdiag_prob hprob_marg hprob_marg
      hc_meas hc_nn (by norm_num)).2 hdiag_ae
  have hprod_coup : densityMeasure lam exampleProdDensity ∈ couplingSet μ μ :=
    densityMeasure_mem_couplingSet_of_mem_densityCouplingSet
      exampleProd_not_mem_densityMomentConstraintSet.1
  have hprod_not_K : densityMeasure lam exampleProdDensity ∉ K := by
    intro hmem
    have hae := (densityMeasure_mem_momentConstraintSet_iff hprob_prod hprob_marg hprob_marg
      hc_meas hc_nn (by norm_num)).1 hmem
    exact exampleProd_not_mem_densityMomentConstraintSet.2
      (mem_densityMomentConstraintSet_iff.2
        ⟨exampleProd_not_mem_densityMomentConstraintSet.1,
          (mem_aeDensityMomentConstraintSet_iff.1 hae).2⟩)
  have hgibbs_not_K : extendedGibbsMeasure φ exampleCost 1 ∉ K :=
    fun h ↦ exampleExtendedGibbsMeasure_not_mem_couplingSet
      (momentConstraintSet_subset_couplingSet _ _ _ _ h)
  have heq := fpdMinimizerSet_extendedGibbsMeasure_momentConstraintSet_eq
    (μ := μ) (ν := μ) (φ := φ) (χ := fun z ↦ ENNReal.ofReal (exampleCost z))
    (η := ENNReal.ofReal (1 / 6)) (ε := 1) hc_meas hc_nn zero_lt_one
  have hG_prob : IsProbabilityMeasure (extendedGibbsMeasure φ exampleCost 1) :=
    isProbabilityMeasure_extendedGibbsMeasure (φ := φ) hc_meas hc_nn zero_lt_one
  have hfin_lam : IsFiniteMeasure lam := by
    dsimp only [lam]
    rw [count_prod_count_bool]
    infer_instance
  set q := extendedGibbsDensity lam exampleCost exampleProdDensity 1
  have hq_prob : InformationTheory.IsProbDensity lam q :=
    isProbDensity_extendedGibbsDensity hc_meas hc_nn zero_lt_one hφ_meas hφ_nn
      hprob_prod.integral_eq_one
  have hq_pos : ∀ z, 0 < q z := fun z ↦
    extendedGibbsDensity_pos_of_pos hc_meas hc_nn zero_lt_one hφ_meas hφ_nn
      hprob_prod.integral_eq_one (hφ_pos z)
  have hG_eq : extendedGibbsMeasure φ exampleCost 1 = densityMeasure lam q := by
    dsimp only [φ, q]
    rw [densityMeasure_def, densityMeasure_def]
    exact extendedGibbsMeasure_withDensity_eq hc_meas hφ_meas hφ_nn
  have hparam_K : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (1 / 12) →
      densityMeasure lam (exampleParamDensity t) ∈ K ∧
        fpdObj (extendedGibbsMeasure φ exampleCost 1)
          (densityMeasure lam (exampleParamDensity t)) =
            ENNReal.ofReal (densityFPDObj lam q (exampleParamDensity t)) := by
    intro t ht
    have hmem_d := exampleParamDensity_mem_densityMomentConstraintSet ht
    have hae := densityMomentConstraintSet_subset_aeDensityMomentConstraintSet _ _ _ _ _ _ hmem_d
    have hp_prob : InformationTheory.IsProbDensity lam (exampleParamDensity t) :=
      (mem_aeDensityCouplingSet_iff.1 (mem_aeDensityMomentConstraintSet_iff.1 hae).1).1
    have hp_K : densityMeasure lam (exampleParamDensity t) ∈ K :=
      (densityMeasure_mem_momentConstraintSet_iff hp_prob hprob_marg hprob_marg
        hc_meas hc_nn (by norm_num)).2 hae
    have hac : densityMeasure lam (exampleParamDensity t) ≪ densityMeasure lam q :=
      densityMeasure_absolutelyContinuous_of_pos hp_prob.aemeasurable hq_prob.aemeasurable
        (ae_of_all _ hq_pos)
    have hkl : fpdObj (extendedGibbsMeasure φ exampleCost 1)
        (densityMeasure lam (exampleParamDensity t)) =
          ENNReal.ofReal (densityFPDObj lam q (exampleParamDensity t)) := by
      rw [hG_eq, fpdObj_def, ← extDensityKL_def,
        extDensityKL_eq_ofReal_densityKL hp_prob hq_prob hac Integrable.of_finite,
        densityKL_def, ← densityFPDObj_def]
    exact ⟨hp_K, hkl⟩
  have hcont_term : ∀ z : Bool × Bool,
      Continuous fun t : ℝ ↦
        exampleParamDensity t z * Real.log (exampleParamDensity t z / q z) := by
    intro z
    have hq0 : q z ≠ 0 := (hq_pos z).ne'
    have hrewrite : (fun t : ℝ ↦
        exampleParamDensity t z * Real.log (exampleParamDensity t z / q z)) =
        fun t : ℝ ↦ q z * ((exampleParamDensity t z / q z) *
          Real.log (exampleParamDensity t z / q z)) := by
      ext t
      field_simp [hq0]
    rw [hrewrite]
    exact continuous_const.mul
      (Real.Continuous.mul_log ((continuous_exampleParamDensity z).div_const (q z)))
  have hcont_obj : Continuous fun t : ℝ ↦ densityFPDObj lam q (exampleParamDensity t) := by
    have hsum : (fun t : ℝ ↦ densityFPDObj lam q (exampleParamDensity t)) = fun t ↦
        (exampleParamDensity t (false, false) *
            Real.log (exampleParamDensity t (false, false) / q (false, false))) +
          (exampleParamDensity t (false, true) *
            Real.log (exampleParamDensity t (false, true) / q (false, true))) +
          (exampleParamDensity t (true, false) *
            Real.log (exampleParamDensity t (true, false) / q (true, false))) +
          (exampleParamDensity t (true, true) *
            Real.log (exampleParamDensity t (true, true) / q (true, true))) := by
      ext t
      rw [densityFPDObj_def, InformationTheory.densityKLDiv_def]
      exact integral_prod_count_bool _
    rw [hsum]
    exact (((hcont_term (false, false)).add (hcont_term (false, true))).add
      (hcont_term (true, false))).add (hcont_term (true, true))
  have hIcc_ne : (Set.Icc (0 : ℝ) (1 / 12)).Nonempty :=
    Set.nonempty_Icc.2 (by norm_num)
  obtain ⟨t₀, ht₀, hmin_t₀⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcont_obj.continuousOn
  set π₀ := densityMeasure lam (exampleParamDensity t₀)
  have hπ₀_min : π₀ ∈ fpdMinimizerSet (extendedGibbsMeasure φ exampleCost 1) K := by
    rw [mem_fpdMinimizerSet_iff, isFPDMinimizer_iff]
    refine ⟨(hparam_K ht₀).1, fun γ hγ ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := eq_exampleParamDensity_of_mem_momentConstraintSet hγ
    rw [(hparam_K ht₀).2, (hparam_K ht).2]
    exact ENNReal.ofReal_le_ofReal (hmin_t₀ ht)
  have hfin_π₀ : fpdObj (extendedGibbsMeasure φ exampleCost 1) π₀ ≠ ⊤ := by
    rw [(hparam_K ht₀).2]
    exact ENNReal.ofReal_ne_top
  have hsub := subsingleton_fpdMinimizerSet_momentConstraintSet ⟨π₀, (hparam_K ht₀).1, hfin_π₀⟩
  exact ⟨⟨_, hdiag_K⟩, ⟨_, hprod_coup, hprod_not_K⟩, hgibbs_not_K, heq,
    ⟨π₀, hπ₀_min, fun σ hσ ↦ hsub hσ hπ₀_min⟩⟩

/-- **Boltzmann specialization non-vacuity and existence-uniqueness witness**: on
`(Bool × Bool, Measure.count)` with non-uniform marginals `(1/3, 2/3)`, off-diagonal cost, and
unit regularization parameter, the Boltzmann ideal measure `π^I` lies outside `couplingSet μ μ`,
the measure- and density-level FPD minimizer sets coincide with the Boltzmann–Shannon
entropy-regularised OT minimizer sets, and a unique Boltzmann FPD–OT minimizer exists (`∃!`). -/
theorem existsUnique_example_boltzmann_fpdOT :
    let lam := (Measure.count : Measure Bool).prod (Measure.count : Measure Bool)
    let μ := densityMeasure Measure.count exampleMarginalDensity
    let K := couplingSet μ μ
    let Kd := densityCouplingSet Measure.count Measure.count
      exampleMarginalDensity exampleMarginalDensity
    boltzmannMeasure lam exampleCost 1 ∉ K ∧
      fpdMinimizerSet (boltzmannMeasure lam exampleCost 1) K =
        boltzmannRegOTMinimizerSet lam (fun z ↦ ENNReal.ofReal (exampleCost z)) 1 K ∧
      densityFPDMinimizerSet lam (boltzmannDensity lam exampleCost 1) Kd =
        densityBoltzmannRegOTMinimizerSet lam exampleCost 1 Kd ∧
      (∃! π, π ∈ fpdMinimizerSet (boltzmannMeasure lam exampleCost 1) K) := by
  intro lam μ K Kd
  have hprob_marg := isProbDensity_exampleMarginalDensity
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hprob_marg
  have hc_meas : Measurable exampleCost := measurable_of_countable _
  have hc_nn : ∀ z, 0 ≤ exampleCost z := fun z ↦ by
    rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleCost]
  have hlam_eq : lam = Measure.count := count_prod_count_bool
  have hfin_lam : IsFiniteMeasure lam := by
    rw [hlam_eq]
    infer_instance
  have h0 : lam Set.univ ≠ 0 := by
    rw [hlam_eq]
    simp
  have htop : lam Set.univ ≠ ⊤ := measure_ne_top lam Set.univ
  have hnot_mem : boltzmannMeasure lam exampleCost 1 ∉ K := by
    intro hmem
    rw [mem_couplingSet_iff] at hmem
    have h1 := congrArg (fun m : Measure Bool ↦ m {false}) hmem.fst_eq
    rw [Measure.fst_apply (measurableSet_singleton false),
      densityMeasure_count_singleton_bool] at h1
    have hf_split : (Prod.fst ⁻¹' ({false} : Set Bool) : Set (Bool × Bool)) =
        {(false, false)} ∪ {(false, true)} := by
      ext ⟨a, b⟩
      cases a <;> cases b <;> simp
    have hbm_eq : boltzmannMeasure lam exampleCost 1 =
        densityMeasure lam (boltzmannDensity lam exampleCost 1) :=
      boltzmannMeasure_eq_densityMeasure h0 htop hc_meas
    rw [hbm_eq, hf_split, measure_union (by simp) (measurableSet_singleton _),
      densityMeasure_prod_count_singleton_bool, densityMeasure_prod_count_singleton_bool] at h1
    have hnorm : boltzmannNormConst lam exampleCost 1 = 2 * (1 + Real.exp (-1)) := by
      rw [boltzmannNormConst_def]
      simp_rw [gibbsKernel_apply]
      rw [integral_prod_count_bool]
      simp only [exampleCost]
      norm_num
      ring
    have hpos_denom : 0 < 1 + Real.exp (-1) := by positivity
    have hbd_nn : ∀ z, 0 ≤ boltzmannDensity lam exampleCost 1 z := fun z ↦ by
      rw [boltzmannDensity_apply, gibbsKernel_apply, hnorm]
      positivity
    have hsum : boltzmannDensity lam exampleCost 1 (false, false) +
        boltzmannDensity lam exampleCost 1 (false, true) = 1 / 2 := by
      simp only [boltzmannDensity_apply, gibbsKernel_apply, hnorm, exampleCost]
      norm_num
      field_simp [hpos_denom.ne']
    rw [← ENNReal.ofReal_add (hbd_nn _) (hbd_nn _), hsum] at h1
    simp only [exampleMarginalDensity] at h1
    rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h1
    norm_num at h1
  have heq_meas : fpdMinimizerSet (boltzmannMeasure lam exampleCost 1) K =
      boltzmannRegOTMinimizerSet lam (fun z ↦ ENNReal.ofReal (exampleCost z)) 1 K :=
    fpdMinimizerSet_boltzmannMeasure_couplingSet_eq h0 htop hc_meas hc_nn zero_lt_one
  have heq_dens : densityFPDMinimizerSet lam (boltzmannDensity lam exampleCost 1) Kd =
      densityBoltzmannRegOTMinimizerSet lam exampleCost 1 Kd :=
    densityFPDMinimizerSet_boltzmannDensity_couplingSet_eq h0 htop hc_meas hc_nn zero_lt_one
      (fun _ _ ↦ Integrable.of_finite) (fun _ _ ↦ Integrable.of_finite)
  have huniq : ∃! π, π ∈ fpdMinimizerSet (boltzmannMeasure lam exampleCost 1) K := by
    rw [heq_meas]
    have hac : μ.prod μ ≪ uniformProbMeasure lam := by
      intro s hs
      have hs_empty : s = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro z hz
        have hle : uniformProbMeasure lam {z} ≤ uniformProbMeasure lam s :=
          measure_mono (Set.singleton_subset_iff.2 hz)
        have hcnt : lam {z} = 1 := by
          rw [hlam_eq, Measure.count_singleton]
        rw [hs, nonpos_iff_eq_zero, uniformProbMeasure_def, smul_apply, smul_eq_mul,
          hcnt, mul_one, ENNReal.inv_eq_zero] at hle
        exact htop hle
      rw [hs_empty, measure_empty]
    have hkl : InformationTheory.klDiv (μ.prod μ) (uniformProbMeasure lam) ≠ ⊤ :=
      InformationTheory.klDiv_ne_top hac Integrable.of_finite
    have hcost : ∫⁻ z, ENNReal.ofReal (exampleCost z) ∂(μ.prod μ) ≠ ⊤ := by
      have hle : ∫⁻ z, ENNReal.ofReal (exampleCost z) ∂(μ.prod μ) ≤
          ∫⁻ _, (1 : ℝ≥0∞) ∂(μ.prod μ) :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_one.2 (by
          rcases z with ⟨_ | _, _ | _⟩ <;> norm_num [exampleCost])
      refine ne_top_of_le_ne_top ?_ hle
      simp
    exact existsUnique_boltzmannRegOTMinimizer_couplingSet h0 htop hc_meas hc_nn zero_lt_one
      ⟨μ.prod μ, prod_mem_couplingSet μ μ, hkl, hcost⟩
  exact ⟨hnot_mem, heq_meas, heq_dens, huniq⟩

end Papers.arxiv_2212_13912
