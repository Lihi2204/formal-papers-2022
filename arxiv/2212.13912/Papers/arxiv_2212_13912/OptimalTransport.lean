module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sarah Boufelja Y., Anthony Quinn, Martin Corless, Robert Shorten,
"Fully Probabilistic Design for Optimal Transport", arXiv:2212.13912 (v1),
https://arxiv.org/abs/2212.13912. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.InformationTheory.Renyi.Salicru
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Optimal Transport and Entropy Regularization

Formalization of the measure-theoretic and Radon–Nikodym density formulations of Kantorovich
optimal transport, Kullback–Leibler divergence, reference-regularised optimal transport, and
Boltzmann–Shannon entropy-regularised optimal transport.

## Main declarations

- **Radon–Nikodym density measures**:
  `Papers.arxiv_2212_13912.densityMeasure`, `Papers.arxiv_2212_13912.densityMeasure_def`,
  `Papers.arxiv_2212_13912.densityMeasure_apply`,
  `Papers.arxiv_2212_13912.isProbabilityMeasure_densityMeasure`,
  `Papers.arxiv_2212_13912.integral_densityMeasure`,
  `Papers.arxiv_2212_13912.lintegral_densityMeasure_ofReal`,
  `Papers.arxiv_2212_13912.densityMeasure_absolutelyContinuous`.
- **Coupling sets**:
  `Papers.arxiv_2212_13912.couplingSet`, `Papers.arxiv_2212_13912.couplingSet_def`,
  `Papers.arxiv_2212_13912.mem_couplingSet_iff`,
  `Papers.arxiv_2212_13912.prod_mem_couplingSet`,
  `Papers.arxiv_2212_13912.smul_add_smul_mem_couplingSet`,
  `Papers.arxiv_2212_13912.densityCouplingSet`,
  `Papers.arxiv_2212_13912.densityCouplingSet_def`,
  `Papers.arxiv_2212_13912.mem_densityCouplingSet_iff`,
  `Papers.arxiv_2212_13912.aeDensityCouplingSet`,
  `Papers.arxiv_2212_13912.aeDensityCouplingSet_def`,
  `Papers.arxiv_2212_13912.mem_aeDensityCouplingSet_iff`,
  `Papers.arxiv_2212_13912.densityCouplingSet_subset_aeDensityCouplingSet`,
  `Papers.arxiv_2212_13912.isCoupling_densityMeasure_iff`,
  `Papers.arxiv_2212_13912.densityMeasure_mem_couplingSet_of_mem_densityCouplingSet`,
  `Papers.arxiv_2212_13912.isProbDensity_marginals_of_mem_densityCouplingSet`,
  `Papers.arxiv_2212_13912.prod_mem_densityCouplingSet`.
- **Kantorovich optimal transport**:
  `Papers.arxiv_2212_13912.kantorovichObj`, `Papers.arxiv_2212_13912.kantorovichObj_def`,
  `Papers.arxiv_2212_13912.IsKantorovichMinimizer`,
  `Papers.arxiv_2212_13912.isKantorovichMinimizer_def`,
  `Papers.arxiv_2212_13912.isKantorovichMinimizer_iff`,
  `Papers.arxiv_2212_13912.kantorovichMinimizerSet`,
  `Papers.arxiv_2212_13912.kantorovichMinimizerSet_def`,
  `Papers.arxiv_2212_13912.mem_kantorovichMinimizerSet_iff`,
  `Papers.arxiv_2212_13912.isKantorovichMinimizer_couplingSet_iff`,
  `Papers.arxiv_2212_13912.kantorovichObj_eq_transportCost_of_isKantorovichMinimizer`,
  `Papers.arxiv_2212_13912.densityKantorovichObj`,
  `Papers.arxiv_2212_13912.densityKantorovichObj_def`,
  `Papers.arxiv_2212_13912.IsDensityKantorovichMinimizer`,
  `Papers.arxiv_2212_13912.isDensityKantorovichMinimizer_def`,
  `Papers.arxiv_2212_13912.isDensityKantorovichMinimizer_iff`,
  `Papers.arxiv_2212_13912.densityKantorovichMinimizerSet`,
  `Papers.arxiv_2212_13912.densityKantorovichMinimizerSet_def`,
  `Papers.arxiv_2212_13912.mem_densityKantorovichMinimizerSet_iff`,
  `Papers.arxiv_2212_13912.kantorovichObj_densityMeasure_eq`,
  `Papers.arxiv_2212_13912.isKantorovichMinimizer_densityMeasure_iff`.
- **Kullback–Leibler divergence**:
  `Papers.arxiv_2212_13912.densityKL`, `Papers.arxiv_2212_13912.densityKL_def`,
  `Papers.arxiv_2212_13912.densityKL_eq_integral`, `Papers.arxiv_2212_13912.extDensityKL`,
  `Papers.arxiv_2212_13912.extDensityKL_def`,
  `Papers.arxiv_2212_13912.extDensityKL_eq_top_of_not_ac`,
  `Papers.arxiv_2212_13912.densityMeasure_absolutelyContinuous_of_pos`,
  `Papers.arxiv_2212_13912.extDensityKL_eq_ofReal_densityKL`.
- **Reference-regularised and Boltzmann–Shannon entropy-regularised optimal transport**:
  `Papers.arxiv_2212_13912.regOTObj`, `Papers.arxiv_2212_13912.regOTObj_def`,
  `Papers.arxiv_2212_13912.IsRegOTMinimizer`,
  `Papers.arxiv_2212_13912.isRegOTMinimizer_def`,
  `Papers.arxiv_2212_13912.isRegOTMinimizer_iff`,
  `Papers.arxiv_2212_13912.regOTMinimizerSet`,
  `Papers.arxiv_2212_13912.regOTMinimizerSet_def`,
  `Papers.arxiv_2212_13912.mem_regOTMinimizerSet_iff`,
  `Papers.arxiv_2212_13912.regOTObj_prod_eq`,
  `Papers.arxiv_2212_13912.isRegOTMinimizer_couplingSet_prod_iff`,
  `Papers.arxiv_2212_13912.densityRegOTObj`, `Papers.arxiv_2212_13912.densityRegOTObj_def`,
  `Papers.arxiv_2212_13912.IsDensityRegOTMinimizer`,
  `Papers.arxiv_2212_13912.isDensityRegOTMinimizer_def`,
  `Papers.arxiv_2212_13912.isDensityRegOTMinimizer_iff`,
  `Papers.arxiv_2212_13912.densityRegOTMinimizerSet`,
  `Papers.arxiv_2212_13912.densityRegOTMinimizerSet_def`,
  `Papers.arxiv_2212_13912.mem_densityRegOTMinimizerSet_iff`,
  `Papers.arxiv_2212_13912.regOTObj_densityMeasure_eq`,
  `Papers.arxiv_2212_13912.isRegOTMinimizer_densityMeasure_iff`,
  `Papers.arxiv_2212_13912.uniformProbMeasure`,
  `Papers.arxiv_2212_13912.uniformProbMeasure_def`,
  `Papers.arxiv_2212_13912.uniformDensity`, `Papers.arxiv_2212_13912.uniformDensity_def`,
  `Papers.arxiv_2212_13912.isProbabilityMeasure_uniformProbMeasure`,
  `Papers.arxiv_2212_13912.isProbDensity_uniformDensity`,
  `Papers.arxiv_2212_13912.densityMeasure_uniformDensity_eq`,
  `Papers.arxiv_2212_13912.boltzmannRegOTObj`,
  `Papers.arxiv_2212_13912.boltzmannRegOTObj_def`,
  `Papers.arxiv_2212_13912.IsBoltzmannRegOTMinimizer`,
  `Papers.arxiv_2212_13912.isBoltzmannRegOTMinimizer_def`,
  `Papers.arxiv_2212_13912.isBoltzmannRegOTMinimizer_iff`,
  `Papers.arxiv_2212_13912.boltzmannRegOTMinimizerSet`,
  `Papers.arxiv_2212_13912.boltzmannRegOTMinimizerSet_def`,
  `Papers.arxiv_2212_13912.mem_boltzmannRegOTMinimizerSet_iff`,
  `Papers.arxiv_2212_13912.densityBoltzmannRegOTObj`,
  `Papers.arxiv_2212_13912.densityBoltzmannRegOTObj_def`,
  `Papers.arxiv_2212_13912.IsDensityBoltzmannRegOTMinimizer`,
  `Papers.arxiv_2212_13912.isDensityBoltzmannRegOTMinimizer_def`,
  `Papers.arxiv_2212_13912.isDensityBoltzmannRegOTMinimizer_iff`,
  `Papers.arxiv_2212_13912.densityBoltzmannRegOTMinimizerSet`,
  `Papers.arxiv_2212_13912.densityBoltzmannRegOTMinimizerSet_def`,
  `Papers.arxiv_2212_13912.mem_densityBoltzmannRegOTMinimizerSet_iff`,
  `Papers.arxiv_2212_13912.boltzmannRegOTObj_densityMeasure_eq`,
  `Papers.arxiv_2212_13912.isBoltzmannRegOTMinimizer_densityMeasure_iff`,
  `Papers.arxiv_2212_13912.densityKL_uniformDensity_eq`,
  `Papers.arxiv_2212_13912.densityBoltzmannRegOTObj_eq_add_log_univ`.

## Source correspondence

- `Fully_Probabilistic_Design_for_Optimal_Transport.tex`, Section 2
  (, `arXiv:2212.13912v1`):
  - Probability densities and Radon–Nikodym measures (lines 123–124):
    `InformationTheory.IsProbDensity`, `densityMeasure`.
  - Coupling sets (Eq. (2), line 133): `couplingSet`, `densityCouplingSet`, `aeDensityCouplingSet`.
  - Kantorovich problem (Eq. (1), ): `kantorovichObj`, `IsKantorovichMinimizer`,
    `kantorovichMinimizerSet`, `densityKantorovichObj`, `IsDensityKantorovichMinimizer`,
    `densityKantorovichMinimizerSet`.
  - Kullback–Leibler divergence (Eq. (3), lines 152–159): `densityKL`, `extDensityKL`.
  - Reference-regularised OT (Eq. (4), ): `regOTObj`, `IsRegOTMinimizer`,
    `regOTMinimizerSet`, `densityRegOTObj`, `IsDensityRegOTMinimizer`,
    `densityRegOTMinimizerSet`.
  - Boltzmann–Shannon entropy-regularised OT (Eq. (5), ): `uniformProbMeasure`,
    `uniformDensity`, `boltzmannRegOTObj`, `IsBoltzmannRegOTMinimizer`,
    `boltzmannRegOTMinimizerSet`, `densityBoltzmannRegOTObj`,
    `IsDensityBoltzmannRegOTMinimizer`, `densityBoltzmannRegOTMinimizerSet`,
    `densityKL_uniformDensity_eq`, `densityBoltzmannRegOTObj_eq_add_log_univ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13912

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Radon–Nikodym density measures -/

/-- The measure on `Ω` having Radon–Nikodym density `ENNReal.ofReal ∘ p` with respect to `lam`. -/
def densityMeasure {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (p : Ω → ℝ) : Measure Ω :=
  lam.withDensity fun z ↦ ENNReal.ofReal (p z)

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (p : Ω → ℝ) :
    densityMeasure lam p = lam.withDensity fun z ↦ ENNReal.ofReal (p z) := by
  rfl

/-- Evaluation of `densityMeasure lam p` on a measurable set `s`. -/
theorem densityMeasure_apply {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (p : Ω → ℝ)
    {s : Set Ω} (hs : MeasurableSet s) :
    densityMeasure lam p s = ∫⁻ z in s, ENNReal.ofReal (p z) ∂lam :=
  withDensity_apply _ hs

/-- The measure induced by a probability density is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {p : Ω → ℝ} (hp : InformationTheory.IsProbDensity lam p) :
    IsProbabilityMeasure (densityMeasure lam p) := by
  rw [densityMeasure_def]
  exact hp.isProbabilityMeasure_withDensity

/-- Bochner integration against `densityMeasure lam p` reduces to weighted integration against
`lam`. -/
theorem integral_densityMeasure {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {p : Ω → ℝ} (hp : AEMeasurable p lam) (hp0 : ∀ᵐ z ∂lam, 0 ≤ p z) (f : Ω → ℝ) :
    ∫ z, f z ∂densityMeasure lam p = ∫ z, p z * f z ∂lam := by
  rw [densityMeasure_def]
  exact TauCeti.Probability.integral_withDensity_ofReal hp hp0 f

/-- Lower Lebesgue integration of `ENNReal.ofReal ∘ f` against `densityMeasure lam p`. -/
theorem lintegral_densityMeasure_ofReal {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {p : Ω → ℝ} (hp : AEMeasurable p lam) (hp0 : ∀ᵐ z ∂lam, 0 ≤ p z) (f : Ω → ℝ) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂densityMeasure lam p =
      ∫⁻ z, ENNReal.ofReal (p z * f z) ∂lam := by
  rw [densityMeasure_def,
    withDensity_congr_ae (hp.ae_eq_mk.mono fun _ hz ↦ congrArg ENNReal.ofReal hz)]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable lam
    hp.measurable_mk.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [hp.ae_eq_mk, hp0] with z hmk hpz0
  dsimp only [Pi.mul_apply]
  rw [← hmk]
  rcases le_total 0 (f z) with hf0 | hf0
  · exact (ENNReal.ofReal_mul hpz0).symm
  · rw [ENNReal.ofReal_of_nonpos hf0, mul_zero,
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpz0 hf0)]

/-- `densityMeasure lam p` is absolutely continuous with respect to `lam`. -/
theorem densityMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (lam : Measure Ω) (p : Ω → ℝ) :
    densityMeasure lam p ≪ lam :=
  withDensity_absolutelyContinuous _ _

/-! ### Coupling sets -/

/-- The set of couplings (transport plans) between `μ` and `ν`. -/
def couplingSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) : Set (Measure (ΩS × ΩT)) :=
  {π | TauCeti.IsCoupling π μ ν}

/-- Definitional unfolding of `couplingSet`. -/
theorem couplingSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) :
    couplingSet μ ν = {π | TauCeti.IsCoupling π μ ν} := by
  rfl

/-- Membership characterization for `couplingSet`. -/
@[simp]
theorem mem_couplingSet_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} {π : Measure (ΩS × ΩT)} :
    π ∈ couplingSet μ ν ↔ TauCeti.IsCoupling π μ ν :=
  Iff.rfl

/-- The product measure of two probability measures belongs to their coupling set. -/
theorem prod_mem_couplingSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.prod ν ∈ couplingSet μ ν :=
  TauCeti.isCoupling_prod μ ν

/-- Convex combinations of couplings remain in `couplingSet μ ν`. -/
theorem smul_add_smul_mem_couplingSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} {π₁ π₂ : Measure (ΩS × ΩT)}
    (hπ₁ : π₁ ∈ couplingSet μ ν) (hπ₂ : π₂ ∈ couplingSet μ ν)
    {θ : ℝ≥0} (hθ : θ ≤ 1) :
    (1 - θ) • π₁ + θ • π₂ ∈ couplingSet μ ν :=
  TauCeti.IsCoupling.smul_add_smul hπ₁ hπ₂ (tsub_add_cancel_of_le hθ)

/-- The set of joint probability densities with respect to `lamS.prod lamT` whose everywhere-defined
marginal integrals equal `ν` and `μ`. -/
def densityCouplingSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ) :
    Set (ΩS × ΩT → ℝ) :=
  {π | InformationTheory.IsProbDensity (lamS.prod lamT) π ∧
    (∀ y, ∫ x, π (x, y) ∂lamS = ν y) ∧ (∀ x, ∫ y, π (x, y) ∂lamT = μ x)}

/-- Definitional unfolding of `densityCouplingSet`. -/
theorem densityCouplingSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ) :
    densityCouplingSet lamS lamT μ ν =
      {π | InformationTheory.IsProbDensity (lamS.prod lamT) π ∧
        (∀ y, ∫ x, π (x, y) ∂lamS = ν y) ∧ (∀ x, ∫ y, π (x, y) ∂lamT = μ x)} := by
  rfl

/-- Membership characterization for `densityCouplingSet`. -/
@[simp]
theorem mem_densityCouplingSet_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {π : ΩS × ΩT → ℝ} :
    π ∈ densityCouplingSet lamS lamT μ ν ↔
      InformationTheory.IsProbDensity (lamS.prod lamT) π ∧
        (∀ y, ∫ x, π (x, y) ∂lamS = ν y) ∧ (∀ x, ∫ y, π (x, y) ∂lamT = μ x) :=
  Iff.rfl

/-- The set of joint probability densities with respect to `lamS.prod lamT` whose marginal
integrals agree almost everywhere with `ν` and `μ`. -/
def aeDensityCouplingSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ) :
    Set (ΩS × ΩT → ℝ) :=
  {π | InformationTheory.IsProbDensity (lamS.prod lamT) π ∧
    (∀ᵐ y ∂lamT, ∫ x, π (x, y) ∂lamS = ν y) ∧ (∀ᵐ x ∂lamS, ∫ y, π (x, y) ∂lamT = μ x)}

/-- Definitional unfolding of `aeDensityCouplingSet`. -/
theorem aeDensityCouplingSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ) :
    aeDensityCouplingSet lamS lamT μ ν =
      {π | InformationTheory.IsProbDensity (lamS.prod lamT) π ∧
        (∀ᵐ y ∂lamT, ∫ x, π (x, y) ∂lamS = ν y) ∧
        (∀ᵐ x ∂lamS, ∫ y, π (x, y) ∂lamT = μ x)} := by
  rfl

/-- Membership characterization for `aeDensityCouplingSet`. -/
@[simp]
theorem mem_aeDensityCouplingSet_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {π : ΩS × ΩT → ℝ} :
    π ∈ aeDensityCouplingSet lamS lamT μ ν ↔
      InformationTheory.IsProbDensity (lamS.prod lamT) π ∧
        (∀ᵐ y ∂lamT, ∫ x, π (x, y) ∂lamS = ν y) ∧
        (∀ᵐ x ∂lamS, ∫ y, π (x, y) ∂lamT = μ x) :=
  Iff.rfl

/-- Every strict density coupling belongs to the almost-everywhere density coupling set. -/
theorem densityCouplingSet_subset_aeDensityCouplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lamS : Measure ΩS) (lamT : Measure ΩT) (μ : ΩS → ℝ) (ν : ΩT → ℝ) :
    densityCouplingSet lamS lamT μ ν ⊆ aeDensityCouplingSet lamS lamT μ ν :=
  fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, ae_of_all _ h2, ae_of_all _ h3⟩

private lemma fst_densityMeasure_prod {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SFinite lamS] [SFinite lamT]
    {π : ΩS × ΩT → ℝ} (hπ : InformationTheory.IsProbDensity (lamS.prod lamT) π) :
    (densityMeasure (lamS.prod lamT) π).fst =
      densityMeasure lamS (fun x ↦ ∫ y, π (x, y) ∂lamT) := by
  ext s hs
  rw [Measure.fst_apply hs, ← prod_univ,
    densityMeasure_apply _ _ (hs.prod MeasurableSet.univ),
    setLIntegral_prod _ hπ.aemeasurable.ennreal_ofReal.restrict,
    densityMeasure_apply _ _ hs]
  refine setLIntegral_congr_fun_ae hs ?_
  filter_upwards [hπ.integrable.prod_right_ae,
    Measure.ae_ae_of_ae_prod hπ.ae_nonneg] with x hx hnn _
  rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hx hnn]

private lemma ae_ae_swap_of_ae_prod {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SFinite lamS] [SFinite lamT]
    {p : ΩS × ΩT → Prop} (hp : ∀ᵐ z ∂lamS.prod lamT, p z) :
    ∀ᵐ y ∂lamT, ∀ᵐ x ∂lamS, p (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := lamT) (ν := lamS)).quasiMeasurePreserving.ae hp)

private lemma snd_densityMeasure_prod {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SFinite lamS] [SFinite lamT]
    {π : ΩS × ΩT → ℝ} (hπ : InformationTheory.IsProbDensity (lamS.prod lamT) π) :
    (densityMeasure (lamS.prod lamT) π).snd =
      densityMeasure lamT (fun y ↦ ∫ x, π (x, y) ∂lamS) := by
  ext t ht
  rw [Measure.snd_apply ht, ← univ_prod,
    densityMeasure_apply _ _ (MeasurableSet.univ.prod ht),
    setLIntegral_prod_symm _ hπ.aemeasurable.ennreal_ofReal.restrict,
    densityMeasure_apply _ _ ht]
  refine setLIntegral_congr_fun_ae ht ?_
  filter_upwards [hπ.integrable.prod_left_ae,
    ae_ae_swap_of_ae_prod hπ.ae_nonneg] with y hy hnn _
  rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hy hnn]

/-- Under σ-finiteness, the Radon–Nikodym measure of a joint probability density `π` couples the
Radon–Nikodym measures of `μ` and `ν` if and only if `π` lies in `aeDensityCouplingSet`. -/
theorem isCoupling_densityMeasure_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SigmaFinite lamS] [SigmaFinite lamT]
    {π : ΩS × ΩT → ℝ} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    (hπ : InformationTheory.IsProbDensity (lamS.prod lamT) π)
    (hμ : InformationTheory.IsProbDensity lamS μ)
    (hν : InformationTheory.IsProbDensity lamT ν) :
    densityMeasure (lamS.prod lamT) π ∈
        couplingSet (densityMeasure lamS μ) (densityMeasure lamT ν) ↔
      π ∈ aeDensityCouplingSet lamS lamT μ ν := by
  have hmμ : AEMeasurable (fun x ↦ ∫ y, π (x, y) ∂lamT) lamS :=
    hπ.integrable.integral_prod_left.aemeasurable
  have hmν : AEMeasurable (fun y ↦ ∫ x, π (x, y) ∂lamS) lamT :=
    hπ.integrable.integral_prod_right.aemeasurable
  rw [mem_couplingSet_iff, mem_aeDensityCouplingSet_iff, and_iff_right hπ]
  have hfst : (densityMeasure (lamS.prod lamT) π).fst = densityMeasure lamS μ ↔
      ∀ᵐ x ∂lamS, ∫ y, π (x, y) ∂lamT = μ x := by
    rw [fst_densityMeasure_prod hπ, densityMeasure_def, densityMeasure_def,
      withDensity_eq_iff_of_sigmaFinite hmμ.ennreal_ofReal hμ.aemeasurable.ennreal_ofReal]
    refine Filter.eventually_congr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hπ.ae_nonneg, hμ.ae_nonneg] with x hπx hμx
    exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hπx) hμx
  have hsnd : (densityMeasure (lamS.prod lamT) π).snd = densityMeasure lamT ν ↔
      ∀ᵐ y ∂lamT, ∫ x, π (x, y) ∂lamS = ν y := by
    rw [snd_densityMeasure_prod hπ, densityMeasure_def, densityMeasure_def,
      withDensity_eq_iff_of_sigmaFinite hmν.ennreal_ofReal hν.aemeasurable.ennreal_ofReal]
    refine Filter.eventually_congr ?_
    filter_upwards [ae_ae_swap_of_ae_prod hπ.ae_nonneg, hν.ae_nonneg] with y hπy hνy
    exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hπy) hνy
  exact ⟨fun h ↦ ⟨hsnd.1 h.snd_eq, hfst.1 h.fst_eq⟩, fun h ↦ ⟨hfst.2 h.2, hsnd.2 h.1⟩⟩

/-- Every joint density in `densityCouplingSet` induces a measure in `couplingSet`. -/
theorem densityMeasure_mem_couplingSet_of_mem_densityCouplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SFinite lamS] [SFinite lamT]
    {π : ΩS × ΩT → ℝ} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    (hπ : π ∈ densityCouplingSet lamS lamT μ ν) :
    densityMeasure (lamS.prod lamT) π ∈
      couplingSet (densityMeasure lamS μ) (densityMeasure lamT ν) := by
  rw [mem_couplingSet_iff]
  refine ⟨?_, ?_⟩
  · rw [fst_densityMeasure_prod hπ.1]
    exact congrArg (densityMeasure lamS) (funext hπ.2.2)
  · rw [snd_densityMeasure_prod hπ.1]
    exact congrArg (densityMeasure lamT) (funext hπ.2.1)

/-- If `π ∈ densityCouplingSet lamS lamT μ ν`, then `μ` and `ν` are probability densities with
respect to `lamS` and `lamT`. -/
theorem isProbDensity_marginals_of_mem_densityCouplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SFinite lamS] [SFinite lamT]
    {π : ΩS × ΩT → ℝ} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    (hπ : π ∈ densityCouplingSet lamS lamT μ ν) :
    InformationTheory.IsProbDensity lamS μ ∧ InformationTheory.IsProbDensity lamT ν := by
  have hπ_int : Integrable π (lamS.prod lamT) := hπ.1.integrable
  have hμ_eq : μ = fun x ↦ ∫ y, π (x, y) ∂lamT := funext fun x ↦ (hπ.2.2 x).symm
  have hν_eq : ν = fun y ↦ ∫ x, π (x, y) ∂lamS := funext fun y ↦ (hπ.2.1 y).symm
  rw [InformationTheory.isProbDensity_iff, InformationTheory.isProbDensity_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hμ_eq]
    exact hπ_int.integral_prod_left.aemeasurable
  · filter_upwards [Measure.ae_ae_of_ae_prod hπ.1.ae_nonneg] with x hx
    rw [← hπ.2.2 x]
    exact integral_nonneg_of_ae hx
  · rw [hμ_eq]
    exact hπ_int.integral_prod_left
  · simp_rw [← hπ.2.2]
    exact (integral_prod π hπ_int).symm.trans hπ.1.integral_eq_one
  · rw [hν_eq]
    exact hπ_int.integral_prod_right.aemeasurable
  · filter_upwards [ae_ae_swap_of_ae_prod hπ.1.ae_nonneg] with y hy
    rw [← hπ.2.1 y]
    exact integral_nonneg_of_ae hy
  · rw [hν_eq]
    exact hπ_int.integral_prod_right
  · simp_rw [← hπ.2.1]
    exact (integral_prod_symm π hπ_int).symm.trans hπ.1.integral_eq_one

/-- The product of two probability densities belongs to `densityCouplingSet`. -/
theorem prod_mem_densityCouplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} [SFinite lamS] [SFinite lamT]
    {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    (hμ : InformationTheory.IsProbDensity lamS μ)
    (hν : InformationTheory.IsProbDensity lamT ν) :
    (fun z : ΩS × ΩT ↦ μ z.1 * ν z.2) ∈ densityCouplingSet lamS lamT μ ν := by
  have hm : AEMeasurable (fun z : ΩS × ΩT ↦ μ z.1 * ν z.2) (lamS.prod lamT) :=
    (hμ.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hν.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hnn : ∀ᵐ z ∂lamS.prod lamT, 0 ≤ μ z.1 * ν z.2 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := lamS) (ν := lamT)).ae hμ.ae_nonneg
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := lamS) (ν := lamT)).ae hν.ae_nonneg
    filter_upwards [h1, h2] with z hz1 hz2
    exact mul_nonneg hz1 hz2
  have hint : Integrable (fun z : ΩS × ΩT ↦ μ z.1 * ν z.2) (lamS.prod lamT) :=
    hμ.integrable.mul_prod hν.integrable
  rw [mem_densityCouplingSet_iff, InformationTheory.isProbDensity_iff]
  refine ⟨⟨hm, hnn, hint, ?_⟩, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [integral_prod _ hint]
    simp_rw [integral_const_mul, hν.integral_eq_one, mul_one, hμ.integral_eq_one]
  · dsimp only
    rw [integral_mul_const, hμ.integral_eq_one, one_mul]
  · dsimp only
    rw [integral_const_mul, hν.integral_eq_one, mul_one]

/-! ### Kantorovich Optimal Transport -/

/-- The Kantorovich transport cost objective `∫⁻ z, c z ∂π` on measures. -/
def kantorovichObj {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (π : Measure (ΩS × ΩT)) : ℝ≥0∞ :=
  ∫⁻ z, c z ∂π

/-- Definitional unfolding of `kantorovichObj`. -/
theorem kantorovichObj_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (π : Measure (ΩS × ΩT)) :
    kantorovichObj c π = ∫⁻ z, c z ∂π := by
  rfl

/-- `IsKantorovichMinimizer c K π` asserts that `π ∈ K` and `π` minimizes `kantorovichObj c`
over `K`. -/
def IsKantorovichMinimizer {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (K : Set (Measure (ΩS × ΩT))) (π : Measure (ΩS × ΩT)) : Prop :=
  π ∈ K ∧ IsMinOn (kantorovichObj c) K π

/-- Definitional unfolding of `IsKantorovichMinimizer`. -/
theorem isKantorovichMinimizer_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (K : Set (Measure (ΩS × ΩT))) (π : Measure (ΩS × ΩT)) :
    IsKantorovichMinimizer c K π = (π ∈ K ∧ IsMinOn (kantorovichObj c) K π) := by
  rfl

/-- Pointwise characterization of `IsKantorovichMinimizer`. -/
@[simp]
theorem isKantorovichMinimizer_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {K : Set (Measure (ΩS × ΩT))} {π : Measure (ΩS × ΩT)} :
    IsKantorovichMinimizer c K π ↔
      π ∈ K ∧ ∀ σ ∈ K, kantorovichObj c π ≤ kantorovichObj c σ :=
  Iff.rfl

/-- The set of minimizers of `kantorovichObj c` within `K`. -/
def kantorovichMinimizerSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (K : Set (Measure (ΩS × ΩT))) : Set (Measure (ΩS × ΩT)) :=
  {π | IsKantorovichMinimizer c K π}

/-- Definitional unfolding of `kantorovichMinimizerSet`. -/
theorem kantorovichMinimizerSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (K : Set (Measure (ΩS × ΩT))) :
    kantorovichMinimizerSet c K = {π | IsKantorovichMinimizer c K π} := by
  rfl

/-- Membership characterization for `kantorovichMinimizerSet`. -/
@[simp]
theorem mem_kantorovichMinimizerSet_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {K : Set (Measure (ΩS × ΩT))} {π : Measure (ΩS × ΩT)} :
    π ∈ kantorovichMinimizerSet c K ↔ IsKantorovichMinimizer c K π :=
  Iff.rfl

/-- Minimizing `kantorovichObj c` over `couplingSet μ ν` is equivalent to
`TauCeti.IsOptimalCoupling c π μ ν`. -/
theorem isKantorovichMinimizer_couplingSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {μ : Measure ΩS} {ν : Measure ΩT} {π : Measure (ΩS × ΩT)} :
    IsKantorovichMinimizer c (couplingSet μ ν) π ↔ TauCeti.IsOptimalCoupling c π μ ν := by
  rw [isKantorovichMinimizer_iff, mem_couplingSet_iff, TauCeti.isOptimalCoupling_iff]
  rfl

/-- Any coupling attaining the minimum of `kantorovichObj c` over `couplingSet μ ν` has cost
equal to `TauCeti.transportCost c μ ν`. -/
theorem kantorovichObj_eq_transportCost_of_isKantorovichMinimizer
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {μ : Measure ΩS} {ν : Measure ΩT} {π : Measure (ΩS × ΩT)}
    (hmin : IsKantorovichMinimizer c (couplingSet μ ν) π) :
    kantorovichObj c π = TauCeti.transportCost c μ ν :=
  (isKantorovichMinimizer_couplingSet_iff.1 hmin).lintegral_eq

/-- The density-form Kantorovich objective `∫ z, c z * π z ∂lam`. -/
def densityKantorovichObj {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c π : ΩS × ΩT → ℝ) : ℝ :=
  ∫ z, c z * π z ∂lam

/-- Definitional unfolding of `densityKantorovichObj`. -/
theorem densityKantorovichObj_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c π : ΩS × ΩT → ℝ) :
    densityKantorovichObj lam c π = ∫ z, c z * π z ∂lam := by
  rfl

/-- `IsDensityKantorovichMinimizer lam c K π` asserts that `π ∈ K` and `π` minimizes
`densityKantorovichObj lam c` over `K`. -/
def IsDensityKantorovichMinimizer {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (K : Set (ΩS × ΩT → ℝ))
    (π : ΩS × ΩT → ℝ) : Prop :=
  π ∈ K ∧ IsMinOn (densityKantorovichObj lam c) K π

/-- Definitional unfolding of `IsDensityKantorovichMinimizer`. -/
theorem isDensityKantorovichMinimizer_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (K : Set (ΩS × ΩT → ℝ))
    (π : ΩS × ΩT → ℝ) :
    IsDensityKantorovichMinimizer lam c K π =
      (π ∈ K ∧ IsMinOn (densityKantorovichObj lam c) K π) := by
  rfl

/-- Pointwise characterization of `IsDensityKantorovichMinimizer`. -/
@[simp]
theorem isDensityKantorovichMinimizer_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {K : Set (ΩS × ΩT → ℝ)}
    {π : ΩS × ΩT → ℝ} :
    IsDensityKantorovichMinimizer lam c K π ↔
      π ∈ K ∧ ∀ σ ∈ K, densityKantorovichObj lam c π ≤ densityKantorovichObj lam c σ :=
  Iff.rfl

/-- The set of minimizers of `densityKantorovichObj lam c` within `K`. -/
def densityKantorovichMinimizerSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (K : Set (ΩS × ΩT → ℝ)) :
    Set (ΩS × ΩT → ℝ) :=
  {π | IsDensityKantorovichMinimizer lam c K π}

/-- Definitional unfolding of `densityKantorovichMinimizerSet`. -/
theorem densityKantorovichMinimizerSet_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (K : Set (ΩS × ΩT → ℝ)) :
    densityKantorovichMinimizerSet lam c K = {π | IsDensityKantorovichMinimizer lam c K π} := by
  rfl

/-- Membership characterization for `densityKantorovichMinimizerSet`. -/
@[simp]
theorem mem_densityKantorovichMinimizerSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {K : Set (ΩS × ΩT → ℝ)}
    {π : ΩS × ΩT → ℝ} :
    π ∈ densityKantorovichMinimizerSet lam c K ↔ IsDensityKantorovichMinimizer lam c K π :=
  Iff.rfl

/-- On an a.e.-nonnegative a.e.-measurable density `π` with integrable cost, `kantorovichObj` of the
lifted cost equals `ENNReal.ofReal` of `densityKantorovichObj`. -/
theorem kantorovichObj_densityMeasure_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hπ : AEMeasurable π lam) (hπ0 : ∀ᵐ z ∂lam, 0 ≤ π z)
    (hint : Integrable (fun z ↦ c z * π z) lam) :
    kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) (densityMeasure lam π) =
      ENNReal.ofReal (densityKantorovichObj lam c π) := by
  rw [kantorovichObj_def, lintegral_densityMeasure_ofReal hπ hπ0 c]
  simp_rw [mul_comm (π _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (hπ0.mono fun z hz ↦ mul_nonneg (hc0 z) hz),
    densityKantorovichObj_def]

/-- Equivalence between measure-level Kantorovich minimization over `densityMeasure lam '' K` and
density-level Kantorovich minimization for `π ∈ K` over a class `K` of a.e.-nonnegative
a.e.-measurable densities. -/
theorem isKantorovichMinimizer_densityMeasure_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {K : Set (ΩS × ΩT → ℝ)}
    {π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hK : ∀ σ ∈ K, AEMeasurable σ lam ∧ ∀ᵐ z ∂lam, 0 ≤ σ z)
    (hintK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hπK : π ∈ K) :
    IsKantorovichMinimizer (fun z ↦ ENNReal.ofReal (c z)) (densityMeasure lam '' K)
        (densityMeasure lam π) ↔
      IsDensityKantorovichMinimizer lam c K π := by
  rw [isKantorovichMinimizer_iff, isDensityKantorovichMinimizer_iff,
    and_iff_right (mem_image_of_mem _ hπK), and_iff_right hπK,
    Set.forall_mem_image,
    kantorovichObj_densityMeasure_eq hc0 (hK π hπK).1 (hK π hπK).2 (hintK π hπK)]
  refine forall₂_congr fun σ hσ ↦ ?_
  rw [kantorovichObj_densityMeasure_eq hc0 (hK σ hσ).1 (hK σ hσ).2 (hintK σ hσ)]
  exact ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg_of_ae ((hK σ hσ).2.mono fun z hz ↦ mul_nonneg (hc0 z) hz))

/-! ### Kullback–Leibler Divergence -/

/-- The real-valued density Kullback–Leibler divergence from `π` to `ζ` with respect to `lam`. -/
def densityKL {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (π ζ : Ω → ℝ) : ℝ :=
  InformationTheory.densityKLDiv lam π ζ

/-- Definitional unfolding of `densityKL`. -/
theorem densityKL_def {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (π ζ : Ω → ℝ) :
    densityKL lam π ζ = InformationTheory.densityKLDiv lam π ζ := by
  rfl

/-- Integral formula `∫ z, π z * Real.log (π z / ζ z) ∂lam` for `densityKL`. -/
theorem densityKL_eq_integral {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (π ζ : Ω → ℝ) :
    densityKL lam π ζ = ∫ z, π z * Real.log (π z / ζ z) ∂lam :=
  InformationTheory.densityKLDiv_def lam π ζ

/-- The extended-nonnegative Kullback–Leibler divergence between `densityMeasure lam π` and
`densityMeasure lam ζ`. -/
def extDensityKL {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (π ζ : Ω → ℝ) : ℝ≥0∞ :=
  InformationTheory.klDiv (densityMeasure lam π) (densityMeasure lam ζ)

/-- Definitional unfolding of `extDensityKL`. -/
theorem extDensityKL_def {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (π ζ : Ω → ℝ) :
    extDensityKL lam π ζ =
      InformationTheory.klDiv (densityMeasure lam π) (densityMeasure lam ζ) := by
  rfl

/-- When `densityMeasure lam π` is not absolutely continuous with respect to `densityMeasure lam ζ`,
`extDensityKL lam π ζ` equals `∞`. -/
theorem extDensityKL_eq_top_of_not_ac {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {π ζ : Ω → ℝ} (h : ¬ densityMeasure lam π ≪ densityMeasure lam ζ) :
    extDensityKL lam π ζ = ∞ :=
  InformationTheory.klDiv_of_not_ac h

private lemma densityMeasure_eq_withDensity_div
    {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} {π ζ : Ω → ℝ}
    (hπ : AEMeasurable π lam) (hπ0 : ∀ᵐ z ∂lam, 0 ≤ π z)
    (hζ : AEMeasurable ζ lam) (hζ0 : ∀ᵐ z ∂lam, 0 ≤ ζ z)
    (hac : densityMeasure lam π ≪ densityMeasure lam ζ) :
    densityMeasure lam π =
      (densityMeasure lam ζ).withDensity fun z ↦ ENNReal.ofReal (π z / ζ z) := by
  let π₀ := hπ.mk π
  let ζ₀ := hζ.mk ζ
  have hπm : Measurable π₀ := hπ.measurable_mk
  have hζm : Measurable ζ₀ := hζ.measurable_mk
  have hZ₀ : MeasurableSet {z | ζ₀ z = 0} := hζm (measurableSet_singleton 0)
  have hP_eq : densityMeasure lam π = densityMeasure lam π₀ :=
    withDensity_congr_ae (hπ.ae_eq_mk.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hQ_eq : densityMeasure lam ζ = densityMeasure lam ζ₀ :=
    withDensity_congr_ae (hζ.ae_eq_mk.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  have hQ₀ : densityMeasure lam ζ₀ {z | ζ₀ z = 0} = 0 := by
    rw [densityMeasure_apply lam ζ₀ hZ₀,
      setLIntegral_eq_zero_iff' hZ₀ hζm.ennreal_ofReal.aemeasurable]
    exact ae_of_all _ fun z hz ↦ by simp [mem_ofPred_eq.mp hz]
  have hP₀ : densityMeasure lam π₀ {z | ζ₀ z = 0} = 0 := by
    rw [← hP_eq]; exact hac (hQ_eq ▸ hQ₀)
  rw [densityMeasure_apply lam π₀ hZ₀,
    setLIntegral_eq_zero_iff' hZ₀ hπm.ennreal_ofReal.aemeasurable] at hP₀
  have hmul : (lam.withDensity fun z ↦ ENNReal.ofReal (ζ₀ z)).withDensity
      (fun z ↦ ENNReal.ofReal (π₀ z / ζ₀ z)) =
      lam.withDensity fun z ↦ ENNReal.ofReal (ζ₀ z) * ENNReal.ofReal (π₀ z / ζ₀ z) :=
    (withDensity_mul lam hζm.ennreal_ofReal (hπm.div hζm).ennreal_ofReal).symm
  have hdiv_congr : (densityMeasure lam ζ).withDensity (fun z ↦ ENNReal.ofReal (π z / ζ z)) =
      (lam.withDensity fun z ↦ ENNReal.ofReal (ζ₀ z)).withDensity
        fun z ↦ ENNReal.ofReal (π₀ z / ζ₀ z) := by
    rw [hQ_eq, densityMeasure_def]
    refine withDensity_congr_ae ((densityMeasure_absolutelyContinuous lam ζ₀).ae_le ?_)
    filter_upwards [hπ.ae_eq_mk, hζ.ae_eq_mk] with z hzπ hzζ
    rw [hzπ, hzζ]
  rw [hP_eq, hdiv_congr, densityMeasure_def, hmul]
  refine withDensity_congr_ae ?_
  filter_upwards [hP₀, hπ.ae_eq_mk, hζ.ae_eq_mk, hπ0, hζ0] with z hz hzπ hzζ hπz0 hζz0
  have hπ₀0 : 0 ≤ π₀ z := by dsimp only [π₀]; rw [← hzπ]; exact hπz0
  have hζ₀0 : 0 ≤ ζ₀ z := by dsimp only [ζ₀]; rw [← hzζ]; exact hζz0
  rcases eq_or_lt_of_le hζ₀0 with hζz | hζpos
  · have hπz : π₀ z = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.1 (hz (mem_ofPred_eq.mpr hζz.symm))) hπ₀0
    simp [← hζz, hπz]
  · rw [← ENNReal.ofReal_mul hζpos.le, mul_div_cancel₀ _ hζpos.ne']

private lemma densityKL_nonneg_of_ac
    {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {π ζ : Ω → ℝ} (hπ : InformationTheory.IsProbDensity lam π)
    (hζ : InformationTheory.IsProbDensity lam ζ)
    (hac : densityMeasure lam π ≪ densityMeasure lam ζ)
    (hint : Integrable (fun z ↦ π z * Real.log (π z / ζ z)) lam) :
    0 ≤ densityKL lam π ζ ∧
      extDensityKL lam π ζ = ENNReal.ofReal (densityKL lam π ζ) := by
  set P := densityMeasure lam π
  set Q := densityMeasure lam ζ
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_densityMeasure hπ
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_densityMeasure hζ
  have hPQ : P = Q.withDensity fun z ↦ ENNReal.ofReal (π z / ζ z) :=
    densityMeasure_eq_withDensity_div hπ.aemeasurable hπ.ae_nonneg hζ.aemeasurable hζ.ae_nonneg hac
  have hdiv_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (π z / ζ z)) Q :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hπ.aemeasurable.div hζ.aemeasurable).mono_ac (densityMeasure_absolutelyContinuous lam ζ))
  have hrn : P.rnDeriv Q =ᵐ[P] fun z ↦ ENNReal.ofReal (π z / ζ z) := by
    refine hac.ae_le ?_
    rw [hPQ]
    exact Measure.rnDeriv_withDensity₀ Q hdiv_meas
  have hP_nonneg : ∀ᵐ z ∂P, 0 ≤ π z / ζ z := by
    filter_upwards [(densityMeasure_absolutelyContinuous lam π).ae_le hπ.ae_nonneg,
      (densityMeasure_absolutelyContinuous lam π).ae_le hζ.ae_nonneg] with z hp hq
    exact div_nonneg hp hq
  have hllr : llr P Q =ᵐ[P] fun z ↦ Real.log (π z / ζ z) := by
    filter_upwards [hrn, hP_nonneg] with z hz hdiv
    rw [llr_def]
    dsimp only
    rw [hz, ENNReal.toReal_ofReal hdiv]
  have hint_log : Integrable (fun z ↦ Real.log (π z / ζ z)) P := by
    have hP_def : P = lam.withDensity fun z ↦ ENNReal.ofReal (π z) := densityMeasure_def lam π
    rw [hP_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hπ.aemeasurable hπ.ae_nonneg]
    simpa [smul_eq_mul] using hint
  have hint_llr : Integrable (llr P Q) P := (integrable_congr hllr).2 hint_log
  have hint_eq : ∫ z, llr P Q z ∂P = densityKL lam π ζ := by
    rw [integral_congr_ae hllr, integral_densityMeasure hπ.aemeasurable hπ.ae_nonneg,
      densityKL_eq_integral]
  have hnonneg : 0 ≤ densityKL lam π ζ := by
    have hgibbs := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hint_llr
    rwa [hint_eq, probReal_univ, probReal_univ, add_sub_cancel_right] at hgibbs
  refine ⟨hnonneg, ?_⟩
  rw [extDensityKL_def, InformationTheory.klDiv_of_ac_of_integrable hac hint_llr,
    hint_eq, probReal_univ, probReal_univ, add_sub_cancel_right]

/-- If `π` and `ζ` are a.e. measurable and `ζ` is strictly positive a.e. (`lam`), then
`densityMeasure lam π ≪ densityMeasure lam ζ`. -/
theorem densityMeasure_absolutelyContinuous_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} {π ζ : Ω → ℝ}
    (hπ : AEMeasurable π lam) (hζ : AEMeasurable ζ lam) (hζpos : ∀ᵐ z ∂lam, 0 < ζ z) :
    densityMeasure lam π ≪ densityMeasure lam ζ := by
  have hmul : (lam.withDensity fun z ↦ ENNReal.ofReal (ζ z)).withDensity
      (fun z ↦ ENNReal.ofReal (π z / ζ z)) =
      lam.withDensity fun z ↦ ENNReal.ofReal (ζ z) * ENNReal.ofReal (π z / ζ z) :=
    (withDensity_mul₀ hζ.ennreal_ofReal (hπ.div hζ).ennreal_ofReal).symm
  have heq : densityMeasure lam π =
      (densityMeasure lam ζ).withDensity fun z ↦ ENNReal.ofReal (π z / ζ z) := by
    rw [densityMeasure_def, densityMeasure_def, hmul]
    refine withDensity_congr_ae (hζpos.mono fun z hz ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul hz.le, mul_div_cancel₀ _ hz.ne']
  rw [heq]
  exact withDensity_absolutelyContinuous _ _

/-- Under absolute continuity `densityMeasure lam π ≪ densityMeasure lam ζ` and integrability of
`π * log (π / ζ)`, the extended KL divergence equals `ENNReal.ofReal` of `densityKL`. -/
theorem extDensityKL_eq_ofReal_densityKL
    {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {π ζ : Ω → ℝ} (hπ : InformationTheory.IsProbDensity lam π)
    (hζ : InformationTheory.IsProbDensity lam ζ)
    (hac : densityMeasure lam π ≪ densityMeasure lam ζ)
    (hint : Integrable (fun z ↦ π z * Real.log (π z / ζ z)) lam) :
    extDensityKL lam π ζ = ENNReal.ofReal (densityKL lam π ζ) :=
  (densityKL_nonneg_of_ac hπ hζ hac hint).2

/-! ### Reference-Regularised and Boltzmann–Shannon Entropy-Regularised OT -/

/-- The reference-regularised optimal transport objective
`∫⁻ z, c z ∂π + ε * klDiv π φ` on measures. -/
def regOTObj {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) (φ π : Measure (ΩS × ΩT)) : ℝ≥0∞ :=
  ∫⁻ z, c z ∂π + ε * InformationTheory.klDiv π φ

/-- Definitional unfolding of `regOTObj`. -/
theorem regOTObj_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) (φ π : Measure (ΩS × ΩT)) :
    regOTObj c ε φ π = ∫⁻ z, c z ∂π + ε * InformationTheory.klDiv π φ := by
  rfl

/-- `IsRegOTMinimizer c ε φ K π` asserts that `π ∈ K` and `π` minimizes `regOTObj c ε φ` over
`K`. -/
def IsRegOTMinimizer {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) (φ : Measure (ΩS × ΩT))
    (K : Set (Measure (ΩS × ΩT))) (π : Measure (ΩS × ΩT)) : Prop :=
  π ∈ K ∧ IsMinOn (regOTObj c ε φ) K π

/-- Definitional unfolding of `IsRegOTMinimizer`. -/
theorem isRegOTMinimizer_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) (φ : Measure (ΩS × ΩT))
    (K : Set (Measure (ΩS × ΩT))) (π : Measure (ΩS × ΩT)) :
    IsRegOTMinimizer c ε φ K π = (π ∈ K ∧ IsMinOn (regOTObj c ε φ) K π) := by
  rfl

/-- Pointwise characterization of `IsRegOTMinimizer`. -/
@[simp]
theorem isRegOTMinimizer_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {φ : Measure (ΩS × ΩT)}
    {K : Set (Measure (ΩS × ΩT))} {π : Measure (ΩS × ΩT)} :
    IsRegOTMinimizer c ε φ K π ↔
      π ∈ K ∧ ∀ σ ∈ K, regOTObj c ε φ π ≤ regOTObj c ε φ σ :=
  Iff.rfl

/-- The set of minimizers of `regOTObj c ε φ` within `K`. -/
def regOTMinimizerSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) (φ : Measure (ΩS × ΩT))
    (K : Set (Measure (ΩS × ΩT))) : Set (Measure (ΩS × ΩT)) :=
  {π | IsRegOTMinimizer c ε φ K π}

/-- Definitional unfolding of `regOTMinimizerSet`. -/
theorem regOTMinimizerSet_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) (φ : Measure (ΩS × ΩT))
    (K : Set (Measure (ΩS × ΩT))) :
    regOTMinimizerSet c ε φ K = {π | IsRegOTMinimizer c ε φ K π} := by
  rfl

/-- Membership characterization for `regOTMinimizerSet`. -/
@[simp]
theorem mem_regOTMinimizerSet_iff {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {φ : Measure (ΩS × ΩT)}
    {K : Set (Measure (ΩS × ΩT))} {π : Measure (ΩS × ΩT)} :
    π ∈ regOTMinimizerSet c ε φ K ↔ IsRegOTMinimizer c ε φ K π :=
  Iff.rfl

/-- Any coupling attaining the minimum of `regOTObj c ε (μ.prod ν)` over `couplingSet μ ν`
has objective value equal to `TauCeti.entropicTransportCost c ε μ ν`. -/
theorem regOTObj_prod_eq {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {μ : Measure ΩS} {ν : Measure ΩT}
    {π : Measure (ΩS × ΩT)}
    (hmin : IsRegOTMinimizer c ε (μ.prod ν) (couplingSet μ ν) π) :
    regOTObj c ε (μ.prod ν) π = TauCeti.entropicTransportCost c ε μ ν :=
  le_antisymm
    (TauCeti.le_entropicTransportCost fun _ hσ ↦ hmin.2 hσ)
    (TauCeti.entropicTransportCost_le hmin.1 c ε)

/-- Minimizing `regOTObj c ε (μ.prod ν)` over `couplingSet μ ν` is equivalent to belonging to
`couplingSet μ ν` and attaining `TauCeti.entropicTransportCost c ε μ ν`. -/
theorem isRegOTMinimizer_couplingSet_prod_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {μ : Measure ΩS} {ν : Measure ΩT}
    {π : Measure (ΩS × ΩT)} :
    IsRegOTMinimizer c ε (μ.prod ν) (couplingSet μ ν) π ↔
      π ∈ couplingSet μ ν ∧
        regOTObj c ε (μ.prod ν) π = TauCeti.entropicTransportCost c ε μ ν :=
  ⟨fun hmin ↦ ⟨hmin.1, regOTObj_prod_eq hmin⟩, fun ⟨hπ, heq⟩ ↦
    ⟨hπ, fun _ hσ ↦ heq.trans_le (TauCeti.entropicTransportCost_le hσ c ε)⟩⟩

/-- The density-form reference-regularised optimal transport objective
`densityKantorovichObj lam c π + ε * densityKL lam π φ`. -/
def densityRegOTObj {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (φ π : ΩS × ΩT → ℝ) : ℝ :=
  densityKantorovichObj lam c π + ε * densityKL lam π φ

/-- Definitional unfolding of `densityRegOTObj`. -/
theorem densityRegOTObj_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (φ π : ΩS × ΩT → ℝ) :
    densityRegOTObj lam c ε φ π = densityKantorovichObj lam c π + ε * densityKL lam π φ := by
  rfl

/-- `IsDensityRegOTMinimizer lam c ε φ K π` asserts that `π ∈ K` and `π` minimizes
`densityRegOTObj lam c ε φ` over `K`. -/
def IsDensityRegOTMinimizer {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (φ : ΩS × ΩT → ℝ)
    (K : Set (ΩS × ΩT → ℝ)) (π : ΩS × ΩT → ℝ) : Prop :=
  π ∈ K ∧ IsMinOn (densityRegOTObj lam c ε φ) K π

/-- Definitional unfolding of `IsDensityRegOTMinimizer`. -/
theorem isDensityRegOTMinimizer_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (φ : ΩS × ΩT → ℝ)
    (K : Set (ΩS × ΩT → ℝ)) (π : ΩS × ΩT → ℝ) :
    IsDensityRegOTMinimizer lam c ε φ K π =
      (π ∈ K ∧ IsMinOn (densityRegOTObj lam c ε φ) K π) := by
  rfl

/-- Pointwise characterization of `IsDensityRegOTMinimizer`. -/
@[simp]
theorem isDensityRegOTMinimizer_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {ε : ℝ} {φ : ΩS × ΩT → ℝ}
    {K : Set (ΩS × ΩT → ℝ)} {π : ΩS × ΩT → ℝ} :
    IsDensityRegOTMinimizer lam c ε φ K π ↔
      π ∈ K ∧ ∀ σ ∈ K, densityRegOTObj lam c ε φ π ≤ densityRegOTObj lam c ε φ σ :=
  Iff.rfl

/-- The set of minimizers of `densityRegOTObj lam c ε φ` within `K`. -/
def densityRegOTMinimizerSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (φ : ΩS × ΩT → ℝ)
    (K : Set (ΩS × ΩT → ℝ)) : Set (ΩS × ΩT → ℝ) :=
  {π | IsDensityRegOTMinimizer lam c ε φ K π}

/-- Definitional unfolding of `densityRegOTMinimizerSet`. -/
theorem densityRegOTMinimizerSet_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (φ : ΩS × ΩT → ℝ)
    (K : Set (ΩS × ΩT → ℝ)) :
    densityRegOTMinimizerSet lam c ε φ K =
      {π | IsDensityRegOTMinimizer lam c ε φ K π} := by
  rfl

/-- Membership characterization for `densityRegOTMinimizerSet`. -/
@[simp]
theorem mem_densityRegOTMinimizerSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {ε : ℝ} {φ : ΩS × ΩT → ℝ}
    {K : Set (ΩS × ΩT → ℝ)} {π : ΩS × ΩT → ℝ} :
    π ∈ densityRegOTMinimizerSet lam c ε φ K ↔ IsDensityRegOTMinimizer lam c ε φ K π :=
  Iff.rfl

private lemma densityRegOTObj_nonneg_and_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)}
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0} {φ π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hφ : InformationTheory.IsProbDensity lam φ)
    (hπ : InformationTheory.IsProbDensity lam π)
    (hac : densityMeasure lam π ≪ densityMeasure lam φ)
    (hintc : Integrable (fun z ↦ c z * π z) lam)
    (hintKL : Integrable (fun z ↦ π z * Real.log (π z / φ z)) lam) :
    0 ≤ densityRegOTObj lam c ε φ π ∧
      regOTObj (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam φ)
        (densityMeasure lam π) = ENNReal.ofReal (densityRegOTObj lam c ε φ π) := by
  obtain ⟨hKL0, hKLeq⟩ := densityKL_nonneg_of_ac hπ hφ hac hintKL
  have hc_nn : 0 ≤ densityKantorovichObj lam c π :=
    integral_nonneg_of_ae (hπ.ae_nonneg.mono fun z hz ↦ mul_nonneg (hc0 z) hz)
  have heps_nn : 0 ≤ (ε : ℝ) * densityKL lam π φ := mul_nonneg ε.coe_nonneg hKL0
  refine ⟨add_nonneg hc_nn heps_nn, ?_⟩
  rw [regOTObj_def, ← kantorovichObj_def,
    kantorovichObj_densityMeasure_eq hc0 hπ.aemeasurable hπ.ae_nonneg hintc,
    ← extDensityKL_def, hKLeq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ε.coe_nonneg,
    ← ENNReal.ofReal_add hc_nn heps_nn, densityRegOTObj_def]

/-- On probability densities `π` and `φ` with `densityMeasure lam π ≪ densityMeasure lam φ` and
integrable cost and log-ratio terms, `regOTObj` equals `ENNReal.ofReal` of `densityRegOTObj`. -/
theorem regOTObj_densityMeasure_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)}
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0} {φ π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hφ : InformationTheory.IsProbDensity lam φ)
    (hπ : InformationTheory.IsProbDensity lam π)
    (hac : densityMeasure lam π ≪ densityMeasure lam φ)
    (hintc : Integrable (fun z ↦ c z * π z) lam)
    (hintKL : Integrable (fun z ↦ π z * Real.log (π z / φ z)) lam) :
    regOTObj (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam φ)
        (densityMeasure lam π) =
      ENNReal.ofReal (densityRegOTObj lam c ε φ π) :=
  (densityRegOTObj_nonneg_and_eq hc0 hφ hπ hac hintc hintKL).2

/-- Equivalence between measure-level reference-regularised OT minimization over
`densityMeasure lam '' K` and density-level minimization for `π ∈ K` over `K`. -/
theorem isRegOTMinimizer_densityMeasure_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)}
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0} {φ : ΩS × ΩT → ℝ} {K : Set (ΩS × ΩT → ℝ)}
    {π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hφ : InformationTheory.IsProbDensity lam φ)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hacK : ∀ σ ∈ K, densityMeasure lam σ ≪ densityMeasure lam φ)
    (hintcK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hintKLK : ∀ σ ∈ K, Integrable (fun z ↦ σ z * Real.log (σ z / φ z)) lam)
    (hπK : π ∈ K) :
    IsRegOTMinimizer (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam φ)
        (densityMeasure lam '' K) (densityMeasure lam π) ↔
      IsDensityRegOTMinimizer lam c ε φ K π := by
  rw [isRegOTMinimizer_iff, isDensityRegOTMinimizer_iff,
    and_iff_right (mem_image_of_mem _ hπK), and_iff_right hπK,
    Set.forall_mem_image,
    regOTObj_densityMeasure_eq hc0 hφ (hK π hπK) (hacK π hπK) (hintcK π hπK) (hintKLK π hπK)]
  refine forall₂_congr fun σ hσ ↦ ?_
  obtain ⟨hnn, heq⟩ := densityRegOTObj_nonneg_and_eq hc0 hφ (hK σ hσ) (hacK σ hσ)
    (hintcK σ hσ) (hintKLK σ hσ)
  rw [heq, ENNReal.ofReal_le_ofReal_iff hnn]

/-- The normalized uniform probability measure `(lam Set.univ)⁻¹ • lam`. -/
def uniformProbMeasure {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) : Measure Ω :=
  (lam Set.univ)⁻¹ • lam

/-- Definitional unfolding of `uniformProbMeasure`. -/
theorem uniformProbMeasure_def {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) :
    uniformProbMeasure lam = (lam Set.univ)⁻¹ • lam := by
  rfl

/-- The constant uniform probability density `fun _ ↦ (lam.real Set.univ)⁻¹` with respect to
`lam`. -/
def uniformDensity {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) : Ω → ℝ :=
  fun _ ↦ (lam.real Set.univ)⁻¹

/-- Definitional unfolding of `uniformDensity`. -/
theorem uniformDensity_def {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) :
    uniformDensity lam = fun _ ↦ (lam.real Set.univ)⁻¹ := by
  rfl

/-- For a nonzero finite measure `lam`, `uniformProbMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_uniformProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤) :
    IsProbabilityMeasure (uniformProbMeasure lam) :=
  ⟨by rw [uniformProbMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 htop]⟩

/-- For a nonzero finite measure `lam`, `uniformDensity lam` is a probability density with respect
to `lam`. -/
theorem isProbDensity_uniformDensity {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤) :
    InformationTheory.IsProbDensity lam (uniformDensity lam) := by
  have hfin : IsFiniteMeasure lam := ⟨lt_top_iff_ne_top.mpr htop⟩
  rw [InformationTheory.isProbDensity_iff]
  refine ⟨measurable_const.aemeasurable, ae_of_all _ fun _ ↦ inv_nonneg.2 ENNReal.toReal_nonneg,
    integrable_const _, ?_⟩
  have hpos : 0 < lam.real Set.univ := ENNReal.toReal_pos h0 htop
  rw [uniformDensity_def, integral_const, smul_eq_mul, mul_inv_cancel₀ hpos.ne']

/-- The Radon–Nikodym measure induced by `uniformDensity lam` equals `uniformProbMeasure lam`. -/
theorem densityMeasure_uniformDensity_eq {Ω : Type*} [MeasurableSpace Ω]
    (lam : Measure Ω) :
    densityMeasure lam (uniformDensity lam) = uniformProbMeasure lam := by
  rw [densityMeasure_def, uniformDensity_def, withDensity_const, uniformProbMeasure_def]
  rcases eq_or_ne (lam Set.univ) 0 with h0 | h0
  · have hlam : lam = 0 := Measure.measure_univ_eq_zero.mp h0
    simp [hlam]
  · rcases eq_or_ne (lam Set.univ) ⊤ with htop | htop
    · simp [MeasureTheory.measureReal_def, htop]
    · have hpos : 0 < lam.real Set.univ := ENNReal.toReal_pos h0 htop
      rw [ENNReal.ofReal_inv_of_pos hpos, MeasureTheory.measureReal_def,
        ENNReal.ofReal_toReal htop]

/-- The Boltzmann–Shannon entropy-regularised optimal transport objective on measures,
specializing the reference measure to `uniformProbMeasure lam`. -/
def boltzmannRegOTObj {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0)
    (π : Measure (ΩS × ΩT)) : ℝ≥0∞ :=
  regOTObj c ε (uniformProbMeasure lam) π

/-- Definitional unfolding of `boltzmannRegOTObj`. -/
theorem boltzmannRegOTObj_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0)
    (π : Measure (ΩS × ΩT)) :
    boltzmannRegOTObj lam c ε π = regOTObj c ε (uniformProbMeasure lam) π := by
  rfl

/-- `IsBoltzmannRegOTMinimizer lam c ε K π` asserts that `π ∈ K` and `π` minimizes
`boltzmannRegOTObj lam c ε` over `K`. -/
def IsBoltzmannRegOTMinimizer {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0)
    (K : Set (Measure (ΩS × ΩT))) (π : Measure (ΩS × ΩT)) : Prop :=
  IsRegOTMinimizer c ε (uniformProbMeasure lam) K π

/-- Definitional unfolding of `IsBoltzmannRegOTMinimizer`. -/
theorem isBoltzmannRegOTMinimizer_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0)
    (K : Set (Measure (ΩS × ΩT))) (π : Measure (ΩS × ΩT)) :
    IsBoltzmannRegOTMinimizer lam c ε K π =
      IsRegOTMinimizer c ε (uniformProbMeasure lam) K π := by
  rfl

/-- Pointwise characterization of `IsBoltzmannRegOTMinimizer`. -/
@[simp]
theorem isBoltzmannRegOTMinimizer_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0}
    {K : Set (Measure (ΩS × ΩT))} {π : Measure (ΩS × ΩT)} :
    IsBoltzmannRegOTMinimizer lam c ε K π ↔
      π ∈ K ∧ ∀ σ ∈ K, boltzmannRegOTObj lam c ε π ≤ boltzmannRegOTObj lam c ε σ :=
  Iff.rfl

/-- The set of minimizers of `boltzmannRegOTObj lam c ε` within `K`. -/
def boltzmannRegOTMinimizerSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0)
    (K : Set (Measure (ΩS × ΩT))) : Set (Measure (ΩS × ΩT)) :=
  regOTMinimizerSet c ε (uniformProbMeasure lam) K

/-- Definitional unfolding of `boltzmannRegOTMinimizerSet`. -/
theorem boltzmannRegOTMinimizerSet_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0)
    (K : Set (Measure (ΩS × ΩT))) :
    boltzmannRegOTMinimizerSet lam c ε K =
      regOTMinimizerSet c ε (uniformProbMeasure lam) K := by
  rfl

/-- Membership characterization for `boltzmannRegOTMinimizerSet`. -/
@[simp]
theorem mem_boltzmannRegOTMinimizerSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0}
    {K : Set (Measure (ΩS × ΩT))} {π : Measure (ΩS × ΩT)} :
    π ∈ boltzmannRegOTMinimizerSet lam c ε K ↔ IsBoltzmannRegOTMinimizer lam c ε K π :=
  Iff.rfl

/-- The density-form Boltzmann–Shannon entropy-regularised optimal transport objective,
specializing the reference density to `uniformDensity lam`. -/
def densityBoltzmannRegOTObj {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (π : ΩS × ΩT → ℝ) : ℝ :=
  densityRegOTObj lam c ε (uniformDensity lam) π

/-- Definitional unfolding of `densityBoltzmannRegOTObj`. -/
theorem densityBoltzmannRegOTObj_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (π : ΩS × ΩT → ℝ) :
    densityBoltzmannRegOTObj lam c ε π = densityRegOTObj lam c ε (uniformDensity lam) π := by
  rfl

/-- `IsDensityBoltzmannRegOTMinimizer lam c ε K π` asserts that `π ∈ K` and `π` minimizes
`densityBoltzmannRegOTObj lam c ε` over `K`. -/
def IsDensityBoltzmannRegOTMinimizer
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ)
    (K : Set (ΩS × ΩT → ℝ)) (π : ΩS × ΩT → ℝ) : Prop :=
  IsDensityRegOTMinimizer lam c ε (uniformDensity lam) K π

/-- Definitional unfolding of `IsDensityBoltzmannRegOTMinimizer`. -/
theorem isDensityBoltzmannRegOTMinimizer_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ)
    (K : Set (ΩS × ΩT → ℝ)) (π : ΩS × ΩT → ℝ) :
    IsDensityBoltzmannRegOTMinimizer lam c ε K π =
      IsDensityRegOTMinimizer lam c ε (uniformDensity lam) K π := by
  rfl

/-- Pointwise characterization of `IsDensityBoltzmannRegOTMinimizer`. -/
@[simp]
theorem isDensityBoltzmannRegOTMinimizer_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {ε : ℝ}
    {K : Set (ΩS × ΩT → ℝ)} {π : ΩS × ΩT → ℝ} :
    IsDensityBoltzmannRegOTMinimizer lam c ε K π ↔
      π ∈ K ∧ ∀ σ ∈ K, densityBoltzmannRegOTObj lam c ε π ≤ densityBoltzmannRegOTObj lam c ε σ :=
  Iff.rfl

/-- The set of minimizers of `densityBoltzmannRegOTObj lam c ε` within `K`. -/
def densityBoltzmannRegOTMinimizerSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ)
    (K : Set (ΩS × ΩT → ℝ)) : Set (ΩS × ΩT → ℝ) :=
  densityRegOTMinimizerSet lam c ε (uniformDensity lam) K

/-- Definitional unfolding of `densityBoltzmannRegOTMinimizerSet`. -/
theorem densityBoltzmannRegOTMinimizerSet_def
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ)
    (K : Set (ΩS × ΩT → ℝ)) :
    densityBoltzmannRegOTMinimizerSet lam c ε K =
      densityRegOTMinimizerSet lam c ε (uniformDensity lam) K := by
  rfl

/-- Membership characterization for `densityBoltzmannRegOTMinimizerSet`. -/
@[simp]
theorem mem_densityBoltzmannRegOTMinimizerSet_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c : ΩS × ΩT → ℝ} {ε : ℝ}
    {K : Set (ΩS × ΩT → ℝ)} {π : ΩS × ΩT → ℝ} :
    π ∈ densityBoltzmannRegOTMinimizerSet lam c ε K ↔
      IsDensityBoltzmannRegOTMinimizer lam c ε K π :=
  Iff.rfl

private lemma absolutelyContinuous_densityMeasure_uniformDensity
    {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (p : Ω → ℝ) (htop : lam Set.univ ≠ ⊤) :
    densityMeasure lam p ≪ densityMeasure lam (uniformDensity lam) := by
  rw [densityMeasure_uniformDensity_eq, uniformProbMeasure_def]
  exact (densityMeasure_absolutelyContinuous lam p).smul_right
    (ENNReal.inv_ne_zero.2 htop)

/-- Bridge between measure-level and density-level Boltzmann–Shannon entropy-regularised OT
objectives on a nonzero finite reference measure `lam`. -/
theorem boltzmannRegOTObj_densityMeasure_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0} {π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hπ : InformationTheory.IsProbDensity lam π)
    (hintc : Integrable (fun z ↦ c z * π z) lam)
    (hintKL : Integrable (fun z ↦ π z * Real.log (π z / uniformDensity lam z)) lam) :
    boltzmannRegOTObj lam (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam π) =
      ENNReal.ofReal (densityBoltzmannRegOTObj lam c ε π) := by
  rw [boltzmannRegOTObj_def, ← densityMeasure_uniformDensity_eq, densityBoltzmannRegOTObj_def]
  exact regOTObj_densityMeasure_eq hc0 (isProbDensity_uniformDensity h0 htop) hπ
    (absolutelyContinuous_densityMeasure_uniformDensity lam π htop) hintc hintKL

/-- Equivalence between measure-level and density-level Boltzmann–Shannon entropy-regularised OT
minimization for `π ∈ K` on a nonzero finite reference measure `lam`. -/
theorem isBoltzmannRegOTMinimizer_densityMeasure_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0} {K : Set (ΩS × ΩT → ℝ)} {π : ΩS × ΩT → ℝ}
    (hc0 : ∀ z, 0 ≤ c z) (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hintcK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hintKLK : ∀ σ ∈ K,
      Integrable (fun z ↦ σ z * Real.log (σ z / uniformDensity lam z)) lam)
    (hπK : π ∈ K) :
    IsBoltzmannRegOTMinimizer lam (fun z ↦ ENNReal.ofReal (c z)) ε
        (densityMeasure lam '' K) (densityMeasure lam π) ↔
      IsDensityBoltzmannRegOTMinimizer lam c ε K π := by
  rw [isBoltzmannRegOTMinimizer_def, ← densityMeasure_uniformDensity_eq,
    isDensityBoltzmannRegOTMinimizer_def]
  exact isRegOTMinimizer_densityMeasure_iff hc0 (isProbDensity_uniformDensity h0 htop)
    hK (fun σ _ ↦ absolutelyContinuous_densityMeasure_uniformDensity lam σ htop)
    hintcK hintKLK hπK

/-- For a probability density `π` with respect to a nonzero finite measure `lam`, the density-form
Kullback–Leibler divergence to `uniformDensity lam` equals the negative Boltzmann–Shannon entropy
`∫ z, π z * Real.log (π z) ∂lam` plus `Real.log (lam.real Set.univ)`. -/
theorem densityKL_uniformDensity_eq {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤) {π : Ω → ℝ}
    (hπ : InformationTheory.IsProbDensity lam π)
    (hint : Integrable (fun z ↦ π z * Real.log (π z)) lam) :
    densityKL lam π (uniformDensity lam) =
      (∫ z, π z * Real.log (π z) ∂lam) + Real.log (lam.real Set.univ) := by
  have hpos : 0 < lam.real Set.univ := ENNReal.toReal_pos h0 htop
  rw [densityKL_eq_integral]
  have hae : (fun z ↦ π z * Real.log (π z / uniformDensity lam z)) =ᵐ[lam]
      fun z ↦ π z * Real.log (π z) + π z * Real.log (lam.real Set.univ) := by
    filter_upwards [hπ.ae_nonneg] with z hz
    rw [uniformDensity_def]
    dsimp only
    rcases eq_or_lt_of_le hz with hπ0 | hπpos
    · rw [← hπ0]
      ring
    · rw [div_inv_eq_mul, Real.log_mul hπpos.ne' hpos.ne', mul_add]
  rw [integral_congr_ae hae, integral_add hint (hπ.integrable.mul_const _),
    integral_mul_const, hπ.integral_eq_one, one_mul]

/-- For a probability density `π` with respect to a nonzero finite measure `lam`, the density-form
Boltzmann–Shannon entropy-regularised optimal transport objective decomposes into the Kantorovich
cost, `ε` times the negative Boltzmann–Shannon entropy `∫ z, π z * Real.log (π z) ∂lam`, and the
constant offset `ε * Real.log (lam.real Set.univ)`. -/
theorem densityBoltzmannRegOTObj_eq_add_log_univ
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT] {lam : Measure (ΩS × ΩT)}
    (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤) (c : ΩS × ΩT → ℝ) (ε : ℝ)
    {π : ΩS × ΩT → ℝ} (hπ : InformationTheory.IsProbDensity lam π)
    (hint : Integrable (fun z ↦ π z * Real.log (π z)) lam) :
    densityBoltzmannRegOTObj lam c ε π =
      densityKantorovichObj lam c π + ε * (∫ z, π z * Real.log (π z) ∂lam) +
        ε * Real.log (lam.real Set.univ) := by
  rw [densityBoltzmannRegOTObj_def, densityRegOTObj_def,
    densityKL_uniformDensity_eq h0 htop hπ hint, mul_add, ← add_assoc]

end Papers.arxiv_2212_13912
