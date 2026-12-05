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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr

import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Density

/-!
# Fully Probabilistic Design and the Extended Gibbs Kernel

Formalization of the Fully Probabilistic Design (FPD) optimization problem and the extended Gibbs
kernel construction from Boufelja Y., Quinn, Corless, and Shorten,
*Fully Probabilistic Design for Optimal Transport* (`arXiv:2212.13912v1`).

## Main declarations

- Measure-level FPD problem: `Papers.arxiv_2212_13912.fpdObj`,
  `Papers.arxiv_2212_13912.IsFPDMinimizer`, `Papers.arxiv_2212_13912.IsFPDMinimizerAC`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet`, and
  `Papers.arxiv_2212_13912.isFPDMinimizerAC_iff_isFPDMinimizer`.
- Density-level FPD problem: `Papers.arxiv_2212_13912.densityFPDObj`,
  `Papers.arxiv_2212_13912.IsDensityFPDMinimizer`,
  `Papers.arxiv_2212_13912.densityFPDMinimizerSet`, and
  `Papers.arxiv_2212_13912.toReal_fpdObj_withDensity`.
- Gibbs kernel, normalizing constants, and extended Gibbs kernel:
  `Papers.arxiv_2212_13912.gibbsKernel`, `Papers.arxiv_2212_13912.gibbsNormConst`,
  `Papers.arxiv_2212_13912.densityGibbsNormConst`,
  `Papers.arxiv_2212_13912.extendedGibbsMeasure`,
  `Papers.arxiv_2212_13912.extendedGibbsDensity`, normalizing-constant bounds (`(0, 1]`),
  absolute-continuity equivalences, density normalization (`InformationTheory.IsProbDensity`),
  `withDensity` compatibility, and
  `Papers.arxiv_2212_13912.fpdObj_extendedGibbsMeasure_ne_top_iff`.

## Source correspondence

- `Fully_Probabilistic_Design_for_Optimal_Transport.tex`:
  - Section 3, Eq. (6): `fpdObj`, `IsFPDMinimizer`,
    `IsFPDMinimizerAC`, `fpdMinimizerSet`, `isFPDMinimizerAC_iff_isFPDMinimizer`,
    `IsFPDMinimizer.absolutelyContinuous`, `mem_fpdMinimizerSet_iff_ac`, `densityFPDObj`,
    `IsDensityFPDMinimizer`, `densityFPDMinimizerSet`.
  - Section 4.1, Eq. (8) (lines 302–303) and Remark 3 (line 328):
    `gibbsKernel`, `gibbsNormConst`, `densityGibbsNormConst`, `extendedGibbsMeasure`,
    `extendedGibbsDensity`, `gibbsNormConst_pos`, `gibbsNormConst_le_one`,
    `neg_log_gibbsNormConst_nonneg`, `densityGibbsNormConst_pos`, `densityGibbsNormConst_le_one`,
    `neg_log_densityGibbsNormConst_nonneg`, `isProbabilityMeasure_extendedGibbsMeasure`,
    `extendedGibbsMeasure_absolutelyContinuous`, `absolutelyContinuous_extendedGibbsMeasure`,
    `absolutelyContinuous_extendedGibbsMeasure_iff`, `measurable_extendedGibbsDensity`,
    `extendedGibbsDensity_nonneg`, `extendedGibbsDensity_pos_of_pos`,
    `integral_extendedGibbsDensity_eq_one`, `isProbDensity_extendedGibbsDensity`,
    `extendedGibbsDensity_eq_inv_mul_gibbsKernel_mul`, `gibbsNormConst_withDensity_eq`,
    `extendedGibbsMeasure_withDensity_eq`, `fpdObj_extendedGibbsMeasure_ne_top_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13912

open MeasureTheory
open scoped ENNReal NNReal

section MeasureFPD

/-- The Fully Probabilistic Design (FPD) objective `InformationTheory.klDiv π πI` measuring the
Kullback–Leibler divergence of a candidate measure `π` from the ideal design `πI`. -/
noncomputable def fpdObj {Ω : Type*} [MeasurableSpace Ω] (πI π : Measure Ω) : ℝ≥0∞ :=
  InformationTheory.klDiv π πI

/-- Definitional unfolding of `fpdObj`. -/
theorem fpdObj_def {Ω : Type*} [MeasurableSpace Ω] (πI π : Measure Ω) :
    fpdObj πI π = InformationTheory.klDiv π πI := by rfl

/-- The FPD objective vanishes when the candidate measure equals the ideal design. -/
@[simp, grind =]
theorem fpdObj_self {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [SigmaFinite π] :
    fpdObj π π = 0 :=
  InformationTheory.klDiv_self π

/-- For finite measures `πI` and `π`, `fpdObj πI π = 0` if and only if `π = πI`. -/
theorem fpdObj_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {πI π : Measure Ω}
    [IsFiniteMeasure πI] [IsFiniteMeasure π] :
    fpdObj πI π = 0 ↔ π = πI :=
  InformationTheory.klDiv_eq_zero_iff

/-- A measure `π` is an FPD minimizer for ideal design `πI` over constraint set `K` if `π ∈ K` and
`π` minimizes `fpdObj πI` on `K`. -/
def IsFPDMinimizer {Ω : Type*} [MeasurableSpace Ω] (πI : Measure Ω)
    (K : Set (Measure Ω)) (π : Measure Ω) : Prop :=
  π ∈ K ∧ IsMinOn (fpdObj πI) K π

/-- Definitional unfolding of `IsFPDMinimizer`. -/
theorem isFPDMinimizer_def {Ω : Type*} [MeasurableSpace Ω] (πI : Measure Ω)
    (K : Set (Measure Ω)) (π : Measure Ω) :
    IsFPDMinimizer πI K π = (π ∈ K ∧ IsMinOn (fpdObj πI) K π) := by rfl

/-- Pointwise characterization of `IsFPDMinimizer`. -/
@[simp, grind =]
theorem isFPDMinimizer_iff {Ω : Type*} [MeasurableSpace Ω] {πI : Measure Ω}
    {K : Set (Measure Ω)} {π : Measure Ω} :
    IsFPDMinimizer πI K π ↔ π ∈ K ∧ ∀ γ ∈ K, fpdObj πI π ≤ fpdObj πI γ :=
  Iff.rfl

/-- A measure `π` is an absolutely-continuous FPD minimizer for ideal design `πI` over `K` if
`π ∈ K`, `π ≪ πI`, and `π` minimizes `fpdObj πI` on `{γ ∈ K | γ ≪ πI}`. -/
def IsFPDMinimizerAC {Ω : Type*} [MeasurableSpace Ω] (πI : Measure Ω)
    (K : Set (Measure Ω)) (π : Measure Ω) : Prop :=
  π ∈ K ∧ π ≪ πI ∧ IsMinOn (fpdObj πI) {γ ∈ K | γ ≪ πI} π

/-- Definitional unfolding of `IsFPDMinimizerAC`. -/
theorem isFPDMinimizerAC_def {Ω : Type*} [MeasurableSpace Ω] (πI : Measure Ω)
    (K : Set (Measure Ω)) (π : Measure Ω) :
    IsFPDMinimizerAC πI K π =
      (π ∈ K ∧ π ≪ πI ∧ IsMinOn (fpdObj πI) {γ ∈ K | γ ≪ πI} π) := by rfl

/-- Pointwise characterization of `IsFPDMinimizerAC`. -/
@[simp, grind =]
theorem isFPDMinimizerAC_iff {Ω : Type*} [MeasurableSpace Ω] {πI : Measure Ω}
    {K : Set (Measure Ω)} {π : Measure Ω} :
    IsFPDMinimizerAC πI K π ↔
      π ∈ K ∧ π ≪ πI ∧ ∀ γ ∈ K, γ ≪ πI → fpdObj πI π ≤ fpdObj πI γ := by
  simp only [isFPDMinimizerAC_def, isMinOn_iff, Set.mem_sep_iff, and_imp]

/-- The set of FPD minimizers in `K` with respect to ideal design `πI`. -/
def fpdMinimizerSet {Ω : Type*} [MeasurableSpace Ω] (πI : Measure Ω)
    (K : Set (Measure Ω)) : Set (Measure Ω) :=
  {π | IsFPDMinimizer πI K π}

/-- Definitional unfolding of `Papers.arxiv_2212_13912.fpdMinimizerSet`. -/
theorem fpdMinimizerSet_def {Ω : Type*} [MeasurableSpace Ω] (πI : Measure Ω)
    (K : Set (Measure Ω)) :
    fpdMinimizerSet πI K = {π | IsFPDMinimizer πI K π} := by rfl

/-- Membership characterization for `Papers.arxiv_2212_13912.fpdMinimizerSet`. -/
@[simp, grind =]
theorem mem_fpdMinimizerSet_iff {Ω : Type*} [MeasurableSpace Ω] {πI : Measure Ω}
    {K : Set (Measure Ω)} {π : Measure Ω} :
    π ∈ fpdMinimizerSet πI K ↔ IsFPDMinimizer πI K π :=
  Iff.rfl

/-- Any FPD minimizer over a constraint set `K` admitting at least one member with finite KL
divergence against `πI` is absolutely continuous with respect to `πI`. -/
theorem IsFPDMinimizer.absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} {K : Set (Measure Ω)} {π : Measure Ω}
    (hπ : IsFPDMinimizer πI K π) (hfin : ∃ γ ∈ K, InformationTheory.klDiv γ πI ≠ ⊤) :
    π ≪ πI := by
  obtain ⟨γ, hγK, hγ⟩ := hfin
  exact (InformationTheory.klDiv_ne_top_iff.mp (ne_top_of_le_ne_top hγ (hπ.2 hγK))).1

/-- When `K` contains at least one measure with finite KL divergence against `πI`, minimizing over
`{γ ∈ K | γ ≪ πI}` with `π ∈ K` and `π ≪ πI` is equivalent to `IsFPDMinimizer πI K π`, since any
`γ` with `¬ γ ≪ πI` has `fpdObj πI γ = ⊤`. -/
theorem isFPDMinimizerAC_iff_isFPDMinimizer {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} {K : Set (Measure Ω)}
    (hfin : ∃ γ ∈ K, InformationTheory.klDiv γ πI ≠ ⊤) {π : Measure Ω} :
    IsFPDMinimizerAC πI K π ↔ IsFPDMinimizer πI K π := by
  refine ⟨fun ⟨hK, _, hmin⟩ ↦ ⟨hK, fun γ hγ ↦ ?_⟩,
    fun h ↦ ⟨h.1, h.absolutelyContinuous hfin, fun γ hγ ↦ h.2 hγ.1⟩⟩
  by_cases hac : γ ≪ πI
  · exact hmin ⟨hγ, hac⟩
  · simp [fpdObj_def, InformationTheory.klDiv_of_not_ac hac]

/-- When `K` contains at least one measure with finite KL divergence against `πI`, membership in
`fpdMinimizerSet πI K` is equivalent to `IsFPDMinimizerAC πI K π`. -/
theorem mem_fpdMinimizerSet_iff_ac {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} {K : Set (Measure Ω)}
    (hfin : ∃ γ ∈ K, InformationTheory.klDiv γ πI ≠ ⊤) {π : Measure Ω} :
    π ∈ fpdMinimizerSet πI K ↔ IsFPDMinimizerAC πI K π := by
  rw [mem_fpdMinimizerSet_iff, isFPDMinimizerAC_iff_isFPDMinimizer hfin]

end MeasureFPD

section DensityFPD

/-- The density-level FPD objective `InformationTheory.densityKLDiv ν π πI` with respect to
reference measure `ν`. -/
noncomputable def densityFPDObj {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πI π : Ω → ℝ) : ℝ :=
  InformationTheory.densityKLDiv ν π πI

/-- Definitional unfolding of `Papers.arxiv_2212_13912.densityFPDObj`. -/
theorem densityFPDObj_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πI π : Ω → ℝ) :
    densityFPDObj ν πI π = InformationTheory.densityKLDiv ν π πI := by rfl

/-- The density-level FPD objective vanishes when the candidate density equals the ideal density. -/
@[simp, grind =]
theorem densityFPDObj_self {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (π : Ω → ℝ) :
    densityFPDObj ν π π = 0 :=
  InformationTheory.densityKLDiv_self ν π

/-- A density `π` is a density-level FPD minimizer for ideal density `πI` over `K` if `π ∈ K` and
`π` minimizes `densityFPDObj ν πI` on `K`. -/
def IsDensityFPDMinimizer {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πI : Ω → ℝ) (K : Set (Ω → ℝ)) (π : Ω → ℝ) : Prop :=
  π ∈ K ∧ IsMinOn (densityFPDObj ν πI) K π

/-- Definitional unfolding of `Papers.arxiv_2212_13912.IsDensityFPDMinimizer`. -/
theorem isDensityFPDMinimizer_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πI : Ω → ℝ) (K : Set (Ω → ℝ)) (π : Ω → ℝ) :
    IsDensityFPDMinimizer ν πI K π = (π ∈ K ∧ IsMinOn (densityFPDObj ν πI) K π) := by rfl

/-- Pointwise characterization of `Papers.arxiv_2212_13912.IsDensityFPDMinimizer`. -/
@[simp, grind =]
theorem isDensityFPDMinimizer_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {πI : Ω → ℝ} {K : Set (Ω → ℝ)} {π : Ω → ℝ} :
    IsDensityFPDMinimizer ν πI K π ↔
      π ∈ K ∧ ∀ γ ∈ K, densityFPDObj ν πI π ≤ densityFPDObj ν πI γ :=
  Iff.rfl

/-- The set of density-level FPD minimizers in `K` with respect to ideal density `πI`. -/
def densityFPDMinimizerSet {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πI : Ω → ℝ) (K : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {π | IsDensityFPDMinimizer ν πI K π}

/-- Definitional unfolding of `Papers.arxiv_2212_13912.densityFPDMinimizerSet`. -/
theorem densityFPDMinimizerSet_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (πI : Ω → ℝ) (K : Set (Ω → ℝ)) :
    densityFPDMinimizerSet ν πI K = {π | IsDensityFPDMinimizer ν πI K π} := by rfl

/-- Membership characterization for `Papers.arxiv_2212_13912.densityFPDMinimizerSet`. -/
@[simp, grind =]
theorem mem_densityFPDMinimizerSet_iff {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {πI : Ω → ℝ} {K : Set (Ω → ℝ)} {π : Ω → ℝ} :
    π ∈ densityFPDMinimizerSet ν πI K ↔ IsDensityFPDMinimizer ν πI K π :=
  Iff.rfl

/-- Bridge relating `(fpdObj (ν.withDensity ...) (ν.withDensity ...)).toReal` to
`densityFPDObj ν πI π` for measurable probability densities `π ≥ 0` and `πI > 0`. -/
theorem toReal_fpdObj_withDensity {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [SigmaFinite ν] {πI π : Ω → ℝ} (hπ : Measurable π) (hπI : Measurable πI)
    (hπ0 : ∀ z, 0 ≤ π z) (hπI0 : ∀ z, 0 < πI z)
    [IsProbabilityMeasure (ν.withDensity fun z ↦ ENNReal.ofReal (π z))]
    [IsProbabilityMeasure (ν.withDensity fun z ↦ ENNReal.ofReal (πI z))]
    (hint : Integrable (fun z ↦ π z * Real.log (π z / πI z)) ν) :
    (fpdObj (ν.withDensity fun z ↦ ENNReal.ofReal (πI z))
        (ν.withDensity fun z ↦ ENNReal.ofReal (π z))).toReal =
      densityFPDObj ν πI π :=
  InformationTheory.toReal_klDiv_withDensity_eq_densityKLDiv hπ hπI hπ0 hπI0 hint

end DensityFPD

section ExtendedGibbs

/-- The Gibbs kernel `z ↦ Real.exp (-(c z / ε))` associated with cost `c` and regularization
parameter `ε`. -/
noncomputable def gibbsKernel {Ω : Type*} (c : Ω → ℝ) (ε : ℝ) : Ω → ℝ :=
  fun z ↦ Real.exp (-(c z / ε))

/-- Definitional unfolding of `Papers.arxiv_2212_13912.gibbsKernel`. -/
theorem gibbsKernel_def {Ω : Type*} (c : Ω → ℝ) (ε : ℝ) :
    gibbsKernel c ε = fun z ↦ Real.exp (-(c z / ε)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2212_13912.gibbsKernel`. -/
@[simp, grind =]
theorem gibbsKernel_apply {Ω : Type*} (c : Ω → ℝ) (ε : ℝ) (z : Ω) :
    gibbsKernel c ε z = Real.exp (-(c z / ε)) := by rfl

/-- The normalizing constant `∫ z, gibbsKernel c ε z ∂φ` of the extended Gibbs measure for
reference measure `φ`, cost `c`, and regularization `ε`. -/
noncomputable def gibbsNormConst {Ω : Type*} [MeasurableSpace Ω] (φ : Measure Ω)
    (c : Ω → ℝ) (ε : ℝ) : ℝ :=
  ∫ z, gibbsKernel c ε z ∂φ

/-- Definitional unfolding of `Papers.arxiv_2212_13912.gibbsNormConst`. -/
theorem gibbsNormConst_def {Ω : Type*} [MeasurableSpace Ω] (φ : Measure Ω)
    (c : Ω → ℝ) (ε : ℝ) :
    gibbsNormConst φ c ε = ∫ z, gibbsKernel c ε z ∂φ := by rfl

/-- The density-level normalizing constant `∫ z, gibbsKernel c ε z * φ z ∂ν` with respect to
reference measure `ν`. -/
noncomputable def densityGibbsNormConst {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (c φ : Ω → ℝ) (ε : ℝ) : ℝ :=
  ∫ z, gibbsKernel c ε z * φ z ∂ν

/-- Definitional unfolding of `Papers.arxiv_2212_13912.densityGibbsNormConst`. -/
theorem densityGibbsNormConst_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (c φ : Ω → ℝ) (ε : ℝ) :
    densityGibbsNormConst ν c φ ε = ∫ z, gibbsKernel c ε z * φ z ∂ν := by rfl

/-- The extended Gibbs measure `φ.tilted (fun z ↦ -(c z / ε))` obtained by exponential tilting
of reference measure `φ` by `-c / ε`. -/
noncomputable def extendedGibbsMeasure {Ω : Type*} [MeasurableSpace Ω] (φ : Measure Ω)
    (c : Ω → ℝ) (ε : ℝ) : Measure Ω :=
  φ.tilted fun z ↦ -(c z / ε)

/-- Definitional unfolding of `Papers.arxiv_2212_13912.extendedGibbsMeasure`. -/
theorem extendedGibbsMeasure_def {Ω : Type*} [MeasurableSpace Ω] (φ : Measure Ω)
    (c : Ω → ℝ) (ε : ℝ) :
    extendedGibbsMeasure φ c ε = φ.tilted fun z ↦ -(c z / ε) := by rfl

/-- Evaluation of `extendedGibbsMeasure φ c ε` on a measurable set `s`. -/
theorem extendedGibbsMeasure_apply' {Ω : Type*} [MeasurableSpace Ω] (φ : Measure Ω)
    (c : Ω → ℝ) (ε : ℝ) {s : Set Ω} (hs : MeasurableSet s) :
    extendedGibbsMeasure φ c ε s =
      ∫⁻ z in s, ENNReal.ofReal (gibbsKernel c ε z / gibbsNormConst φ c ε) ∂φ :=
  MeasureTheory.tilted_apply' φ _ hs

/-- Evaluation of `extendedGibbsMeasure φ c ε` on any set `s` for an `s`-finite reference
measure `φ`. -/
theorem extendedGibbsMeasure_apply {Ω : Type*} [MeasurableSpace Ω] (φ : Measure Ω)
    [SFinite φ] (c : Ω → ℝ) (ε : ℝ) (s : Set Ω) :
    extendedGibbsMeasure φ c ε s =
      ∫⁻ z in s, ENNReal.ofReal (gibbsKernel c ε z / gibbsNormConst φ c ε) ∂φ :=
  MeasureTheory.tilted_apply φ _ s

/-- The extended Gibbs density `z ↦ gibbsKernel c ε z * (φ z / densityGibbsNormConst ν c φ ε)`
with respect to reference measure `ν`. -/
noncomputable def extendedGibbsDensity {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (c φ : Ω → ℝ) (ε : ℝ) : Ω → ℝ :=
  fun z ↦ gibbsKernel c ε z * (φ z / densityGibbsNormConst ν c φ ε)

/-- Definitional unfolding of `Papers.arxiv_2212_13912.extendedGibbsDensity`. -/
theorem extendedGibbsDensity_def {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (c φ : Ω → ℝ) (ε : ℝ) :
    extendedGibbsDensity ν c φ ε =
      fun z ↦ gibbsKernel c ε z * (φ z / densityGibbsNormConst ν c φ ε) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2212_13912.extendedGibbsDensity`. -/
@[simp, grind =]
theorem extendedGibbsDensity_apply {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (c φ : Ω → ℝ) (ε : ℝ) (z : Ω) :
    extendedGibbsDensity ν c φ ε z =
      gibbsKernel c ε z * (φ z / densityGibbsNormConst ν c φ ε) := by rfl

/-- Strict positivity of `gibbsKernel c ε z`. -/
theorem gibbsKernel_pos {Ω : Type*} (c : Ω → ℝ) (ε : ℝ) (z : Ω) :
    0 < gibbsKernel c ε z :=
  Real.exp_pos _

/-- Upper bound `gibbsKernel c ε z ≤ 1` when `0 ≤ c z` and `0 < ε`. -/
theorem gibbsKernel_le_one {Ω : Type*} {c : Ω → ℝ} {ε : ℝ} {z : Ω}
    (hc : 0 ≤ c z) (hε : 0 < ε) :
    gibbsKernel c ε z ≤ 1 := by
  rw [gibbsKernel_apply, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg hc hε.le

/-- Integrability of `gibbsKernel c ε` with respect to a finite measure `φ` when `c ≥ 0` is
measurable and `0 < ε`. -/
theorem integrable_gibbsKernel {Ω : Type*} [MeasurableSpace Ω] {φ : Measure Ω}
    [IsFiniteMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    Integrable (gibbsKernel c ε) φ := by
  refine Integrable.of_bound
    ((hc_meas.div_const ε).neg.exp : Measurable (gibbsKernel c ε)).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (gibbsKernel_pos c ε z).le]
  exact gibbsKernel_le_one (hc z) hε

/-- Strict positivity of `gibbsNormConst φ c ε` for a probability measure `φ`. -/
theorem gibbsNormConst_pos {Ω : Type*} [MeasurableSpace Ω] {φ : Measure Ω}
    [IsProbabilityMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    0 < gibbsNormConst φ c ε := by
  rw [gibbsNormConst_def]
  exact integral_exp_pos (integrable_gibbsKernel hc_meas hc hε)

/-- Upper bound `gibbsNormConst φ c ε ≤ 1` for a probability measure `φ`. -/
theorem gibbsNormConst_le_one {Ω : Type*} [MeasurableSpace Ω] {φ : Measure Ω}
    [IsProbabilityMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    gibbsNormConst φ c ε ≤ 1 := by
  rw [gibbsNormConst_def]
  refine (integral_mono (integrable_gibbsKernel hc_meas hc hε) (integrable_const 1)
    fun z ↦ gibbsKernel_le_one (hc z) hε).trans_eq ?_
  simp

/-- Nonnegativity of `-Real.log (gibbsNormConst φ c ε)` for a probability measure `φ`. -/
theorem neg_log_gibbsNormConst_nonneg {Ω : Type*} [MeasurableSpace Ω] {φ : Measure Ω}
    [IsProbabilityMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    0 ≤ -Real.log (gibbsNormConst φ c ε) :=
  neg_nonneg.mpr (Real.log_nonpos
    (gibbsNormConst_pos hc_meas hc hε).le
    (gibbsNormConst_le_one hc_meas hc hε))

private lemma integrable_gibbsKernel_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ_int : Integrable φ ν) :
    Integrable (fun z ↦ gibbsKernel c ε z * φ z) ν := by
  refine hφ_int.mono' ((hc_meas.div_const ε).neg.exp.mul hφ_meas).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gibbsKernel_pos c ε z).le (hφ0 z))]
  exact mul_le_of_le_one_left (hφ0 z) (gibbsKernel_le_one (hc z) hε)

/-- Strict positivity of `densityGibbsNormConst ν c φ ε` for a probability density `φ`. -/
theorem densityGibbsNormConst_pos {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂ν = 1) :
    0 < densityGibbsNormConst ν c φ ε := by
  have hφ_int : Integrable φ ν := integrable_of_integral_eq_one hφ1
  have hmul_int : Integrable (fun z ↦ gibbsKernel c ε z * φ z) ν :=
    integrable_gibbsKernel_mul hc_meas hc hε hφ_meas hφ0 hφ_int
  have hsupp_φ : 0 < ν (Function.support φ) :=
    (integral_pos_iff_support_of_nonneg hφ0 hφ_int).mp (by linarith)
  have hsupp_eq : Function.support (fun z ↦ gibbsKernel c ε z * φ z) = Function.support φ := by
    ext z
    simp
  rw [densityGibbsNormConst_def,
    integral_pos_iff_support_of_nonneg (fun z ↦ mul_nonneg (gibbsKernel_pos c ε z).le (hφ0 z))
      hmul_int,
    hsupp_eq]
  exact hsupp_φ

/-- Upper bound `densityGibbsNormConst ν c φ ε ≤ 1` for a probability density `φ`. -/
theorem densityGibbsNormConst_le_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂ν = 1) :
    densityGibbsNormConst ν c φ ε ≤ 1 := by
  have hφ_int : Integrable φ ν := integrable_of_integral_eq_one hφ1
  have hmul_int : Integrable (fun z ↦ gibbsKernel c ε z * φ z) ν :=
    integrable_gibbsKernel_mul hc_meas hc hε hφ_meas hφ0 hφ_int
  rw [densityGibbsNormConst_def, ← hφ1]
  exact integral_mono hmul_int hφ_int fun z ↦
    mul_le_of_le_one_left (hφ0 z) (gibbsKernel_le_one (hc z) hε)

/-- Nonnegativity of `-Real.log (densityGibbsNormConst ν c φ ε)` for a probability density `φ`. -/
theorem neg_log_densityGibbsNormConst_nonneg {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂ν = 1) :
    0 ≤ -Real.log (densityGibbsNormConst ν c φ ε) :=
  neg_nonneg.mpr (Real.log_nonpos
    (densityGibbsNormConst_pos hc_meas hc hε hφ_meas hφ0 hφ1).le
    (densityGibbsNormConst_le_one hc_meas hc hε hφ_meas hφ0 hφ1))

/-- The extended Gibbs measure of a probability measure `φ` is a probability measure. -/
theorem isProbabilityMeasure_extendedGibbsMeasure {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    IsProbabilityMeasure (extendedGibbsMeasure φ c ε) := by
  rw [extendedGibbsMeasure_def]
  exact isProbabilityMeasure_tilted (integrable_gibbsKernel hc_meas hc hε)

/-- The extended Gibbs measure is always absolutely continuous with respect to `φ`. -/
theorem extendedGibbsMeasure_absolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (φ : Measure Ω) (c : Ω → ℝ) (ε : ℝ) :
    extendedGibbsMeasure φ c ε ≪ φ :=
  tilted_absolutelyContinuous φ _

/-- A finite reference measure `φ` is absolutely continuous with respect to its extended Gibbs
measure when `c ≥ 0` is measurable and `0 < ε`. -/
theorem absolutelyContinuous_extendedGibbsMeasure {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsFiniteMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    φ ≪ extendedGibbsMeasure φ c ε :=
  absolutelyContinuous_tilted (integrable_gibbsKernel hc_meas hc hε)

/-- Equivalence of absolute continuity against `extendedGibbsMeasure φ c ε` and against `φ`. -/
@[simp, grind =]
theorem absolutelyContinuous_extendedGibbsMeasure_iff {Ω : Type*} [MeasurableSpace Ω]
    {π φ : Measure Ω} [IsFiniteMeasure φ] {c : Ω → ℝ} {ε : ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    π ≪ extendedGibbsMeasure φ c ε ↔ π ≪ φ :=
  ⟨fun h ↦ h.trans (extendedGibbsMeasure_absolutelyContinuous φ c ε),
    fun h ↦ h.trans (absolutelyContinuous_extendedGibbsMeasure hc_meas hc hε)⟩

/-- Measurability of `extendedGibbsDensity ν c φ ε`. -/
theorem measurable_extendedGibbsDensity {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hφ_meas : Measurable φ) :
    Measurable (extendedGibbsDensity ν c φ ε) :=
  (hc_meas.div_const ε).neg.exp.mul (hφ_meas.div_const _)

/-- Nonnegativity of `extendedGibbsDensity ν c φ ε` whenever `φ` is nonnegative. -/
theorem extendedGibbsDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hφ0 : ∀ z, 0 ≤ φ z) (z : Ω) :
    0 ≤ extendedGibbsDensity ν c φ ε z := by
  rw [extendedGibbsDensity_apply]
  refine mul_nonneg (gibbsKernel_pos c ε z).le (div_nonneg (hφ0 z) ?_)
  exact integral_nonneg fun y ↦ mul_nonneg (gibbsKernel_pos c ε y).le (hφ0 y)

/-- Strict positivity of `extendedGibbsDensity ν c φ ε z` at points where `0 < φ z`. -/
theorem extendedGibbsDensity_pos_of_pos {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂ν = 1)
    {z : Ω} (hφz : 0 < φ z) :
    0 < extendedGibbsDensity ν c φ ε z := by
  rw [extendedGibbsDensity_apply]
  exact mul_pos (gibbsKernel_pos c ε z)
    (div_pos hφz (densityGibbsNormConst_pos hc_meas hc hε hφ_meas hφ0 hφ1))

/-- The extended Gibbs density integrates to `1` with respect to `ν`. -/
theorem integral_extendedGibbsDensity_eq_one {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂ν = 1) :
    ∫ z, extendedGibbsDensity ν c φ ε z ∂ν = 1 := by
  have hpos := densityGibbsNormConst_pos hc_meas hc hε hφ_meas hφ0 hφ1
  have heq : (fun z ↦ extendedGibbsDensity ν c φ ε z) =
      fun z ↦ (densityGibbsNormConst ν c φ ε)⁻¹ * (gibbsKernel c ε z * φ z) := by
    ext z
    rw [extendedGibbsDensity_apply]
    ring
  rw [heq, integral_const_mul, ← densityGibbsNormConst_def, inv_mul_cancel₀ hpos.ne']

/-- The extended Gibbs density is a probability density with respect to `ν`. -/
theorem isProbDensity_extendedGibbsDensity {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂ν = 1) :
    InformationTheory.IsProbDensity ν (extendedGibbsDensity ν c φ ε) := by
  rw [InformationTheory.isProbDensity_iff]
  exact ⟨(measurable_extendedGibbsDensity hc_meas hφ_meas).aemeasurable,
    Filter.Eventually.of_forall (extendedGibbsDensity_nonneg hφ0),
    integrable_of_integral_eq_one
      (integral_extendedGibbsDensity_eq_one hc_meas hc hε hφ_meas hφ0 hφ1),
    integral_extendedGibbsDensity_eq_one hc_meas hc hε hφ_meas hφ0 hφ1⟩

/-- Two-factor decomposition of `extendedGibbsDensity ν c φ ε` into the normalized Gibbs kernel
and the reference density `φ`. -/
theorem extendedGibbsDensity_eq_inv_mul_gibbsKernel_mul {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (c φ : Ω → ℝ) (ε : ℝ) (z : Ω) :
    extendedGibbsDensity ν c φ ε z =
      (densityGibbsNormConst ν c φ ε)⁻¹ * gibbsKernel c ε z * φ z := by
  rw [extendedGibbsDensity_apply]
  ring

/-- Compatibility between `gibbsNormConst` on `ν.withDensity (ENNReal.ofReal ∘ φ)` and
`densityGibbsNormConst ν c φ ε`. -/
theorem gibbsNormConst_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) :
    gibbsNormConst (ν.withDensity fun z ↦ ENNReal.ofReal (φ z)) c ε =
      densityGibbsNormConst ν c φ ε := by
  rw [gibbsNormConst_def,
    TauCeti.Probability.integral_withDensity_ofReal hφ_meas.aemeasurable (ae_of_all _ hφ0),
    densityGibbsNormConst_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Compatibility between `extendedGibbsMeasure` on `ν.withDensity (ENNReal.ofReal ∘ φ)` and
`ν.withDensity (ENNReal.ofReal ∘ extendedGibbsDensity ν c φ ε)`. -/
theorem extendedGibbsMeasure_withDensity_eq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c φ : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hφ_meas : Measurable φ)
    (hφ0 : ∀ z, 0 ≤ φ z) :
    extendedGibbsMeasure (ν.withDensity fun z ↦ ENNReal.ofReal (φ z)) c ε =
      ν.withDensity fun z ↦ ENNReal.ofReal (extendedGibbsDensity ν c φ ε z) := by
  rw [extendedGibbsMeasure_def, Measure.tilted]
  change (ν.withDensity fun z ↦ ENNReal.ofReal (φ z)).withDensity
      (fun z ↦ ENNReal.ofReal (gibbsKernel c ε z /
        gibbsNormConst (ν.withDensity fun z ↦ ENNReal.ofReal (φ z)) c ε)) =
    ν.withDensity fun z ↦ ENNReal.ofReal (extendedGibbsDensity ν c φ ε z)
  have h1 : Measurable fun z ↦ ENNReal.ofReal (φ z) := hφ_meas.ennreal_ofReal
  have h2 : Measurable fun z ↦
      ENNReal.ofReal (gibbsKernel c ε z / densityGibbsNormConst ν c φ ε) :=
    ((hc_meas.div_const ε).neg.exp.div_const _).ennreal_ofReal
  rw [gibbsNormConst_withDensity_eq hφ_meas hφ0, ← withDensity_mul ν h1 h2]
  congr 1
  ext z
  simp only [Pi.mul_apply, extendedGibbsDensity_apply]
  rw [← ENNReal.ofReal_mul (hφ0 z)]
  congr 1
  ring

private lemma klDiv_smul_left_ne_top_iff {Ω : Type*} [MeasurableSpace Ω]
    {π ν : Measure Ω} [IsFiniteMeasure π] [SigmaFinite ν] {a : ℝ≥0} (ha : a ≠ 0) :
    InformationTheory.klDiv (a • π) ν ≠ ⊤ ↔ InformationTheory.klDiv π ν ≠ ⊤ := by
  rw [InformationTheory.klDiv_ne_top_iff, InformationTheory.klDiv_ne_top_iff]
  have hac : (a • π) ≪ ν ↔ π ≪ ν :=
    ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ ha] using h.smul_left a⁻¹,
      fun h ↦ h.smul_left a⟩
  rw [hac]
  refine and_congr_right fun hπν ↦ ?_
  have ha_coe : (a : ℝ≥0∞) ≠ 0 := by simpa
  rw [← Measure.coe_nnreal_smul, integrable_smul_measure ha_coe ENNReal.coe_ne_top,
    Measure.coe_nnreal_smul, integrable_congr (MeasureTheory.llr_smul_nnreal_left hπν a ha)]
  exact integrable_add_iff_integrable_left' (integrable_const _)

private lemma ennreal_mul_ne_top_iff {c x : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    c * x ≠ ⊤ ↔ x ≠ ⊤ := by
  rw [ne_eq, ENNReal.mul_eq_top]
  simp [hc0, hctop]

/-- Finiteness characterization of `fpdObj (extendedGibbsMeasure φ c ε) π`: for a finite
measure `π`, a probability measure `φ`, and a measurable nonnegative cost `c` with `0 < ε`,
`fpdObj (extendedGibbsMeasure φ c ε) π ≠ ⊤` if and only if both `InformationTheory.klDiv π φ ≠ ⊤`
and `∫⁻ z, ENNReal.ofReal (c z) ∂π ≠ ⊤`. -/
theorem fpdObj_extendedGibbsMeasure_ne_top_iff {Ω : Type*} [MeasurableSpace Ω]
    {π φ : Measure Ω} [IsFiniteMeasure π] [IsProbabilityMeasure φ]
    {c : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdObj (extendedGibbsMeasure φ c ε) π ≠ ⊤ ↔
      InformationTheory.klDiv π φ ≠ ⊤ ∧ ∫⁻ z, ENNReal.ofReal (c z) ∂π ≠ ⊤ := by
  rw [fpdObj_def]
  have : IsProbabilityMeasure (extendedGibbsMeasure φ c ε) :=
    isProbabilityMeasure_extendedGibbsMeasure hc_meas hc hε
  by_cases hπ : π = 0
  · subst hπ
    simp [InformationTheory.klDiv_zero_left]
  · have huniv0 : π Set.univ ≠ 0 := fun h ↦ hπ (Measure.measure_univ_eq_zero.mp h)
    have huniv_top : π Set.univ ≠ ⊤ := measure_ne_top π Set.univ
    have htoNN : (π Set.univ).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.mpr ⟨huniv0, huniv_top⟩
    set a : ℝ≥0 := (π Set.univ).toNNReal⁻¹
    have ha0 : a ≠ 0 := inv_ne_zero htoNN
    have ha_coe : (a : ℝ≥0∞) = (π Set.univ)⁻¹ := by
      rw [ENNReal.coe_inv htoNN, ENNReal.coe_toNNReal huniv_top]
    have hprob_smul : IsProbabilityMeasure (a • π) := ⟨by
      rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, ha_coe,
        ENNReal.inv_mul_cancel huniv0 huniv_top]⟩
    have htilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := a • π) (ν := φ)
      (f := fun z ↦ c z / ε) (hc_meas.div_const ε).aemeasurable
      (ae_of_all _ fun z ↦ div_nonneg (hc z) hε.le)
    have hne : (InformationTheory.klDiv (a • π) (extendedGibbsMeasure φ c ε) +
        ENNReal.ofReal (-Real.log (∫ z, Real.exp (-(c z / ε)) ∂φ))) ≠ ⊤ ↔
        (∫⁻ z, ENNReal.ofReal (c z / ε) ∂(a • π) +
          InformationTheory.klDiv (a • π) φ) ≠ ⊤ := by
      rw [extendedGibbsMeasure_def, htilted]
    simp only [ENNReal.add_ne_top, eq_true ENNReal.ofReal_ne_top, and_true] at hne
    have hdiv_eq : ∫⁻ z, ENNReal.ofReal (c z / ε) ∂π =
        ENNReal.ofReal ε⁻¹ * ∫⁻ z, ENNReal.ofReal (c z) ∂π := by
      rw [← lintegral_const_mul _ hc_meas.ennreal_ofReal]
      refine lintegral_congr fun z ↦ ?_
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
    rw [← klDiv_smul_left_ne_top_iff ha0, hne,
      klDiv_smul_left_ne_top_iff ha0, ← Measure.coe_nnreal_smul,
      lintegral_smul_measure, smul_eq_mul,
      ennreal_mul_ne_top_iff (by simp [ha0]) ENNReal.coe_ne_top,
      hdiv_eq, ennreal_mul_ne_top_iff (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε)).ne'
        ENNReal.ofReal_ne_top,
      and_comm]

end ExtendedGibbs

end Papers.arxiv_2212_13912
