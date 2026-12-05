module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2205_09291.Defs
public import TauCeti.Probability.LargeDeviations.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Goodness and Compactness of Sublevel Sets of the Reinforced-Chain Rate Function

This module establishes the compactness of sublevel sets and lower semicontinuity of the
infinite-horizon discounted control rate function `rateFun` for linearly reinforced Markov chains
on `Fin d` (Section `sec:levelset` of Budhiraja and Waterbury, `arXiv:2205.09291v1`), together
with attainment of the infimum in `rateFun` and the `TauCeti.Probability.IsGoodRateFunction`
certificate for `rateFunENNReal`.

## Main declarations

- `Papers.arxiv_2205_09291.expNegMeasure`: the standard exponential probability measure
  `e^{-s} ds` on `ℝ≥0`, together with its Lebesgue/Bochner integral and tail formulas.
- `Papers.arxiv_2205_09291.discountedControlMeasure`,
  `Papers.arxiv_2205_09291.discountedKernelMeasure`: discounted probability measures
  `γ̂` and `θ̂` on `Fin d × ℝ≥0` constructed via `expNegMeasure ⊗ₘ κ` and `Prod.swap`.
- `Papers.arxiv_2205_09291.klDiv_discountedControlMeasure_discountedKernelMeasure`,
  `Papers.arxiv_2205_09291.toReal_klDiv_discountedControlMeasure_discountedKernelMeasure`:
  exact chain-rule identification of `klDiv γ̂ θ̂` with `controlCost A hA η M`.
- `Papers.arxiv_2205_09291.exists_discountedControlMeasure_of_snd_eq`: Radon–Nikodym
  disintegration on `Fin d × ℝ≥0` for any probability measure with second marginal `expNegMeasure`.
- `Papers.arxiv_2205_09291.exists_limit_control_of_tendsto`: subsequence compactness and
  lower semicontinuity for sequences of controlled trajectories `(m n, η n, M n)`.
- `Papers.arxiv_2205_09291.exists_optimal_control_rateFun`: attainment of the infimum
  defining `rateFun A hA m`.
- `Papers.arxiv_2205_09291.lowerSemicontinuous_rateFun`,
  `Papers.arxiv_2205_09291.isCompact_sublevel_rateFun`,
  `Papers.arxiv_2205_09291.isGoodRateFunction_rateFunENNReal`: lower semicontinuity,
  compact sublevel sets, and good rate function property (`sec:levelset`).

## Source correspondence

- Section 5:
  `discountedControlMeasure`, `discountedKernelMeasure`,
  `klDiv_discountedControlMeasure_discountedKernelMeasure`, `exists_limit_control_of_tendsto`,
  `lowerSemicontinuous_rateFun`, `isCompact_sublevel_rateFun`,
  `isGoodRateFunction_rateFunENNReal`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2205_09291

/-! ### 1. Standard Exponential Probability Measure on `ℝ≥0` -/

section ExpNegMeasure

/-- The standard exponential probability measure `e^{-s} ds` on `ℝ≥0`. -/
noncomputable def expNegMeasure : Measure ℝ≥0 :=
  (expMeasure 1).map Real.toNNReal

/-- `expNegMeasure` is a probability measure on `ℝ≥0`. -/
instance isProbabilityMeasure_expNegMeasure : IsProbabilityMeasure expNegMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold expNegMeasure
  infer_instance

private lemma expMeasure_one_eq_withDensity :
    expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

private lemma measurable_exponentialPDF_one : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

private lemma lintegral_expMeasure_one {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(expMeasure 1) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) * g x := by
  rw [expMeasure_one_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume measurable_exponentialPDF_one hg]
  have hsplit := lintegral_add_compl (μ := volume)
    (fun x ↦ exponentialPDF 1 x * g x) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
  change ∫⁻ x, exponentialPDF 1 x * g x = _
  rw [← hsplit]
  have hcompl : ∫⁻ x in (Set.Ioi (0 : ℝ))ᶜ, exponentialPDF 1 x * g x = 0 := by
    rw [compl_Ioi]
    have hsplit0 : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq]
    rw [hsplit0, lintegral_union (measurableSet_singleton 0)
      (Set.disjoint_singleton_right.mpr (by simp)),
      lintegral_singleton, measure_singleton, mul_zero, add_zero]
    refine (setLIntegral_congr_fun measurableSet_Iio fun x hx ↦ ?_).trans lintegral_zero
    rw [exponentialPDF_of_neg hx, zero_mul]
  rw [hcompl, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [exponentialPDF_of_nonneg (le_of_lt hx), one_mul, one_mul]

/-- Lebesgue integration against `expNegMeasure` equals the exponentially weighted integral on
`(0, ∞)`. -/
theorem lintegral_expNegMeasure {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂expNegMeasure =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * f s.toNNReal := by
  rw [expNegMeasure, lintegral_map hf measurable_real_toNNReal]
  exact lintegral_expMeasure_one (hf.comp measurable_real_toNNReal)

/-- Bochner integration against `expNegMeasure` equals the exponentially weighted integral on
`(0, ∞)` for every bounded measurable function. -/
theorem integral_expNegMeasure {f : ℝ≥0 → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ s : ℝ≥0, |f s| ≤ C) :
    ∫ s, f s ∂expNegMeasure = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * f s.toNNReal := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [expNegMeasure, integral_map measurable_real_toNNReal.aemeasurable
    hf.aestronglyMeasurable, expMeasure_one_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_exponentialPDF_one
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_full : Integrable
      (fun x : ℝ ↦ (exponentialPDF 1 x).toReal • f x.toNNReal) volume := by
    have hpdf_int : Integrable (fun x : ℝ ↦ exponentialPDFReal 1 x) volume := by
      refine Integrable.mono'
        ((integrableOn_exp_neg_Ioi (0 : ℝ)).integrable_indicator measurableSet_Ioi)
        (measurable_exponentialPDFReal 1).aestronglyMeasurable ?_
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (exponentialPDFReal_nonneg zero_lt_one x)]
      by_cases hxpos : 0 < x
      · rw [Set.indicator_of_mem hxpos]
        have heq : exponentialPDFReal 1 x = Real.exp (-x) := by
          have := exponentialPDF_of_nonneg hxpos.le (r := 1)
          rw [exponentialPDF, one_mul, one_mul,
            ENNReal.ofReal_eq_ofReal_iff (exponentialPDFReal_nonneg zero_lt_one x)
              (Real.exp_pos _).le] at this
          exact this
        rw [heq]
      · have hxlt : x < 0 := lt_of_le_of_ne (not_lt.mp hxpos) hx
        rw [Set.indicator_of_notMem hxpos]
        have h0 : exponentialPDF 1 x = 0 := exponentialPDF_of_neg hxlt
        rw [exponentialPDF, ENNReal.ofReal_eq_zero] at h0
        exact h0
    refine (hpdf_int.mul_const (max C 0)).mono'
      ((measurable_exponentialPDF_one.ennreal_toReal.smul
        (hf.comp measurable_real_toNNReal)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, exponentialPDF,
      ENNReal.toReal_ofReal (exponentialPDFReal_nonneg zero_lt_one x),
      abs_of_nonneg (exponentialPDFReal_nonneg zero_lt_one x)]
    exact mul_le_mul_of_nonneg_left ((hC x.toNNReal).trans (le_max_left _ _))
      (exponentialPDFReal_nonneg zero_lt_one x)
  have hcompl : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, (exponentialPDF 1 x).toReal • f x.toNNReal = 0 := by
    rw [compl_Ioi]
    have hsplit0 : Set.Iic (0 : ℝ) = Set.Iio (0 : ℝ) ∪ {0} := by
      ext x; simp [le_iff_lt_or_eq]
    rw [hsplit0, setIntegral_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton 0) hint_full.integrableOn hint_full.integrableOn]
    have hsing : ∫ x in ({0} : Set ℝ), (exponentialPDF 1 x).toReal • f x.toNNReal = 0 := by
      simp
    have hneg : ∫ x in Set.Iio (0 : ℝ), (exponentialPDF 1 x).toReal • f x.toNNReal = 0 := by
      have hzero : ∀ x ∈ Set.Iio (0 : ℝ), (exponentialPDF 1 x).toReal • f x.toNNReal = 0 := by
        intro x hx
        rw [exponentialPDF_of_neg hx, ENNReal.toReal_zero, zero_smul]
      rw [setIntegral_congr_fun measurableSet_Iio hzero, integral_zero]
    rw [hsing, hneg, add_zero]
  rw [← integral_add_compl measurableSet_Ioi hint_full, hcompl, add_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [exponentialPDF_of_nonneg hx.le, one_mul, one_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- Every singleton has `expNegMeasure`-measure zero. -/
@[simp]
lemma expNegMeasure_singleton (t : ℝ≥0) : expNegMeasure {t} = 0 := by
  have h := lintegral_expNegMeasure (f := Set.indicator {t} (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator (measurableSet_singleton t))
  rw [lintegral_indicator (measurableSet_singleton t), lintegral_one,
    Measure.restrict_apply_univ] at h
  rw [h]
  have hzero : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ENNReal.ofReal (Real.exp (-s)) * Set.indicator {t} (fun _ ↦ (1 : ℝ≥0∞)) s.toNNReal = 0 := by
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ (t : ℝ) := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioi] with s hs hspos
    have hnotmem : s.toNNReal ∉ ({t} : Set ℝ≥0) := by
      intro heq
      apply hs
      have := congrArg (fun u : ℝ≥0 ↦ (u : ℝ)) (Set.mem_singleton_iff.mp heq)
      rwa [Real.coe_toNNReal s (le_of_lt hspos)] at this
    rw [Set.indicator_of_notMem hnotmem, mul_zero]
  rw [lintegral_congr_ae hzero, lintegral_zero]

/-- Explicit formula for `expNegMeasure (Set.Iic t)`. -/
theorem expNegMeasure_Iic (t : ℝ≥0) :
    expNegMeasure (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-(t : ℝ))) := by
  rw [expNegMeasure, Measure.map_apply measurable_real_toNNReal measurableSet_Iic]
  have hpre : Real.toNNReal ⁻¹' Set.Iic t = Set.Iic (t : ℝ) := by
    ext x
    simp [Real.toNNReal_le_iff_le_coe]
  rw [hpre, expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv zero_lt_one (t : ℝ), one_mul]
  simp

/-- Explicit tail formula `expNegMeasure (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t))`. -/
theorem expNegMeasure_Ioi (t : ℝ≥0) :
    expNegMeasure (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(t : ℝ))) := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    expNegMeasure_Iic]
  have hle : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hle)]
  ring_nf

end ExpNegMeasure

/-! ### 2. Discounted Measures on `Fin d × ℝ≥0` and the Chain Rule -/

section DiscountedMeasures

variable {d : ℕ}

/-- Measurability of the kernel-mapped continuous trajectory `s ↦ kernelMap A hA (M s.toNNReal)`. -/
lemma measurable_kernelMap_path (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    Measurable (fun s : ℝ ↦ kernelMap A hA (M s.toNNReal)) := by
  rw [measurable_iff_forall_probVec]
  intro y
  exact ((continuous_probVec y).comp ((continuous_kernelMap A hA).comp
    (M.continuous.comp continuous_real_toNNReal))).measurable

private noncomputable def probKernelOfFun (η : ℝ → ProbabilityMeasure (Fin d))
    (hη : Measurable η) : Kernel ℝ≥0 (Fin d) where
  toFun s := (η (s : ℝ) : Measure (Fin d))
  measurable' := measurable_subtype_coe.comp (hη.comp measurable_subtype_coe)

private instance instIsMarkovKernel_probKernelOfFun (η : ℝ → ProbabilityMeasure (Fin d))
    (hη : Measurable η) : IsMarkovKernel (probKernelOfFun η hη) :=
  ⟨fun s ↦ (η (s : ℝ)).prop⟩

/-- The discounted control probability measure `γ̂` on `Fin d × ℝ≥0` associated with a measurable
control `η`, satisfying `γ̂({x} × B) = ∫_{s ∈ B} e^{-s} η(s)(x) ds`. -/
noncomputable def discountedControlMeasure (η : ℝ → ProbabilityMeasure (Fin d))
    (hη : Measurable η) : ProbabilityMeasure (Fin d × ℝ≥0) :=
  ⟨(expNegMeasure ⊗ₘ probKernelOfFun η hη).map Prod.swap, inferInstance⟩

/-- The discounted kernel probability measure `θ̂` on `Fin d × ℝ≥0` associated with a continuous
trajectory `M`, satisfying `θ̂({x} × B) = ∫_{s ∈ B} e^{-s} K(M(s))(x) ds`. -/
noncomputable def discountedKernelMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    ProbabilityMeasure (Fin d × ℝ≥0) :=
  discountedControlMeasure (fun s ↦ kernelMap A hA (M s.toNNReal))
    (measurable_kernelMap_path A hA M)

/-- `discountedKernelMeasure` is a special case of `discountedControlMeasure`. -/
lemma discountedKernelMeasure_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    discountedKernelMeasure A hA M =
      discountedControlMeasure (fun s ↦ kernelMap A hA (M s.toNNReal))
        (measurable_kernelMap_path A hA M) := by
  rfl

/-- The second marginal of `discountedControlMeasure η hη` is `expNegMeasure`. -/
theorem discountedControlMeasure_snd (η : ℝ → ProbabilityMeasure (Fin d)) (hη : Measurable η) :
    (discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)).snd = expNegMeasure := by
  change ((expNegMeasure ⊗ₘ probKernelOfFun η hη).map Prod.swap).map Prod.snd = expNegMeasure
  rw [Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd expNegMeasure (probKernelOfFun η hη)

/-- The second marginal of `discountedKernelMeasure A hA M` is `expNegMeasure`. -/
theorem discountedKernelMeasure_snd (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    (discountedKernelMeasure A hA M : Measure (Fin d × ℝ≥0)).snd = expNegMeasure :=
  discountedControlMeasure_snd _ _

/-- Evaluation of `discountedControlMeasure η hη` on measurable rectangles `{x} ×ˢ B`. -/
theorem discountedControlMeasure_apply_singleton_prod (η : ℝ → ProbabilityMeasure (Fin d))
    (hη : Measurable η) (x : Fin d) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)) ({x} ×ˢ B) =
      ∫⁻ s in B, ENNReal.ofReal (probVec (η (s : ℝ)) x) ∂expNegMeasure := by
  change ((expNegMeasure ⊗ₘ probKernelOfFun η hη).map Prod.swap) ({x} ×ˢ B) = _
  rw [Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hB)]
  have hpre : Prod.swap ⁻¹' ({x} ×ˢ B) = B ×ˢ {x} := by
    ext ⟨s, y⟩; simp [and_comm]
  rw [hpre, Measure.compProd_apply_prod hB (measurableSet_singleton x)]
  refine setLIntegral_congr_fun hB fun s _ ↦ ?_
  change (η (s : ℝ) : Measure (Fin d)) {x} = ENNReal.ofReal (probVec (η (s : ℝ)) x)
  rw [probVec_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Bochner integral against `discountedControlMeasure η hη` for any bounded measurable function. -/
theorem integral_discountedControlMeasure (η : ℝ → ProbabilityMeasure (Fin d))
    (hη : Measurable η) {g : Fin d × ℝ≥0 → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ p : Fin d × ℝ≥0, |g p| ≤ C) :
    ∫ p, g p ∂(discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)) =
      ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s) * ∑ x : Fin d, probVec (η s) x * g (x, s.toNNReal) := by
  change ∫ p, g p ∂((expNegMeasure ⊗ₘ probKernelOfFun η hη).map Prod.swap) = _
  rw [integral_map measurable_swap.aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun q : ℝ≥0 × Fin d ↦ g q.swap)
      (expNegMeasure ⊗ₘ probKernelOfFun η hη) := by
    refine Integrable.of_bound (hg.comp measurable_swap).aestronglyMeasurable (max C 0) ?_
    exact Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]
      exact (hC q.swap).trans (le_max_left _ _)
  rw [Measure.integral_compProd hint]
  have hinner (s : ℝ≥0) :
      ∫ x, g (x, s) ∂(probKernelOfFun η hη s) = ∑ x : Fin d, probVec (η (s : ℝ)) x * g (x, s) := by
    change ∫ x, g (x, s) ∂(η (s : ℝ) : Measure (Fin d)) = _
    rw [integral_fintype Integrable.of_finite]
    simp [probVec_def, smul_eq_mul]
  simp_rw [Prod.swap_prod_mk, hinner]
  have hmeas_sum : Measurable (fun s : ℝ≥0 ↦ ∑ x : Fin d, probVec (η (s : ℝ)) x * g (x, s)) :=
    Finset.measurable_sum Finset.univ fun x _ ↦
      ((measurable_probVec x).comp (hη.comp measurable_subtype_coe)).mul
        (hg.comp (measurable_const.prodMk measurable_id))
  have hbd_sum (s : ℝ≥0) :
      |∑ x : Fin d, probVec (η (s : ℝ)) x * g (x, s)| ≤ max C 0 := by
    calc
      |∑ x : Fin d, probVec (η (s : ℝ)) x * g (x, s)|
          ≤ ∑ x : Fin d, |probVec (η (s : ℝ)) x * g (x, s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin d, probVec (η (s : ℝ)) x * max C 0 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (probVec_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left ((hC (x, s)).trans (le_max_left _ _))
              (probVec_nonneg _ _)
      _ = max C 0 := by rw [← Finset.sum_mul, sum_probVec_eq_one, one_mul]
  rw [integral_expNegMeasure hmeas_sum hbd_sum]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [Real.coe_toNNReal s hs.le]

private lemma klDiv_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map Prod.swap) (ν.map Prod.swap) =
      InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν measurable_swap) ?_
  have h := InformationTheory.klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
    Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at h

/-- **Chain rule for discounted relative entropy**:
`klDiv γ̂ θ̂ = ENNReal.ofReal (controlCost A hA η M)`. -/
theorem klDiv_discountedControlMeasure_discountedKernelMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {η : ℝ → ProbabilityMeasure (Fin d)} (hη : Measurable η)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    InformationTheory.klDiv
        (discountedControlMeasure η hη : Measure (Fin d × ℝ≥0))
        (discountedKernelMeasure A hA M : Measure (Fin d × ℝ≥0)) =
      ENNReal.ofReal (controlCost A hA η M) := by
  have hd : NeZero d := ⟨by
    rintro rfl
    exact not_nonempty_iff.mpr inferInstance (isProbDist_probVec (η 0)).nonempty⟩
  let κη := probKernelOfFun η hη
  let κM := probKernelOfFun (fun s ↦ kernelMap A hA (M s.toNNReal))
    (measurable_kernelMap_path A hA M)
  change InformationTheory.klDiv
      ((expNegMeasure ⊗ₘ κη).map Prod.swap) ((expNegMeasure ⊗ₘ κM).map Prod.swap) = _
  rw [klDiv_map_swap, TauCeti.klDiv_compProd_right]
  have hmeas_kl : Measurable (fun s : ℝ≥0 ↦ InformationTheory.klDiv (κη s) (κM s)) :=
    ProbabilityTheory.Kernel.measurable_klDiv κη κM
  rw [lintegral_expNegMeasure hmeas_kl]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-s)) *
          InformationTheory.klDiv (κη s.toNNReal) (κM s.toNNReal) =
        ENNReal.ofReal (Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal))) := by
    intro s hs
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
    change ENNReal.ofReal (Real.exp (-s)) *
        InformationTheory.klDiv (η (s.toNNReal : ℝ) : Measure (Fin d))
          (kernelMap A hA (M ((s.toNNReal : ℝ).toNNReal)) : Measure (Fin d)) = _
    rw [hs_coe]
    have hne := klDiv_ne_top_of_pos (ν := η s) (probVec_kernelMap_pos A hA (M s.toNNReal))
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul (Real.exp_pos (-s)).le, relEnt_def]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint := integrableOn_controlCost_integrand A hA hη M
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun s : ℝ ↦ Real.exp (-s) * relEnt (η s) (kernelMap A hA (M s.toNNReal))) :=
    Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, controlCost_def]

/-- Real-valued chain rule: `(klDiv γ̂ θ̂).toReal = controlCost A hA η M`. -/
theorem toReal_klDiv_discountedControlMeasure_discountedKernelMeasure
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    {η : ℝ → ProbabilityMeasure (Fin d)} (hη : Measurable η)
    (M : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
    (InformationTheory.klDiv
        (discountedControlMeasure η hη : Measure (Fin d × ℝ≥0))
        (discountedKernelMeasure A hA M : Measure (Fin d × ℝ≥0))).toReal =
      controlCost A hA η M := by
  rw [klDiv_discountedControlMeasure_discountedKernelMeasure,
    ENNReal.toReal_ofReal (controlCost_nonneg A hA η M)]

end DiscountedMeasures

/-! ### 3. Disintegration and Weak-Convergence Bridges -/

section DisintegrationAndLimits

variable {d : ℕ}

private lemma measure_fin_prod_ext {μ ν : Measure (Fin d × ℝ≥0)}
    (h : ∀ (x : Fin d) (B : Set ℝ≥0), MeasurableSet B → μ ({x} ×ˢ B) = ν ({x} ×ˢ B)) :
    μ = ν := by
  refine Measure.ext fun S hS ↦ ?_
  have hdecomp (ρ : Measure (Fin d × ℝ≥0)) :
      ρ S = ∑ x : Fin d, ρ ({x} ×ˢ (Prod.mk x ⁻¹' S)) := by
    have hEq : S = ⋃ x : Fin d, ({x} ×ˢ (Prod.mk x ⁻¹' S)) := by
      ext ⟨x, s⟩
      simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin d ↦
        ({x} ×ˢ (Prod.mk x ⁻¹' S))) := by
      intro x y hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨z, s⟩ hz1 hz2
      exact hxy ((Set.mem_singleton_iff.mp hz1.1).symm.trans (Set.mem_singleton_iff.mp hz2.1))
    have hm (x : Fin d) : MeasurableSet ({x} ×ˢ (Prod.mk x ⁻¹' S)) :=
      (measurableSet_singleton x).prod (hS.preimage (measurable_const.prodMk measurable_id))
    conv_lhs => rw [hEq]
    rw [measure_iUnion hdisj hm, tsum_fintype]
  rw [hdecomp μ, hdecomp ν]
  refine Finset.sum_congr rfl fun x _ ↦
    h x (Prod.mk x ⁻¹' S) (hS.preimage (measurable_const.prodMk measurable_id))

/-- **Elementary Radon–Nikodym disintegration on `Fin d × ℝ≥0`**: every probability measure `γ` on
`Fin d × ℝ≥0` whose second marginal equals `expNegMeasure` has the form
`discountedControlMeasure η hη` for some measurable `η : ℝ → ProbabilityMeasure (Fin d)`. -/
theorem exists_discountedControlMeasure_of_snd_eq (γ : ProbabilityMeasure (Fin d × ℝ≥0))
    (hsnd : (γ : Measure (Fin d × ℝ≥0)).snd = expNegMeasure) :
    ∃ (η : ℝ → ProbabilityMeasure (Fin d)) (hη : Measurable η),
      γ = discountedControlMeasure η hη := by
  classical
  have hne_fin : Nonempty (Fin d) := by
    by_contra h
    have : IsEmpty (Fin d) := not_nonempty_iff.mp h
    have h0 : (γ : Measure (Fin d × ℝ≥0)) Set.univ = 0 := by
      simp [Set.eq_empty_of_isEmpty (Set.univ : Set (Fin d × ℝ≥0))]
    have h1 : (γ : Measure (Fin d × ℝ≥0)) Set.univ = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  let m₀ : ProbabilityMeasure (Fin d) :=
    ⟨Measure.dirac (Classical.arbitrary (Fin d)), inferInstance⟩
  let μ : Fin d → Measure ℝ≥0 := fun x ↦
    ((γ : Measure (Fin d × ℝ≥0)).restrict ({x} ×ˢ Set.univ)).map Prod.snd
  have hμ_apply (x : Fin d) {B : Set ℝ≥0} (hB : MeasurableSet B) :
      μ x B = (γ : Measure (Fin d × ℝ≥0)) ({x} ×ˢ B) := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (hB.preimage measurable_snd)]
    congr 1
    ext ⟨y, s⟩
    simp [and_comm]
  have hsum_μ : Measure.sum μ = expNegMeasure := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.sum_apply _ hB, tsum_fintype, ← hsnd, Measure.snd,
      Measure.map_apply measurable_snd hB]
    have hpre : Prod.snd ⁻¹' B = ⋃ x : Fin d, ({x} ×ˢ B) := by
      ext ⟨x, s⟩; simp
    have hdisj : Pairwise (Function.onFun Disjoint fun x : Fin d ↦ ({x} ×ˢ B)) := by
      intro x y hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨z, s⟩ hz1 hz2
      exact hxy ((Set.mem_singleton_iff.mp hz1.1).symm.trans (Set.mem_singleton_iff.mp hz2.1))
    rw [hpre, measure_iUnion hdisj fun x ↦ (measurableSet_singleton x).prod hB, tsum_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ hμ_apply x hB
  have hμ_le (x : Fin d) : μ x ≤ expNegMeasure := by
    rw [← hsum_μ]
    exact Measure.le_sum μ x
  have hμ_ac (x : Fin d) : μ x ≪ expNegMeasure :=
    Measure.absolutelyContinuous_of_le (hμ_le x)
  let ρ : Fin d → ℝ≥0 → ℝ≥0∞ := fun x ↦ (μ x).rnDeriv expNegMeasure
  have hρ_meas (x : Fin d) : Measurable (ρ x) := Measure.measurable_rnDeriv (μ x) expNegMeasure
  have hρ_wd (x : Fin d) : expNegMeasure.withDensity (ρ x) = μ x :=
    Measure.withDensity_rnDeriv_eq (μ x) expNegMeasure (hμ_ac x)
  have hsum_ρ_ae : (fun s : ℝ≥0 ↦ ∑ x : Fin d, ρ x s) =ᵐ[expNegMeasure] fun _ ↦ (1 : ℝ≥0∞) := by
    have hwd_sum : expNegMeasure.withDensity (fun s ↦ ∑ x : Fin d, ρ x s) =
        expNegMeasure.withDensity (1 : ℝ≥0 → ℝ≥0∞) := by
      rw [withDensity_one]
      refine Measure.ext fun B hB ↦ ?_
      rw [withDensity_apply _ hB, lintegral_finsetSum Finset.univ fun x _ ↦ hρ_meas x]
      calc
        ∑ x : Fin d, ∫⁻ s in B, ρ x s ∂expNegMeasure
            = ∑ x : Fin d, μ x B := Finset.sum_congr rfl fun x _ ↦ by
                rw [← withDensity_apply _ hB, hρ_wd x]
        _ = (Measure.sum μ) B := by rw [Measure.sum_apply _ hB, tsum_fintype]
        _ = expNegMeasure B := by rw [hsum_μ]
    exact (withDensity_eq_iff_of_sigmaFinite
      (Finset.measurable_sum Finset.univ fun x _ ↦ hρ_meas x).aemeasurable
      measurable_const.aemeasurable).mp hwd_sum
  let p : ℝ → Fin d → ℝ := fun s x ↦ (ρ x s.toNNReal).toReal
  let good : Set ℝ := {s : ℝ | ∑ x : Fin d, p s x = 1}
  have hgood_meas : MeasurableSet good :=
    (measurableSet_singleton (1 : ℝ)).preimage <|
      Finset.measurable_sum Finset.univ fun x _ ↦
        ENNReal.measurable_toReal.comp ((hρ_meas x).comp measurable_real_toNNReal)
  let η : ℝ → ProbabilityMeasure (Fin d) := fun s ↦
    if hs : s ∈ good then
      ofProbDist (isProbDist_iff.mpr ⟨fun x ↦ ENNReal.toReal_nonneg, hs⟩)
    else m₀
  have hη : Measurable η := by
    rw [measurable_iff_forall_probVec]
    intro x
    have hcoord : (fun s : ℝ ↦ probVec (η s) x) =
        fun s ↦ if s ∈ good then p s x else probVec m₀ x := by
      ext s
      dsimp only [η]
      split_ifs with hs
      · exact probVec_ofProbDist _ x
      · rfl
    rw [hcoord]
    exact Measurable.ite hgood_meas
      (ENNReal.measurable_toReal.comp ((hρ_meas x).comp measurable_real_toNNReal))
      measurable_const
  refine ⟨η, hη, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  refine measure_fin_prod_ext fun x B hB ↦ ?_
  rw [discountedControlMeasure_apply_singleton_prod η hη x hB, ← hμ_apply x hB, ← hρ_wd x,
    withDensity_apply _ hB]
  refine setLIntegral_congr_fun_ae hB ?_
  filter_upwards [hsum_ρ_ae] with s hs _
  have hne_top (y : Fin d) : ρ y s ≠ ⊤ := by
    intro htop
    have hle : ρ y s ≤ ∑ z : Fin d, ρ z s :=
      Finset.single_le_sum (f := fun z ↦ ρ z s) (fun z _ ↦ bot_le) (Finset.mem_univ y)
    rw [htop, hs] at hle
    exact ENNReal.top_ne_one (top_unique hle).symm
  have hgood_s : (s : ℝ) ∈ good := by
    change ∑ y : Fin d, (ρ y (s : ℝ).toNNReal).toReal = 1
    simp only [Real.toNNReal_coe]
    rw [← ENNReal.toReal_sum fun y _ ↦ hne_top y, hs, ENNReal.toReal_one]
  have hval : probVec (η (s : ℝ)) x = (ρ x s).toReal := by
    dsimp only [η]
    rw [dite_eq_left hgood_s, probVec_ofProbDist, Real.toNNReal_coe]
  rw [hval, ENNReal.ofReal_toReal (hne_top x)]

private noncomputable def rampTestFun (x : Fin d) (t : ℝ≥0) (δ : ℝ) :
    BoundedContinuousFunction (Fin d × ℝ≥0) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ (if p.1 = x then (1 : ℝ) else 0) *
        (Real.exp (min (p.2 : ℝ) ((t : ℝ) + δ)) *
          max 0 (min 1 (1 - ((p.2 : ℝ) - (t : ℝ)) / δ))),
      by
        have h1 : Continuous (fun p : Fin d × ℝ≥0 ↦ if p.1 = x then (1 : ℝ) else 0) :=
          (continuous_of_discreteTopology (f := fun a : Fin d ↦
            if a = x then (1 : ℝ) else 0)).comp continuous_fst
        have h2 : Continuous (fun p : Fin d × ℝ≥0 ↦
            Real.exp (min (p.2 : ℝ) ((t : ℝ) + δ)) *
              max 0 (min 1 (1 - ((p.2 : ℝ) - (t : ℝ)) / δ))) :=
          (Real.continuous_exp.comp
            ((NNReal.continuous_coe.comp continuous_snd).min continuous_const)).mul
            (continuous_const.max (continuous_const.min
              (continuous_const.sub
                (((NNReal.continuous_coe.comp continuous_snd).sub continuous_const).div_const δ))))
        exact h1.mul h2⟩
    (Real.exp ((t : ℝ) + δ))
    (fun p q ↦ by
      have hb (r : Fin d × ℝ≥0) :
          0 ≤ (if r.1 = x then (1 : ℝ) else 0) *
              (Real.exp (min (r.2 : ℝ) ((t : ℝ) + δ)) *
                max 0 (min 1 (1 - ((r.2 : ℝ) - (t : ℝ)) / δ))) ∧
          (if r.1 = x then (1 : ℝ) else 0) *
              (Real.exp (min (r.2 : ℝ) ((t : ℝ) + δ)) *
                max 0 (min 1 (1 - ((r.2 : ℝ) - (t : ℝ)) / δ))) ≤ Real.exp ((t : ℝ) + δ) := by
        by_cases hrx : r.1 = x
        · simp only [hrx, ite_true, one_mul]
          refine ⟨mul_nonneg (Real.exp_pos _).le (le_max_left _ _), ?_⟩
          calc
            Real.exp (min (r.2 : ℝ) ((t : ℝ) + δ)) *
                max 0 (min 1 (1 - ((r.2 : ℝ) - (t : ℝ)) / δ))
                ≤ Real.exp ((t : ℝ) + δ) * 1 := by
                  refine mul_le_mul (Real.exp_le_exp.mpr (min_le_right _ _))
                    (max_le zero_le_one (min_le_left _ _))
                    (le_max_left _ _) (Real.exp_pos _).le
            _ = Real.exp ((t : ℝ) + δ) := mul_one _
        · simp only [hrx, ite_false, zero_mul]
          exact ⟨le_rfl, (Real.exp_pos _).le⟩
      change dist ((if p.1 = x then (1 : ℝ) else 0) *
          (Real.exp (min (p.2 : ℝ) ((t : ℝ) + δ)) *
            max 0 (min 1 (1 - ((p.2 : ℝ) - (t : ℝ)) / δ))))
        ((if q.1 = x then (1 : ℝ) else 0) *
          (Real.exp (min (q.2 : ℝ) ((t : ℝ) + δ)) *
            max 0 (min 1 (1 - ((q.2 : ℝ) - (t : ℝ)) / δ)))) ≤ Real.exp ((t : ℝ) + δ)
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(hb p).1, (hb q).2], by linarith [(hb p).2, (hb q).1]⟩)

private lemma rampTestFun_apply (x : Fin d) (t : ℝ≥0) (δ : ℝ) (p : Fin d × ℝ≥0) :
    rampTestFun x t δ p = (if p.1 = x then (1 : ℝ) else 0) *
      (Real.exp (min (p.2 : ℝ) ((t : ℝ) + δ)) *
        max 0 (min 1 (1 - ((p.2 : ℝ) - (t : ℝ)) / δ))) := rfl

private lemma ramp_integral_approx (η : ℝ → ProbabilityMeasure (Fin d)) (hη : Measurable η)
    (x : Fin d) (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    (∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x) ≤
        ∫ p, rampTestFun x t δ p ∂(discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)) ∧
      (∫ p, rampTestFun x t δ p ∂(discountedControlMeasure η hη : Measure (Fin d × ℝ≥0))) ≤
        (∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x) + δ := by
  let f := rampTestFun x t δ
  let r : ℝ → ℝ := fun s ↦ max 0 (min 1 (1 - (s - (t : ℝ)) / δ))
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
  have htd0 : (0 : ℝ) ≤ (t : ℝ) + δ := by linarith
  have hr_bounds (s : ℝ) : 0 ≤ r s ∧ r s ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hr_one {s : ℝ} (hs : s ≤ (t : ℝ)) : r s = 1 := by
    have hge : 1 ≤ 1 - (s - (t : ℝ)) / δ := by
      have hnonpos : (s - (t : ℝ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      linarith
    simp [r, min_eq_left hge]
  have hr_zero {s : ℝ} (hs : (t : ℝ) + δ ≤ s) : r s = 0 := by
    have hle : 1 - (s - (t : ℝ)) / δ ≤ 0 := by
      have hge1 : 1 ≤ (s - (t : ℝ)) / δ := (one_le_div hδ).mpr (by linarith)
      linarith
    simp [r, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hf_int :
      ∫ p, f p ∂(discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)) =
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) *
          (probVec (η s) x * (Real.exp (min s ((t : ℝ) + δ)) * r s)) := by
    rw [integral_discountedControlMeasure η hη f.continuous.measurable (C := ‖f‖)
      (fun p ↦ (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm p))]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    congr 1
    rw [Finset.sum_eq_single x]
    · simp [f, rampTestFun_apply, r, Real.coe_toNNReal s hs.le]
    · intro y _ hyx; simp [f, rampTestFun_apply, hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  change (∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x) ≤
      ∫ p, f p ∂(discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)) ∧
    (∫ p, f p ∂(discountedControlMeasure η hη : Measure (Fin d × ℝ≥0))) ≤
      (∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x) + δ
  rw [hf_int]
  let h : ℝ → ℝ := fun s ↦ Real.exp (-s) *
    (probVec (η s) x * (Real.exp (min s ((t : ℝ) + δ)) * r s))
  have hh_zero {s : ℝ} (hs : (t : ℝ) + δ ≤ s) : h s = 0 := by
    simp [h, hr_zero hs]
  have hh_nonneg (s : ℝ) : 0 ≤ h s :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (probVec_nonneg _ _)
      (mul_nonneg (Real.exp_pos _).le (hr_bounds s).1))
  have hh_le_one {s : ℝ} (hs : s ≤ (t : ℝ) + δ) : h s ≤ 1 := by
    have hexp : Real.exp (-s) * Real.exp (min s ((t : ℝ) + δ)) = 1 := by
      rw [min_eq_left hs, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      h s = (Real.exp (-s) * Real.exp (min s ((t : ℝ) + δ))) * (probVec (η s) x * r s) := by
            dsimp only [h]; ring
      _ = probVec (η s) x * r s := by rw [hexp, one_mul]
      _ ≤ 1 * 1 := mul_le_mul (probVec_le_one _ _) (hr_bounds s).2 (hr_bounds s).1 zero_le_one
      _ = 1 := one_mul 1
  have hh_eq_on {s : ℝ} (hs : s ≤ (t : ℝ)) : h s = probVec (η s) x := by
    have hle : s ≤ (t : ℝ) + δ := by linarith
    have hexp : Real.exp (-s) * Real.exp (min s ((t : ℝ) + δ)) = 1 := by
      rw [min_eq_left hle, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      h s = (Real.exp (-s) * Real.exp (min s ((t : ℝ) + δ))) * (probVec (η s) x * r s) := by
            dsimp only [h]; ring
      _ = probVec (η s) x := by rw [hexp, hr_one hs, mul_one, one_mul]
  have hmeas_h : Measurable h := by
    refine (Real.continuous_exp.comp continuous_neg).measurable.mul
      (((measurable_probVec x).comp hη).mul ?_)
    refine (Real.continuous_exp.comp (continuous_id.min continuous_const)).measurable.mul ?_
    exact (continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_id.sub continuous_const).div_const δ)))).measurable
  have hh_int_Ioi : IntegrableOn h (Set.Ioi (0 : ℝ)) volume := by
    refine ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const (Real.exp ((t : ℝ) + δ))).mono'
      hmeas_h.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg s)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc
      probVec (η s) x * (Real.exp (min s ((t : ℝ) + δ)) * r s)
          ≤ 1 * (Real.exp ((t : ℝ) + δ) * 1) := by
            refine mul_le_mul (probVec_le_one _ _)
              (mul_le_mul (Real.exp_le_exp.mpr (min_le_right _ _)) (hr_bounds s).2
                (hr_bounds s).1 (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le (hr_bounds s).1) zero_le_one
      _ = Real.exp ((t : ℝ) + δ) := by ring
  have hsplit_Ioi : Set.Ioi (0 : ℝ) = Set.Ioc 0 ((t : ℝ) + δ) ∪ Set.Ioi ((t : ℝ) + δ) := by
    ext s
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hs; rcases le_or_gt s ((t : ℝ) + δ) with hle | hgt
      · exact Or.inl ⟨hs, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hs, _⟩ | hgt)
      · exact hs
      · exact lt_of_le_of_lt htd0 hgt
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) ((t : ℝ) + δ)) (Set.Ioi ((t : ℝ) + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2
  have htail : ∫ s in Set.Ioi ((t : ℝ) + δ), h s = 0 :=
    (setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hh_zero hs.le).trans (by simp)
  have hsub_tail : Set.Ioi ((t : ℝ) + δ) ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦
    lt_of_le_of_lt htd0 hs
  have hfull : ∫ s in Set.Ioi (0 : ℝ), h s = ∫ s in (0 : ℝ)..((t : ℝ) + δ), h s := by
    rw [hsplit_Ioi, setIntegral_union hdisj1 measurableSet_Ioi
      (hh_int_Ioi.mono_set fun s hs ↦ hs.1) (hh_int_Ioi.mono_set hsub_tail),
      htail, add_zero, intervalIntegral.integral_of_le htd0]
  have hint_0_t : IntervalIntegrable h volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
      (hh_int_Ioi.mono_set fun s hs ↦ hs.1)
  have hsub_t_td : Set.Ioc (t : ℝ) ((t : ℝ) + δ) ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦
    lt_of_le_of_lt ht0 hs.1
  have hint_t_td : IntervalIntegrable h volume (t : ℝ) ((t : ℝ) + δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hh_int_Ioi.mono_set hsub_t_td)
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals hint_0_t hint_t_td]
  have hfirst : ∫ s in (0 : ℝ)..(t : ℝ), h s = ∫ s in (0 : ℝ)..(t : ℝ), probVec (η s) x :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht0] at hs
      exact hh_eq_on hs.2
  rw [hfirst]
  have hrem_nonneg : 0 ≤ ∫ s in (t : ℝ)..((t : ℝ) + δ), h s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hh_nonneg s
  have hrem_le : ∫ s in (t : ℝ)..((t : ℝ) + δ), h s ≤ δ := by
    calc
      ∫ s in (t : ℝ)..((t : ℝ) + δ), h s
          ≤ ∫ _s in (t : ℝ)..((t : ℝ) + δ), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) hint_t_td intervalIntegrable_const
              fun s hs ↦ hh_le_one hs.2
      _ = δ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  exact ⟨by linarith, by linarith⟩

/-- Weak convergence `discountedControlMeasure (η n) → discountedControlMeasure η` implies
convergence of the time integrals `∫_0^t probVec (η n s) x → ∫_0^t probVec (η s) x`. -/
theorem tendsto_integral_probVec_of_tendsto_discountedControlMeasure
    {η : ℕ → ℝ → ProbabilityMeasure (Fin d)} (hη : ∀ n, Measurable (η n))
    {η₀ : ℝ → ProbabilityMeasure (Fin d)} (hη₀ : Measurable η₀)
    (htend : Tendsto (fun n ↦ discountedControlMeasure (η n) (hη n)) atTop
      (𝓝 (discountedControlMeasure η₀ hη₀)))
    (t : ℝ≥0) (x : Fin d) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ), probVec (η n s) x) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), probVec (η₀ s) x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hf_lim :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (rampTestFun x t δ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_lim δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := ramp_integral_approx (η n) (hη n) x t hδ
  have h0 := ramp_integral_approx η₀ hη₀ x t hδ
  have hdiff := hN n hn
  rw [Real.dist_eq, abs_lt] at hdiff
  have hlow : -ε < (∫ s in (0 : ℝ)..(t : ℝ), probVec (η n s) x) -
      ∫ s in (0 : ℝ)..(t : ℝ), probVec (η₀ s) x := by
    linarith [h1.2, h0.1, hdiff.1, show ε = 3 * δ by ring]
  have hup : (∫ s in (0 : ℝ)..(t : ℝ), probVec (η n s) x) -
      ∫ s in (0 : ℝ)..(t : ℝ), probVec (η₀ s) x < ε := by
    linarith [h1.1, h0.2, hdiff.2, show ε = 3 * δ by ring]
  rw [Real.dist_eq, abs_lt]
  exact ⟨hlow, hup⟩

/-- Pointwise convergence of continuous trajectories `M n → M₀` implies weak convergence of the
discounted kernel measures `discountedKernelMeasure A hA (M n) → discountedKernelMeasure A hA M₀`.
-/
theorem tendsto_discountedKernelMeasure_of_tendsto_pointwise (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {M : ℕ → C(ℝ≥0, ProbabilityMeasure (Fin d))}
    {M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hM : ∀ t : ℝ≥0, Tendsto (fun n ↦ M n t) atTop (𝓝 (M₀ t))) :
    Tendsto (fun n ↦ discountedKernelMeasure A hA (M n)) atTop
      (𝓝 (discountedKernelMeasure A hA M₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have hrew (M' : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
      ∫ p, g p ∂(discountedKernelMeasure A hA M' : Measure (Fin d × ℝ≥0)) =
        ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-s) *
            ∑ x : Fin d, probVec (kernelMap A hA (M' s.toNNReal)) x * g (x, s.toNNReal) :=
    integral_discountedControlMeasure _ _ g.continuous.measurable (C := ‖g‖)
      (fun p ↦ (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm p))
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-s) * ‖g‖) ?_ ?_ ?_ ?_
  · intro n
    refine ((Real.continuous_exp.comp continuous_neg).measurable.mul ?_).aestronglyMeasurable
    refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
    exact (((continuous_probVec x).comp ((continuous_kernelMap A hA).comp
      ((M n).continuous.comp continuous_real_toNNReal))).measurable).mul
      (g.continuous.measurable.comp (measurable_const.prodMk measurable_real_toNNReal))
  · exact (integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const ‖g‖
  · intro n
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc
      |∑ x : Fin d, probVec (kernelMap A hA (M n s.toNNReal)) x * g (x, s.toNNReal)|
          ≤ ∑ x : Fin d, |probVec (kernelMap A hA (M n s.toNNReal)) x * g (x, s.toNNReal)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin d, probVec (kernelMap A hA (M n s.toNNReal)) x * ‖g‖ := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (probVec_nonneg _ _)]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _)) (probVec_nonneg _ _)
      _ = ‖g‖ := by rw [← Finset.sum_mul, sum_probVec_eq_one, one_mul]
  · refine Eventually.of_forall fun s ↦ ?_
    refine Tendsto.const_mul (Real.exp (-s)) ?_
    refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
    have hK := ((continuous_probVec x).comp (continuous_kernelMap A hA)).tendsto (M₀ s.toNNReal)
    exact (hK.comp (hM s.toNNReal)).mul tendsto_const_nhds

end DisintegrationAndLimits

/-! ### 4. Tightness, Arzelà–Ascoli, and Sequential Limit Extraction -/

section TightnessAndCompactness

variable {d : ℕ}

/-- Every family of probability measures on `Fin d × ℝ≥0` whose second marginal equals
`expNegMeasure` is tight. -/
theorem isTightMeasureSet_of_snd_eq_expNegMeasure
    {S : Set (Measure (Fin d × ℝ≥0))} (hS : ∀ μ ∈ S, μ.snd = expNegMeasure) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  obtain ⟨T_real, hT_real⟩ := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).eventually
    (gt_mem_nhds hεpos) |> Filter.eventually_atTop.mp
  let T : ℝ≥0 := (max T_real 0).toNNReal
  have hT_le : Real.exp (-(T : ℝ)) ≤ ε.toReal := by
    have hge : T_real ≤ (T : ℝ) := by
      simp only [T, Real.coe_toNNReal _ (le_max_right _ _)]
      exact le_max_left _ _
    exact (hT_real (T : ℝ) hge).le
  refine ⟨(Set.univ : Set (Fin d)) ×ˢ Set.Icc (0 : ℝ≥0) T,
    isCompact_univ.prod isCompact_Icc, fun μ hμ ↦ ?_⟩
  have hsub : ((Set.univ : Set (Fin d)) ×ˢ Set.Icc (0 : ℝ≥0) T)ᶜ ⊆
      Prod.snd ⁻¹' Set.Ioi T := by
    rintro ⟨x, s⟩ hmem
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc,
      not_and_or, not_le] at hmem
    rcases hmem with hneg | hgt
    · exact (not_lt.mpr s.2 hneg).elim
    · exact hgt
  calc
    μ ((Set.univ : Set (Fin d)) ×ˢ Set.Icc (0 : ℝ≥0) T)ᶜ
        ≤ μ (Prod.snd ⁻¹' Set.Ioi T) := measure_mono hsub
    _ = μ.snd (Set.Ioi T) := (Measure.map_apply measurable_snd measurableSet_Ioi).symm
    _ = expNegMeasure (Set.Ioi T) := by rw [hS μ hμ]
    _ = ENNReal.ofReal (Real.exp (-(T : ℝ))) := expNegMeasure_Ioi T
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hT_le
    _ = ε := ENNReal.ofReal_toReal hεtop

/-- **Arzelà–Ascoli subsequence extraction** for uniformly `2`-Lipschitz trajectories in
`C(ℝ≥0, ProbabilityMeasure (Fin d))`. -/
theorem exists_subseq_tendsto_of_lipschitz
    {M : ℕ → C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hlip : ∀ (n : ℕ) (t s : ℝ≥0), l1Dist (M n t) (M n s) ≤ 2 * |(t : ℝ) - (s : ℝ)|) :
    ∃ (M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d))) (φ : ℕ → ℕ),
      StrictMono φ ∧ ∀ t : ℝ≥0, Tendsto (fun k ↦ M (φ k) t) atTop (𝓝 (M₀ t)) := by
  let F : ℕ → C(ℝ≥0, Fin d → ℝ) := fun n ↦
    ⟨fun t x ↦ probVec (M n t) x,
      continuous_pi fun x ↦ (continuous_probVec x).comp (M n).continuous⟩
  have hFlip (n : ℕ) : LipschitzWith 2 (F n) := by
    refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro x
    rw [Real.dist_eq]
    calc
      |probVec (M n t) x - probVec (M n s) x|
          ≤ l1Dist (M n t) (M n s) := abs_probVec_sub_le_l1Dist (M n t) (M n s) x
      _ ≤ 2 * |(t : ℝ) - (s : ℝ)| := hlip n t s
      _ = ((2 : ℝ≥0) : ℝ) * dist t s := by
            rw [NNReal.dist_eq]
            norm_num
  have hequi : Equicontinuous (fun n ↦ ⇑(F n)) :=
    (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(F n)) 2 hFlip).equicontinuous
  have hcomp : IsCompact (closure (Set.range F)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi fun t ↦
      ⟨Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1,
        isCompact_univ_pi fun _ ↦ isCompact_Icc,
        fun n x _ ↦ ⟨probVec_nonneg _ _, probVec_le_one _ _⟩⟩
  obtain ⟨g, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
  have hpt (t : ℝ≥0) (x : Fin d) :
      Tendsto (fun k ↦ probVec (M (φ k) t) x) atTop (𝓝 (g t x)) :=
    ((continuous_apply x).comp (continuous_eval_const t)).tendsto g |>.comp hlim
  have hg_dist (t : ℝ≥0) : IsProbDist (g t) := by
    refine isProbDist_iff.mpr ⟨fun x ↦ ge_of_tendsto' (hpt t x) fun k ↦ probVec_nonneg _ _, ?_⟩
    have hsum := tendsto_finsetSum Finset.univ fun x _ ↦ hpt t x
    have hconst : (fun k ↦ ∑ x : Fin d, probVec (M (φ k) t) x) = fun _ ↦ (1 : ℝ) := by
      ext k; exact sum_probVec_eq_one _
    rw [hconst] at hsum
    exact tendsto_nhds_unique hsum tendsto_const_nhds
  let M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
    ⟨fun t ↦ ofProbDist (hg_dist t), by
      rw [continuous_iff_continuousAt]
      intro t
      rw [ContinuousAt, tendsto_iff_forall_probVec]
      intro x
      simp only [probVec_ofProbDist]
      exact ((continuous_apply x).comp g.continuous).tendsto t⟩
  refine ⟨M₀, φ, hφ, fun t ↦ ?_⟩
  rw [tendsto_iff_forall_probVec]
  intro x
  simpa only [M₀, ContinuousMap.coe_mk, probVec_ofProbDist] using hpt t x

/-- **Sequential limit extraction and lower semicontinuity for controlled trajectories**:
given convergent initial states `m n → m₀` and controlled solutions `(η n, M n)` with costs
bounded above by a sequence `c n → L`, there exists a limiting admissible trajectory `(η₀, M₀)`
starting at `m₀` with `controlCost A hA η₀ M₀ ≤ L`. -/
theorem exists_limit_control_of_tendsto (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {m : ℕ → ProbabilityMeasure (Fin d)}
    {m₀ : ProbabilityMeasure (Fin d)} (hm : Tendsto m atTop (𝓝 m₀))
    {η : ℕ → ℝ → ProbabilityMeasure (Fin d)} {M : ℕ → C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hsol : ∀ n, SolvesControlEq (m n) (η n) (M n))
    {c : ℕ → ℝ} {L : ℝ} (hc_le : ∀ n, controlCost A hA (η n) (M n) ≤ c n)
    (hc_lim : Tendsto c atTop (𝓝 L)) :
    ∃ (η₀ : ℝ → ProbabilityMeasure (Fin d)) (M₀ : C(ℝ≥0, ProbabilityMeasure (Fin d))),
      SolvesControlEq m₀ η₀ M₀ ∧ controlCost A hA η₀ M₀ ≤ L := by
  -- Step 1: Extract a subsequence along which `M` converges pointwise to `M₀`.
  obtain ⟨M₀, φ₁, hφ₁, hM₁⟩ := exists_subseq_tendsto_of_lipschitz fun n t s ↦ (hsol n).lipschitz t s
  -- Step 2: Extract a further subsequence along which `γ̂_n` converges weakly to `γ₀`.
  let γ : ℕ → ProbabilityMeasure (Fin d × ℝ≥0) := fun k ↦
    discountedControlMeasure (η (φ₁ k)) (hsol (φ₁ k)).1
  have htight : IsTightMeasureSet {(μ : Measure (Fin d × ℝ≥0)) | μ ∈ Set.range γ} := by
    refine isTightMeasureSet_of_snd_eq_expNegMeasure ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact discountedControlMeasure_snd _ _
  have hcomp_γ : IsCompact (closure (Set.range γ)) :=
    isCompact_closure_of_isTightMeasureSet htight
  obtain ⟨γ₀, -, φ₂, hφ₂, hγ_lim⟩ :=
    hcomp_γ.tendsto_subseq fun k ↦ subset_closure (Set.mem_range_self k)
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  -- Step 3: Identify the second marginal of `γ₀` and disintegrate `γ₀`.
  have hγ₀_snd : (γ₀ : Measure (Fin d × ℝ≥0)).snd = expNegMeasure := by
    have hmap : Tendsto (fun k ↦ (γ (φ₂ k)).map Prod.snd) atTop (𝓝 (γ₀.map Prod.snd)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hγ_lim continuous_snd
    have hconst : (fun k ↦ (γ (φ₂ k)).map Prod.snd) =
        fun _ ↦ ⟨expNegMeasure, inferInstance⟩ := by
      ext k : 1
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk]
      exact discountedControlMeasure_snd _ _
    rw [hconst] at hmap
    have heq := tendsto_nhds_unique hmap tendsto_const_nhds
    have htoM := congrArg ProbabilityMeasure.toMeasure heq
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] at htoM
    exact htoM
  obtain ⟨η₀, hη₀, rfl⟩ := exists_discountedControlMeasure_of_snd_eq γ₀ hγ₀_snd
  -- Step 4: Pass to the limit in `SolvesControlEq`.
  have hM_lim (t : ℝ≥0) : Tendsto (fun k ↦ M (φ k) t) atTop (𝓝 (M₀ t)) :=
    (hM₁ t).comp hφ₂.tendsto_atTop
  have hm_lim : Tendsto (fun k ↦ m (φ k)) atTop (𝓝 m₀) := hm.comp hφ.tendsto_atTop
  have hsol₀ : SolvesControlEq m₀ η₀ M₀ := by
    refine ⟨hη₀, fun t x ↦ ?_⟩
    have hlhs : Tendsto (fun k ↦ probVec (M (φ k) t) x) atTop (𝓝 (probVec (M₀ t) x)) :=
      tendsto_iff_forall_probVec.mp (hM_lim t) x
    have hm_x : Tendsto (fun k ↦ probVec (m (φ k)) x) atTop (𝓝 (probVec m₀ x)) :=
      tendsto_iff_forall_probVec.mp hm_lim x
    have hη_int : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..(t : ℝ), probVec (η (φ k) s) x) atTop
        (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), probVec (η₀ s) x)) :=
      tendsto_integral_probVec_of_tendsto_discountedControlMeasure
        (fun k ↦ (hsol (φ k)).1) hη₀ hγ_lim t x
    have hM_int : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..(t : ℝ), probVec (M (φ k) s.toNNReal) x) atTop
        (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), probVec (M₀ s.toNNReal) x)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun k ↦
          ((continuous_probVec x).comp
            ((M (φ k)).continuous.comp continuous_real_toNNReal)).measurable.aestronglyMeasurable
      · exact Eventually.of_forall fun k ↦ Eventually.of_forall fun s _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg _ _)]
          exact probVec_le_one _ _
      · exact Eventually.of_forall fun s _ ↦
          tendsto_iff_forall_probVec.mp (hM_lim s.toNNReal) x
    have hrhs := (hm_x.sub hη_int).add hM_int
    have heq : (fun k ↦ probVec (M (φ k) t) x) =
        fun k ↦ probVec (m (φ k)) x - (∫ s in (0 : ℝ)..(t : ℝ), probVec (η (φ k) s) x) +
          ∫ s in (0 : ℝ)..(t : ℝ), probVec (M (φ k) s.toNNReal) x := by
      ext k; exact (hsol (φ k)).2 t x
    rw [heq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  -- Step 5: Weak convergence of `θ̂_k` and joint lower semicontinuity of `klDiv`.
  have hθ_lim : Tendsto (fun k ↦ discountedKernelMeasure A hA (M (φ k))) atTop
      (𝓝 (discountedKernelMeasure A hA M₀)) :=
    tendsto_discountedKernelMeasure_of_tendsto_pointwise A hA hM_lim
  have hpair : Tendsto
      (fun k ↦ (discountedControlMeasure (η (φ k)) (hsol (φ k)).1,
        discountedKernelMeasure A hA (M (φ k))))
      atTop (𝓝 (discountedControlMeasure η₀ hη₀, discountedKernelMeasure A hA M₀)) :=
    hγ_lim.prodMk_nhds hθ_lim
  have hkl_lsc :=
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (α := Fin d × ℝ≥0))
      (discountedControlMeasure η₀ hη₀, discountedKernelMeasure A hA M₀)
  have hcost_le : controlCost A hA η₀ M₀ ≤ L := by
    by_contra hgt
    push Not at hgt
    have hL_nn : 0 ≤ L :=
      ge_of_tendsto' hc_lim fun n ↦ (controlCost_nonneg A hA _ _).trans (hc_le n)
    have hcost_pos : 0 < controlCost A hA η₀ M₀ := hL_nn.trans_lt hgt
    have hmid : L < (L + controlCost A hA η₀ M₀) / 2 := by linarith
    have hmid' : (L + controlCost A hA η₀ M₀) / 2 < controlCost A hA η₀ M₀ := by linarith
    set y : ℝ≥0∞ := ENNReal.ofReal ((L + controlCost A hA η₀ M₀) / 2)
    have hy_lt : y < InformationTheory.klDiv
        (discountedControlMeasure η₀ hη₀ : Measure (Fin d × ℝ≥0))
        (discountedKernelMeasure A hA M₀ : Measure (Fin d × ℝ≥0)) := by
      rw [klDiv_discountedControlMeasure_discountedKernelMeasure]
      exact (ENNReal.ofReal_lt_ofReal_iff hcost_pos).mpr hmid'
    have hev_kl := hpair.eventually (hkl_lsc y hy_lt)
    have hev_c := (hc_lim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hmid)
    obtain ⟨k, hk_kl, hk_c⟩ := (hev_kl.and hev_c).exists
    have hk_kl' : y < ENNReal.ofReal (controlCost A hA (η (φ k)) (M (φ k))) := by
      simpa only [klDiv_discountedControlMeasure_discountedKernelMeasure] using hk_kl
    have hle_y : ENNReal.ofReal (controlCost A hA (η (φ k)) (M (φ k))) ≤ y :=
      ENNReal.ofReal_le_ofReal ((hc_le (φ k)).trans hk_c.le)
    exact not_lt.mpr hle_y hk_kl'
  exact ⟨η₀, M₀, hsol₀, hcost_le⟩

end TightnessAndCompactness

/-! ### 5. Goodness, Attainment, and Compact Sublevel Sets of `rateFun` (`sec:levelset`) -/

section Goodness

variable {d : ℕ}

/-- Attainment of the infimum in `rateFun`: for every `m : ProbabilityMeasure (Fin d)`, there
exists an admissible trajectory `(η, M)` with `controlCost A hA η M = rateFun A hA m`. -/
theorem exists_optimal_control_rateFun (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (m : ProbabilityMeasure (Fin d)) :
    ∃ (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))),
      SolvesControlEq m η M ∧ controlCost A hA η M = rateFun A hA m := by
  have happrox (n : ℕ) :
      ∃ (η : ℝ → ProbabilityMeasure (Fin d)) (M : C(ℝ≥0, ProbabilityMeasure (Fin d))),
        SolvesControlEq m η M ∧ controlCost A hA η M < rateFun A hA m + ((n : ℝ) + 1)⁻¹ :=
    exists_admissible_controlCost_lt A hA m (by positivity)
  choose η M hsol hlt using happrox
  have hc_lim : Tendsto (fun n : ℕ ↦ rateFun A hA m + ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (rateFun A hA m)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := rateFun A hA m)).add hinv
  obtain ⟨η₀, M₀, hsol₀, hle⟩ := exists_limit_control_of_tendsto A hA
    (m := fun _ ↦ m) tendsto_const_nhds hsol (fun n ↦ (hlt n).le) hc_lim
  exact ⟨η₀, M₀, hsol₀, le_antisymm hle (rateFun_le_controlCost A hA hsol₀)⟩

/-- **Lower semicontinuity of `rateFun`** (`sec:levelset`). -/
theorem lowerSemicontinuous_rateFun (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) :
    LowerSemicontinuous (rateFun A hA) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro k
  refine IsSeqClosed.isClosed fun m m₀ hm_mem hm_lim ↦ ?_
  have hex (n : ℕ) := exists_optimal_control_rateFun A hA (m n)
  choose η M hsol heq using hex
  obtain ⟨η₀, M₀, hsol₀, hle⟩ := exists_limit_control_of_tendsto A hA hm_lim hsol
    (c := fun _ ↦ k) (fun n ↦ (heq n).le.trans (hm_mem n)) tendsto_const_nhds
  exact (rateFun_le_controlCost A hA hsol₀).trans hle

/-- Every sublevel set `{m | rateFun A hA m ≤ k}` is compact (`sec:levelset`). -/
theorem isCompact_sublevel_rateFun (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (k : ℝ) :
    IsCompact {m : ProbabilityMeasure (Fin d) | rateFun A hA m ≤ k} :=
  ((lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_rateFun A hA)) k).isCompact

/-- **Section 5 (`sec:levelset`)**: `rateFunENNReal A hA` is a good rate function on
`ProbabilityMeasure (Fin d)`. -/
theorem isGoodRateFunction_rateFunENNReal (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) :
    TauCeti.Probability.IsGoodRateFunction (rateFunENNReal A hA) := by
  have hlsc : LowerSemicontinuous (rateFunENNReal A hA) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    rcases eq_or_ne α ⊤ with rfl | hα
    · convert isClosed_univ
      ext m
      simp
    · have hset : (rateFunENNReal A hA ⁻¹' Set.Iic α) =
          (rateFun A hA ⁻¹' Set.Iic α.toReal) := by
        ext m
        simp [rateFunENNReal_def, ENNReal.ofReal_le_iff_le_toReal hα]
      rw [hset]
      exact lowerSemicontinuous_iff_isClosed_preimage.mp (lowerSemicontinuous_rateFun A hA) α.toReal
  exact ⟨hlsc, fun α _ ↦ (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc α).isCompact⟩

end Goodness

end Papers.arxiv_2205_09291
