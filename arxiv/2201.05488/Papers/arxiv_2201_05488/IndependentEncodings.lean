module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Østergaard, "Stabilizing Error
   Correction Codes for Controlling LTI Systems over Erasure Channels", arXiv:2201.05488 (v1),
   https://arxiv.org/abs/2201.05488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2201_05488.CausalCodes
public import Papers.arxiv_2201_05488.LTISystem

import PaperLib.Probability.Moments.VarianceSumBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Kernel.Randomization

/-!
# Stabilizing Codes Based on Independent Encodings (`arXiv:2201.05488v1`, Section IV)

This module formalizes Section IV-A and the independent-encoding parts of Section IV-B of
Jan Østergaard, *Stabilizing Error Correction Codes for Controlling LTI Systems over Erasure
Channels* (`arXiv:2201.05488v1`):

* **Independent encodings**: conditional independence of $w_i = v + q_i$ ($i \ne j$) given the
  source variable $v$, together with its derivation from mutual independence of
  $(v, q_0, \dots, q_{k-1})$.
* **Subset-averaging reconstruction**: linearity, Gaussianity (`HasGaussianLaw`), zero-mean
  preservation, $1 / |\mathcal{I}|$ variance scaling, mean squared error around $v$, and subset
  signal-to-noise ratio $\mathrm{SNR}(\mathcal{I}) = |\mathcal{I}| \sigma_v^2 / \sigma^2$.
* **$(k, k')$ stabilizing code design**: strict and boundary noise-variance thresholds for
  independent encodings to form a $(k, k')$ SNR-stabilizing code, plus a boundary equality proof
  showing that strict stabilization fails at equality.
* **Minimum sum-rate and efficiency**: the minimum sum-rate lower bound
  $R_S \ge \frac{k}{2} \log_2(1 + \|S - 1\|_2^2 / k')$, a concrete counterexample on
  `optSensitivityTwo` and an internally stable linear Gaussian system refuting the printed
  $\|S + 1\|^2$ numerator, exact efficiency $\eta$, asymptotic optimality
  $\lim_{x \to 0^+} \eta(x) = 1$, and strict monotonicity of $\eta(x)$ for $k' < k$.
* **Closed-loop performance**: output error variance $\sigma_e^2(\ell)$ when using $\ell \ge k'$
  descriptions of a minimum sum-rate independent-encoding code.
* **Benchmark Example 1 and probability-space witness**: verification of the $(4, 2)$ stabilizing
  code at $\gamma = 7.2$ and an explicit product-Gaussian probability space witness inhabiting all
  hypotheses simultaneously on `example1LinearGaussianSystem`.

## Main declarations

* `Papers.arxiv_2201_05488.IsIndependentEncodings`,
  `Papers.arxiv_2201_05488.isIndependentEncodings_def`,
  `Papers.arxiv_2201_05488.isIndependentEncodings_iff`,
  `Papers.arxiv_2201_05488.isIndependentEncodings_of_iIndepFun`: conditional independence
  characterization of independent encodings and derivation from mutual independence.
* `Papers.arxiv_2201_05488.subsetAvg`, `Papers.arxiv_2201_05488.subsetAvg_add`,
  `Papers.arxiv_2201_05488.hasGaussianLaw_subsetAvg`,
  `Papers.arxiv_2201_05488.integral_subsetAvg_eq_zero`,
  `Papers.arxiv_2201_05488.variance_subsetAvg_indep`,
  `Papers.arxiv_2201_05488.integral_sq_sub_subsetAvg_indep`,
  `Papers.arxiv_2201_05488.subsetSnr`, `Papers.arxiv_2201_05488.subsetSnr_indep_eq`:
  subset-averaging moments, Gaussianity, and subset SNR.
* `Papers.arxiv_2201_05488.lemma1_independent_stabilizing_code`,
  `Papers.arxiv_2201_05488.lemma1_independent_stabilizing_code_gaussian`,
  `Papers.arxiv_2201_05488.lemma1_independent_stabilizing_code_weak`,
  `Papers.arxiv_2201_05488.errata_lemma1_boundary_eq`: strict and boundary $(k, k')$
  stabilizing code variance bounds and boundary non-stabilization.
* `Papers.arxiv_2201_05488.indepSumRate`,
  `Papers.arxiv_2201_05488.lemma2_min_sumRate_independent`,
  `Papers.arxiv_2201_05488.lemma2_min_sumRate_system`,
  `Papers.arxiv_2201_05488.errata_lemma2_plus_one_false`,
  `Papers.arxiv_2201_05488.optSensitivityTwoSystem`,
  `Papers.arxiv_2201_05488.errata_lemma2_plus_one_false_system`: minimum sum-rate lower bound
  and counterexamples to the printed $\|S + 1\|^2$ expression.
* `Papers.arxiv_2201_05488.minSumRateEfficiency`,
  `Papers.arxiv_2201_05488.lemma3_efficiency_eq`,
  `Papers.arxiv_2201_05488.lemma3_tendsto_efficiency_one`,
  `Papers.arxiv_2201_05488.lemma3_efficiency_strictAntiOn`: minimum sum-rate code efficiency,
  small-rate limit $\eta \to 1$, and strict decreasing monotonicity for $k' < k$.
* `Papers.arxiv_2201_05488.minSumRateNoiseVar`,
  `Papers.arxiv_2201_05488.ellDescPerformance`,
  `Papers.arxiv_2201_05488.lemma4_performance_ell_descriptions`: closed-loop output variance
  for $\ell \ge k'$ received descriptions.
* `Papers.arxiv_2201_05488.example1_min_rate_eq_one`,
  `Papers.arxiv_2201_05488.example1_four_two_code_props`,
  `Papers.arxiv_2201_05488.indepEncodingMeasure`,
  `Papers.arxiv_2201_05488.example1_joint_gaussian_witness`: Example 1 rate/SNR/efficiency
  calculations and concrete product-Gaussian probability space witness.

## Source correspondence

Corresponds to `stabilizing_codes_cdc_2021.tex`
(`arXiv:2201.05488v1`):
* Section IV-A, Definition 4 (, lines 363–365): `IsIndependentEncodings`,
  `isIndependentEncodings_def`, `isIndependentEncodings_iff`, `isIndependentEncodings_of_iIndepFun`.
* Section IV-A, Lemma 1 (, , , lines 369–395):
  `subsetAvg`, `subsetAvg_add`, `hasGaussianLaw_subsetAvg`, `integral_subsetAvg_eq_zero`,
  `variance_subsetAvg_indep`, `subsetSnr`, `subsetSnr_indep_eq`,
  `lemma1_independent_stabilizing_code`, `lemma1_independent_stabilizing_code_gaussian`,
  `lemma1_independent_stabilizing_code_weak`, `errata_lemma1_boundary_eq`.
* Section IV-A, Lemma 2 (, lines 403–423): `indepSumRate`,
  `lemma2_min_sumRate_independent`, `lemma2_min_sumRate_system`, `errata_lemma2_plus_one_false`,
  `optSensitivityTwoSystem`, `errata_lemma2_plus_one_false_system`.
* Section IV-A, Lemma 3 (, lines 429–445): `minSumRateEfficiency`,
  `lemma3_efficiency_eq`, `lemma3_tendsto_efficiency_one`, `lemma3_efficiency_strictAntiOn`.
* Section IV-A, Lemma 4 (lines 453–467): `minSumRateNoiseVar`, `ellDescPerformance`,
  `lemma4_performance_ell_descriptions`.
* Section IV-B, Example 1 (lines 470–503, Figures 3–4): `example1_min_rate_eq_one`,
  `example1_four_two_code_props`, `indepEncodingMeasure`, `example1_joint_gaussian_witness`.

## Formalization Notes

* Section IV-A, Lemma 1, Equation (12) (`stabilizing_codes_cdc_2021.tex`, line 374): prints a
  non-strict inequality
  $\sigma^2 \le \frac{\gamma k' \|L_y P_{21} S\|^2}{\|S - 1\|^2 (\gamma - \|S - 1\|^2)}$,
  whereas stability requires the strict SNR inequality $\gamma' > \|S - 1\|^2$ (Equation (13),
  line 384) and the proof derives the strict bound Equation (15) (line 392). At exact equality in
  Equation (12), any subset $\mathcal{I}$ of cardinality $k'$ satisfies
  $\mathrm{SNR}(\mathcal{I}) = \|S - 1\|_2^2$, so strict $(k, k')$ stabilization fails
  (`errata_lemma1_boundary_eq`).
* Section IV-A, Lemma 2, Equation (16) (`stabilizing_codes_cdc_2021.tex`, line 406): prints
  $R_S \ge \frac{k}{2} \log_2\bigl(1 + \frac{\|S + 1\|^2}{k'}\bigr)$ with $\|S + 1\|^2$ instead
  of $\|S - 1\|^2$, whereas the proof (lines 414–422, Equation (17)) uses the critical stability
  threshold $\|S - 1\|^2$. On `optSensitivityTwo` ($S(z) = (z - 2)/(z - 1/2)$, where
  $\|S - 1\|_2^2 = 3$ and $\|S + 1\|_2^2 = 7$) and on the internally stable linear Gaussian system
  `optSensitivityTwoSystem` at $\gamma = 7.2$ with $(4, 2)$ code variance $\sigma^2 = 4\sigma_q^2$,
  the sum-rate is $R_S = 2 \log_2(2.8) < 2 \log_2(4.5) = \frac{4}{2} \log_2(1 + \|S + 1\|_2^2 / 2)$
  (`errata_lemma2_plus_one_false`, `errata_lemma2_plus_one_false_system`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05488

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Polynomial Topology

/-! ### Section 1: Independent Encodings -/

section IndependentEncodingsDef

/-- Independent encodings of a real source random variable $v$: descriptions $w_0, \dots, w_{k-1}$
are pairwise conditionally independent given $v$ under $\mu$. -/
def IsIndependentEncodings {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {k : ℕ} (v : Ω → ℝ) (hv : Measurable v) (w : Fin k → Ω → ℝ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Prop :=
  ∀ i j : Fin k, i ≠ j →
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap v inferInstance) (Measurable.comap_le hv) (w i) (w j) μ

/-- Defining unfolding equation for `IsIndependentEncodings`. -/
theorem isIndependentEncodings_def {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {k : ℕ} (v : Ω → ℝ) (hv : Measurable v)
    (w : Fin k → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsIndependentEncodings v hv w μ =
      (∀ i j : Fin k, i ≠ j →
        ProbabilityTheory.CondIndepFun
          (MeasurableSpace.comap v inferInstance) (Measurable.comap_le hv) (w i) (w j) μ) :=
  rfl

/-- Characterization of `IsIndependentEncodings` by pairwise conditional independence given $v$. -/
@[simp, grind =]
theorem isIndependentEncodings_iff {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {k : ℕ} (v : Ω → ℝ) (hv : Measurable v)
    (w : Fin k → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsIndependentEncodings v hv w μ ↔
      ∀ i j : Fin k, i ≠ j →
        ProbabilityTheory.CondIndepFun
          (MeasurableSpace.comap v inferInstance) (Measurable.comap_le hv) (w i) (w j) μ :=
  Iff.rfl

/-- Extract pairwise conditional independence given $v$ for distinct indices $i \ne j$. -/
theorem IsIndependentEncodings.condIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {k : ℕ} {v : Ω → ℝ} {hv : Measurable v}
    {w : Fin k → Ω → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : IsIndependentEncodings v hv w μ) {i j : Fin k} (hij : i ≠ j) :
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap v inferInstance) (Measurable.comap_le hv) (w i) (w j) μ :=
  h i j hij

private noncomputable def shiftKernel (ν : Measure ℝ) [SFinite ν] :
    ProbabilityTheory.Kernel ℝ ℝ where
  toFun z := ν.map (fun y ↦ z + y)
  measurable' :=
    TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry (measurable_fst.add measurable_snd)

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ν : Measure α) [IsProbabilityMeasure ν] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (ν.map f) where
  measure_univ := by
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp

private instance instIsMarkovKernelShiftKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsMarkovKernel (shiftKernel ν) where
  isProbabilityMeasure _ :=
    isProbabilityMeasure_map_of_measurable ν (measurable_const.add measurable_id)

/-- Additive encodings $w_i = v + q_i$ driven by mutually independent source $v$ and noises
$q_0, \dots, q_{k-1}$ are conditionally independent given $v$. -/
theorem isIndependentEncodings_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {k : ℕ} {v : Ω → ℝ} (hv : Measurable v)
    {q : Fin k → Ω → ℝ} (hq : ∀ i, Measurable (q i))
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hind : ProbabilityTheory.iIndepFun (Option.elim' v q) μ) :
    IsIndependentEncodings v hv (fun i ω ↦ v ω + q i ω) μ := by
  intro i j hij
  dsimp only
  have hmeas_opt : ∀ o : Option (Fin k), Measurable (Option.elim' v q o) := Option.rec hv hq
  have hcond_single : ∀ m : Fin k,
      condDistrib (fun ω ↦ v ω + q m ω) v μ =ᵐ[μ.map v] shiftKernel (μ.map (q m)) := by
    intro m
    have _ : IsProbabilityMeasure (μ.map (q m)) :=
      isProbabilityMeasure_map_of_measurable μ (hq m)
    have hv_qm : IndepFun v (q m) μ := hind.indepFun (by simp : (none : Option (Fin k)) ≠ some m)
    have hpair : μ.map (fun ω ↦ (v ω, q m ω)) = (μ.map v).prod (μ.map (q m)) :=
      hv_qm.map_prod_eq_prod_map_map hv.aemeasurable (hq m).aemeasurable
    have hcomp_add :
        μ.map (fun ω ↦ (v ω, v ω + q m ω)) =
          ((μ.map v).prod (μ.map (q m))).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) := by
      rw [← hpair, Measure.map_map (by fun_prop) (hv.prodMk (hq m))]
      rfl
    refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hv (by fun_prop) ?_
    rw [hcomp_add]
    exact (shiftKernel (μ.map (q m))).map_prod_eq_compProd_of_map (μ.map (q m))
      (fun z y ↦ z + y) (measurable_fst.add measurable_snd) (fun _ ↦ rfl)
  have _ : IsProbabilityMeasure (μ.map (q i)) :=
    isProbabilityMeasure_map_of_measurable μ (hq i)
  have _ : IsProbabilityMeasure (μ.map (q j)) :=
    isProbabilityMeasure_map_of_measurable μ (hq j)
  have hq_ij : IndepFun (q i) (q j) μ := hind.indepFun ((Option.some_injective (Fin k)).ne hij)
  have hq_pair : μ.map (fun ω ↦ (q i ω, q j ω)) = (μ.map (q i)).prod (μ.map (q j)) :=
    hq_ij.map_prod_eq_prod_map_map (hq i).aemeasurable (hq j).aemeasurable
  have hv_qij : IndepFun v (fun ω ↦ (q i ω, q j ω)) μ := by
    have hfin := hind.indepFun_finset {none} {some i, some j} (by simp) hmeas_opt
    let idxNone : ({none} : Finset (Option (Fin k))) := ⟨none, by simp⟩
    let idxI : ({some i, some j} : Finset (Option (Fin k))) := ⟨some i, by simp⟩
    let idxJ : ({some i, some j} : Finset (Option (Fin k))) := ⟨some j, by simp⟩
    have hφ : Measurable (fun z : ({none} : Finset (Option (Fin k))) → ℝ ↦ z idxNone) :=
      measurable_pi_apply idxNone
    have hψ : Measurable
        (fun z : ({some i, some j} : Finset (Option (Fin k))) → ℝ ↦ (z idxI, z idxJ)) :=
      (measurable_pi_apply idxI).prodMk (measurable_pi_apply idxJ)
    exact hfin.comp hφ hψ
  have htriple :
      μ.map (fun ω ↦ (v ω, q i ω, q j ω)) =
        (μ.map v).prod ((μ.map (q i)).prod (μ.map (q j))) := by
    rw [← hq_pair]
    exact hv_qij.map_prod_eq_prod_map_map hv.aemeasurable ((hq i).prodMk (hq j)).aemeasurable
  have hmap_add3 :
      μ.map (fun ω ↦ (v ω, v ω + q i ω, v ω + q j ω)) =
        ((μ.map v).prod ((μ.map (q i)).prod (μ.map (q j)))).map
          (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.1 + p.2.1, p.1 + p.2.2)) := by
    rw [← htriple, Measure.map_map (by fun_prop) (hv.prodMk ((hq i).prodMk (hq j)))]
    rfl
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
    (by fun_prop) (by fun_prop) hv, hmap_add3,
    (shiftKernel (μ.map (q i))).map_prod_prod_eq_compProd_prod_of_map
      (shiftKernel (μ.map (q j))) (μ.map (q i)) (μ.map (q j))
      (fun z y ↦ z + y) (fun z y ↦ z + y)
      (measurable_fst.add measurable_snd) (measurable_fst.add measurable_snd)
      (fun _ ↦ rfl) (fun _ ↦ rfl),
    ← Measure.compProd_eq_comp_prod]
  refine Measure.compProd_congr ?_
  filter_upwards [hcond_single i, hcond_single j] with z hzi hzj
  rw [Kernel.prod_apply, Kernel.prod_apply, hzi, hzj]

end IndependentEncodingsDef

/-! ### Section 2: Subset-Averaging Variance and Gaussianity -/

section SubsetAveraging

/-- Arithmetic average $\frac{1}{|\mathcal{I}|} \sum_{i \in \mathcal{I}} w_i$ over a received
description index subset $\mathcal{I} \subseteq \{0, \dots, k - 1\}$. -/
noncomputable def subsetAvg {Ω : Type*} {k : ℕ} (w : Fin k → Ω → ℝ)
    (I : Finset (Fin k)) (ω : Ω) : ℝ :=
  (∑ i ∈ I, w i ω) / (I.card : ℝ)

/-- Defining unfolding equation for `subsetAvg`. -/
theorem subsetAvg_def {Ω : Type*} {k : ℕ} (w : Fin k → Ω → ℝ)
    (I : Finset (Fin k)) (ω : Ω) :
    subsetAvg w I ω = (∑ i ∈ I, w i ω) / (I.card : ℝ) :=
  rfl

/-- Pointwise evaluation of `subsetAvg`. -/
@[simp, grind =]
theorem subsetAvg_apply {Ω : Type*} {k : ℕ} (w : Fin k → Ω → ℝ)
    (I : Finset (Fin k)) (ω : Ω) :
    subsetAvg w I ω = (∑ i ∈ I, w i ω) / (I.card : ℝ) :=
  rfl

/-- For a nonempty subset $\mathcal{I}$, the subset average of $w_i = v + q_i$ splits as
$v + \bar{q}_{\mathcal{I}}$. -/
theorem subsetAvg_add {Ω : Type*} {k : ℕ} (v : Ω → ℝ) (q : Fin k → Ω → ℝ)
    {I : Finset (Fin k)} (hI : I.Nonempty) (ω : Ω) :
    subsetAvg (fun i ω ↦ v ω + q i ω) I ω = v ω + subsetAvg q I ω := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_ne_zero
  rw [subsetAvg_def, subsetAvg_def, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hcard]

/-- Subset-averaging preserves $\mathcal{L}^p$ integrability. -/
theorem memLp_subsetAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {k : ℕ} {q : Fin k → Ω → ℝ} {I : Finset (Fin k)} {p : ℝ≥0∞}
    (hq : ∀ i ∈ I, MemLp (q i) p μ) :
    MemLp (subsetAvg q I) p μ := by
  have havg : subsetAvg q I = fun ω ↦ (I.card : ℝ)⁻¹ * (∑ i ∈ I, q i) ω := by
    ext ω
    rw [subsetAvg_def, Finset.sum_apply, div_eq_inv_mul]
  rw [havg]
  exact (memLp_finsetSum' I hq).const_mul (I.card : ℝ)⁻¹

/-- The subset average of mutually independent Gaussian random variables has a Gaussian law. -/
theorem hasGaussianLaw_subsetAvg {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {k : ℕ} {q : Fin k → Ω → ℝ}
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (I : Finset (Fin k)) :
    ProbabilityTheory.HasGaussianLaw (subsetAvg q I) μ := by
  have hjoint : ProbabilityTheory.HasGaussianLaw (fun ω i ↦ q i ω) μ :=
    hq_indep.hasGaussianLaw hq_gauss
  let L : (Fin k → ℝ) →L[ℝ] ℝ :=
    (I.card : ℝ)⁻¹ • ∑ i ∈ I, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i
  have hmap : (fun ω ↦ L (fun i ↦ q i ω)) = subsetAvg q I := by
    ext ω
    simp [L, div_eq_inv_mul]
  rw [← hmap]
  exact hjoint.map_fun L

/-- The subset average of zero-mean Gaussian random variables has expectation $0$. -/
theorem integral_subsetAvg_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {k : ℕ} {q : Fin k → Ω → ℝ}
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hq_mean : ∀ i, μ[q i] = 0)
    (I : Finset (Fin k)) :
    μ[subsetAvg q I] = 0 := by
  have hint : ∀ i ∈ I, Integrable (q i) μ := fun i _ ↦ (hq_gauss i).integrable
  have havg : subsetAvg q I = fun ω ↦ (I.card : ℝ)⁻¹ * ∑ i ∈ I, q i ω := by
    ext ω
    rw [subsetAvg_def, div_eq_inv_mul]
  rw [havg, integral_const_mul, integral_finsetSum I hint, Finset.sum_congr rfl fun i _ ↦ hq_mean i]
  simp

/-- Variance of the subset average of mutually independent square-integrable noises with common
variance $\sigma^2$ equals $\sigma^2 / |\mathcal{I}|$. -/
theorem variance_subsetAvg_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {k : ℕ} {q : Fin k → Ω → ℝ} {I : Finset (Fin k)} {σSq : ℝ}
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_mem : ∀ i ∈ I, MemLp (q i) 2 μ)
    (hq_var : ∀ i ∈ I, Var[q i; μ] = σSq) :
    Var[subsetAvg q I; μ] = σSq / (I.card : ℝ) := by
  have havg : subsetAvg q I = fun ω ↦ (I.card : ℝ)⁻¹ * (∑ i ∈ I, q i) ω := by
    ext ω
    rw [subsetAvg_def, Finset.sum_apply, div_eq_inv_mul]
  rw [havg, variance_const_mul,
    IndepFun.variance_sum hq_mem (fun i _ j _ hij ↦ hq_indep.indepFun hij),
    Finset.sum_congr rfl hq_var, Finset.sum_const, nsmul_eq_mul]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  · have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_ne_zero
    field_simp [hcard]

/-- Mean squared reconstruction error of the subset average around $v$ equals
$\sigma^2 / |\mathcal{I}|$ for zero-mean mutually independent noises of common variance
$\sigma^2$. -/
theorem integral_sq_sub_subsetAvg_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (v : Ω → ℝ) {q : Fin k → Ω → ℝ}
    {I : Finset (Fin k)} {σSq : ℝ} (hI : I.Nonempty)
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_mem : ∀ i ∈ I, MemLp (q i) 2 μ)
    (hq_mean : ∀ i ∈ I, μ[q i] = 0)
    (hq_var : ∀ i ∈ I, Var[q i; μ] = σSq) :
    ∫ ω, (v ω - subsetAvg (fun i ω ↦ v ω + q i ω) I ω) ^ 2 ∂μ = σSq / (I.card : ℝ) := by
  have heq : (fun ω ↦ (v ω - subsetAvg (fun i ω ↦ v ω + q i ω) I ω) ^ 2) =
      fun ω ↦ (0 - subsetAvg q I ω) ^ 2 := by
    ext ω
    rw [subsetAvg_add v q hI ω]
    ring
  have hmean0 : μ[subsetAvg q I] = 0 := by
    have havg : subsetAvg q I = fun ω ↦ (I.card : ℝ)⁻¹ * ∑ i ∈ I, q i ω := by
      ext ω
      rw [subsetAvg_def, div_eq_inv_mul]
    rw [havg, integral_const_mul,
      integral_finsetSum I (fun i hi ↦ (hq_mem i hi).integrable one_le_two),
      Finset.sum_congr rfl hq_mean]
    simp
  rw [heq,
    ProbabilityTheory.integral_sq_sub_eq_variance_of_integral_eq (memLp_subsetAvg hq_mem) hmean0,
    variance_subsetAvg_indep hq_indep hq_mem hq_var]

/-- Signal-to-noise ratio
$\mathrm{SNR}(\mathcal{I}) = \sigma_v^2 / \mathrm{Var}(\bar{q}_{\mathcal{I}})$
achieved when linearly averaging the received descriptions indexed by $\mathcal{I}$. -/
noncomputable def subsetSnr {Ω : Type*} {mΩ : MeasurableSpace Ω} (σvSq : ℝ) {k : ℕ}
    (q : Fin k → Ω → ℝ) (μ : Measure Ω) (I : Finset (Fin k)) : ℝ :=
  σvSq / Var[subsetAvg q I; μ]

/-- Defining unfolding equation for `subsetSnr`. -/
theorem subsetSnr_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (σvSq : ℝ) {k : ℕ}
    (q : Fin k → Ω → ℝ) (μ : Measure Ω) (I : Finset (Fin k)) :
    subsetSnr σvSq q μ I = σvSq / Var[subsetAvg q I; μ] :=
  rfl

/-- Exact subset SNR formula $\mathrm{SNR}(\mathcal{I}) = |\mathcal{I}| \sigma_v^2 / \sigma^2$
for a nonempty subset $\mathcal{I}$ of independent encodings with common noise variance
$\sigma^2 > 0$. -/
theorem subsetSnr_indep_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {k : ℕ} {σvSq σSq : ℝ} {q : Fin k → Ω → ℝ} {I : Finset (Fin k)}
    (hI : I.Nonempty) (hσ : 0 < σSq)
    (hvar : Var[subsetAvg q I; μ] = σSq / (I.card : ℝ)) :
    subsetSnr σvSq q μ I = (I.card : ℝ) * σvSq / σSq := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_ne_zero
  rw [subsetSnr_def, hvar]
  field_simp [hcard, hσ.ne']

end SubsetAveraging

/-! ### Section 3: $(k, k')$ Stabilizing Codes Based on Independent Encodings -/

section Lemma1

private theorem k'_snr_le_subsetSnr {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk'1 : 1 ≤ k')
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    {q : Fin k → Ω → ℝ} {σSq : ℝ}
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hσ_pos : 0 < σSq) (hσ_var : ∀ i, Var[q i; μ] = σSq)
    {I : Finset (Fin k)} (hI_card : k' ≤ I.card) :
    (k' : ℝ) * signalVar sys / σSq ≤ subsetSnr (signalVar sys) q μ I := by
  have hI_ne : I.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hk'1.trans hI_card))
  have hsnr_gt := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hσv_pos : 0 < signalVar sys := by
    rw [signalVar_eq_of_snr_gt sys hsnr_gt]
    exact mul_pos (mul_pos (hS_pos.trans hsnr_gt) (inv_pos.mpr (sub_pos.mpr hsnr_gt))) hLy_pos
  have hvar_avg : Var[subsetAvg q I; μ] = σSq / (I.card : ℝ) :=
    variance_subsetAvg_indep hq_indep (fun i _ ↦ (hq_gauss i).memLp_two) (fun i _ ↦ hσ_var i)
  rw [subsetSnr_indep_eq hI_ne hσ_pos hvar_avg]
  have hk'_le : (k' : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI_card
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk'_le hσv_pos.le) hσ_pos.le

/-- Strict $(k, k')$ stabilizing code theorem for independent encodings: if
$q_0, \dots, q_{k-1}$ are mutually independent Gaussian noises with common variance
$\sigma^2 > 0$ strictly below the critical threshold, then their subset-average SNRs form a
$(k, k')$ SNR-stabilizing code. -/
theorem lemma1_independent_stabilizing_code {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    {q : Fin k → Ω → ℝ} {σSq : ℝ}
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hσ_pos : 0 < σSq) (hσ_var : ∀ i, Var[q i; μ] = σSq)
    (hσ_lt :
      σSq < snr sys * (k' : ℝ) *
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) /
        (h2NormSq (sensitivity sys.plant sys.controller - 1) *
          (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)))) :
    IsSnrStabilizingCode k k'
      (h2NormSq (sensitivity sys.plant sys.controller - 1)) (subsetSnr (signalVar sys) q μ) := by
  refine ⟨hk'1, hk'k, fun I hI_card ↦ ?_⟩
  have hsnr_gt := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hdiff_pos : 0 < snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) :=
    sub_pos.mpr hsnr_gt
  have hmul_lt := (lt_div_iff₀ (mul_pos hS_pos hdiff_pos)).mp hσ_lt
  have hstrict_k' :
      h2NormSq (sensitivity sys.plant sys.controller - 1) <
        (k' : ℝ) * signalVar sys / σSq := by
    rw [lt_div_iff₀ hσ_pos, signalVar_eq_of_snr_gt sys hsnr_gt]
    have hdiv_lt :
        h2NormSq (sensitivity sys.plant sys.controller - 1) * σSq <
          (k' : ℝ) * (snr sys *
            h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) /
            (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)) := by
      rw [lt_div_iff₀ hdiff_pos]
      linarith
    calc
      h2NormSq (sensitivity sys.plant sys.controller - 1) * σSq
          < (k' : ℝ) * (snr sys *
              h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) /
              (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)) := hdiv_lt
      _ = (k' : ℝ) * (snr sys *
            (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1))⁻¹ *
            h2NormSq
              (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) := by
          rw [div_eq_mul_inv]
          ring
  exact hstrict_k'.trans_le
    (k'_snr_le_subsetSnr sys hk'1 hS_pos hLy_pos hq_indep hq_gauss hσ_pos hσ_var hI_card)

/-- Full $(k, k')$ stabilizing code theorem including zero-mean Gaussianity of every subset
average of size at least $k'$. -/
theorem lemma1_independent_stabilizing_code_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    {q : Fin k → Ω → ℝ} {σSq : ℝ}
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hq_mean : ∀ i, μ[q i] = 0)
    (hσ_pos : 0 < σSq) (hσ_var : ∀ i, Var[q i; μ] = σSq)
    (hσ_lt :
      σSq < snr sys * (k' : ℝ) *
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) /
        (h2NormSq (sensitivity sys.plant sys.controller - 1) *
          (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)))) :
    IsSnrStabilizingCode k k'
        (h2NormSq (sensitivity sys.plant sys.controller - 1)) (subsetSnr (signalVar sys) q μ) ∧
      ∀ I : Finset (Fin k), k' ≤ I.card →
        ProbabilityTheory.HasGaussianLaw (subsetAvg q I) μ ∧ μ[subsetAvg q I] = 0 :=
  ⟨lemma1_independent_stabilizing_code sys hk'1 hk'k hS_pos hLy_pos hq_indep hq_gauss
    hσ_pos hσ_var hσ_lt,
    fun I _ ↦ ⟨hasGaussianLaw_subsetAvg hq_gauss hq_indep I,
      integral_subsetAvg_eq_zero hq_gauss hq_mean I⟩⟩

/-- Boundary (non-strict) $(k, k')$ stabilizing code theorem when $\sigma^2$ satisfies the
non-strict variance inequality. -/
theorem lemma1_independent_stabilizing_code_weak {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    {q : Fin k → Ω → ℝ} {σSq : ℝ}
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hσ_pos : 0 < σSq) (hσ_var : ∀ i, Var[q i; μ] = σSq)
    (hσ_le :
      σSq ≤ snr sys * (k' : ℝ) *
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) /
        (h2NormSq (sensitivity sys.plant sys.controller - 1) *
          (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)))) :
    IsSnrStabilizingCodeWeak k k'
      (h2NormSq (sensitivity sys.plant sys.controller - 1)) (subsetSnr (signalVar sys) q μ) := by
  refine ⟨hk'1, hk'k, fun I hI_card ↦ ?_⟩
  have hsnr_gt := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hdiff_pos : 0 < snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) :=
    sub_pos.mpr hsnr_gt
  have hmul_le := (le_div_iff₀ (mul_pos hS_pos hdiff_pos)).mp hσ_le
  have hweak_k' :
      h2NormSq (sensitivity sys.plant sys.controller - 1) ≤
        (k' : ℝ) * signalVar sys / σSq := by
    rw [le_div_iff₀ hσ_pos, signalVar_eq_of_snr_gt sys hsnr_gt]
    have hdiv_le :
        h2NormSq (sensitivity sys.plant sys.controller - 1) * σSq ≤
          (k' : ℝ) * (snr sys *
            h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) /
            (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)) := by
      rw [le_div_iff₀ hdiff_pos]
      linarith
    calc
      h2NormSq (sensitivity sys.plant sys.controller - 1) * σSq
          ≤ (k' : ℝ) * (snr sys *
              h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) /
              (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)) := hdiv_le
      _ = (k' : ℝ) * (snr sys *
            (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1))⁻¹ *
            h2NormSq
              (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) := by
          rw [div_eq_mul_inv]
          ring
  exact hweak_k'.trans
    (k'_snr_le_subsetSnr sys hk'1 hS_pos hLy_pos hq_indep hq_gauss hσ_pos hσ_var hI_card)

/-- Boundary equality refutation: when $\sigma^2$ equals the critical threshold, every subset
$\mathcal{I}$ of cardinality $k'$ attains $\mathrm{SNR}(\mathcal{I}) = \|S - 1\|_2^2$, so strict
$(k, k')$ stabilization does not hold. -/
theorem errata_lemma1_boundary_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (sys : LinearGaussianSystem) {k k' : ℕ}
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller))
    {q : Fin k → Ω → ℝ} {σSq : ℝ}
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_gauss : ∀ i, ProbabilityTheory.HasGaussianLaw (q i) μ)
    (hσ_var : ∀ i, Var[q i; μ] = σSq)
    (hσ_eq :
      σSq = snr sys * (k' : ℝ) *
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) /
        (h2NormSq (sensitivity sys.plant sys.controller - 1) *
          (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)))) :
    (∀ I : Finset (Fin k), I.card = k' →
      subsetSnr (signalVar sys) q μ I =
        h2NormSq (sensitivity sys.plant sys.controller - 1)) ∧
    ¬ IsSnrStabilizingCode k k'
        (h2NormSq (sensitivity sys.plant sys.controller - 1)) (subsetSnr (signalVar sys) q μ) := by
  have hsnr_gt := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  have hdiff_pos : 0 < snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) :=
    sub_pos.mpr hsnr_gt
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'1
  have hσ_pos : 0 < σSq := by
    rw [hσ_eq]
    exact div_pos (mul_pos (mul_pos (hS_pos.trans hsnr_gt) hk'_pos) hLy_pos)
      (mul_pos hS_pos hdiff_pos)
  have hσv_eq := signalVar_eq_of_snr_gt sys hsnr_gt
  have hcard_eq : ∀ I : Finset (Fin k), I.card = k' →
      subsetSnr (signalVar sys) q μ I =
        h2NormSq (sensitivity sys.plant sys.controller - 1) := by
    intro I hI_card
    have hI_ne : I.Nonempty :=
      Finset.card_pos.mp (hI_card.symm ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one hk'1)
    have hvar_avg : Var[subsetAvg q I; μ] = σSq / (I.card : ℝ) :=
      variance_subsetAvg_indep hq_indep (fun i _ ↦ (hq_gauss i).memLp_two) (fun i _ ↦ hσ_var i)
    rw [subsetSnr_indep_eq hI_ne hσ_pos hvar_avg, hI_card, hσv_eq, hσ_eq]
    have hS_ne : h2NormSq (sensitivity sys.plant sys.controller - 1) ≠ 0 := hS_pos.ne'
    have hLy_ne :
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) ≠ 0 :=
      hLy_pos.ne'
    have hsnr_ne : snr sys ≠ 0 := (hS_pos.trans hsnr_gt).ne'
    have hdiff_ne : snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) ≠ 0 :=
      hdiff_pos.ne'
    have hcomm :
        h2NormSq (sensitivity sys.plant sys.controller * sys.controller.Ly * sys.plant.p21) =
          h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) := by
      congr 1
      ring
    field_simp [hk'_pos.ne', hS_ne, hLy_ne, hsnr_ne, hdiff_ne]
    rw [hcomm]
    exact div_self hLy_ne
  refine ⟨hcard_eq, fun hstab ↦ ?_⟩
  obtain ⟨I, _, hI_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k))) (by simpa using hk'k)
  have hlt := hstab.lt_snrOf (le_of_eq hI_card.symm)
  rw [hcard_eq I hI_card] at hlt
  exact lt_irrefl _ hlt

end Lemma1

/-! ### Section 4: Minimum Sum-Rate Lower Bound and Counterexample -/

section Lemma2

/-- Sum-rate $R_S = \frac{k}{2} \log_2(1 + \sigma_v^2 / \sigma^2)$ of $k$ independent Gaussian
descriptions with signal variance $\sigma_v^2$ and per-description coding-noise variance
$\sigma^2$. -/
noncomputable def indepSumRate (k : ℕ) (σvSq σSq : ℝ) : ℝ :=
  ((k : ℝ) / 2) * Real.logb 2 (1 + σvSq / σSq)

/-- Defining unfolding equation for `indepSumRate`. -/
theorem indepSumRate_def (k : ℕ) (σvSq σSq : ℝ) :
    indepSumRate k σvSq σSq = ((k : ℝ) / 2) * Real.logb 2 (1 + σvSq / σSq) :=
  rfl

/-- Evaluation equation for `indepSumRate`. -/
@[simp, grind =]
theorem indepSumRate_apply (k : ℕ) (σvSq σSq : ℝ) :
    indepSumRate k σvSq σSq = ((k : ℝ) / 2) * Real.logb 2 (1 + σvSq / σSq) :=
  rfl

/-- Minimum sum-rate lower bound for a $(k, k')$ stabilizing code based on independent encodings:
when $k' \sigma_v^2 / \sigma^2 \ge \mathrm{snrMin} \ge 0$, the sum-rate satisfies
$R_S \ge \frac{k}{2} \log_2(1 + \mathrm{snrMin} / k')$. -/
theorem lemma2_min_sumRate_independent {k k' : ℕ} {σvSq σSq snrMin : ℝ}
    (hk' : 1 ≤ k') (hσv : 0 < σvSq) (hσ : 0 < σSq) (hsnr_nn : 0 ≤ snrMin)
    (hstab : snrMin ≤ (k' : ℝ) * σvSq / σSq) :
    ((k : ℝ) / 2) * Real.logb 2 (1 + snrMin / (k' : ℝ)) ≤ indepSumRate k σvSq σSq := by
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have hdiv_le : snrMin / (k' : ℝ) ≤ σvSq / σSq := by
    calc
      snrMin / (k' : ℝ) ≤ ((k' : ℝ) * σvSq / σSq) / (k' : ℝ) :=
        div_le_div_of_nonneg_right hstab hk'_pos.le
      _ = σvSq / σSq := by field_simp [hk'_pos.ne', hσ.ne']
  have h1_pos : 0 < 1 + snrMin / (k' : ℝ) := by
    have : 0 ≤ snrMin / (k' : ℝ) := div_nonneg hsnr_nn hk'_pos.le
    linarith
  have h2_pos : 0 < 1 + σvSq / σSq := by
    have : 0 < σvSq / σSq := div_pos hσv hσ
    linarith
  have hlog : Real.logb 2 (1 + snrMin / (k' : ℝ)) ≤ Real.logb 2 (1 + σvSq / σSq) :=
    (Real.logb_le_logb one_lt_two h1_pos h2_pos).mpr (by linarith)
  rw [indepSumRate_def]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- System-level minimum sum-rate lower bound for any weak $(k, k')$ stabilizing code with
independent noise variances $\sigma^2 > 0$:
$R_S \ge \frac{k}{2} \log_2(1 + \|S - 1\|_2^2 / k')$. -/
theorem lemma2_min_sumRate_system {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (sys : LinearGaussianSystem) {k k' : ℕ}
    {q : Fin k → Ω → ℝ} {σSq : ℝ}
    (hσ_pos : 0 < σSq)
    (hq_indep : ProbabilityTheory.iIndepFun q μ)
    (hq_mem : ∀ i, MemLp (q i) 2 μ)
    (hq_var : ∀ i, Var[q i; μ] = σSq)
    (hcode : IsSnrStabilizingCodeWeak k k'
      (h2NormSq (sensitivity sys.plant sys.controller - 1)) (subsetSnr (signalVar sys) q μ)) :
    ((k : ℝ) / 2) *
        Real.logb 2 (1 + h2NormSq (sensitivity sys.plant sys.controller - 1) / (k' : ℝ)) ≤
      indepSumRate k (signalVar sys) σSq := by
  rcases hcode with ⟨hk'1, hk'k, hsnr⟩
  obtain ⟨I, _, hI_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k))) (by simpa using hk'k)
  have hI_ne : I.Nonempty :=
    Finset.card_pos.mp (hI_card.symm ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one hk'1)
  have hvar_avg : Var[subsetAvg q I; μ] = σSq / (I.card : ℝ) :=
    variance_subsetAvg_indep hq_indep (fun i _ ↦ hq_mem i) (fun i _ ↦ hq_var i)
  have hI_snr := hsnr I (le_of_eq hI_card.symm)
  rw [subsetSnr_indep_eq hI_ne hσ_pos hvar_avg, hI_card] at hI_snr
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'1
  have hdiv_le :
      h2NormSq (sensitivity sys.plant sys.controller - 1) / (k' : ℝ) ≤ signalVar sys / σSq := by
    calc
      h2NormSq (sensitivity sys.plant sys.controller - 1) / (k' : ℝ)
          ≤ ((k' : ℝ) * signalVar sys / σSq) / (k' : ℝ) :=
            div_le_div_of_nonneg_right hI_snr hk'_pos.le
      _ = signalVar sys / σSq := by field_simp [hk'_pos.ne', hσ_pos.ne']
  have h1_pos : 0 < 1 + h2NormSq (sensitivity sys.plant sys.controller - 1) / (k' : ℝ) := by
    have : 0 ≤ h2NormSq (sensitivity sys.plant sys.controller - 1) / (k' : ℝ) :=
      div_nonneg (h2NormSq_nonneg _) hk'_pos.le
    linarith
  have h2_pos : 0 < 1 + signalVar sys / σSq := by
    have : 0 ≤ signalVar sys / σSq := div_nonneg (signalVar_nonneg sys) hσ_pos.le
    linarith
  have hlog :
      Real.logb 2 (1 + h2NormSq (sensitivity sys.plant sys.controller - 1) / (k' : ℝ)) ≤
        Real.logb 2 (1 + signalVar sys / σSq) :=
    (Real.logb_le_logb one_lt_two h1_pos h2_pos).mpr (by linarith)
  rw [indepSumRate_def]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Counterexample refuting the printed $\|S + 1\|^2$ sum-rate lower bound on `optSensitivityTwo`
($S(z) = (z - 2)/(z - 1/2)$, where $\|S - 1\|_2^2 = 3$ and $\|S + 1\|_2^2 = 7$): for $k = 4$,
$k' = 2$, $\gamma = 7.2$, and $\sigma^2 = 4\sigma_q^2$, the actual sum-rate is
$2 \log_2(2.8) < 2 \log_2(4.5) = \frac{4}{2} \log_2(1 + \|S + 1\|_2^2 / 2)$. -/
theorem errata_lemma2_plus_one_false {σqSq : ℝ} (hσq : 0 < σqSq) :
    indepSumRate 4 (7.2 * σqSq) (4 * σqSq) = 2 * Real.logb 2 2.8 ∧
      2 * Real.logb 2 2.8 < 2 * Real.logb 2 4.5 ∧
      ((4 : ℝ) / 2) * Real.logb 2 (1 + h2NormSq (optSensitivityTwo + 1) / 2) =
        2 * Real.logb 2 4.5 := by
  have hσq_ne : σqSq ≠ 0 := hσq.ne'
  have h1 : indepSumRate 4 (7.2 * σqSq) (4 * σqSq) = 2 * Real.logb 2 2.8 := by
    rw [indepSumRate_def]
    have hdiv : 1 + 7.2 * σqSq / (4 * σqSq) = 2.8 := by
      field_simp [hσq_ne]
      norm_num
    rw [hdiv]
    norm_num
  have h2 : 2 * Real.logb 2 2.8 < 2 * Real.logb 2 4.5 :=
    mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num))
      (by norm_num)
  have h3 :
      ((4 : ℝ) / 2) * Real.logb 2 (1 + h2NormSq (optSensitivityTwo + 1) / 2) =
        2 * Real.logb 2 4.5 := by
    rw [h2NormSq_optSensitivityTwo_add_one]
    norm_num
  exact ⟨h1, h2, h3⟩

/-- Benchmark LTI plant $P_{11} = 0$, $P_{12} = P_{21} = 1$, $P_{22}(z) = (z - 2)^{-1}$ realizing
the optimal sensitivity `optSensitivityTwo` under static feedback. -/
def optSensitivityTwoPlant : Plant where
  p11 := 0
  p12 := 1
  p21 := 1
  p22 := (RatFunc.X - 2)⁻¹

/-- Feedback controller $F = 1$, $L_w = 0$, $L_y = -3/2$ achieving $S = \mathrm{optSensitivityTwo}$
for `optSensitivityTwoPlant`. -/
def optSensitivityTwoController : Controller where
  F := 1
  Lw := 0
  Ly := -3 / 2

private theorem ratFunc_X_sub_two_ne_zero : (RatFunc.X : RatFunc ℝ) - 2 ≠ 0 := by
  have heq : (RatFunc.X : RatFunc ℝ) - 2 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C 2) := by
    simp only [map_sub, RatFunc.algebraMap_X, map_ofNat]
  rw [heq]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 2)

private theorem ratFunc_X_sub_half_ne_zero : (RatFunc.X : RatFunc ℝ) - 1 / 2 ≠ 0 := by
  have heq : (RatFunc.X : RatFunc ℝ) - 1 / 2 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (1 / 2)) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_div₀, map_one, map_ofNat]
  rw [heq]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (1 / 2))

private theorem optSensitivityTwoPlant_denom_eq :
    1 - optSensitivityTwoController.Lw * delayOp -
        optSensitivityTwoPlant.p22 * optSensitivityTwoController.F *
          optSensitivityTwoController.Ly =
      (RatFunc.X - 1 / 2) / (RatFunc.X - 2) := by
  dsimp [optSensitivityTwoPlant, optSensitivityTwoController]
  field_simp [ratFunc_X_sub_two_ne_zero]
  ring

/-- Closed-loop sensitivity of `(optSensitivityTwoPlant, optSensitivityTwoController)` equals
`optSensitivityTwo`. -/
theorem optSensitivityTwoPlant_sensitivity :
    sensitivity optSensitivityTwoPlant optSensitivityTwoController = optSensitivityTwo := by
  rw [sensitivity_def, optSensitivityTwoPlant_denom_eq, inv_div, optSensitivityTwo_def]

/-- Internal stability of `(optSensitivityTwoPlant, optSensitivityTwoController)`. -/
theorem optSensitivityTwoPlant_isInternallyStable :
    IsInternallyStable optSensitivityTwoPlant optSensitivityTwoController := by
  have hwp : IsWellPosed optSensitivityTwoPlant optSensitivityTwoController := by
    refine ⟨by dsimp [optSensitivityTwoController]; norm_num, ?_⟩
    rw [optSensitivityTwoPlant_denom_eq]
    exact div_ne_zero ratFunc_X_sub_half_ne_zero ratFunc_X_sub_two_ne_zero
  have hS : IsDiscreteStable (sensitivity optSensitivityTwoPlant optSensitivityTwoController) := by
    rw [optSensitivityTwoPlant_sensitivity]
    exact isDiscreteStable_optSensitivityTwo
  have hLy_eq :
      optSensitivityTwoController.Ly * optSensitivityTwoPlant.p21 *
          sensitivity optSensitivityTwoPlant optSensitivityTwoController =
        RatFunc.C (-3 / 2) * optSensitivityTwo := by
    rw [optSensitivityTwoPlant_sensitivity]
    dsimp [optSensitivityTwoPlant, optSensitivityTwoController]
    simp only [map_neg, map_div₀, map_ofNat, mul_one]
  have hLy :
      IsDiscreteStable
        (optSensitivityTwoController.Ly * optSensitivityTwoPlant.p21 *
          sensitivity optSensitivityTwoPlant optSensitivityTwoController) := by
    rw [hLy_eq]
    exact isDiscreteStable_mul (isDiscreteStable_C (-3 / 2)) isDiscreteStable_optSensitivityTwo
  have hP12FS_eq :
      optSensitivityTwoPlant.p12 * optSensitivityTwoController.F *
          sensitivity optSensitivityTwoPlant optSensitivityTwoController =
        optSensitivityTwo := by
    rw [optSensitivityTwoPlant_sensitivity]
    dsimp [optSensitivityTwoPlant, optSensitivityTwoController]
    ring
  have hP12FS :
      IsDiscreteStable
        (optSensitivityTwoPlant.p12 * optSensitivityTwoController.F *
          sensitivity optSensitivityTwoPlant optSensitivityTwoController) := by
    rw [hP12FS_eq]
    exact isDiscreteStable_optSensitivityTwo
  have hEd :
      IsDiscreteStable (transferEFromD optSensitivityTwoPlant optSensitivityTwoController) := by
    rw [transferEFromD_def]
    have hp11 : optSensitivityTwoPlant.p11 = 0 := rfl
    have hp12 : optSensitivityTwoPlant.p12 = 1 := rfl
    have hp21 : optSensitivityTwoPlant.p21 = 1 := rfl
    have hF : optSensitivityTwoController.F = 1 := rfl
    have hLyC : optSensitivityTwoController.Ly = RatFunc.C (-3 / 2) := by
      dsimp [optSensitivityTwoController]
      simp only [map_neg, map_div₀, map_ofNat]
    rw [hp11, hp12, hp21, hF, hLyC, optSensitivityTwoPlant_sensitivity,
      show (0 : RatFunc ℝ) + 1 * 1 * optSensitivityTwo * RatFunc.C (-3 / 2) * 1 =
        RatFunc.C (-3 / 2) * optSensitivityTwo by ring]
    exact isDiscreteStable_mul (isDiscreteStable_C (-3 / 2)) isDiscreteStable_optSensitivityTwo
  have hFS :
      IsDiscreteStable
        (optSensitivityTwoController.F *
          sensitivity optSensitivityTwoPlant optSensitivityTwoController) := by
    have hF : optSensitivityTwoController.F = 1 := rfl
    rw [hF, one_mul]
    exact hS
  have hP22FS :
      IsDiscreteStable
        (optSensitivityTwoPlant.p22 * optSensitivityTwoController.F *
          sensitivity optSensitivityTwoPlant optSensitivityTwoController) := by
    have hEq :
        optSensitivityTwoPlant.p22 * optSensitivityTwoController.F *
            sensitivity optSensitivityTwoPlant optSensitivityTwoController =
          RatFunc.C (-2 / 3) * (optSensitivityTwo - 1) := by
      rw [optSensitivityTwoPlant_sensitivity, optSensitivityTwo_def]
      dsimp [optSensitivityTwoPlant, optSensitivityTwoController]
      simp only [map_neg, map_div₀, map_ofNat]
      have hsub1 :
          ((RatFunc.X : RatFunc ℝ) - 2) / (RatFunc.X - 1 / 2) - 1 =
            (-3 / 2) / (RatFunc.X - 1 / 2) := by
        rw [div_sub_one ratFunc_X_sub_half_ne_zero]
        congr 1
        ring
      have hcancel :
          ((RatFunc.X : RatFunc ℝ) - 2)⁻¹ * 1 * ((RatFunc.X - 2) / (RatFunc.X - 1 / 2)) =
            (RatFunc.X - 1 / 2)⁻¹ := by
        rw [mul_one, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ratFunc_X_sub_two_ne_zero,
          one_mul]
      rw [hsub1, hcancel]
      ring
    rw [hEq]
    exact isDiscreteStable_mul (isDiscreteStable_C (-2 / 3))
      (isDiscreteStable_sub isDiscreteStable_optSensitivityTwo isDiscreteStable_one)
  exact ⟨hwp, hS, isDiscreteStable_sub hS isDiscreteStable_one, hLy, hP12FS, hEd, hFS, hP22FS⟩

/-- Internally stable linear Gaussian system with sensitivity `optSensitivityTwo` and
$\gamma = 7.2$, providing a full system-level counterexample to the printed $\|S + 1\|^2$ sum-rate
bound. -/
def optSensitivityTwoSystem : LinearGaussianSystem where
  plant := optSensitivityTwoPlant
  controller := optSensitivityTwoController
  noiseVar := 15 / 7
  internallyStable := optSensitivityTwoPlant_isInternallyStable
  noiseVar_pos := by norm_num

private theorem h2NormSq_optSensitivityTwo : h2NormSq optSensitivityTwo = 4 := by
  have hS := isDiscreteStable_optSensitivityTwo
  have hadd := isDiscreteStable_add hS isDiscreteStable_one
  have hsub := isDiscreteStable_sub hS isDiscreteStable_one
  have hadd_norm :
      h2NormSq (optSensitivityTwo + 1) =
        ‖toHardySpace optSensitivityTwo hS + TauCeti.hardyBasis 0‖ ^ 2 := by
    rw [h2NormSq_of_isDiscreteStable hadd, toHardySpace_add hS isDiscreteStable_one hadd,
      toHardySpace_one]
  have hsub_norm :
      h2NormSq (optSensitivityTwo - 1) =
        ‖toHardySpace optSensitivityTwo hS - TauCeti.hardyBasis 0‖ ^ 2 := by
    rw [h2NormSq_of_isDiscreteStable hsub, toHardySpace_sub hS isDiscreteStable_one hsub,
      toHardySpace_one]
  have hp1 := norm_add_sq (𝕜 := ℂ) (toHardySpace optSensitivityTwo hS) (TauCeti.hardyBasis 0)
  have hp2 := norm_sub_sq (𝕜 := ℂ) (toHardySpace optSensitivityTwo hS) (TauCeti.hardyBasis 0)
  have he0 : ‖TauCeti.hardyBasis 0‖ = 1 := TauCeti.hardyBasis.orthonormal.1 0
  rw [h2NormSq_optSensitivityTwo_add_one] at hadd_norm
  rw [h2NormSq_optSensitivityTwo_sub_one] at hsub_norm
  rw [h2NormSq_of_isDiscreteStable hS]
  rw [he0] at hp1 hp2
  linarith

/-- Full linear-Gaussian system counterexample to the printed $\|S + 1\|^2$ sum-rate lower bound:
`optSensitivityTwoSystem` is internally stable with $\gamma = 7.2$, $\|S - 1\|_2^2 = 3$, and
$\|S + 1\|_2^2 = 7$, and its $(4, 2)$ independent-encoding code at $\sigma^2 = 4 \sigma_q^2$
has sum-rate strictly smaller than $\frac{4}{2} \log_2(1 + \|S + 1\|_2^2 / 2)$. -/
theorem errata_lemma2_plus_one_false_system :
    snr optSensitivityTwoSystem = 7.2 ∧
      h2NormSq (sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller - 1) =
        3 ∧
      h2NormSq (sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller + 1) =
        7 ∧
      indepSumRate 4 (signalVar optSensitivityTwoSystem) (4 * optSensitivityTwoSystem.noiseVar) <
        ((4 : ℝ) / 2) *
          Real.logb 2
            (1 + h2NormSq
              (sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller + 1) /
              2) := by
  have hS_eq :
      sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller =
        optSensitivityTwo :=
    optSensitivityTwoPlant_sensitivity
  have hLy_eq :
      optSensitivityTwoSystem.controller.Ly * optSensitivityTwoSystem.plant.p21 *
          sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller =
        (-3 / 2 : ℝ) • optSensitivityTwo := by
    change optSensitivityTwoController.Ly * optSensitivityTwoPlant.p21 *
        sensitivity optSensitivityTwoPlant optSensitivityTwoController =
      (-3 / 2 : ℝ) • optSensitivityTwo
    rw [optSensitivityTwoPlant_sensitivity]
    dsimp [optSensitivityTwoPlant, optSensitivityTwoController]
    rw [RatFunc.smul_eq_C_mul]
    simp only [map_neg, map_div₀, map_ofNat, mul_one]
  have hLy_stable :
      IsDiscreteStable
        (optSensitivityTwoSystem.controller.Ly * optSensitivityTwoSystem.plant.p21 *
          sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller) :=
    optSensitivityTwoSystem.internallyStable.2.2.2.1
  have hLy_norm :
      h2NormSq
        (optSensitivityTwoSystem.controller.Ly * optSensitivityTwoSystem.plant.p21 *
          sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller) = 9 := by
    have hsmul_stable : IsDiscreteStable ((-3 / 2 : ℝ) • optSensitivityTwo) :=
      hLy_eq ▸ hLy_stable
    have hcongr :
        h2NormSq
            (optSensitivityTwoSystem.controller.Ly * optSensitivityTwoSystem.plant.p21 *
              sensitivity optSensitivityTwoSystem.plant optSensitivityTwoSystem.controller) =
          h2NormSq ((-3 / 2 : ℝ) • optSensitivityTwo) := by
      congr 1
    rw [hcongr, h2NormSq_of_isDiscreteStable hsmul_stable,
      toHardySpace_smul (-3 / 2) isDiscreteStable_optSensitivityTwo hsmul_stable,
      norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← h2NormSq_of_isDiscreteStable isDiscreteStable_optSensitivityTwo, h2NormSq_optSensitivityTwo]
    norm_num
  have hsnr : snr optSensitivityTwoSystem = 7.2 := by
    rw [snr_eq, hLy_norm, hS_eq, h2NormSq_optSensitivityTwo_sub_one]
    change 3 + 1 / (15 / 7 : ℝ) * 9 = 7.2
    norm_num
  have hsig : signalVar optSensitivityTwoSystem = 7.2 * optSensitivityTwoSystem.noiseVar := by
    rw [← hsnr, snr_def, div_mul_cancel₀ _ optSensitivityTwoSystem.noiseVar_pos.ne']
  have herr := errata_lemma2_plus_one_false optSensitivityTwoSystem.noiseVar_pos
  refine ⟨hsnr, ?_, ?_, ?_⟩
  · rw [hS_eq, h2NormSq_optSensitivityTwo_sub_one]
  · rw [hS_eq, h2NormSq_optSensitivityTwo_add_one]
  · rw [hsig, hS_eq, herr.1, herr.2.2]
    exact herr.2.1

end Lemma2

/-! ### Section 5: Efficiency of Minimum Sum-Rate Independent Encodings -/

section Lemma3

/-- Code efficiency $\eta(x) = \frac{\log_2(1 + k (k')^{-1} x)}{k \log_2(1 + (k')^{-1} x)}$ of
a minimum sum-rate $(k, k')$ stabilizing code based on independent encodings at critical threshold
$x = \|S - 1\|_2^2$. -/
noncomputable def minSumRateEfficiency (k k' : ℕ) (x : ℝ) : ℝ :=
  Real.logb 2 (1 + (k : ℝ) * (k' : ℝ)⁻¹ * x) /
    ((k : ℝ) * Real.logb 2 (1 + (k' : ℝ)⁻¹ * x))

/-- Defining unfolding equation for `minSumRateEfficiency`. -/
theorem minSumRateEfficiency_def (k k' : ℕ) (x : ℝ) :
    minSumRateEfficiency k k' x =
      Real.logb 2 (1 + (k : ℝ) * (k' : ℝ)⁻¹ * x) /
        ((k : ℝ) * Real.logb 2 (1 + (k' : ℝ)⁻¹ * x)) :=
  rfl

/-- Evaluation equation for `minSumRateEfficiency`. -/
@[simp, grind =]
theorem minSumRateEfficiency_apply (k k' : ℕ) (x : ℝ) :
    minSumRateEfficiency k k' x =
      Real.logb 2 (1 + (k : ℝ) * (k' : ℝ)⁻¹ * x) /
        ((k : ℝ) * Real.logb 2 (1 + (k' : ℝ)⁻¹ * x)) :=
  rfl

private theorem minSumRateEfficiency_eq_log (k k' : ℕ) (x : ℝ) :
    minSumRateEfficiency k k' x =
      Real.log (1 + (k : ℝ) * (k' : ℝ)⁻¹ * x) /
        ((k : ℝ) * Real.log (1 + (k' : ℝ)⁻¹ * x)) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [minSumRateEfficiency_def, Real.logb, Real.logb]
  field_simp [hlog2]

/-- At the minimum sum-rate variance $\sigma^2 = k' \sigma_v^2 / x$, the code efficiency with
single-description SNR $\sigma_v^2 / \sigma^2$ and $k$-description SNR $k \sigma_v^2 / \sigma^2$
equals `minSumRateEfficiency k k' x`. -/
theorem lemma3_efficiency_eq {k k' : ℕ} {σvSq σSq x : ℝ}
    (hk : 1 ≤ k) (hk' : 1 ≤ k') (hσv : 0 < σvSq) (hx : 0 < x)
    (hσ : σSq = (k' : ℝ) * σvSq / x) :
    codeEfficiency k (σvSq / σSq) ((k : ℝ) * σvSq / σSq) = minSumRateEfficiency k k' x := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk'_ne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : σvSq / σSq = (k' : ℝ)⁻¹ * x := by
    rw [hσ]
    field_simp [hk'_ne, hσv.ne', hx.ne']
  have h2 : (k : ℝ) * σvSq / σSq = (k : ℝ) * (k' : ℝ)⁻¹ * x := by
    rw [hσ]
    field_simp [hk_ne, hk'_ne, hσv.ne', hx.ne']
  rw [codeEfficiency_def, minSumRateEfficiency_def, h1, h2]

private theorem hasDerivAt_log_one_add_mul (α : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + α * x)) α 0 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + α * x) α 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul α).const_add 1
  have h2 : HasDerivAt Real.log (1 : ℝ)⁻¹ (1 + α * 0) := by
    simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
  convert h2.comp (0 : ℝ) h1 using 2
  · rfl
  · ring

private theorem tendsto_log_one_add_mul_div (α : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (1 + α * x) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds α) := by
  have hsl := (hasDerivAt_log_one_add_mul α).tendsto_slope_zero_right
  refine hsl.congr fun x ↦ ?_
  simp [div_eq_inv_mul]

/-- Asymptotic efficiency of minimum sum-rate independent encodings: as $x = \|S - 1\|_2^2 \to 0^+$,
the code efficiency $\eta(x)$ converges to $1$. -/
theorem lemma3_tendsto_efficiency_one {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    Filter.Tendsto (minSumRateEfficiency k k') (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk'_ne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m : ℝ := (k : ℝ)
  set c : ℝ := (k' : ℝ)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero hk'_ne
  have hmc_ne : m * c ≠ 0 := mul_ne_zero hk_ne hc_ne
  have hnum := tendsto_log_one_add_mul_div (m * c)
  have hden := (tendsto_log_one_add_mul_div c).const_mul m
  have hquot :
      Filter.Tendsto (fun x : ℝ ↦ (Real.log (1 + m * c * x) / x) / (m * (Real.log (1 + c * x) / x)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hdiv := hnum.div hden hmc_ne
    rw [div_self hmc_ne] at hdiv
    exact hdiv
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [minSumRateEfficiency_eq_log]
  change (Real.log (1 + m * c * x) / x) / (m * (Real.log (1 + c * x) / x)) =
    Real.log (1 + m * c * x) / (m * Real.log (1 + c * x))
  field_simp [hx.ne']

/-- Strict decreasing monotonicity of the minimum sum-rate code efficiency $\eta(x)$ for
$x > 0$ whenever $1 \le k' < k$. -/
theorem lemma3_efficiency_strictAntiOn {k k' : ℕ} (hk' : 1 ≤ k') (hkk' : k' < k) :
    StrictAntiOn (minSumRateEfficiency k k') (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  have hx₁_pos : 0 < x₁ := hx₁
  have hx₂_pos : 0 < x₂ := hx₂
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have hm_gt : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt hk' hkk'
  have hm_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans hm_gt
  set c : ℝ := (k' : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hk'_pos
  set u₁ : ℝ := c * x₁
  set u₂ : ℝ := c * x₂
  have hu₁ : 0 < u₁ := mul_pos hc_pos hx₁_pos
  have hu₂ : 0 < u₂ := mul_pos hc_pos hx₂_pos
  have hu₁₂ : u₁ < u₂ := mul_lt_mul_of_pos_left hx₁₂ hc_pos
  set p : ℝ := Real.log (1 + (k : ℝ) * u₂) / Real.log (1 + u₂)
  have hlog_u₁ : 0 < Real.log (1 + u₁) := Real.log_pos (by linarith)
  have hlog_u₂ : 0 < Real.log (1 + u₂) := Real.log_pos (by linarith)
  have hp_gt : 1 < p := by
    rw [one_lt_div hlog_u₂]
    exact Real.log_lt_log (by linarith) (by nlinarith)
  have hrpow_u₂ : (1 + u₂) ^ p = 1 + (k : ℝ) * u₂ := by
    rw [Real.rpow_def_of_pos (by linarith),
      show Real.log (1 + u₂) * p = Real.log (1 + (k : ℝ) * u₂) by
        dsimp [p]
        field_simp [hlog_u₂.ne'],
      Real.exp_log (by positivity)]
  have ha : 0 < 1 - u₁ / u₂ := sub_pos.mpr ((div_lt_one hu₂).mpr hu₁₂)
  have hb : 0 < u₁ / u₂ := div_pos hu₁ hu₂
  have hconv := (strictConvexOn_rpow hp_gt).2 (zero_le_one : (0 : ℝ) ≤ 1)
    (by linarith : (0 : ℝ) ≤ 1 + u₂) (by linarith : (1 : ℝ) ≠ 1 + u₂) ha hb (sub_add_cancel _ _)
  have harg : (1 - u₁ / u₂) • (1 : ℝ) + (u₁ / u₂) • (1 + u₂) = 1 + u₁ := by
    simp only [smul_eq_mul]
    field_simp [hu₂.ne']
    ring
  have hrhs : (1 - u₁ / u₂) • (1 : ℝ) ^ p + (u₁ / u₂) • (1 + u₂) ^ p = 1 + (k : ℝ) * u₁ := by
    rw [Real.one_rpow, hrpow_u₂]
    simp only [smul_eq_mul]
    field_simp [hu₂.ne']
    ring
  rw [harg, hrhs] at hconv
  have hlog_lt : Real.log ((1 + u₁) ^ p) < Real.log (1 + (k : ℝ) * u₁) :=
    Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) p) hconv
  rw [Real.log_rpow (by linarith)] at hlog_lt
  have hp_lt : p < Real.log (1 + (k : ℝ) * u₁) / Real.log (1 + u₁) :=
    (lt_div_iff₀ hlog_u₁).mpr hlog_lt
  rw [minSumRateEfficiency_eq_log, minSumRateEfficiency_eq_log]
  have heq₂ :
      Real.log (1 + (k : ℝ) * c * x₂) / ((k : ℝ) * Real.log (1 + c * x₂)) =
        (k : ℝ)⁻¹ * p := by
    dsimp [p, u₂]
    rw [mul_assoc (k : ℝ) c x₂]
    field_simp [hm_pos.ne', hlog_u₂.ne']
  have heq₁ :
      Real.log (1 + (k : ℝ) * c * x₁) / ((k : ℝ) * Real.log (1 + c * x₁)) =
        (k : ℝ)⁻¹ * (Real.log (1 + (k : ℝ) * u₁) / Real.log (1 + u₁)) := by
    dsimp [u₁]
    rw [mul_assoc (k : ℝ) c x₁]
    field_simp [hm_pos.ne', hlog_u₁.ne']
  rw [heq₂, heq₁]
  exact mul_lt_mul_of_pos_left hp_lt (inv_pos.mpr hm_pos)

end Lemma3

/-! ### Section 6: Closed-Loop Output Variance Using $\ell \ge k'$ Descriptions -/

section Lemma4

/-- Minimum sum-rate independent-encoding noise variance
$\sigma^2 = \frac{k' \gamma \|L_y P_{21} S\|_2^2}{\|S - 1\|_2^2 (\gamma - \|S - 1\|_2^2)}$. -/
noncomputable def minSumRateNoiseVar (sys : LinearGaussianSystem) (k' : ℕ) : ℝ :=
  (k' : ℝ) * snr sys *
    h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) /
    (h2NormSq (sensitivity sys.plant sys.controller - 1) *
      (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1)))

/-- Defining unfolding equation for `minSumRateNoiseVar`. -/
theorem minSumRateNoiseVar_def (sys : LinearGaussianSystem) (k' : ℕ) :
    minSumRateNoiseVar sys k' =
      (k' : ℝ) * snr sys *
        h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller) /
        (h2NormSq (sensitivity sys.plant sys.controller - 1) *
          (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1))) :=
  rfl

/-- Positivity of `minSumRateNoiseVar` when $1 \le k'$, $\|S - 1\|_2^2 > 0$, and
$\|L_y P_{21} S\|_2^2 > 0$. -/
theorem minSumRateNoiseVar_pos (sys : LinearGaussianSystem) {k' : ℕ}
    (hk' : 1 ≤ k')
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hLy_pos :
      0 < h2NormSq (sys.controller.Ly * sys.plant.p21 * sensitivity sys.plant sys.controller)) :
    0 < minSumRateNoiseVar sys k' := by
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk'
  have hsnr_gt := snr_gt_sensitivity_sub_one_sq sys hLy_pos
  rw [minSumRateNoiseVar_def]
  exact div_pos (mul_pos (mul_pos hk'_pos (hS_pos.trans hsnr_gt)) hLy_pos)
    (mul_pos hS_pos (sub_pos.mpr hsnr_gt))

/-- Closed-loop output error variance $\sigma_e^2(\ell)$ achieved when averaging $\ell$ independent
descriptions of per-description noise variance $\sigma^2$. -/
noncomputable def ellDescPerformance (sys : LinearGaussianSystem) (σSq : ℝ) (ℓ : ℕ) : ℝ :=
  h2NormSq (sys.plant.p11 +
    sys.plant.p12 * feedbackController sys.controller *
      (1 - sys.plant.p22 * feedbackController sys.controller)⁻¹ * sys.plant.p21) +
    h2NormSq (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller) *
      (σSq / (ℓ : ℝ))

/-- Defining unfolding equation for `ellDescPerformance`. -/
theorem ellDescPerformance_def (sys : LinearGaussianSystem) (σSq : ℝ) (ℓ : ℕ) :
    ellDescPerformance sys σSq ℓ =
      h2NormSq (sys.plant.p11 +
        sys.plant.p12 * feedbackController sys.controller *
          (1 - sys.plant.p22 * feedbackController sys.controller)⁻¹ * sys.plant.p21) +
        h2NormSq (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller) *
          (σSq / (ℓ : ℝ)) :=
  rfl

/-- Connection between `ellDescPerformance` and `performance` of the linear Gaussian system with
effective channel noise variance $\sigma^2 / \ell$. -/
theorem ellDescPerformance_eq_performance (sys : LinearGaussianSystem) {σSq : ℝ} {ℓ : ℕ}
    (hσ : 0 < σSq) (hℓ : 1 ≤ ℓ) :
    ellDescPerformance sys σSq ℓ =
      performance
        { sys with
          noiseVar := σSq / (ℓ : ℝ)
          noiseVar_pos :=
            div_pos hσ (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ) } := by
  rw [ellDescPerformance_def, performance_def]

/-- Monotonicity of `ellDescPerformance` in the number of received descriptions $\ell$: receiving
more descriptions ($\ell_1 \le \ell_2$) decreases or maintains $\sigma_e^2(\ell)$. -/
theorem ellDescPerformance_anti (sys : LinearGaussianSystem) {σSq : ℝ} {ℓ₁ ℓ₂ : ℕ}
    (hσ : 0 ≤ σSq) (hℓ₁ : 1 ≤ ℓ₁) (hℓ₁₂ : ℓ₁ ≤ ℓ₂) :
    ellDescPerformance sys σSq ℓ₂ ≤ ellDescPerformance sys σSq ℓ₁ := by
  have hℓ₁_pos : (0 : ℝ) < (ℓ₁ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hℓ₁
  have hℓ_le : (ℓ₁ : ℝ) ≤ (ℓ₂ : ℝ) := by exact_mod_cast hℓ₁₂
  have hnorm_nn := h2NormSq_nonneg
    (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller)
  rw [ellDescPerformance_def, ellDescPerformance_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hσ hℓ₁_pos hℓ_le) hnorm_nn) _

/-- Closed-loop output error variance $\sigma_e^2(\ell)$ when using $\ell \ge k'$ descriptions of
a minimum sum-rate independent-encoding stabilizing code. -/
theorem lemma4_performance_ell_descriptions (sys : LinearGaussianSystem) {k' ℓ : ℕ}
    (hℓ : 1 ≤ ℓ)
    (hS_pos : 0 < h2NormSq (sensitivity sys.plant sys.controller - 1))
    (hsnr_gt : h2NormSq (sensitivity sys.plant sys.controller - 1) < snr sys) :
    ellDescPerformance sys (minSumRateNoiseVar sys k') ℓ =
      h2NormSq (sys.plant.p11 +
        sys.plant.p12 * feedbackController sys.controller *
          (1 - sys.plant.p22 * feedbackController sys.controller)⁻¹ * sys.plant.p21) +
        ((k' : ℝ) * snr sys *
          h2NormSq (sys.plant.p12 * sys.controller.F * sensitivity sys.plant sys.controller) *
          h2NormSq (sys.controller.Ly * sys.plant.p21 *
            sensitivity sys.plant sys.controller)) /
          ((ℓ : ℝ) * h2NormSq (sensitivity sys.plant sys.controller - 1) *
            (snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1))) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : h2NormSq (sensitivity sys.plant sys.controller - 1) ≠ 0 := hS_pos.ne'
  have hdiff_ne : snr sys - h2NormSq (sensitivity sys.plant sys.controller - 1) ≠ 0 :=
    (sub_pos.mpr hsnr_gt).ne'
  rw [ellDescPerformance_def, minSumRateNoiseVar_def]
  field_simp [hℓ_ne, hS_ne, hdiff_ne]

end Lemma4

/-! ### Section 7: Benchmark Example 1 Verification and Product-Gaussian Witness -/

section Example1

/-- Minimum coding rate required to stabilize a plant with an unstable pole at $z = 2$
($\|S - 1\|_2^2 = 3$) equals $\frac{1}{2} \log_2(1 + 3) = 1$ bit per sample. -/
theorem example1_min_rate_eq_one :
    (1 / 2 : ℝ) * Real.logb 2 (1 + h2NormSq (optSensitivityTwo - 1)) = 1 := by
  rw [h2NormSq_optSensitivityTwo_sub_one]
  have h4 : (1 : ℝ) + 3 = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- Verification of the $(4, 2)$ stabilizing code parameters for $\gamma = 7.2$,
$\sigma_q^2 > 0$, $\sigma_v^2 = 7.2 \sigma_q^2$, and $\sigma^2 = 4 \sigma_q^2$:
the $\ell$-description SNRs are $1.8, 3.6, 5.4, 7.2$ for $\ell = 1, 2, 3, 4$, and the code
efficiency satisfies $1 / 4 < 1 / 2 < \eta < 1$. -/
theorem example1_four_two_code_props {σqSq σvSq σSq : ℝ}
    (hσq : 0 < σqSq) (hσv : σvSq = 7.2 * σqSq) (hσ : σSq = 4 * σqSq) :
    (∀ ℓ : ℕ, (ℓ : ℝ) * σvSq / σSq = (ℓ : ℝ) * 7.2 / 4) ∧
      ((1 : ℝ) * 7.2 / 4 = 1.8 ∧
        (2 : ℝ) * 7.2 / 4 = 3.6 ∧
        (3 : ℝ) * 7.2 / 4 = 5.4 ∧
        (4 : ℝ) * 7.2 / 4 = 7.2) ∧
      (1 / 2 < codeEfficiency 4 1.8 7.2 ∧ codeEfficiency 4 1.8 7.2 < 1) ∧
      (codeEfficiency 4 1.8 1.8 = 1 / 4 ∧
        codeEfficiency 4 1.8 1.8 < codeEfficiency 4 1.8 7.2) := by
  have hσq_ne : σqSq ≠ 0 := hσq.ne'
  have hsnr : ∀ ℓ : ℕ, (ℓ : ℝ) * σvSq / σSq = (ℓ : ℝ) * 7.2 / 4 := by
    intro ℓ
    rw [hσv, hσ]
    field_simp [hσq_ne]
  have hvals :
      (1 : ℝ) * 7.2 / 4 = 1.8 ∧
        (2 : ℝ) * 7.2 / 4 = 3.6 ∧
        (3 : ℝ) * 7.2 / 4 = 5.4 ∧
        (4 : ℝ) * 7.2 / 4 = 7.2 := by
    norm_num
  have hlog28_pos : 0 < Real.logb 2 (1 + 1.8) := Real.logb_pos one_lt_two (by norm_num)
  have hdenom_pos : 0 < (4 : ℝ) * Real.logb 2 (1 + 1.8) := mul_pos (by norm_num) hlog28_pos
  have h4cast : ((4 : ℕ) : ℝ) = 4 := by norm_num
  have heff_gt_half : 1 / 2 < codeEfficiency 4 1.8 7.2 := by
    rw [codeEfficiency_def, h4cast, div_lt_div_iff₀ (by norm_num) hdenom_pos]
    have hpow : (2 : ℝ) * Real.logb 2 (1 + 1.8) = Real.logb 2 ((1 + 1.8) ^ (2 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    have hlt : Real.logb 2 ((1 + 1.8) ^ (2 : ℕ)) < Real.logb 2 (1 + 7.2) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    linarith
  have heff_lt_one : codeEfficiency 4 1.8 7.2 < 1 := by
    rw [codeEfficiency_def, h4cast, div_lt_one hdenom_pos]
    have hpow : (4 : ℝ) * Real.logb 2 (1 + 1.8) = Real.logb 2 ((1 + 1.8) ^ (4 : ℕ)) := by
      rw [Real.logb_pow]
      norm_num
    have hlt : Real.logb 2 (1 + 7.2) < Real.logb 2 ((1 + 1.8) ^ (4 : ℕ)) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    linarith
  have hrep : codeEfficiency 4 1.8 1.8 = 1 / 4 := by
    simpa using codeEfficiency_repetition (by norm_num : 1 ≤ 4) (by norm_num : (0 : ℝ) < 1.8)
  refine ⟨hsnr, hvals, ⟨heff_gt_half, heff_lt_one⟩, hrep, ?_⟩
  linarith

/-- Coordinate family of centered Gaussian laws for `indepEncodingMeasure`: variance $\sigma_v^2$
on `none` and variance $\sigma^2$ on `some i`. -/
noncomputable def indepEncodingLaws (k : ℕ) (σvSq σSq : ℝ≥0) :
    Option (Fin k) → Measure ℝ
  | none => gaussianReal 0 σvSq
  | some _ => gaussianReal 0 σSq

instance instIsProbabilityMeasureIndepEncodingLaws (k : ℕ) (σvSq σSq : ℝ≥0)
    (idx : Option (Fin k)) : IsProbabilityMeasure (indepEncodingLaws k σvSq σSq idx) := by
  cases idx <;> dsimp [indepEncodingLaws] <;> infer_instance

/-- Product-Gaussian probability measure on `Option (Fin k) → ℝ` with independent zero-mean
Gaussian components of variances $\sigma_v^2$ (for `none`) and $\sigma^2$ (for `some i`). -/
noncomputable def indepEncodingMeasure (k : ℕ) (σvSq σSq : ℝ≥0) :
    Measure (Option (Fin k) → ℝ) :=
  Measure.pi (indepEncodingLaws k σvSq σSq)

/-- Defining unfolding equation for `indepEncodingMeasure`. -/
theorem indepEncodingMeasure_def (k : ℕ) (σvSq σSq : ℝ≥0) :
    indepEncodingMeasure k σvSq σSq = Measure.pi (indepEncodingLaws k σvSq σSq) :=
  rfl

instance instIsProbabilityMeasureIndepEncodingMeasure (k : ℕ) (σvSq σSq : ℝ≥0) :
    IsProbabilityMeasure (indepEncodingMeasure k σvSq σSq) := by
  rw [indepEncodingMeasure_def]
  infer_instance

private theorem example1_sensitivity_sub_one_eq :
    sensitivity example1Plant example1Controller - 1 =
      example1Controller.Ly * example1Plant.p21 * sensitivity example1Plant example1Controller := by
  have hp21 : example1Plant.p21 = example1Plant.p22 := rfl
  have hF : example1Controller.F = 1 := rfl
  have hLw : example1Controller.Lw = 0 := rfl
  have hwp : (1 - example1Controller.Lw * delayOp -
      example1Plant.p22 * example1Controller.F * example1Controller.Ly) ≠ 0 :=
    example1_isInternallyStable.1.2
  rw [hp21, sensitivity_def]
  field_simp [hwp]
  rw [hLw, hF]
  ring

/-- Concrete product-Gaussian probability space witness inhabiting `IsIndependentEncodings`,
`iIndepFun`, `HasGaussianLaw`, and `lemma1_independent_stabilizing_code` simultaneously for a
$(4, 2)$ stabilizing code on `example1LinearGaussianSystem` with $\sigma^2 = 1$. -/
theorem example1_joint_gaussian_witness :
    let σvNN : ℝ≥0 := ⟨signalVar example1LinearGaussianSystem,
      signalVar_nonneg example1LinearGaussianSystem⟩
    let μ : Measure (Option (Fin 4) → ℝ) := indepEncodingMeasure 4 σvNN 1
    let v : (Option (Fin 4) → ℝ) → ℝ := fun ω ↦ ω none
    let q : Fin 4 → (Option (Fin 4) → ℝ) → ℝ := fun i ω ↦ ω (some i)
    let w : Fin 4 → (Option (Fin 4) → ℝ) → ℝ := fun i ω ↦ v ω + q i ω
    IsProbabilityMeasure μ ∧
      ProbabilityTheory.HasGaussianLaw v μ ∧
      μ[v] = 0 ∧
      Var[v; μ] = signalVar example1LinearGaussianSystem ∧
      (∀ i : Fin 4, ProbabilityTheory.HasGaussianLaw (q i) μ) ∧
      (∀ i : Fin 4, μ[q i] = 0) ∧
      (∀ i : Fin 4, Var[q i; μ] = 1) ∧
      ProbabilityTheory.iIndepFun (Option.elim' v q) μ ∧
      ProbabilityTheory.iIndepFun q μ ∧
      IsIndependentEncodings v (measurable_pi_apply none) w μ ∧
      IsSnrStabilizingCode 4 2
        (h2NormSq (sensitivity example1Plant example1Controller - 1))
        (subsetSnr (signalVar example1LinearGaussianSystem) q μ) := by
  let σvNN : ℝ≥0 := ⟨signalVar example1LinearGaussianSystem,
    signalVar_nonneg example1LinearGaussianSystem⟩
  let μ : Measure (Option (Fin 4) → ℝ) := indepEncodingMeasure 4 σvNN 1
  let v : (Option (Fin 4) → ℝ) → ℝ := fun ω ↦ ω none
  let q : Fin 4 → (Option (Fin 4) → ℝ) → ℝ := fun i ω ↦ ω (some i)
  let w : Fin 4 → (Option (Fin 4) → ℝ) → ℝ := fun i ω ↦ v ω + q i ω
  have hprob : IsProbabilityMeasure μ := instIsProbabilityMeasureIndepEncodingMeasure 4 σvNN 1
  have hv_meas : Measurable v := measurable_pi_apply none
  have hq_meas : ∀ i : Fin 4, Measurable (q i) := fun i ↦ measurable_pi_apply (some i)
  have hv_map : μ.map v = gaussianReal 0 σvNN := by
    dsimp only [μ, v]
    rw [indepEncodingMeasure_def]
    exact (measurePreserving_eval (indepEncodingLaws 4 σvNN 1) none).map_eq
  have hq_map : ∀ i : Fin 4, μ.map (q i) = gaussianReal 0 1 := fun i ↦ by
    dsimp only [μ, q]
    rw [indepEncodingMeasure_def]
    exact (measurePreserving_eval (indepEncodingLaws 4 σvNN 1) (some i)).map_eq
  have hv_gauss : ProbabilityTheory.HasGaussianLaw v μ :=
    ⟨hv_meas.aemeasurable, by rw [hv_map]; infer_instance⟩
  have hq_gauss : ∀ i : Fin 4, ProbabilityTheory.HasGaussianLaw (q i) μ := fun i ↦
    ⟨(hq_meas i).aemeasurable, by rw [hq_map i]; infer_instance⟩
  have hv_mean : μ[v] = 0 := by
    have hmap : ∫ y, y ∂(μ.map v) = ∫ ω, v ω ∂μ :=
      integral_map hv_meas.aemeasurable measurable_id.aestronglyMeasurable
    rw [hv_map, integral_id_gaussianReal] at hmap
    exact hmap.symm
  have hq_mean : ∀ i : Fin 4, μ[q i] = 0 := fun i ↦ by
    have hmap : ∫ y, y ∂(μ.map (q i)) = ∫ ω, q i ω ∂μ :=
      integral_map (hq_meas i).aemeasurable measurable_id.aestronglyMeasurable
    rw [hq_map i, integral_id_gaussianReal] at hmap
    exact hmap.symm
  have hv_var : Var[v; μ] = signalVar example1LinearGaussianSystem := by
    rw [← variance_id_map hv_meas.aemeasurable, hv_map, variance_id_gaussianReal]
    rfl
  have hq_var : ∀ i : Fin 4, Var[q i; μ] = 1 := fun i ↦ by
    rw [← variance_id_map (hq_meas i).aemeasurable, hq_map i, variance_id_gaussianReal]
    simp
  have hind_opt : ProbabilityTheory.iIndepFun (Option.elim' v q) μ := by
    have heq : (fun idx : Option (Fin 4) ↦ fun ω : Option (Fin 4) → ℝ ↦ id (ω idx)) =
        Option.elim' v q := by
      ext idx ω
      cases idx <;> rfl
    rw [← heq]
    dsimp only [μ]
    rw [indepEncodingMeasure_def]
    exact iIndepFun_pi (μ := indepEncodingLaws 4 σvNN 1)
      (X := fun _ : Option (Fin 4) ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hind_q : ProbabilityTheory.iIndepFun q μ :=
    hind_opt.precomp (Option.some_injective (Fin 4))
  have hind_enc : IsIndependentEncodings v hv_meas w μ :=
    isIndependentEncodings_of_iIndepFun hv_meas hq_meas hind_opt
  let S := sensitivity example1LinearGaussianSystem.plant example1LinearGaussianSystem.controller
  let T := example1LinearGaussianSystem.controller.Ly * example1LinearGaussianSystem.plant.p21 * S
  have hLy_pos : 0 < h2NormSq T := example1_transferWFromD_h2NormSq_pos
  have hS_eq_Ly : h2NormSq (S - 1) = h2NormSq T := by
    change h2NormSq (sensitivity example1Plant example1Controller - 1) =
      h2NormSq (example1Controller.Ly * example1Plant.p21 *
        sensitivity example1Plant example1Controller)
    rw [example1_sensitivity_sub_one_eq]
  have hS_pos : 0 < h2NormSq (S - 1) := by
    rw [hS_eq_Ly]
    exact hLy_pos
  have hsnr_eq : snr example1LinearGaussianSystem = 2 * h2NormSq T := by
    rw [snr_eq]
    change h2NormSq (S - 1) + 1 / 1 * h2NormSq T = 2 * h2NormSq T
    rw [hS_eq_Ly]
    ring
  have hthresh :
      (1 : ℝ) < snr example1LinearGaussianSystem * (2 : ℝ) * h2NormSq T /
        (h2NormSq (S - 1) * (snr example1LinearGaussianSystem - h2NormSq (S - 1))) := by
    rw [hS_eq_Ly, hsnr_eq]
    have hLy_ne : h2NormSq T ≠ 0 := hLy_pos.ne'
    have hfour : (2 * h2NormSq T) * (2 : ℝ) * h2NormSq T /
        (h2NormSq T * (2 * h2NormSq T - h2NormSq T)) = 4 := by
      field_simp [hLy_ne]
      ring
    rw [hfour]
    norm_num
  have hstab := lemma1_independent_stabilizing_code example1LinearGaussianSystem
    (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 4) hS_pos hLy_pos
    hind_q hq_gauss zero_lt_one hq_var hthresh
  exact ⟨hprob, hv_gauss, hv_mean, hv_var, hq_gauss, hq_mean, hq_var,
    hind_opt, hind_q, hind_enc, hstab⟩

end Example1

end Papers.arxiv_2201_05488
